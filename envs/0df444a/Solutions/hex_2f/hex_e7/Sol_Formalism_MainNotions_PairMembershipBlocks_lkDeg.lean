-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.lkDeg
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:22:14.887578+00:00
-- url     : https://prove2.me/submissions/a023425b-b3a4-4410-9391-e222519bc730

import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entry_le_last
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone
import Theorems.hex_96.hex_dc.Thm_Formalism_MainNotions_NormalSetCounting_fr_rev_inj
import Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_NormalSetCounting_ll_between
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_NormalSetCounting_restSpec

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

noncomputable section

open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.NormalSetCounting
open Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.TraceSpectra

section Degree

variable {ι : Type*} {n : ℕ}

private theorem blockDegree_add (a b : ι × Fin n →₀ ℕ) (x : ι) :
    multideg (a + b) x = multideg a x + multideg b x := by
  simp [multideg, Finset.sum_add_distrib]

private theorem blockDegree_nsmul (k : ℕ) (a : ι × Fin n →₀ ℕ) (x : ι) :
    multideg (k • a) x = k * multideg a x := by
  simp [multideg, Finset.mul_sum]

private theorem blockDegree_single (v : ι × Fin n) (k : ℕ) (x : ι) :
    multideg (Finsupp.single v k) x = if v.1 = x then k else 0 := by
  rcases v with ⟨y, a⟩
  by_cases h : y = x
  · subst y
    simp [multideg, Finsupp.single_apply]
  · simp [multideg, Prod.ext_iff, h]

end Degree

section Substitution

variable {p n' r J : ℕ} [NeZero n'] [NeZero r] [NeZero J]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} (Dt : SignedChainData p O r J)

private theorem phiVariable (hV : Fr.Valid L₁ N₁)
    (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (hJ : 2 ≤ J) (j : ZMod J)
    (v : ℤ × Fin r) (hv : v.1 ∈ Fr.letters (segZ j)) :
    ∃ e : TL J Dt.nL r × Fin r →₀ ℕ, PhiJ Fr Dt j (X v) = monomial e 1 ∧
      ∀ m : Fin r, multideg e ⟨j - 1, Sum.inr m⟩ =
        Dt.P (j - 1) m * (if v.1 = Fr.fr (segZ j - 1) (r - 1 - m.val) then 1 else 0) := by
  have : Fact (1 < J) := ⟨by omega⟩
  have hne : j ≠ j - 1 := by
    intro h
    have h1 : (1 : ZMod J) = 0 := by linear_combination h
    exact one_ne_zero h1
  have hr : 1 ≤ r := NeZero.one_le
  have hgap := hV.2.2.2.1 (segZ j - 1)
  rw [sub_add_cancel] at hgap
  rw [PhiJ, AlgHom.comp_apply, chi, aeval_X, if_pos hv]
  rcases restSpec n' r Fr L₁ N₁ hV J Dt.nL hnL j v.1 hv with
    ⟨l, hy, hml⟩ | ⟨k, hy, hml⟩ | ⟨k, hy, hml⟩
  · rw [hml]
    refine ⟨Finsupp.single (⟨j, Sum.inl l⟩, v.2) 1, ?_, fun m => ?_⟩
    · rw [SignedChainData.ph, aeval_X]
      rfl
    · rw [blockDegree_single, if_neg (fun h => hne (congrArg Sigma.fst h)), if_neg, mul_zero]
      intro h
      have hlo := (ll_between hnL j l).1
      have hhi := frame_entry_le_last Fr L₁ N₁ hV (segZ j - 1) (r - 1 - m.val) (by omega)
      omega
  · rw [hml]
    refine ⟨Finsupp.single (⟨j, Sum.inr k⟩, v.2) 1, ?_, fun m => ?_⟩
    · rw [SignedChainData.ph, aeval_X]
      rfl
    · rw [blockDegree_single, if_neg (fun h => hne (congrArg Sigma.fst h)), if_neg, mul_zero]
      intro h
      have hlo := frame_row_monotone Fr L₁ N₁ hV (segZ j) (r - 1 - k.val) (by omega)
      have hhi := frame_entry_le_last Fr L₁ N₁ hV (segZ j - 1) (r - 1 - m.val) (by omega)
      omega
  · rw [hml]
    refine ⟨Finsupp.single (⟨j - 1, Sum.inr k⟩, v.2) (Dt.P (j - 1) k), ?_, fun m => ?_⟩
    · rw [SignedChainData.ph, aeval_X]
      exact X_pow_eq_monomial
    · rw [blockDegree_single]
      by_cases hkm : k = m
      · subst m
        rw [if_pos rfl, if_pos hy, mul_one]
      · have hout : (⟨j - 1, Sum.inr k⟩ : TL J Dt.nL r) ≠ ⟨j - 1, Sum.inr m⟩ := by
          intro h
          exact hkm (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
        have hin : v.1 ≠ Fr.fr (segZ j - 1) (r - 1 - m.val) := by
          rw [hy]
          exact fun h => hkm (fr_rev_inj hV _ h)
        rw [if_neg hout, if_neg hin, mul_zero]

private theorem phiMonomial (hV : Fr.Valid L₁ N₁)
    (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (hJ : 2 ≤ J) (j : ZMod J)
    (μ : ℤ × Fin r →₀ ℕ) (hμ : ∀ v ∈ μ.support, v.1 ∈ Fr.letters (segZ j)) :
    ∃ ν : TL J Dt.nL r × Fin r →₀ ℕ,
      (∀ c : KK O, PhiJ Fr Dt j (monomial μ c) = monomial ν c) ∧
      ∀ m : Fin r, multideg ν ⟨j - 1, Sum.inr m⟩ =
        Dt.P (j - 1) m * multideg μ (Fr.fr (segZ j - 1) (r - 1 - m.val)) := by
  induction μ using Finsupp.induction_linear with
  | zero =>
    exact ⟨0, fun c => MvPolynomial.algHom_C _ c, fun m => by simp [multideg]⟩
  | add f g ihf ihg =>
    obtain ⟨ef, hφf, hdegf⟩ := ihf fun v hv => hμ v (by
      rw [Finsupp.mem_support_iff] at hv ⊢
      rw [Finsupp.add_apply]
      omega)
    obtain ⟨eg, hφg, hdegg⟩ := ihg fun v hv => hμ v (by
      rw [Finsupp.mem_support_iff] at hv ⊢
      rw [Finsupp.add_apply]
      omega)
    refine ⟨ef + eg, fun c => ?_, fun m => ?_⟩
    · have hmul : (monomial (f + g) c : MvPolynomial (ℤ × Fin r) (KK O)) =
          monomial f c * monomial g 1 := by rw [monomial_mul, mul_one]
      rw [hmul, map_mul, hφf, hφg, monomial_mul, mul_one]
    · rw [blockDegree_add, blockDegree_add, hdegf, hdegg, mul_add]
  | single v k =>
    by_cases hk : k = 0
    · subst k
      refine ⟨0, fun c => ?_, fun m => by simp [multideg]⟩
      rw [Finsupp.single_zero]
      exact MvPolynomial.algHom_C _ c
    · have hv := hμ v (by simpa [Finsupp.mem_support_iff] using hk)
      obtain ⟨e, hφ, hdeg⟩ := phiVariable Dt hV hnL hJ j v hv
      refine ⟨k • e, fun c => ?_, fun m => ?_⟩
      · have hpow : (monomial (Finsupp.single v k) c : MvPolynomial (ℤ × Fin r) (KK O)) =
            C c * X v ^ k := by rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
        rw [hpow, map_mul, map_pow, hφ, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          monomial_pow, one_pow, C_mul_monomial, mul_one]
      · rw [blockDegree_nsmul, hdeg, blockDegree_single]
        split_ifs <;> simp [Nat.mul_comm]

end Substitution

theorem solution : LkDeg := by
  intro p _ n' r _ _ O _ _ _ Fr L₁ N₁ hV J _ Dt hTie hJ j F hF δ hδ ν hν m
  have hsum := congrArg (PhiJ Fr Dt j) F.as_sum
  rw [map_sum] at hsum
  rw [hsum] at hν
  obtain ⟨μ, hμ, hνμ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hν)
  obtain ⟨e, hφ, hdeg⟩ := phiMonomial Dt hV hTie.2.1 hJ j μ fun v hv =>
    (mem_supported.1 hF) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨μ, hμ, hv⟩))
  rw [hφ] at hνμ
  have hνe := Finset.mem_singleton.1 (support_monomial_subset hνμ)
  rw [hνe, hdeg, hδ μ hμ]
