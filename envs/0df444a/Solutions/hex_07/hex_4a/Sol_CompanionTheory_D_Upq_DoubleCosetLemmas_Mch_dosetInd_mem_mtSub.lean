-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.dosetInd_mem_mtSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:46:14.853206+00:00
-- url     : https://prove2.me/submissions/b88eea77-2a85-4582-ac5e-48441554729a

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_c8.hex_80.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_Tj_mem_mtSub
import Theorems.hex_2f.hex_d3.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_conv_mem_mtSub
import Theorems.hex_b9.hex_43.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_neg_mem_mtSub
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_d9.hex_45.Thm_Formalism_UG_Final_HeckeConvMem
import Theorems.hex_4b.hex_8a.Thm_GlobalTheory_LFun_SatCompare_ne_zero_of_isUnifV
import Theorems.hex_25.hex_90.Thm_GlobalTheory_LFun_exists_isUnifV
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
import Theorems.hex_89.hex_0f.Thm_GlobalTheory_WeylGL_conv_supp
import Theorems.hex_eb.hex_0c.Thm_GlobalTheory_WeylGL_conv_top
import Theorems.hex_2d.hex_53.Thm_GlobalTheory_WeylGL_dosetInd_congr
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
import Theorems.hex_59.hex_54.Thm_GlobalTheory_WeylGL_dosetInd_of_not
import Theorems.hex_f0.hex_f8.Thm_GlobalTheory_WeylGL_gen_nat
import Theorems.hex_e5.hex_7d.Thm_GlobalTheory_WeylGL_tor_add
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_WeylGL_tor_const_comm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution {c t : ℕ} (g : GL (Fin (c + t)) (Cv v)) :
    dosetInd ℂ (KGL v (c + t)) g ∈ mtSub v c t := by
  have hK : IsCommensurated (KGL v (c + t)) := Final.GLintComm K v _
  obtain ⟨ϖ, hu⟩ := exists_isUnifV v
  have h0 := ne_zero_of_isUnifV hu
  have shift : ∀ g, dosetInd ℂ (KGL v (c + t)) g ∈ mtSub v c t →
      dosetInd ℂ (KGL v (c + t)) (tor h0 (fun _ => -1) * g) ∈ mtSub v c t := by
    intro g hg
    set z := tor h0 fun _ : Fin (c + t) => -1
    have hc := conv_mem_mtSub _ (neg_mem_mtSub hu h0) _ hg
    have hb := (Final.HeckeConvMem _ _ ℂ hK _ (Final.DosetIndMem _ (KGL v (c + t)) ℂ z) _
      (Final.DosetIndMem _ (KGL v (c + t)) ℂ g)).1
    have hne := conv_top hK z g
    have e : dosetInd ℂ (KGL v (c + t)) (z * g) = (conv (KGL v (c + t))
        (dosetInd ℂ (KGL v (c + t)) z)
        (dosetInd ℂ (KGL v (c + t)) g) (z * g))⁻¹ • conv (KGL v (c + t))
        (dosetInd ℂ (KGL v (c + t)) z) (dosetInd ℂ (KGL v (c + t)) g) := by
      funext x
      by_cases hx : ∃ a ∈ KGL v (c + t), ∃ b ∈ KGL v (c + t), x = a * (z * g) * b
      · rw [dosetInd_of_mem hx]
        obtain ⟨a, ha, b, hb', rfl⟩ := hx
        rw [Pi.smul_apply, hb ⟨a, ha⟩ ⟨b, hb'⟩, smul_eq_mul, inv_mul_cancel₀ hne]
      · rw [dosetInd_of_not hx, Pi.smul_apply, smul_eq_mul, eq_comm, mul_eq_zero]
        refine Or.inr (by_contra fun h => hx ?_)
        obtain ⟨y, y', ⟨a, ha, b, hb, rfl⟩, ⟨a', ha', b', hb', rfl⟩, rfl⟩ := conv_supp hK h
        refine ⟨a * b * a', mul_mem (mul_mem ha hb) ha', b', hb', ?_⟩
        have : z * (b * a') = b * a' * z := tor_const_comm h0 (-1) (b * a')
        calc a * z * b * (a' * g * b') = a * (z * (b * a')) * g * b' := by group
          _ = _ := by rw [this]; group
    rw [e]
    exact Submodule.smul_mem _ _ hc
  have hall : ∀ (N : ℕ) (a : Fin (c + t) → ℤ), Antitone a → (∀ i, 0 ≤ a i + N) →
      dosetInd ℂ (KGL v (c + t)) (tor h0 a) ∈ mtSub v c t := by
    intro N
    induction N with
    | zero =>
      intro a ha ha0
      obtain ⟨d, rfl⟩ : ∃ d : Fin (c + t) → ℕ, a = fun i => (d i : ℤ) :=
        ⟨fun i => (a i).toNat, funext fun i =>
          (Int.toNat_of_nonneg (by simpa using ha0 i)).symm⟩
      exact gen_nat h0 hu _ (Tj_mem_mtSub hu) conv_mem_mtSub _ _ d
        (fun a b hab => Int.ofNat_le.1 (ha hab)) rfl rfl
    | succ N ih =>
      intro a ha ha0
      have := shift _ (ih (fun i => a i + 1) (fun i j hij => by have := ha hij; simp only; omega)
        fun i => by have := ha0 i; push_cast at this; omega)
      rw [← tor_add] at this
      convert this using 3
      funext i
      simp
  obtain ⟨a, ha, hg⟩ := cartan h0 hu g
  rw [dosetInd_congr hg]
  refine hall (∑ i, (a i).natAbs) a ha fun i => ?_
  have := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega
