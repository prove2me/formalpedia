-- Prove2me | solution 1 for GlobalTheory.EisNonConst.nonconst_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T21:43:27.84238+00:00
-- url     : https://prove2.me/submissions/df37f82d-54bb-4be9-ac91-6c65f0ce7938

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_e7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepNeZero
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivLatticeClassesFibreSummandStatement
import Definitions.hex_6a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivFourierClassesPosConeSummandStatement
import Definitions.hex_ba.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumEqConeSum
import Definitions.hex_e9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinNonconstantTermsHasSum
import Theorems.hex_5f.hex_c8.Thm_GlobalTheory_EisNonConst_qTerm_norm
import Theorems.hex_3d.hex_a8.Thm_GlobalTheory_EisPerB_lattice_sum_eq_cone_sum
import Theorems.hex_43.hex_83.Thm_GlobalTheory_SlopeTestRemainingChoices_EisFibre_rep_ne_zero
import Theorems.hex_34.hex_74.Thm_GlobalTheory_T_exists_equiv_fourierClasses_posCone_summand
import Theorems.hex_f3.hex_ef.Thm_GlobalTheory_T_exists_equiv_latticeClasses_fibre_summand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.EisNonConst
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.SlopeTestRemainingChoices.EisFibre
namespace GlobalTheory.EisNonConst
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent.Lipschitz →
  ∀ (𝔞 𝔟 : GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.Frac F) (k : ℕ), 2 ≤ k → Even k →
  (∀ z ∈ GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.upperHalf F, Summable (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.eisClass 𝔞 𝔟 k 0 z)) →
  ∀ z ∈ GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.upperHalf F, Summable (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.qClass 𝔞 𝔟 k z) ∧
    HasSum (fun c : {c : Quotient (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.latRel 𝔞 𝔟) // c.out.1.2 ≠ 0} => GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.eisClass 𝔞 𝔟 k 0 z c)
      ((GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.omegaFactor 𝔞 : ℂ) ^ k / (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.cK F k : ℂ) * ∑' c, GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.qClass 𝔞 𝔟 k z c) := by
  intro F _ _ _ hL 𝔞 𝔟 k hk2 hke hsum z hz
  obtain ⟨e1, he1⟩ := GlobalTheory.T.exists_equiv_latticeClasses_fibre_summand F 𝔞 𝔟
  obtain ⟨e2, he2⟩ := GlobalTheory.T.exists_equiv_fourierClasses_posCone_summand F 𝔞 𝔟
  set C : ℂ := (omegaFactor 𝔞 : ℂ) ^ k / (cK F k : ℂ) with hC
  set y : Emb F → ℂ := fun τ => Complex.I * ((z τ).im : ℂ) with hy_def
  have hdF : 0 < dF F := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hN : 0 < nrm 𝔞 := by
    unfold nrm
    have h2 : FractionalIdeal.absNorm (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact 𝔞.ne_zero
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) h2.symm
  have hCne : C ≠ 0 := by
    have h1 : 0 < omegaFactor 𝔞 := mul_pos (Real.rpow_pos_of_pos hdF _) hN
    have h2 : 0 < cK F k := mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) (Real.rpow_pos_of_pos hdF _)
    rw [hC]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast h1.ne')) (by exact_mod_cast h2.ne')
  have hy : y ∈ upperHalf F := fun τ => by simpa [hy_def] using hz τ

  have hlat : ∀ w ∈ upperHalf F, Summable (fun x : (Σ _β : NzCls 𝔟, (latM 𝔞 : Set F)) =>
      eisTerm k 0 w ((x.2 : F), rep x.1)) := by
    intro w hw
    have h1 : Summable (fun c : {c : Quotient (latRel 𝔞 𝔟) // c.out.1.2 ≠ 0} => eisClass 𝔞 𝔟 k 0 w c) :=
      (hsum w hw).subtype _
    have h2 := (e1.summable_iff (f := fun c : {c : Quotient (latRel 𝔞 𝔟) // c.out.1.2 ≠ 0} => eisClass 𝔞 𝔟 k 0 w c)).2 h1
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply]
    exact he1 k hke 0 w x

  have hqfib : ∀ β : NzCls 𝔟, Summable (fun ν : posCone 𝔞 (rep β) => ‖qTerm 𝔞 k z (ν.1, rep β)‖) := by
    intro β
    have := (GlobalTheory.EisPerB.lattice_sum_eq_cone_sum F hL 𝔞 k hk2 hke (rep β) (rep_ne_zero β) y hy).1
    rw [← Complex.summable_ofReal]
    refine this.congr fun ν => ?_
    exact (qTerm_norm 𝔞 k z _).symm
  have hqsig : Summable (fun x : (Σ β : NzCls 𝔟, posCone 𝔞 (rep β)) => qTerm 𝔞 k z (x.2.1, rep x.1)) := by
    refine Summable.of_norm ?_
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨hqfib, ?_⟩
    have hmarg : Summable (fun β : NzCls 𝔟 => ∑' a : (latM 𝔞 : Set F), ‖eisTerm k 0 y ((a : F), rep β)‖) :=
      (summable_norm_iff.2 (hlat y hy)).sigma
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun β => ?_) (hmarg.mul_left ‖C‖⁻¹)
    obtain ⟨-, hP⟩ := GlobalTheory.EisPerB.lattice_sum_eq_cone_sum F hL 𝔞 k hk2 hke (rep β) (rep_ne_zero β) y hy
    have hfib := hqfib β
    have hT : ((∑' ν : posCone 𝔞 (rep β), ‖qTerm 𝔞 k z (ν.1, rep β)‖ : ℝ) : ℂ) =
        ∑' ν : posCone 𝔞 (rep β), qTerm 𝔞 k y (ν.1, rep β) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun ν => qTerm_norm 𝔞 k z _
    have hE : ∑' ν : posCone 𝔞 (rep β), qTerm 𝔞 k y (ν.1, rep β) =
        C⁻¹ * ∑' a : (latM 𝔞 : Set F), eisTerm k 0 y ((a : F), rep β) := by
      rw [hP.tsum_eq, ← mul_assoc, inv_mul_cancel₀ hCne, one_mul]
    have hnn : 0 ≤ ∑' ν : posCone 𝔞 (rep β), ‖qTerm 𝔞 k z (ν.1, rep β)‖ := tsum_nonneg fun _ => norm_nonneg _
    calc ∑' ν : posCone 𝔞 (rep β), ‖qTerm 𝔞 k z (ν.1, rep β)‖
        = ‖((∑' ν : posCone 𝔞 (rep β), ‖qTerm 𝔞 k z (ν.1, rep β)‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖C‖⁻¹ * ‖∑' a : (latM 𝔞 : Set F), eisTerm k 0 y ((a : F), rep β)‖ := by
          rw [hT, hE, norm_mul, norm_inv]
      _ ≤ ‖C‖⁻¹ * ∑' a : (latM 𝔞 : Set F), ‖eisTerm k 0 y ((a : F), rep β)‖ := by
          gcongr
          exact norm_tsum_le_tsum_norm ((summable_norm_iff.2 (hlat y hy)).sigma_factor β)
  have hq : Summable (qClass 𝔞 𝔟 k z) := by
    have : Summable (qClass 𝔞 𝔟 k z ∘ e2) := hqsig.congr fun x => (he2 k z x).symm
    exact (e2.summable_iff).1 this
  refine ⟨hq, ?_⟩

  have hQ : HasSum (fun β : NzCls 𝔟 => ∑' ν : posCone 𝔞 (rep β), qTerm 𝔞 k z (ν.1, rep β)) (∑' c, qClass 𝔞 𝔟 k z c) := by
    have h1 : HasSum (fun x => qTerm 𝔞 k z (x.2.1, rep x.1) : (Σ β : NzCls 𝔟, posCone 𝔞 (rep β)) → ℂ) (∑' c, qClass 𝔞 𝔟 k z c) := by
      have := (e2.hasSum_iff (f := qClass 𝔞 𝔟 k z)).2 hq.hasSum
      exact this.congr_fun fun x => (he2 k z x).symm
    exact h1.sigma fun β => (hqsig.sigma_factor β).hasSum
  have hL1 : HasSum (fun x : (Σ _β : NzCls 𝔟, (latM 𝔞 : Set F)) => eisTerm k 0 z ((x.2 : F), rep x.1))
      (C * ∑' c, qClass 𝔞 𝔟 k z c) := by
    have hs := (hlat z hz).hasSum
    have hg := hs.sigma fun β => (GlobalTheory.EisPerB.lattice_sum_eq_cone_sum F hL 𝔞 k hk2 hke (rep β) (rep_ne_zero β) z hz).2
    rw [(hQ.mul_left C).unique hg]
    exact hs
  have : HasSum (fun x => eisClass 𝔞 𝔟 k 0 z (e1 x).1) (C * ∑' c, qClass 𝔞 𝔟 k z c) :=
    hL1.congr_fun fun x => he1 k hke 0 z x
  exact (e1.hasSum_iff (f := fun c : {c : Quotient (latRel 𝔞 𝔟) // c.out.1.2 ≠ 0} => eisClass 𝔞 𝔟 k 0 z c)).1 this
end GlobalTheory.EisNonConst
