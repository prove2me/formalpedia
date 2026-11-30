-- Prove2me | solution 1 for GlobalTheory.HodgeHoriz.hodge_horiz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:09.26004+00:00
-- url     : https://prove2.me/submissions/46e56959-e8e3-4194-8fab-d93f48cac5d0

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Theorems.hex_c0.hex_be.Thm_GlobalTheory_HodgeHoriz_sum_form_eq_trace
import Theorems.hex_af.hex_44.Thm_GlobalTheory_HodgeHoriz_eq_zero_of_cols
import Theorems.hex_38.hex_a8.Thm_GlobalTheory_HodgeHoriz_weighted_sub
import Theorems.hex_96.hex_95.Thm_GlobalTheory_HodgeHoriz_diagVal_horizForm
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_HermFrame_IsHermFrame_two
import Theorems.hex_46.hex_aa.Thm_GlobalTheory_HermFrame_form_secondForm
import Theorems.hex_8d.hex_93.Thm_GlobalTheory_HermFrame_form_secondFormAdj_mul
import Theorems.hex_e1.hex_c4.Thm_GlobalTheory_HermFrame_form_self
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz
namespace GlobalTheory.HodgeHoriz
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.SubQuotCurvature →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ) (Y : Set E) (π : E → ι → ℂ)
    (AW eW : E → Matrix (Fin p) (Fin p) ℂ) (Aω eω : E → Matrix (Fin q) (Fin q) ℂ),
    IsHodgeFrame U ψ → 0 < a → 0 < b → IsFlagFamily Y U π AW → IsFlagFamily Y U π Aω →
    IsUnitaryFlagFrame Y (fun x => (a : ℂ) • quotGram (ψ x)) π AW eW →
    IsUnitaryFlagFrame Y (fun x => (b : ℂ) • -subGram (ψ x)) π Aω eω →
    ∀ y ∈ Y, ∀ lam : Fin (p + q) → ℝ, Antitone lam → ∀ ξ,
      0 ≤ diagVal (horizForm (fun x => (a : ℂ) • quotGram (ψ x)) π eW
            (fun i => lam (Fin.castAdd q i)) y) ξ +
          diagVal (horizForm (fun x => (b : ℂ) • -subGram (ψ x)) π eω
            (fun i => lam (Fin.natAdd p i)) y) ξ ∧
      (StrictAnti lam → secondForm ψ (π y) (fderiv ℂ π y ξ) ≠ 0 →
        0 < diagVal (horizForm (fun x => (a : ℂ) • quotGram (ψ x)) π eW
            (fun i => lam (Fin.castAdd q i)) y) ξ +
          diagVal (horizForm (fun x => (b : ℂ) • -subGram (ψ x)) π eω
            (fun i => lam (Fin.natAdd p i)) y) ξ) := by
  intro hSQ E _ _ _ _ _ ι _ p q U ψ a b Y π AW eW Aω eω hψ ha hb hF _ hW hω y hy lam hlam ξ
  have hz : π y ∈ U := hF.mapsTo hy
  have hu : ∀ z ∈ U, IsUnit (subGram (ψ z)).det := fun z hz => by
    have := (isUnit_iff_isUnit_det _).1 (hψ.neg_sub z hz).isUnit
    rw [det_neg] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨hS, hQ, hat⟩ := (hSQ (ι → ℂ) (Fin q) (Fin p) U ψ).1 hψ.isHermFrame hu
  obtain ⟨-, -, hadj, -, hcS, hcQ⟩ := hat _ hz
  set v := fderiv ℂ π y ξ with hv
  set B := secondForm ψ (π y) v with hB
  set B' := secondFormAdj ψ (π y) v with hB'
  have hh := hψ.isHermFrame.herm _ hz
  have cW : curv (fun x => (a : ℂ) • quotGram (ψ x)) (π y) v v = B * B' := by
    have := curv_smul (f := fun _ => a) contDiffAt_const ha.ne' (hQ.two hz) (hQ.isUnit _ hz) v v
    rw [hcQ, hψ.flat _ hz] at this
    refine this.trans ?_
    simp [blockQQ, GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.wedgeHolAnti, hB, hB']
  have cω : curv (fun x => (b : ℂ) • -subGram (ψ x)) (π y) v v = -(B' * B) := by
    have := curv_smul (f := fun _ => -b) contDiffAt_const (neg_ne_zero.2 hb.ne') (hS.two hz)
      (hS.isUnit _ hz) v v
    rw [hcS, hψ.flat _ hz] at this
    have e : (fun x => (b : ℂ) • -subGram (ψ x)) =
        fun x => ((-b : ℝ) : ℂ) • GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.gramS ψ x := by
      funext x; simp [GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.gramS]
    rw [e]
    refine this.trans ?_
    simp [blockSS, GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.wedgeAntiHol, hB, hB']
  have pS := hψ.neg_sub _ hz
  have pQ := hψ.pos_quot _ hz
  have fneg : ∀ s t, form (-subGram (ψ (π y))) s t = -form (subGram (ψ (π y))) s t := fun s t => by
    simp [form, neg_mulVec]
  set x : Fin p → ℝ := fun i => a * gnorm (-subGram (ψ (π y))) (B' *ᵥ fun c => eW y c i) ^ 2
    with hxd
  set w : Fin q → ℝ := fun j => b * gnorm (quotGram (ψ (π y))) (B *ᵥ fun c => eω y c j) ^ 2
    with hwd
  have hX : ∀ i, curvDiag (fun x => (a : ℂ) • quotGram (ψ x)) π eW i y ξ ξ = ((-x i : ℝ) : ℂ) := by
    intro i
    rw [curvDiag, ← hv, cW, form_smul, ← mulVec_mulVec, hB, form_secondForm hh (hu _ hz), ← hB',
      hxd, ofReal_neg, ofReal_mul, ← form_self pS.posSemidef, fneg]
    ring
  have hY : ∀ j, curvDiag (fun x => (b : ℂ) • -subGram (ψ x)) π eω j y ξ ξ = (w j : ℂ) := by
    intro j
    rw [curvDiag, ← hv, cω, form_smul, fneg, hB, hB', form_secondFormAdj_mul hh (hu _ hz), ← hB,
      hwd, ofReal_mul, ← form_self pQ.posSemidef, neg_neg]
  have hsum : ∑ i, x i = ∑ j, w j := by
    have h1 := sum_form_eq_trace (hW.unitary y hy) (B * B')
    have h2 := sum_form_eq_trace (hω.unitary y hy) (-(B' * B))
    rw [← cW] at h1
    rw [← cω] at h2
    have h1' : ∑ i, ((-x i : ℝ) : ℂ) = (B * B').trace := by
      rw [← cW, ← h1]; exact Finset.sum_congr rfl fun i _ => (hX i).symm
    have h2' : ∑ j, (w j : ℂ) = (-(B' * B)).trace := by
      rw [← cω, ← h2]; exact Finset.sum_congr rfl fun i _ => (hY i).symm
    rw [trace_neg, trace_mul_comm, ← h1'] at h2'
    have : ((∑ j, w j : ℝ) : ℂ) = ((∑ i, x i : ℝ) : ℂ) := by
      push_cast at h2' ⊢
      rw [h2', Finset.sum_neg_distrib, neg_neg]
    exact (ofReal_injective this).symm
  have hlt : ∀ (i : Fin p) (j : Fin q), Fin.castAdd q i < Fin.natAdd p j := fun i j => by
    rw [Fin.lt_def]; simp; omega
  obtain ⟨r1, r2⟩ := weighted_sub x (fun i => lam (Fin.castAdd q i)) w
    (fun j => lam (Fin.natAdd p j)) (fun i => by positivity) (fun j => by positivity) hsum
    fun i j => hlam (hlt i j).le
  have hval : diagVal (horizForm (fun x => (a : ℂ) • quotGram (ψ x)) π eW
            (fun i => lam (Fin.castAdd q i)) y) ξ +
          diagVal (horizForm (fun x => (b : ℂ) • -subGram (ψ x)) π eω
            (fun i => lam (Fin.natAdd p i)) y) ξ = (2 * Real.pi)⁻¹ *
          (∑ i, lam (Fin.castAdd q i) * x i - ∑ j, lam (Fin.natAdd p j) * w j) := by
    rw [diagVal_horizForm _ _ _ _ _ _ _ hX, diagVal_horizForm _ _ _ _ _ _ _ hY]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [hval]
  refine ⟨mul_nonneg hπ.le r1, fun hst hB0 => mul_pos hπ (r2 (fun i j => hst (hlt i j)) ?_)⟩
  by_contra hc
  push Not at hc
  refine hB0 (eq_zero_of_cols (hω.unitary y hy) fun j => ?_)
  by_contra hne
  have := gnorm_pos pQ hne
  have h3 : 0 < w j := by positivity
  exact h3.ne' (hc j)
end GlobalTheory.HodgeHoriz
