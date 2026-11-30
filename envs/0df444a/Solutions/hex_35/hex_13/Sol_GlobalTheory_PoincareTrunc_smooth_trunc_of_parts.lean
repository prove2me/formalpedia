-- Prove2me | solution 1 for GlobalTheory.PoincareTrunc.smooth_trunc_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:42.848878+00:00
-- url     : https://prove2.me/submissions/6e1f53c5-5ebb-4906-bc7c-6a68f667b516

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmoothStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_PoincareTrunc_exists_exact_truncation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PoincareTrunc
open Filter Topology
open scoped ContDiff
namespace GlobalTheory.PoincareTrunc
theorem _root_.solution (hsm : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1) →
    IsClosed (boundary σ) ∧ A.SmoothOn (boundary σ)ᶜ (fun y => pFun Λ σ c y / 2)) (hlv : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (x : X) (j : Fin A.n), ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (α.U x ∩ (boundary σ)ᶜ),
      ∀ w : Fin d → ℂ, 0 ≤ levi ((fun z => α.φ x z + pFun Λ σ c z / 2) ∘ (A.chart j).symm) y w) (hbt : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ a : ℝ, closure {x | x ∈ (boundary σ)ᶜ ∧ -a ≤ pFun Λ σ c x / 2} ⊆ (boundary σ)ᶜ) : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∃ (w : ℕ → X → ℝ) (K : ℝ) (O : ℕ → Set X),
      (∀ R, A.Smooth (w R)) ∧ (∀ R, IsPsh A (α + LocPot.ofFun (w R))) ∧
      (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) ∧
      (∀ R, IsOpen (O R)) ∧ Monotone O ∧ (∀ R, O R ⊆ (boundary σ)ᶜ) ∧
      (∀ x, x ∉ boundary σ → ∃ R, x ∈ O R) ∧
      (∀ R, ∀ x ∈ O R, w R x = pFun Λ σ c x / 2) := by
  intro d X _ _ _ A m α Λ σ c h
  obtain ⟨hα, hαpos, hΛ, hadm⟩ := h
  have hΛ' : ∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1 := fun i => ⟨(hΛ i).1, (hΛ i).2.1, (hΛ i).2.2.2⟩
  obtain ⟨hZ, hsmu⟩ := hsm d X A m Λ σ c hΛ'
  set Z := boundary σ with hZdef
  set u : X → ℝ := fun y => pFun Λ σ c y / 2 with hu
  have hc : 0 < c := hadm.1
  have hlogr : ∀ i y, 0 ≤ Real.log (rFun (Λ i) (σ i) y) := by
    intro i y
    have h0 : 0 ≤ normSec (Λ i) (σ i) y := by unfold normSec; positivity
    have h1 : logNormSec (Λ i) (σ i) y ≤ 0 := Real.log_nonpos h0 ((hΛ i).2.2.2 y)
    have h2 : (1 : ℝ) ≤ rFun (Λ i) (σ i) y := by
      unfold rFun
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg h2
  have hsum : ∀ y, 0 ≤ ∑ i, Real.log (rFun (Λ i) (σ i) y) :=
    fun y => Finset.sum_nonneg fun i _ => hlogr i y
  have hneg : ∀ x ∈ Zᶜ, u x ≤ 0 := by
    intro x _
    simp only [hu, pFun]
    have := hsum x
    have : 0 ≤ c * ∑ i, Real.log (rFun (Λ i) (σ i) x) := mul_nonneg hc.le this
    linarith
  have hpsh : IsPsh A α := fun x j y hy w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [levi]
    · exact (hαpos x j y hy w hw).le
  have htr : ∀ R : ℕ, ∃ v : X → ℝ, A.Smooth v ∧ IsPsh A (α + LocPot.ofFun v) ∧
      (∀ x ∈ Zᶜ, u x ≤ v x ∧ v x ≤ 0) ∧ ∀ x ∈ Zᶜ, -((R : ℝ) + 2) + 2 ≤ u x → v x = u x :=
    fun R => exists_exact_truncation d X A α Z u ((R : ℝ) + 2) (by linarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R)]) hZ hα hpsh hsmu hneg
      (hlv d X A m α Λ σ c ⟨hα, hαpos, hΛ, hadm⟩) (hbt d X A m α Λ σ c ⟨hα, hαpos, hΛ, hadm⟩)
  choose w hw1 hw2 hw3 hw4 using htr

  have hcont : ∀ x ∈ Zᶜ, ContinuousAt u x := by
    intro x hx
    obtain ⟨j, hj⟩ := A.cover x
    have hO := (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
    have hxO : A.chart j x ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ :=
      ⟨(A.chart j).map_source hj, by simp only [Set.mem_preimage, (A.chart j).left_inv hj]; exact hx⟩
    have h1 : ContinuousAt (u ∘ (A.chart j).symm) (A.chart j x) :=
      ((hsmu j).continuousOn.continuousAt (hO.mem_nhds hxO))
    have h2 : ContinuousAt ((u ∘ (A.chart j).symm) ∘ A.chart j) x :=
      h1.comp ((A.chart j).continuousAt hj)
    refine h2.congr ?_
    filter_upwards [(A.chart j).open_source.mem_nhds hj] with y hy
    simp [(A.chart j).left_inv hy]
  refine ⟨w, c / 2, fun R => {x | x ∈ Zᶜ ∧ -(R : ℝ) < u x}, hw1, hw2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R x hx
    have h3 := hw3 R x hx
    refine ⟨?_, h3.2⟩
    have e1 : u x = pFun Λ σ c x / 2 := rfl
    rw [e1] at h3
    unfold pFun at h3
    refine le_trans ?_ h3.1
    nlinarith
  · intro R
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hZ.isOpen_compl.mem_nhds hx.1,
      (hcont x hx.1).eventually (lt_mem_nhds hx.2)] with y h1 h2
    exact ⟨h1, h2⟩
  · intro R R' hRR' x hx
    refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
    have : (R : ℝ) ≤ R' := by exact_mod_cast hRR'
    linarith
  · intro R x hx
    exact hx.1
  · intro x hx
    obtain ⟨R, hR⟩ := exists_nat_gt (-u x)
    exact ⟨R, hx, by linarith⟩
  · intro R x hx
    exact hw4 R x hx.1 (by linarith [hx.2])
end GlobalTheory.PoincareTrunc
