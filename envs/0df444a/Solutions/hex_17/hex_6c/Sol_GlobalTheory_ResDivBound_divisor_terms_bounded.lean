-- Prove2me | solution 1 for GlobalTheory.ResDivBound.divisor_terms_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:33:09.974784+00:00
-- url     : https://prove2.me/submissions/ff8353a9-888e-46ff-aab1-c8d7936194bd

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlasStatement
import Definitions.hex_1a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotentialStatement
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlasStatement
import Definitions.hex_04.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundTwo
import Theorems.hex_d7.hex_87.Thm_GlobalTheory_T_boundary_potential_section_atlas
import Theorems.hex_69.hex_c3.Thm_GlobalTheory_T_snc_atlas_rank_drop_potential
import Theorems.hex_5c.hex_57.Thm_GlobalTheory_T_snc_component_holomorphic_atlas
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResDivBound
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
theorem solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas (n + 1) Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    (∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k)) →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∃ Bk : ∀ k, FinHolAtlas n (W k), (∀ k, HoloMap (Bk k) B Subtype.val) ∧ ∃ C : ℝ,
      ∀ (R : ℕ) (T : Fin n → LocPot Y), (∀ k, T k = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T k = α.pullback μ hμ.1) → ∀ k, 1 ≤ e 0 k →
        -C ≤ mInt (Bk k) (fun i => (T i).pullback Subtype.val continuous_subtype_val) (fun y => w R (μ y.1)) := by
  intro d X _ _ _ A m α Λ σ c hset L s hL hs hs1 n Y _ _ _ B hB μ hμ r W e hsnc hRD w K hw hpsh hbd
  choose Bk hBk hBkA using GlobalTheory.T.snc_component_holomorphic_atlas n Y B X μ (m + 1) r (Fin.cons L Λ) (Fin.cons s σ) W e hsnc
  refine ⟨Bk, hBk, ?_⟩
  have key : ∀ k, ∃ c : ℝ, ∀ (R : ℕ) (T : Fin n → LocPot Y),
      (∀ i, T i = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T i = α.pullback μ hμ.1) → 1 ≤ e 0 k →
        -c ≤ mInt (Bk k) (fun i => (T i).pullback Subtype.val continuous_subtype_val)
          (fun y => w R (μ y.1)) := by
    intro k
    by_cases hk : ∃ i : Fin m, 1 ≤ e i.succ k
    · refine ⟨0, fun R T hT he0 => ?_⟩
      classical
      let Φ : Fin n → LocPot X := fun i =>
        if T i = α.pullback μ hμ.1 then α else α + LocPot.ofFun (w R)
      have hα : IsPotential A α := hset.1
      have hΦ : ∀ i, IsPotential A (Φ i) := by
        intro i
        by_cases h : T i = α.pullback μ hμ.1
        · simp only [Φ, if_pos h]; exact hα
        · simp only [Φ, if_neg h]
          exact isPotentialAdd A _ _ hα (isPotential_ofFun A (w R) (hw R))
      have hTΦ : (fun i => (T i).pullback (Subtype.val : W k → Y) continuous_subtype_val) =
          fun i => ((Φ i).pullback μ hμ.1).pullback (Subtype.val : W k → Y) continuous_subtype_val := by
        funext i
        by_cases h : T i = α.pullback μ hμ.1
        · simp only [Φ, if_pos h, h]
        · simp only [Φ, if_neg h]
          rw [(hT i).resolve_right h]
      rw [hTΦ, GlobalTheory.T.snc_atlas_rank_drop_potential d n X Y A B μ hμ (m + 1) r (Fin.cons L Λ) (Fin.cons s σ) W e k (Bk k) (hBk k)
        (hBkA k) (hRD k he0 hk) Φ hΦ (fun y => w R (μ y.1))]
      simp
    · push_neg at hk
      have hk' : ∀ i : Fin m, e i.succ k = 0 := fun i => by have := hk i; omega
      by_cases he0 : 1 ≤ e 0 k
      · obtain ⟨c, hc⟩ := GlobalTheory.T.boundary_potential_section_atlas d X A m α Λ σ c hset L s hL hs hs1 n Y B hB μ hμ r W e hsnc w K hw hpsh
          hbd k (Bk k) (hBk k) (hBkA k) he0 hk'
        exact ⟨c, fun R T hT _ => hc R T hT⟩
      · exact ⟨0, fun R T hT h => absurd h he0⟩
  choose c hc using key
  refine ⟨∑ k, |c k|, fun R T hT k he0 => ?_⟩
  have h1 := hc k R T hT he0
  have h2 : c k ≤ ∑ k, |c k| := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ k))
  linarith
