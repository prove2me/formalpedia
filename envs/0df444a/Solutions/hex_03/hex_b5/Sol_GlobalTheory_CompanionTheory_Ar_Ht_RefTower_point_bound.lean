-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefTower.point_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:44:09.437789+00:00
-- url     : https://prove2.me/submissions/c6033996-e923-419c-800c-5a08aa1c6d7f

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
import Theorems.hex_66.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_ptsOver_mono
import Theorems.hex_52.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_rootHt_affine
import Theorems.hex_c2.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_line_smooth
import Theorems.hex_51.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_collect
import Theorems.hex_35.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_transfer
import Theorems.hex_69.hex_1a.Thm_GlobalTheory_T_height_of_zero_dim_variety


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefTower
theorem _root_.solution [DecidableEq Ψ] {II : IntersectionSystem} (hII : IsIntersectionSystem II) (M R : RootModel Ψ N)
    (i : R.Ω →+* M.Ω) (u : Option (Ψ × Fin N) → M.Ω) {C C₁ G t s b l : ℝ} (mu : Wt Ψ N)
    (hC₁ : 1 ≤ C₁) (hG : 0 ≤ G) (hs : 0 < s) (hs1 : s ≤ 1) (hb : 0 ≤ b) (hl : 0 ≤ l) (hmu : l1 mu ≤ G)
    (hRef : ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L R.P, -C₁ ≤ rootHt R 1 0 1 L w ∧
      -(C₁ * Real.log (2 + C₁ + rootHt R 1 0 1 L w)) - C₁ ≤ rootHt R 1 mu 0 L w)
    (hClose : Close M R i u (C * b)) (hA : ArchBetween M R i u t mu s (-(C * l) - C) C)
    {W : Ideal (MRing M.ι)} (hW : M.IsPt W) :
    ∃ x, -C₁ ≤ x ∧ s * x - (C₁ + |C| * (G + 2) + 1) * Real.log (2 + (C₁ + |C| * (G + 2) + 1) + x) -
      (C₁ + |C| * (G + 2) + 1) * l - (C₁ + |C| * (G + 2) + 1) * b - (C₁ + |C| * (G + 2) + 1) ≤
        M.ht II t mu s W := by
  obtain ⟨L, _, _, w, hWw, hwW, hII'⟩ := GlobalTheory.T.height_of_zero_dim_variety M.K M.ι II hII W hW.1
  have hwP : w ∈ ptsOver L M.P := ptsOver_mono hW.2 hwW
  have hht : M.ht II t mu s W = rootHt M t mu s L w := by
    unfold RootModel.ht rootHt
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, hII' _ (line_smooth M t j)]
  obtain ⟨F, _, _, v, hv, hIcc⟩ := transfer M R i u (C * b) t s (-(C * l) - C) C mu hClose hA L w hwP
  obtain ⟨hx, hy⟩ := hRef F v hv
  refine ⟨rootHt R 1 0 1 F v, hx, ?_⟩
  rw [hht]
  have hl1 : 0 ≤ l1 mu := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  refine collect (a := l1 mu) (y := rootHt R 1 mu 0 F v) hC₁ hG hs hs1 hb hl hx hl1 hmu hy ?_
  rw [← rootHt_affine]
  linarith [hIcc.1]
end GlobalTheory.CompanionTheory.Ar.Ht.RefTower
