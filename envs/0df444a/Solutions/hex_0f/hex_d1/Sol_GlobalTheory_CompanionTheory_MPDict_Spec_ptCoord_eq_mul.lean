-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.Spec.ptCoord_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:45.064316+00:00
-- url     : https://prove2.me/submissions/2adb1479-eb25-4d41-9abd-5f020d1c4080

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Theorems.hex_8b.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_MPDict_Spec_evaluation_resG__3f87d0969d1e
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.Spec
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MPDict.Spec
theorem _root_.solution (c : ∀ k, Bk n k) {z : MP ℤ m n} (hz : z ∈ mchart c) (p : Σ k, Bk n k) :
    ptCoord z p = ptCoord z ⟨p.1, c p.1⟩ * (MP ℤ m n).evaluation (mchart c) z hz (mratio c p) := by
  obtain ⟨k, i⟩ := p
  let W₀ := blockChart n k (ptChart z k)
  let V : (MP ℤ m n).Opens := W₀ ⊓ mchart c
  have hzV : z ∈ V := ⟨mem_ptChart z k, hz⟩
  have hV₀ : V ≤ prB n k ⁻¹ᵁ chart ℤ (n k) (ptChart z k) := inf_le_left
  have hV₁ : V ≤ prB n k ⁻¹ᵁ chart ℤ (n k) (c k) := inf_le_right.trans (mchart_le c k)
  have e₀ : ∀ j : Bk n k, ptCoord z ⟨k, j⟩ =
      (MP ℤ m n).evaluation V z hzV (pullRatio (prB n k) V (ptChart z k) hV₀ j) := fun j => by
    rw [← resG_pullRatio (φ := prB n k) (W := W₀) (i := ptChart z k) (hi := le_rfl) (inf_le_left : V ≤ W₀),
      evaluation_resG']
    rfl
  have e₁ : (MP ℤ m n).evaluation (mchart c) z hz (mratio c ⟨k, i⟩) =
      (MP ℤ m n).evaluation V z hzV (pullRatio (prB n k) V (c k) hV₁ i) := by
    rw [← resG_pullRatio (φ := prB n k) (W := mchart c) (i := c k) (hi := mchart_le c k)
      (inf_le_right : V ≤ mchart c), evaluation_resG']
    rfl
  rw [e₀ i, e₀ (c k), e₁, ← map_mul]
  exact congrArg _ (pullRatio_mul_pullRatio (φ := prB n k) (hi := hV₀) (hj := hV₁) (k := i)).symm
end GlobalTheory.CompanionTheory.MPDict.Spec
