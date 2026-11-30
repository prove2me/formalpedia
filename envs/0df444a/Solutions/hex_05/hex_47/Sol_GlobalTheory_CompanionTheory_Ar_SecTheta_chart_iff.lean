-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.chart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:31.872739+00:00
-- url     : https://prove2.me/submissions/eaf6e440-f360-4b73-9624-b019deee31d6

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_81.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_top_le_wchart_iff
import Theorems.hex_60.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution {N : ℕ} (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) (j : (Out.powOver A L ⊤ N).ι) :
    ⊤ ≤ (lp x) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j ↔ ∀ k, ⊤ ≤ x.left ⁻¹ᵁ L.U (j k) := by
  refine (top_le_wchart_iff L _ (lp x) j).trans ?_
  simp only [lp_comp]
end GlobalTheory.CompanionTheory.Ar.SecTheta
