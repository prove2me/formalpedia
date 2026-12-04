-- Prove2me | solution 1 for GlobalTheory.ExpTan.gtTanR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:55.430148+00:00
-- url     : https://prove2.me/submissions/10d8df33-1700-43a5-8301-bc797ef7a2f2

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_3e.hex_8d.Thm_GlobalTheory_ExpTan_isZero_iff_eq_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2d.hex_38.Thm_GlobalTheory_HolHom_fst_constVec
import Theorems.hex_cd.hex_0b.Thm_GlobalTheory_TorusModel_isPull_unique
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
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {D : DegPre ℂ} {y : Sp ℂ ⟶ Sp ℂ} {g : ℕ}
variable {H : Over (Sp ℂ)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T} {e : (Fin g → ℂ) → (Over.mk y ⟶ H)}
namespace GlobalTheory.ExpTan
theorem _root_.solution (hΦ : Represents Φ) (v : epsR ℂ ⟶ H) : GtTanR (Φ _ v) ↔
    spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (1 : Over.mk (𝟙 (Sp ℂ)) ⟶ H).left := by
  let ρ : Over.mk (𝟙 (Sp ℂ)) ⟶ epsR ℂ := Over.homMk (spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
    ((congrArg _ (Category.comp_id _).symm).trans (fst_constVec (𝟙 (Sp ℂ))))
  have h := hΦ.1 _ _ ρ v
  constructor
  · rintro ⟨g₀, h₀, h₁⟩
    obtain rfl := isPull_unique (k := ρ) h h₁
    exact congrArg (fun q => q.left) ((isZero_iff_eq_one hΦ _).1 h₀)
  · exact fun h₀ => ⟨_, (isZero_iff_eq_one hΦ _).2 (Over.OverMorphism.ext h₀), h⟩
end GlobalTheory.ExpTan
