-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.lieCorr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:05.907214+00:00
-- url     : https://prove2.me/submissions/3daa3a84-3708-4ce5-b808-5c3d468817af

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁)
variable {v v' : epsR O ⟶ A}
variable {t} {x x' : G.Lie}
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution : t.LieCorr 0 1 :=
  ⟨(GrpTangent.isTangent_iff _).2 (MonObj.comp_one _), fun n =>
    ⟨(1 : WithConv (G.A n →ₐ[O] DualNumber (ModPow p O n))).ofConv, (_root_.map_one (t.pts n _)).trans (MonObj.comp_one _).symm, fun w a _ => by
      rw [LinearMap.zero_apply, map_zero]; rfl⟩⟩
end GlobalTheory.PDivGroup.TorsionTower
