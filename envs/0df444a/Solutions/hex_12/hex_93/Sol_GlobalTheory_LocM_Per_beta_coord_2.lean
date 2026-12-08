-- Prove2me | solution 2 for GlobalTheory.LocM.Per.beta_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:08:20.967919+00:00
-- url     : https://prove2.me/submissions/1ce092b5-1169-4161-9ead-b07c55207b14

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_8f.hex_bc.Thm_GlobalTheory_DatAtCheck_coord_ne_zero
import Theorems.hex_9f.hex_ad.Thm_GlobalTheory_DatAtCheck_vPsiAt_eq
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_DatUniq_vPsiAt_eq
import Theorems.hex_9a.hex_32.Thm_GlobalTheory_PointLawsEdge_coord_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Per
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
namespace GlobalTheory.LocM.Per
theorem _root_.solution (A : DatAt Y P) {a b : A.Ylat} {r₁ r₂ r₃ : A.R} (h₁ : PsiCoord A.U.D.toPre (a + b) r₁)
    (h₂ : PsiCoord A.U.D.toPre a r₂) (h₃ : PsiCoord A.U.D.toPre b r₃) :
    A.beta a b = -Real.logb p ‖(A.f r₁ : ↥C.S) / (A.f r₂ * A.f r₃)‖ := by
  have n₁ := norm_ne_zero_iff.2 (DatAtCheck.coord_ne_zero A _ _ h₁)
  have n₂ := norm_ne_zero_iff.2 (DatAtCheck.coord_ne_zero A _ _ h₂)
  have n₃ := norm_ne_zero_iff.2 (DatAtCheck.coord_ne_zero A _ _ h₃)
  change vPsiAt _ (DatAtCheck.fC A) p _ - vPsiAt _ (DatAtCheck.fC A) p _ - vPsiAt _ (DatAtCheck.fC A) p _ =
    -Real.logb p ‖DatAtCheck.fC A r₁ / (DatAtCheck.fC A r₂ * DatAtCheck.fC A r₃)‖
  rw [(DatAtCheck.vPsiAt_eq A _).2 _ h₁, (DatAtCheck.vPsiAt_eq A _).2 _ h₂, (DatAtCheck.vPsiAt_eq A _).2 _ h₃, norm_div,
    norm_mul, Real.logb_div n₁ (mul_ne_zero n₂ n₃), Real.logb_mul n₂ n₃]
  ring
end GlobalTheory.LocM.Per
