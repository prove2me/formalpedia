-- Prove2me | Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecScalIffPullAb
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecScalIffPullAb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:56:32.79673+00:00
-- url     : https://prove2.me/theorems/9ddb35d6-ea05-53d5-a350-149a9436850e
-- title:
--   Sec Scal Iff Pull Ab
-- statement:
--   Definitions and structural lemmas for Sec Scal Iff Pull Ab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SecScalIffPullAb.lean

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ZH.AdaptedSpan
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation GlobalTheory.IntegralCombination
variable {V : Type} [CommRing V] [IsDomain V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
abbrev SecGen (U : UnifPre I D A G) (k : ℕ) : Type :=
  SecOver (R := FractionRing V) (pullback.snd G.hom (jK V))
    (LB.LinComb U.LG.L (K := Fin 1) (fun _ => pullback.fst G.hom (jK V)) (fun _ => (k : ℤ)))
def toGen (U : UnifPre I D A G) (k : ℕ) : SecG U k →ₛₗ[algebraMap V (FractionRing V)] SecGen U k :=
  pullOver U.LG.L (fun _ : Fin 1 => (k : ℤ)) (pullback.condition : pullback.fst G.hom (jK V) ≫ G.hom = _)
    (fun _ => (Category.comp_id _).symm)
def famAt (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F] (k : ℕ) (α : D.X) :
    Fam D F k →ₗ[F] SecAbF D F k α where
  toFun s := s.s α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.ZH.AdaptedSpan


