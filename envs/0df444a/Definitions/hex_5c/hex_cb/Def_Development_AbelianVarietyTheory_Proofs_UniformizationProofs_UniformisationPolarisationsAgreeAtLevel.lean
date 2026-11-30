-- Prove2me | Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:47:10.912943+00:00
-- url     : https://prove2.me/theorems/5ccbb567-3db0-481c-a0a7-cd7e8810c933
-- title:
--   Uniformisation Polarisations Agree At Level
-- statement:
--   Definitions and structural lemmas for Uniformisation Polarisations Agree At Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisationsAgreeAtLevel.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_af.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourthSide
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariantStatement
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LevelComparison
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Compare
variable {B B' G E : Scheme.{0}} {M : LB B} {M' : LB B'} {L L' : LB G} {p : E ⟶ B} {p' : E ⟶ B'} {f : E ⟶ G}
def germ (w : LB.Iso (L.pull f) (M.pull p)) (w' : LB.Iso (L'.pull f) (M'.pull p')) (wL : LB.Iso L' (L.pull (𝟙 G)))
    {Z : Scheme.{0}} (r : Z ⟶ E) (z : Z) (jM : M.ι) (jM' : M'.ι) (jL : L.ι) (jL' : L'.ι) :
    (Z.presheaf.stalk z)ˣ :=
  gw w r z jM (fun _ => jL) * gw wL (r ≫ f) z jL jL' * (gw w' r z jM' (fun _ => jL'))⁻¹
end Compare
section Descend
variable {X Y : Scheme.{0}} (q : X ⟶ Y) [Flat q] [Surjective q]
end Descend
end GlobalTheory.LevelComparison
namespace GlobalTheory
end GlobalTheory


