-- Prove2me | Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:59.507093+00:00
-- url     : https://prove2.me/theorems/1c2446a2-518d-4a32-bdff-9224680d2018
-- title:
--   Exists Iso Of Section Ring
-- statement:
--   Definitions and structural lemmas for Exists Iso Of Section Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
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
namespace GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
abbrev ch (L : LB Y) (j : Fin 1 → L.ι) : Y.Opens := LB.wchart L (fun _ : Fin 1 => 𝟙 Y) j
abbrev vl {L : LB Y} {n : ℕ} (s : H0 L n) (r : Z ⟶ Y) (z : Z) (j : Fin 1 → L.ι) : Z.presheaf.stalk z :=
  gs r z (ch L j) (s.f j)
end GlobalTheory.SectionRingIso


