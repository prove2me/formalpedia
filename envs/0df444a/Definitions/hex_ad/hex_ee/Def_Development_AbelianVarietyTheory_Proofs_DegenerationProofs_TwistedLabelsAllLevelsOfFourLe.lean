-- Prove2me | Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLe
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:49:49.315998+00:00
-- url     : https://prove2.me/theorems/adee94e2-10d3-578c-9f33-929fd0de62bd
-- title:
--   Twisted Labels All Levels Of Four Le
-- statement:
--   Definitions and structural lemmas for Twisted Labels All Levels Of Four Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistedLabelsAllLevelsOfFourLe.lean

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
namespace GlobalTheory.Ex.LabelsAllLevels
section Values
variable {O : Type} [CommRing O] {N N' : NumD O}
def lower {k m : ℕ} (p : N.QT (k * m)) : N.QT k :=
  ⟨(p.1.1, p.1.2 ^ m), (pow_mul' _ k m).symm.trans p.2⟩
end Values
end GlobalTheory.Ex.LabelsAllLevels
end


