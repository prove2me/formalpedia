-- Prove2me | Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:43:18.720225+00:00
-- url     : https://prove2.me/theorems/96367613-d58b-422a-97f6-89dfea76e9fe
-- title:
--   Data At Traits Of Trait Data
-- statement:
--   Definitions and structural lemmas for Data At Traits Of Trait Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
end GlobalTheory.TraitDataIntrinsic


