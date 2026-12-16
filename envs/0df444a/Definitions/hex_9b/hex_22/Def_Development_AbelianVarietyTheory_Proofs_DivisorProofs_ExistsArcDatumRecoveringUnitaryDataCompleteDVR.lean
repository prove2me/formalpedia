-- Prove2me | Definitions.hex_9b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArcDatumRecoveringUnitaryDataCompleteDVR
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArcDatumRecoveringUnitaryDataCompleteDVR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:47.868981+00:00
-- url     : https://prove2.me/theorems/9b223ce1-4a4e-549a-899a-621174e7d2ac
-- title:
--   Exists Arc Datum Recovering Unitary Data Complete DVR
-- statement:
--   Definitions and structural lemmas for Exists Arc Datum Recovering Unitary Data Complete DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArcDatumRecoveringUnitaryDataCompleteDVR.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_25.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLevelPointsOfLattice
import Definitions.hex_76.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelOKOfIsPullDeg
import Definitions.hex_22.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegCompOfInjective
import Definitions.hex_7a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitExtensionDivisibleValuationFormStatement
import Definitions.hex_c5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalTatePairsUnitaryTypeStatement
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullDegArcDataAtUniformiserStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.TraitArc
open GlobalTheory.TauTwist ReciprocityTheory.ChartRestriction.G.DVR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dm : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {T : Formalism.L2.Pj.CDVR}
end GlobalTheory.TraitArc


