-- Prove2me | Definitions.hex_5e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianActionAbelianGeneric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianActionAbelianGeneric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:34:26.755494+00:00
-- url     : https://prove2.me/theorems/5ec5a11f-6568-5969-b372-8821b405cfe8
-- title:
--   Semiabelian Action Abelian Generic
-- statement:
--   Definitions and structural lemmas for Semiabelian Action Abelian Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianActionAbelianGeneric.lean

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_0a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackAbelianGenericStatement
import Definitions.hex_50.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericIsogenyExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DieuCover
end GlobalTheory.DieuCover


