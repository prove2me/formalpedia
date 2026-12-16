-- Prove2me | Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyGaloisActionPulledBackUniformisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyGaloisActionPulledBackUniformisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:57:26.599578+00:00
-- url     : https://prove2.me/theorems/1144d7c8-df90-5db2-9ac9-b89fb84e6022
-- title:
--   Nonempty Galois Action Pulled Back Uniformisation
-- statement:
--   Definitions and structural lemmas for Nonempty Galois Action Pulled Back Uniformisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyGaloisActionPulledBackUniformisation.lean

import Mathlib
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_4a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupGaloisAutomorphismMapStatement
import Definitions.hex_08.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUniqueStatement
import Definitions.hex_f4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapOneStatement
import Definitions.hex_5d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Mum
end GlobalTheory.Mum


