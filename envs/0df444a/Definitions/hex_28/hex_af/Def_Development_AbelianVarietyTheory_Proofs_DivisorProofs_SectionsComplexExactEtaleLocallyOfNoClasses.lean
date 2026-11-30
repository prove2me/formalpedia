-- Prove2me | Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsComplexExactEtaleLocallyOfNoClasses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsComplexExactEtaleLocallyOfNoClasses
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:35:55.103896+00:00
-- url     : https://prove2.me/theorems/28af4a8e-6973-58f8-8e81-a386eb4b2c00
-- title:
--   Sections Complex Exact Etale Locally Of No Classes
-- statement:
--   Definitions and structural lemmas for Sections Complex Exact Etale Locally Of No Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsComplexExactEtaleLocallyOfNoClasses.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.SchLocExact
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.SchLocExact


