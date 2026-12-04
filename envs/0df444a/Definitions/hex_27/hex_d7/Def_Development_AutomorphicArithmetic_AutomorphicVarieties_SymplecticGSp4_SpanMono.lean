-- Prove2me | Definitions.hex_27.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanMono
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanMono
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:07.265857+00:00
-- url     : https://prove2.me/theorems/27d7090f-b607-5596-be22-4a81d98d3a54
-- title:
--   Span Mono
-- statement:
--   Definitions and structural lemmas for Span Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SpanMono.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
import Definitions.hex_48.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresMaximalIdealGrZeroEqSupSpanMonomials
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_2f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresNew
import Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement


