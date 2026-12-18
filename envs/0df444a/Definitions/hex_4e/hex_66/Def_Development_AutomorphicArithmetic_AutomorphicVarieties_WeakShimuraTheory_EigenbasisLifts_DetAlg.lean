-- Prove2me | Definitions.hex_4e.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_DetAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_DetAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T12:06:40.54936+00:00
-- url     : https://prove2.me/theorems/4e664e79-01e6-53c9-8667-8df945cf5943
-- title:
--   Det Alg
-- statement:
--   Definitions and structural lemmas for Det Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/DetAlg.lean

import Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_0d.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_MatrixUnits2
import Definitions.hex_c0.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DUnit
import Definitions.hex_f3.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DLiftIdem
import Definitions.hex_cb.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DIdemRank
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
import Definitions.hex_66.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCorner
import Definitions.hex_be.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmaDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open TensorProduct Polynomial UpperTheory.V.W UpperTheory.V.CA
end
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Eb GlobalTheory.GalOfCusp


