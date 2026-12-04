-- Prove2me | Definitions.hex_d7.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyCoverOfRelativePresentationSmoothPt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyCoverOfRelativePresentationSmoothPt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:35:40.028145+00:00
-- url     : https://prove2.me/theorems/d741c617-6f4d-55f3-801d-ca0b6aa3e25c
-- title:
--   Nonempty Cover Of Relative Presentation Smooth Pt
-- statement:
--   Definitions and structural lemmas for Nonempty Cover Of Relative Presentation Smooth Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/NonemptyCoverOfRelativePresentationSmoothPt.lean

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_3f.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerGen
import Definitions.hex_2c.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogSpan
import Definitions.hex_28.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartAdd
import Definitions.hex_ae.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement


