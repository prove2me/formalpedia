-- Prove2me | Definitions.hex_67.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TorusConjugateCornerEntryEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TorusConjugateCornerEntryEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:50.013603+00:00
-- url     : https://prove2.me/theorems/67adec45-84cb-521e-9d3f-b78eadce6c4e
-- title:
--   Torus Conjugate Corner Entry Eq
-- statement:
--   Definitions and structural lemmas for Torus Conjugate Corner Entry Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TorusConjugateCornerEntryEq.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TriComb
import Definitions.hex_76.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DiagCases
import Definitions.hex_99.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanZero
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Definitions.hex_92.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GeAlgTop
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement


