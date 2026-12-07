-- Prove2me | Definitions.hex_c6.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLiftOfDerivationOnIdeal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLiftOfDerivationOnIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:32.201515+00:00
-- url     : https://prove2.me/theorems/c64cdf23-ccc9-54b2-9765-92dfcafddc76
-- title:
--   Exists Lift Of Derivation On Ideal
-- statement:
--   Definitions and structural lemmas for Exists Lift Of Derivation On Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsLiftOfDerivationOnIdeal.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_b7.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoIrr
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_64.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtActInternal
import Definitions.hex_1a.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtExt
import Definitions.hex_a1.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanScale
import Definitions.hex_36.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_RigidDiag
import Definitions.hex_f7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WcompMulHomog
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement


