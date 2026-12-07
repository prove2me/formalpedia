-- Prove2me | Definitions.hex_56.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MemOfInt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MemOfInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:48.86778+00:00
-- url     : https://prove2.me/theorems/56dc9711-b4b5-595e-a397-5f6f4ddb1fa9
-- title:
--   Mem Of Int
-- statement:
--   Definitions and structural lemmas for Mem Of Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MemOfInt.lean

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_FlagL
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_f1.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_IrrIff
import Definitions.hex_27.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Clifford
import Definitions.hex_af.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_IneSpan
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.ResidualIrreducibilityUnramified
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
end UpperTheory.V.GradeZeroInterpolatingElement.ResidualIrreducibilityUnramified


