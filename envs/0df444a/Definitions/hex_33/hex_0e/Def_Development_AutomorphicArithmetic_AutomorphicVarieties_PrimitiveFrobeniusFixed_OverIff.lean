-- Prove2me | Definitions.hex_33.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_OverIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_OverIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:43.358656+00:00
-- url     : https://prove2.me/theorems/330e3217-b0fc-5367-8e59-dc8a81dfea92
-- title:
--   Over Iff
-- statement:
--   Definitions and structural lemmas for Over Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/OverIff.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_42.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycle
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML.ReciprocityFromPoitouTateDuality
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {r : ℕ}
def Cob (l : ℕ) [Fact l.Prime] (r : ℕ) (A : ValuationSubring Ω) (w : G F Ω → G F Ω → ZMod (l ^ r)) : Prop :=
  ∃ b : Dec (F := F) A → ZMod (l ^ r), Continuous b ∧ ∀ g h : Dec (F := F) A,
    ((cycMod F Ω l r g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * b h - b (g * h) + b g = w g h
end UpperTheory.V.ML.ReciprocityFromPoitouTateDuality


