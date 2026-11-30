-- Prove2me | Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:22.051696+00:00
-- url     : https://prove2.me/theorems/acc9360b-f0bf-4a40-a664-48531ae9ae4e
-- title:
--   Imaginary Generator Mul Denominator
-- statement:
--   Definitions and structural lemmas for Imaginary Generator Mul Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
namespace Formalism.IndefR.NX
section general
variable {E : Type} [Field E] [NumberField E]
end general
section record
variable (D : D7)
theorem isIntegral_sqrtMinusD : IsIntegral ℤ D.host.sqrtMinusD := by
  have h : D.host.sqrtMinusD ^ 2 = (((-(D.host.d : ℤ) : ℤ) : 𝓞 D.host.E) : D.host.E) := by
    rw [Host.sqrtMinusD_sq]; push_cast; ring
  exact IsIntegral.of_pow (by norm_num : 0 < 2) (h ▸ RingOfIntegers.isIntegral_coe _)
def sqrtO : 𝓞 D.host.E := ⟨D.host.sqrtMinusD, isIntegral_sqrtMinusD D⟩
def xiDen : 𝓞 D.host.E := ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) * sqrtO D
def IsXiRes (kv : Σ k : Fin 2, D.nd.PlG k) (x : ZMod (D.host.g kv.1)) : Prop :=
  ∃ a c : 𝓞 D.host.E, c ∉ (pG D kv).asIdeal ∧ (a : D.host.E) = D.host.xi0 * c ∧
    ((x.val : 𝓞 D.host.E) * c - a) ∈ (pG D kv).asIdeal
end record
end Formalism.IndefR.NX


