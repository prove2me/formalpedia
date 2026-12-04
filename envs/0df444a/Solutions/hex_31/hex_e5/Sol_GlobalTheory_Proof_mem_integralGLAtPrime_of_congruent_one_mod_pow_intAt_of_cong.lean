-- Prove2me | solution 1 for GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.intAt_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:22:40.668241+00:00
-- url     : https://prove2.me/submissions/4f33376c-13f9-4e54-991a-c544a92f5536

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_intAt_iff_mem
import Theorems.hex_d7.hex_00.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_qOf_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (d : ℕ) (M : Matrix (Fin n) (Fin n) E)
    (h : ∀ a b, IntAt P (((qOf P : E) ^ d)⁻¹ * (M a b - (1 : Matrix (Fin n) (Fin n) E) a b))) (a b : Fin n) :
    IntAt P (M a b) := by
  have hq : ((qOf P : E) ^ d) ≠ 0 := pow_ne_zero _ (qOf_ne_zero P)
  have e : M a b = (1 : Matrix (Fin n) (Fin n) E) a b +
      (qOf P : E) ^ d * (((qOf P : E) ^ d)⁻¹ * (M a b - (1 : Matrix (Fin n) (Fin n) E) a b)) := by
    field_simp
    ring
  rw [e, intAt_iff_mem]
  refine Subring.add_mem _ ?_ (Subring.mul_mem _ ?_ ((intAt_iff_mem P _).1 (h a b)))
  · rw [Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · exact Subring.pow_mem _ (natCast_mem _ _) _
end GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
