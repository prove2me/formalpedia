-- Prove2me | Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:25:44.408038+00:00
-- url     : https://prove2.me/theorems/e5839c9e-c233-586a-bc4f-51cc51ac508e
-- title:
--   DSplit
-- statement:
--   Definitions and structural lemmas for DSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Ideal
open scoped Pointwise
namespace PI.UnitaryGroupMassFormula.HostPrimeFacts
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R)
theorem sqrt_sq : H.sqrtMinusD ^ 2 = -((H.d : ℤ) : H.E) := by
  unfold Formalism.BasicNotions.Host.sqrtMinusD
  rw [H.sqd_sq]
  push_cast
  rfl
theorem sqrt_isIntegral : IsIntegral ℤ H.sqrtMinusD := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [sqrt_sq]
  simpa using (isIntegral_algebraMap (R := ℤ) (A := H.E) (x := (H.d : ℤ))).neg
def sqrtO : 𝓞 H.E := ⟨H.sqrtMinusD, sqrt_isIntegral H⟩
abbrev cE : H.E ≃ₐ[ℚ] H.E := H.conj
def conjPrime (P : HeightOneSpectrum (𝓞 H.E)) : HeightOneSpectrum (𝓞 H.E) where
  asIdeal := cE H • P.asIdeal
  isPrime := by have := P.isPrime; infer_instance
  ne_bot := by
    intro h
    apply P.ne_bot
    rw [← inv_smul_smul (cE H) P.asIdeal, h, Ideal.smul_bot]
end PI.UnitaryGroupMassFormula.HostPrimeFacts


