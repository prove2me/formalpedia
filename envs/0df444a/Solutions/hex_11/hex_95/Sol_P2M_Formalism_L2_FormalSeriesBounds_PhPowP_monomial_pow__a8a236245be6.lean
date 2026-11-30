-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_PhPowP_monomial_pow__a8a236245be6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:05.678141+00:00
-- url     : https://prove2.me/submissions/23bc59b5-9a56-4daf-8339-708d4e9db295

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PhPowP
open PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.PhPowP
theorem _root_.solution {σ : Type} (β : σ →₀ ℕ) (a : C) :
    ∀ n : ℕ, (monomial β a) ^ n = monomial (n • β) (a ^ n)
  | 0 => by
    ext μ
    rw [pow_zero, zero_smul, pow_zero, coeff_one, coeff_monomial]
  | n + 1 => by
    rw [pow_succ, solution β a n, monomial_mul_monomial, succ_nsmul, pow_succ]
end Formalism.L2.FormalSeriesBounds.PhPowP
