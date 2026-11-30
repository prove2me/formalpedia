-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PhPowP.frob_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:26:38.648628+00:00
-- url     : https://prove2.me/submissions/a321bfe3-56a3-487a-88f8-12e4363f9cba

import Definitions.hex_8f.hex_ca.Def_Formalism_LocalToGlobal_CharacterGerms_CanonicalGaugeFirstPartialLawEq
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Theorems.hex_fb.hex_93.Thm_Formalism_L2_FormalSeriesBounds_PhPowP_frob_mv
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_19.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_add
import Theorems.hex_5c.hex_88.Thm_Formalism_L2_FormalSeriesBounds_ValuationNonnegativity_mm_zero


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
theorem _root_.solution {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ C) (hf : ∀ i, IntS V (f i))
    (μ : σ →₀ ℕ) : V.MM (coeff μ ((∑ i ∈ s, f i) ^ V.l - ∑ i ∈ s, f i ^ V.l)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow V.l_prime.ne_zero, sub_zero, map_zero]
    exact ValuationNonnegativity.mm_zero
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have hS : IntS V (∑ i ∈ s, f i) := intS_sum _ fun i _ => hf i
    have e : (f b + ∑ i ∈ s, f i) ^ V.l - (f b ^ V.l + ∑ i ∈ s, f i ^ V.l) =
        ((f b + ∑ i ∈ s, f i) ^ V.l - f b ^ V.l - (∑ i ∈ s, f i) ^ V.l) +
          ((∑ i ∈ s, f i) ^ V.l - ∑ i ∈ s, f i ^ V.l) := by ring
    rw [e, map_add]
    exact ValuationNonnegativity.mm_add (frob_mv (hf b) hS μ) ih
end Formalism.L2.FormalSeriesBounds.PhPowP
