-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.expS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:42:36.977769+00:00
-- url     : https://prove2.me/submissions/9770d02e-a177-4fc8-b4ca-31aac69c84b8

import Definitions.hex_1d.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_LeafHolds
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_b6.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMJet
import Definitions.hex_59.hex_96.Def_Formalism_DropLevelBounds_ConstantCoeffVanishing_UbintConstantCoeffEqZero
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Theorems.hex_d8.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_og
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_f9.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_ordGE_finsupp_prod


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {n dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (f : PS C n dd) (hf : MvPowerSeries.constantCoeff f = 0) : FB.expS C f = mvExp f := by
  have hpow : ∀ (k : ℕ) (m : Fin n × Fin dd →₀ ℕ), m.degree < k → MvPowerSeries.coeff m (f ^ k) = 0 := by
    intro k m hm
    have h1 := ordGE_finsupp_prod (fun _ : Unit => f) (fun _ => og (a := fun _ : Unit => f) (fun _ => hf) ())
      (Finsupp.single () k)
    simp only [Finsupp.prod_single_index, pow_zero, Finsupp.degree_single] at h1
    exact h1 m hm
  ext m
  rw [FB.expS, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hf)]
  change _ = ∑ k ∈ Finset.range (m.degree + 1), MvPowerSeries.coeff m (f ^ k) / (k.factorial : C)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m.degree + 1)) ?_]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [PowerSeries.coeff_exp]
    simp only [smul_eq_mul, map_div₀, map_one, map_natCast]
    ring
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hk (by rw [hpow k m (by omega), smul_zero])
end Formalism.L2.FormalSeriesBounds.VP
