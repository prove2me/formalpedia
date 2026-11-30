-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:03:29.685371+00:00
-- url     : https://prove2.me/submissions/cfbb89e6-748b-47c4-bf1f-0c44a3abeb84

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] {V : VF C} {τ : Type}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, IntS V (a s)) {f : MvPowerSeries σ C}
    (hf : IntS V f) : IntS V (subst a f) := by
  intro μ
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha0)]
  refine finsum_induction (fun x => V.Ge 0 x) (VF.Ge.zero 0) (fun x y hx hy => hx.add hy) fun e => ?_
  rw [smul_eq_mul]
  refine (hf e).mul_int ?_
  have hp : IntS V (e.prod fun s m => a s ^ m) := by
    unfold Finsupp.prod
    exact Finset.prod_induction _ (IntS V) (fun _ _ h1 h2 => intS_mul h1 h2) intS_one fun s _ => intS_pow (ha s) _
  exact hp μ
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
