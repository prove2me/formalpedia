-- Prove2me | Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
-- name    : Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:23:31.189057+00:00
-- url     : https://prove2.me/theorems/b7eee0bd-30fa-4c66-8eb9-ca7bdacae3a8
-- title:
--   Maximal Of Valuation Ge One
-- statement:
--   Definitions and structural lemmas for Maximal Of Valuation Ge One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_f1.hex_09.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pow
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
def MMS {σ : Type} (V : VF C) (f : MvPowerSeries σ C) : Prop := ∀ μ, V.MM (MvPowerSeries.coeff μ f)
variable {σ τ : Type}
theorem hasSubst_lemma_2 [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) : MvPowerSeries.HasSubst a := by
  first
    | exact MvPowerSeries.HasSubst.of_constantCoeff_zero ha0
    | exact MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
    | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent (fun s => by rw [ha0 s]; exact IsNilpotent.zero)
    | exact MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun s => by rw [ha0 s]; exact IsNilpotent.zero)
theorem mm_finsum_lemma_3 {ι : Type} {g : ι → C} (h : ∀ i, V.MM (g i)) : V.MM (∑ᶠ i, g i) := by
  rw [finsum_def]
  split_ifs
  · exact mm_sum _ _ (fun i _ => h i)
  · exact mm_zero
theorem intS_fprod_lemma_4 {a : σ → MvPowerSeries τ C} (ha : ∀ s, IntS V (a s)) (d : σ →₀ ℕ) :
    IntS V (d.prod fun s e => a s ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (IntS V) (fun _ _ hx hy => intS_mul hx hy) intS_one
    (fun s _ => intS_pow (ha s) _)
theorem MMS.subst [Finite σ] {a : σ → MvPowerSeries τ C} (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0)
    (ha : ∀ s, IntS V (a s)) {f : MvPowerSeries σ C} (hf : MMS V f) : MMS V (MvPowerSeries.subst a f) := by
  have hs := hasSubst_lemma_2 ha0
  intro μ
  rw [MvPowerSeries.coeff_subst hs]
  apply mm_finsum_lemma_3
  intro d
  rw [smul_eq_mul]
  exact mm_mul_ge (hf d) (intS_fprod_lemma_4 ha d μ)
def intSer (V : VF C) (σ : Type) : Subring (MvPowerSeries σ C) where
  carrier := {f | IntS V f}
  mul_mem' := fun ha hb => intS_mul ha hb
  one_mem' := intS_one
  add_mem' := fun ha hb => intS_add ha hb
  zero_mem' := intS_zero
  neg_mem' := fun ha => intS_neg ha
end MaximalIdealCongruence
end Formalism.L2.FormalSeriesBounds


