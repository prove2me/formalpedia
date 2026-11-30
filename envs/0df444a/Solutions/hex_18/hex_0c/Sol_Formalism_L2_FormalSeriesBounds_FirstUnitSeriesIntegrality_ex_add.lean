-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:30.078227+00:00
-- url     : https://prove2.me/submissions/1cdbaf41-854a-4ce6-a486-9e53866d50f7

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_0d.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_exp_biv
import Theorems.hex_d9.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_subst_ex
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution {σ : Type} (f g : MvPowerSeries σ C) (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) : ex (f + g) = ex f * ex g := by
  have hh : ∀ i, constantCoeff ((![f, g] : Fin 2 → MvPowerSeries σ C) i) = 0 := by
    intro i; fin_cases i <;> simp [hf, hg]
  have hs : HasSubst (![f, g] : Fin 2 → MvPowerSeries σ C) := hasSubst_of_constantCoeff_zero hh
  have key := congrArg (subst (![f, g] : Fin 2 → MvPowerSeries σ C)) (exp_biv (C := C))
  rw [subst_mul hs, subst_ex _ hh _ (by simp), subst_ex _ hh _ (by simp),
    subst_ex _ hh _ (by simp), subst_add hs, subst_X hs, subst_X hs] at key
  simpa using key
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
