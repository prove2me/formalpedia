-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.jac_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:51.095927+00:00
-- url     : https://prove2.me/submissions/d1bdbc80-cd25-43aa-9b25-20ad6e9d4e49

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_7c.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_cmp_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_cmp_one
import Theorems.hex_57.hex_d4.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_JF
import Theorems.hex_02.hex_94.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_jac_mulL
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (n : ℕ) :
    Jac (mulL Y.B.G.F n) = n • (cmp (mulL Y.B.G.F n) (JF Y.B.G) * Jac Y.lg) := by
  have h1 : cmp (mulL Y.B.G.F n) (Jac Y.lg) * cmp (mulL Y.B.G.F n) (JF Y.B.G) = 1 := by
    rw [← cmp_mul (multiplication_constantCoeff_zero Y.B.G n), JL_JF, cmp_one]
  have h2 := mul_eq_one_comm.1 h1
  rw [← Matrix.one_mul (Jac (mulL Y.B.G.F n)), ← h2, Matrix.mul_assoc, jac_mulL, Matrix.mul_smul]
end Formalism.L2.FormalSeriesBounds.MulLFrob
