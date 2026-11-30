-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.lg_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:53:44.803361+00:00
-- url     : https://prove2.me/submissions/f6b8d888-d41d-411f-ad49-3b46af04642a

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_0b.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_ev_zero_pt
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_56.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_eval_points_two
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (n : ℕ) (k : Fin dd) :
    ev (n := 1) ![mulL Y.B.G.F n] (Y.lg k) = n • Y.lg k := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    show ev (n := 1) ![(0 : Pt C 1 dd)] (Y.lg k) = 0
    rw [ev_zero_pt]
    have : constantCoeff (Y.lg k) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, Y.lg_lin k 0 (by simp), coeff_zero_X]
    rw [this, map_zero]
  | succ n ih =>
    have hA : Z0 (![mulL Y.B.G.F n, pt C (n := 1) dd 0] : Fin 2 → Pt C 1 dd) := fun k' j => by
      fin_cases k'
      · exact multiplication_constantCoeff_zero Y.B.G n j
      · exact z0_pt 0 j
    have hAdd : addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C dd 1) = Y.B.G.F :=
      funext fun j => PartialDerivEval.eval_points_two _
    have h1 := congrArg (ev ![mulL Y.B.G.F n, pt C (n := 1) dd 0]) (Y.lg_add k)
    rw [hAdd, ev_add hA, ev_ev (z0_1 _ Y.B.G.const) hA, ev_ev (z0_1 _ (fun j => z0_pt 0 j)) hA,
      ev_ev (z0_1 _ (fun j => z0_pt 1 j)) hA] at h1
    have e1 : (fun k' j => ev ![mulL Y.B.G.F n, pt C (n := 1) dd 0]
        ((![Y.B.G.F] : Fin 1 → Pt C 2 dd) k' j)) = ![mulL Y.B.G.F (n + 1)] := by
      funext k' j; fin_cases k'; rfl
    have e2 : (fun k' j => ev ![mulL Y.B.G.F n, pt C (n := 1) dd 0]
        ((![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) k' j)) = ![mulL Y.B.G.F n] := by
      funext k' j; fin_cases k'; exact ev_X hA 0 j
    have e3 : (fun k' j => ev ![mulL Y.B.G.F n, pt C (n := 1) dd 0]
        ((![pt C (n := 2) dd 1] : Fin 1 → Pt C 2 dd) k' j)) = ![pt C (n := 1) dd 0] := by
      funext k' j; fin_cases k'; exact ev_X hA 1 j
    rw [e1, e2, e3, germEval_oneStandardPoint_self, ih] at h1
    rw [h1, succ_nsmul]
end Formalism.L2.FormalSeriesBounds.MulLFrob
