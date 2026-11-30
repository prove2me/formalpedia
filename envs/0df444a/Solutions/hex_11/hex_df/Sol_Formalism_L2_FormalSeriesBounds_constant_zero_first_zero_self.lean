-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.constant_zero_first_zero_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:48.49515+00:00
-- url     : https://prove2.me/submissions/c24e9230-e0ae-45d6-8c55-728be427bce8

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_47.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_aux_statement_9
import Theorems.hex_ae.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_expS
import Theorems.hex_6f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zl_hAB
import Theorems.hex_85.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_height_at_zero_product
import Theorems.hex_d2.hex_27.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_const_hAB
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_comp1_identity_left
import Theorems.hex_ff.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_linAct_id
import Theorems.hex_53.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointLinearTerm_zId
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open SelfAdjointLinearTerm PartialDerivEval FirstUnitSeriesIntegrality MulLFrob
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
    (Y : FBChart C V O dd) (e eb : Pt C 1 dd) (he0 : ∀ i, MvPowerSeries.constantCoeff (e i) = 0)
    (heb0 : ∀ i, MvPowerSeries.constantCoeff (eb i) = 0) (v : Fin dd → C) :
    zl v (FB.expS C (ev (n := 2) ![comp1 e (pt C dd 0), pt C dd 1] Y.h -
      ev (n := 2) ![pt C dd 0, comp1 eb (pt C dd 1)] Y.h)) =
      Y.sgP (linAct eb v) - ev (n := 1) ![e] (Y.sgP v) := by
  have e1 : (![comp1 e (pt C (n := 2) dd 0), pt C dd 1] : Fin 2 → Pt C 2 dd) = PAB e (pt C (n := 1) dd 0) := by
    unfold PAB
    rw [comp1_identity_left]
  have e2 : (![pt C (n := 2) dd 0, comp1 eb (pt C dd 1)] : Fin 2 → Pt C 2 dd) = PAB (pt C (n := 1) dd 0) eb := by
    unfold PAB
    rw [comp1_identity_left]
  rw [e1, e2, zl_expS v
      (by rw [map_sub, const_hAB Y he0 zId, const_hAB Y zId heb0, sub_zero])
      (by rw [ev_sub aux_statement_9, height_at_zero_product Y he0 zId, height_at_zero_product Y zId heb0, sub_zero]),
    zl_sub, zl_hAB Y he0 zId, zl_hAB Y zId heb0, linAct_id, germEval_oneStandardPoint_self]
  ring
end Formalism.L2.FormalSeriesBounds
