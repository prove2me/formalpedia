-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.module_form_pos_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:07:32.764364+00:00
-- url     : https://prove2.me/submissions/6d36ae13-d6d6-4af6-9c67-5bdf82123201

import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_57.hex_58.Thm_Formalism_FourierDecayAlt_P_JCTx5_exists_haar_level_zero
import Theorems.hex_d4.hex_f1.Thm_Formalism_FourierDecayAlt_P_JCTx5_haar_glev
import Theorems.hex_f9.hex_22.Thm_Formalism_FourierDecayAlt_P_JCTx5_isPlace_lev
import Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_JCTx5_wordOK_of
import Theorems.hex_0b.hex_4e.Thm_Formalism_FourierDecayAlt_P_JCx2_form_zero_indep
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_83.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBF_common_eps_R
import Theorems.hex_da.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBF_pic_of_cptClause
import Theorems.hex_da.hex_c0.Thm_Formalism_FourierDecayAlt_P_actual_operators_exist
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_level_start_actual
import Theorems.hex_fe.hex_e7.Thm_Formalism_FourierDecayAlt_P_radial_module_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexOrder
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : ModuleFormPositivity.FormPosCpt := by
  intro hP Wp Wq _ _ _ _ _ _ P p j hj w hc x hx
  obtain ⟨ε, hε, R, hxN, hxR, -, -⟩ := Formalism.FourierDecayAlt.P.PBF.common_eps_R (p.T.bs j) x x hx hx
  obtain ⟨hl1, hlk, -⟩ := p.hl
  let jF : Fin (P.r + 1) := ⟨j, by omega⟩
  have hPl := Formalism.FourierDecayAlt.P.JCTx5.isPlace_lev P p.T jF p.hP
  obtain ⟨X⟩ := Formalism.FourierDecayAlt.P.actual_operators_exist _ _ _ _ _ _ _ hPl
  obtain ⟨L, st, h1, h2, h3, h4, h5, h6⟩ := Formalism.FourierDecayAlt.P.level_start_actual _ _ _ _ _ _ _ hPl X p.l0
  obtain ⟨μ0, hμ0⟩ := Formalism.FourierDecayAlt.P.JCTx5.exists_haar_level_zero (Nat.sub_self P.r) (p.T.bs P.r)
  set μ := μ0.map (Formalism.FourierDecayAlt.P.JCTx5.embL P.k (P.r - j)) with hμ
  have hD : IsData (JC.parLev P jF) (p.T.bs jF).z (p.T.bs jF).z' (p.T.bs jF).π (p.T.bs jF).π' X μ L st p.l0 :=
    ⟨hPl, Formalism.FourierDecayAlt.P.JCTx5.haar_glev μ0 hμ0, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨K, hThm, -, -, hJc⟩ := hP Wp Wq (Fin w.length) (JC.parLev P jF) _ _ _ _ X μ L st p.l0
    (p.T.bs jF) _ _ hD hl1 hlk rfl rfl rfl rfl le_rfl le_rfl
  obtain ⟨Cst, hC, hform⟩ := Formalism.FourierDecayAlt.P.radial_module_form Wp Wq P p.T jF X μ L st p.l0 hD
  choose Φ hΦK hΦ using fun a =>
    Formalism.FourierDecayAlt.P.PBF.pic_of_cptClause (p.T.bs jF) (K 0) hJc hε (hxN a) (hxR a)
  have hW := Formalism.FourierDecayAlt.P.JCTx5.wordOK_of (JC.parLev P jF) _ _ _ _ st p.l0 hPl.1 hl1 hlk h3 h4 w hc.1 hc.2
  have hpos := ((hThm (D.positionted w) hW).2.2 0 (fun _ => 1) (fun _ => one_ne_zero)).2 Φ (fun a _ => hΦK a)
  have hpos' : 0 ≤ P5.form μ 0 (P5.act (P5.RRi L st 0 (D.positionted w)) Φ) Φ 0 :=
    hpos.trans_eq (Formalism.FourierDecayAlt.P.JCx2.form_zero_indep μ _ _ _ _)
  have e := hform w x x Φ Φ ε hε hxN hxN hΦ hΦ
  show 0 ≤ D.formLev p.T (M.sgn P p.l0) jF w x x
  rw [e]
  exact mul_nonneg (by exact_mod_cast hC.le) hpos'
end Formalism.FourierDecayAlt.P
