-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linear_pullback_eval_point_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:57:37.03433+00:00
-- url     : https://prove2.me/submissions/09ab5b74-4a2c-49fa-b36c-2fdfdcc28181

import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_38.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValG
import Theorems.hex_a5.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_linPt
import Theorems.hex_93.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exZero
import Theorems.hex_f1.hex_67.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_two_points_zero
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_db.hex_e5.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_zero__0bce5ca5ae89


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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {Var : Type} [Fintype Var] {n : ℕ}
variable (Y : FBChart C V O dd) (M : Var → Fin n × Fin dd → C)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (b : Fin n) (G : PS C 2 dd) :
    linPull Y M (ev (n := n) ![pt C dd b, 0] G) =
      MvPowerSeries.subst (linS (colLin M b)) (MvPowerSeries.subst (exZero Y) G) := by
  have hL : ∀ s, MvPowerSeries.constantCoeff (linS (colLin M b) s : MvPowerSeries Var C) = 0 := fun s => by
    simp [linS, MvPowerSeries.smul_eq_C_mul]
  unfold linPull ev
  rw [VP.subst_subst (fun q => VP.constantCoeff_two_points_zero b q) (cc_linPt Y M), VP.subst_subst (cc_exZero Y) hL]
  congr 1
  funext q
  rcases q with ⟨i, k⟩
  fin_cases i
  · simp [pt, exZero, linPt, e, VP.subst_X (cc_linPt Y M)]
  · simp [exZero, VP.subst_zero' (cc_linPt Y M), VP.subst_zero' hL]
end Formalism.L2.FormalSeriesBounds.VP
