-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.hRow_eqS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:57.608345+00:00
-- url     : https://prove2.me/submissions/88fd67e9-8780-4bd3-9332-2b1b674d5bed

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_4c.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_expPtS
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_d3.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_zero
import Theorems.hex_d5.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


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
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution (o : Orb) : (Y.rawSelf (p o)).hRow = (Y.k : C) • ∑ col : Fin 2,
    VP.hAt Y (fun i => (Y.rawSelf (p o)).expPt 0 (col, i)) (fun i => (Y.rawSelf (p o)).expPt 1 (col, i)) := by
  have hS : MvPowerSeries.HasSubst
      (fun q : Fin 2 × (Fin 2 × Fin dd) => (Y.rawSelf (p o)).expPt q.1 q.2) :=
    by first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => cc_expPtS Y p o q.1 q.2
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [cc_expPtS Y p o q.1 q.2]; exact IsNilpotent.zero
  unfold RawChart.hRow
  congr 1
  show MvPowerSeries.subst (fun q : Fin 2 × (Fin 2 × Fin dd) => (Y.rawSelf (p o)).expPt q.1 q.2)
    (∑ col, hCol col Y.h) = _
  rw [← MvPowerSeries.coe_substAlgHom hS, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hX : MvPowerSeries.HasSubst (fun q : Fin 2 × Fin dd =>
      (MvPowerSeries.X (q.1, (col, q.2)) : MvPowerSeries (Fin 2 × (Fin 2 × Fin dd)) C)) :=
    by first
      | exact MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => MvPowerSeries.constantCoeff_X _
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent fun q => by
          rw [MvPowerSeries.constantCoeff_X]; exact IsNilpotent.zero
  rw [MvPowerSeries.coe_substAlgHom, hCol, MvPowerSeries.subst_comp_subst_apply hX hS]
  simp only [MvPowerSeries.subst_X hS]
  unfold VP.hAt
  congr 1
  funext q
  rcases q with ⟨g, i⟩
  fin_cases g <;> first | rfl | simp [VP.P2]
end Formalism.L2.FormalSeriesBounds.VS
