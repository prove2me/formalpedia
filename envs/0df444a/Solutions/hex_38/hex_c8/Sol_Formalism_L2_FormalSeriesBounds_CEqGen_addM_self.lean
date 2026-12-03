-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.addM_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:42:31.565156+00:00
-- url     : https://prove2.me/submissions/ebc0aca0-b62d-46ea-97e0-288245677f4c

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_ae.hex_37.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_subst_sg_self
import Theorems.hex_d3.hex_13.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_addM_rawU
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol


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
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution : AddM V (Y.rawSelf p) := by
  intro τ _ γ γ' hγ hγ'
  have hcol := fun col : Fin 2 => addM_rawU Y d (fun g c i => (Y.rawSelf p).u g c (col, i)) τ
    (fun i => γ (col, i)) (fun i => γ' (col, i)) (fun i => hγ (col, i)) (fun i => hγ' (col, i))
  choose G hG hGlg hGsg using hcol
  have hG0 : ∀ x : Fin 2 × Fin dd, MvPowerSeries.constantCoeff (G x.1 x.2) = 0 := fun x => (hG x.1 x.2).1
  refine ⟨fun x => G x.1 x.2, fun x => hG x.1 x.2, ?_, ?_⟩
  · rintro ⟨col, i⟩
    show MvPowerSeries.subst _ (inCol col (un1 (Y.lg i))) =
      MvPowerSeries.subst γ (inCol col (un1 (Y.lg i))) + MvPowerSeries.subst γ' (inCol col (un1 (Y.lg i)))
    rw [subst_inCol hG0, subst_inCol (fun x => (hγ x).1), subst_inCol (fun x => (hγ' x).1)]
    exact hGlg col i
  · intro v hv
    rw [subst_sg_self Y p hG0, subst_sg_self Y p (fun x => (hγ x).1), subst_sg_self Y p (fun x => (hγ' x).1),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact intS_sum _ fun col _ => hGsg col _ fun i => hv (col, i)
end Formalism.L2.FormalSeriesBounds.CEqGen
