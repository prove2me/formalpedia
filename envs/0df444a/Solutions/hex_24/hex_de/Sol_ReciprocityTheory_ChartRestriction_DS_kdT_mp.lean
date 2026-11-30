-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kdT_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:32:07.655124+00:00
-- url     : https://prove2.me/submissions/67e23619-9d85-4dac-b8d8-3ffe7a2aca98

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Theorems.hex_f0.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_kdRe_mp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
private lemma measurePreserving_realCoordinatesSplitBySign (ε : Fin n → Bool) : MeasurePreserving (realCoordinatesSplitBySign ε) volume volume := by
  unfold realCoordinatesSplitBySign
  exact (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))).comp
    (MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ)) (kdIx ε)))
private lemma measurePreserving_complexCoordinatesSplitBySign (ε : Fin n → Bool) : MeasurePreserving (complexCoordinatesSplitBySign ε) volume volume := by
  unfold complexCoordinatesSplitBySign
  exact (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℂ))).comp
    (MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : KPair ε => (volume : Measure ℂ)) (kdPx ε)))
section KDChart
open Set Topology
variable {N : ℕ}
section KDCont
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end KDCont
end KDChart
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : MeasurePreserving (kdT ε) volume volume := by
  unfold kdT
  exact kdRe_mp.comp ((measurePreserving_realCoordinatesSplitBySign ε).prod (measurePreserving_complexCoordinatesSplitBySign ε))
end ReciprocityTheory.ChartRestriction.DS
