-- Prove2me | solution 1 for WlocSk.HM.uwb_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:11.260123+00:00
-- url     : https://prove2.me/submissions/96275554-288e-4b22-9e23-23dea3353224

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_1d.hex_95.Thm_WlocSk_HM_mulVec_bvec
import Theorems.hex_14.hex_f2.Thm_WlocSk_HM_bvec_apply
import Theorems.hex_e2.hex_ca.Thm_WlocSk_HM_not_mid_cases
import Theorems.hex_56.hex_c2.Thm_Formalism_FourierDecayAlt_P_B2x3_bvec_apply
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_b3.hex_2a.Thm_Formalism_FourierDecayAlt_P_B2x3_not_mid_cases
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution {g : Mx k r} (hg : g ∈ UWb k r) (i l : Fin (2 * r + k + 1)) (hi : ¬ mid k r i) :
    g l i = if l = i then 1 else 0 := by
  obtain ⟨a, rfl | rfl⟩ := not_mid_cases i hi
  · rw [← mulVec_bvec g (eI k r a) l, (hg.2 a).1, bvec_apply]
  · rw [← mulVec_bvec g (esI k r a) l, (hg.2 a).2, bvec_apply]
end WlocSk.HM
