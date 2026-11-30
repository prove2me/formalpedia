-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoW_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:58.122851+00:00
-- url     : https://prove2.me/submissions/d20e5d36-dbd1-45b3-a28d-d0a3a2f953bf

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_c0.hex_87.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoK_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (u : WeightFamilies.Wt D j) (a : ℕ) (f : ↥(Vw X la N u)) :
    rhoW X la w u a f = 0 ↔ (f : Rp X la N) ∈ Fil X la w u a := by
  have hf : (f : Rp X la N) ∈ Vw X la N (addL u wL 0) := by rw [addL_zero]; exact f.2
  have h := rhoK_eq_zero_iff X la w u a 0 ⟨f, hf⟩
  have e : Fil X la w (addL u wL 0) a = Fil X la w u a := by rw [addL_zero]
  rw [e] at h
  exact h
end Formalism.MainNotions.Gaps.EtaleWeightGaps
