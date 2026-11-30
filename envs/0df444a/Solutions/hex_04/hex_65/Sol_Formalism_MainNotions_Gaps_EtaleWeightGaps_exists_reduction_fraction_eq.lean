-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_reduction_fraction_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:26.163463+00:00
-- url     : https://prove2.me/submissions/295c0398-e316-4069-99cd-ae72f328675d

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_45.hex_f5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reductionMap_surjective
import Theorems.hex_81.hex_2d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_toHK_eq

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
theorem _root_.solution (u : WeightFamilies.Wt D j) (x : SectionSheafQuotient X la w u) :
    ∃ (T : ℕ) (f : ↥(Vw X la N (addL u wL T))), toA0K X la w u (toHK X la w u T f) = x := by
  obtain ⟨y, rfl⟩ := reductionMap_surjective X la w u x
  obtain ⟨T, f, rfl⟩ := exists_toHK_eq X la w u y
  exact ⟨T, f, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
