-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.val_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:03:51.700487+00:00
-- url     : https://prove2.me/submissions/ea5c5e6d-b140-47fa-acd3-d7b7ed5fe8e3

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (a : B.KO) : Valued.v (algebraMap B.KO (X.Kl la) a) = la.valuation B.KO a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' la a
end Formalism.MainNotions.Gaps.EtaleWeightGaps
