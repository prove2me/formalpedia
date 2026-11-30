-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.isUnif_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:13:35.972049+00:00
-- url     : https://prove2.me/submissions/3cb10b97-cbc7-4832-b808-15f66470bcdb

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Theorems.hex_bd.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_unifO_irreducible
import Theorems.hex_ea.hex_f7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_field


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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (Q : LocalPointData G la) (hC : Q.InCurve) : IsUnif (OsK X la G.w) (unifO X la G.N) := by
  have := hC.1
  have : Algebra.IsIntegral (Kp X la G.N) (OsK X la G.w) := Algebra.IsIntegral.of_finite _ _
  exact isUnif_of_field (Kp X la G.N) (unifO_irreducible X la G.N)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
