-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_mono_66d7340dfa49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:34.494945+00:00
-- url     : https://prove2.me/submissions/6caac882-47ca-4230-8385-62b56a746c12

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    {V : Set X} {P : LocPot X} (h : FormNonneg A Set.univ P) : FormNonneg A V P :=
  fun x k y hy w => h x k y ⟨hy.1, trivial, hy.2.2⟩ w
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
