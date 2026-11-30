-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:23.047905+00:00
-- url     : https://prove2.me/submissions/b05fb4b1-8e86-4654-915e-7d16753da21a

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_ea.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Telescoping
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Theorems.hex_c2.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens chartPartMeasure
  existsPartition)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Family
theorem _root_.solution (F : Family A) {a : LocPot X} (ha : IsPotential A a)
    (x : Option (Fin F.m) → ℝ) {t : ℝ} (ht : F.Admissible t) : IsPotential A (F.coefForm a x t) :=
  ReciprocityTheory.AnForm.M.isPotentialAdd A _ _
    (isPotential_lincomb _ _ _ fun i => ReciprocityTheory.AnForm.M.isPotentialAdd A _ _ (F.R i).θ_pot
      (ReciprocityTheory.AnForm.M.isPotential_ofFun A _ ((F.sys i).smooth t ht.1 (ht.2 i))))
    (ReciprocityTheory.AnForm.M.isPotentialRsmul A _ a ha)
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
