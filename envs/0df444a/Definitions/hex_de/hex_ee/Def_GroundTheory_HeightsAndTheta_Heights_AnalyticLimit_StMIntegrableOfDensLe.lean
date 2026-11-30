-- Prove2me | Definitions.hex_de.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntegrableOfDensLe
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StMIntegrableOfDensLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:27:56.662781+00:00
-- url     : https://prove2.me/theorems/deee7a25-2a2b-5ffa-9a54-e7a80f6f82dc
-- title:
--   St MIntegrable Of Dens Le
-- statement:
--   Definitions and structural lemmas for St MIntegrable Of Dens Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StMIntegrableOfDensLe.lean

import Mathlib
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_7d.hex_8c.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg_of_psh
import Theorems.hex_30.hex_7a.Thm_ReciprocityTheory_AnForm_M_projLine_isPlurisubharmonic
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot locDens MIntegrable)
def MIntegrableOfDensLe.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) (V : Set X) (Φ Ψ : Fin D → LocPot X),
    IsOpen V → (∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' V)) →
    (∀ j, ContinuousOn (locDens A Ψ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' V)) →
    (∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ V →
      0 ≤ locDens A Φ j y ∧ locDens A Φ j y ≤ locDens A Ψ j y) →
    ∀ g : X → ℝ, (∀ x, x ∉ V → g x = 0) → MIntegrable A Ψ g → MIntegrable A Φ g
section Inhabitants
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineChartData)
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential projLine_isPlurisubharmonic locDensCont locDens_nonneg_of_psh)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


