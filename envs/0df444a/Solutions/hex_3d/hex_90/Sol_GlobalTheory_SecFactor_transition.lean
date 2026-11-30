-- Prove2me | solution 1 for GlobalTheory.SecFactor.transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:05:01.833691+00:00
-- url     : https://prove2.me/submissions/0759246a-be47-40c4-b46c-db15402695b2

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
import Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
import Theorems.hex_fd.hex_31.Thm_GlobalTheory_SecFactor_holo_chart
import Theorems.hex_69.hex_f7.Thm_GlobalTheory_SecFactor_holo_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.SecFactor
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.SecFactor
theorem _root_.solution {A : FinHolAtlas e X} {ψ ψ' : OpenPartialHomeomorph X (Fin e → ℂ)}
    (hψ : IsCompatChart A ψ) (hψ' : IsCompatChart A ψ') :
    AnalyticOnNhd ℂ (ψ' ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' ψ'.source) := fun z hz => by
  rw [analyticAt_pi_iff]
  intro i
  exact holo_chart hψ ψ'.open_source (holo_coord hψ' i) z hz
end GlobalTheory.SecFactor
