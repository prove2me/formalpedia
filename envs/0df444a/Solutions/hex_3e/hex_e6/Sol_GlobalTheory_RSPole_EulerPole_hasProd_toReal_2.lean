-- Prove2me | solution 2 for GlobalTheory.RSPole.EulerPole.hasProd_toReal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:29:40.546629+00:00
-- url     : https://prove2.me/submissions/2c7043dd-8056-46ac-9615-e08b2f24cc45

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.JSW
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RSPole GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole
theorem _root_.solution {I : Type} (f : I → ℝ≥0∞) (hf : ∀ i, 1 ≤ f i) (hfin : ∏' i, f i ≠ ⊤) :
    HasProd (fun i => (f i).toReal) (∏' i, f i).toReal := by
  have hmono : Monotone (fun s : Finset I => ∏ i ∈ s, f i) := fun s t hst =>
    Finset.prod_le_prod_of_subset_of_one_le' hst (fun i _ _ => hf i)
  have hp0 : HasProd f (⨆ s : Finset I, ∏ i ∈ s, f i) := tendsto_atTop_iSup hmono
  have hp : HasProd f (∏' i, f i) := hp0.multipliable.hasProd
  have := (ENNReal.tendsto_toReal hfin).comp hp
  unfold HasProd
  convert this using 1
  funext s
  simp [Function.comp_def, ENNReal.toReal_prod]
