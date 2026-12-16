-- Prove2me | solution 1 for GlobalTheory.RSPole.EulerPole.finset_prod_le_tprod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:15:29.044131+00:00
-- url     : https://prove2.me/submissions/fee9b17f-6e87-4db1-9a0e-1bf9c4c6e3a2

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
theorem solution {I : Type} (f : I → ℝ≥0∞) (hf : ∀ i, 1 ≤ f i) (s : Finset I) :
    ∏ i ∈ s, f i ≤ ∏' i, f i := by
  have hmono : Monotone (fun s : Finset I => ∏ i ∈ s, f i) := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_one_le' hst (fun i _ _ => hf i)
  have hp : HasProd f (⨆ s : Finset I, ∏ i ∈ s, f i) := tendsto_atTop_iSup hmono
  rw [hp.tprod_eq]
  exact le_iSup (fun s : Finset I => ∏ i ∈ s, f i) s
