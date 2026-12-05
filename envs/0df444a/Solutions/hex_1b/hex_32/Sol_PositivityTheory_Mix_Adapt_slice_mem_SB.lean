-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.slice_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:31:50.150831+00:00
-- url     : https://prove2.me/submissions/a7c67760-a84f-4535-9bc2-197424862685

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_03.hex_d0.Thm_PositivityTheory_Mix_Adapt_continuous_glue
import Theorems.hex_27.hex_23.Thm_PositivityTheory_Mix_Adapt_glue_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {κ κ₀ κ₁ : Type} (ε : κ ≃ κ₀ ⊕ κ₁)
theorem solution {R : Type} [TopologicalSpace R] [T2Space R] (a : κ₀ → R) {g : (κ → R) → ℂ} (hg : g ∈ SB (κ → R)) :
    (fun b => g (glue ε a b)) ∈ SB (κ₁ → R) := by
  have hs : Continuous fun b => glue ε a b := continuous_glue ε continuous_const continuous_id
  have hinv : Function.LeftInverse (fun (x : κ → R) k => x (ε.symm (.inr k))) fun b => glue ε a b :=
    fun b => funext fun k => glue_inr ε a b k
  exact ⟨hg.1.comp_continuous hs, hg.2.comp_isClosedEmbedding (hinv.isClosedEmbedding (by fun_prop) hs)⟩
