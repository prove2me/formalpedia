-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.slice_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:02.575877+00:00
-- url     : https://prove2.me/submissions/2799781d-a3d6-4f2b-8224-5bbdd4a716e1

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_56.hex_c1.Thm_PositivityTheory_Mix_Adapt_exists_slice
import Theorems.hex_f8.hex_c5.Thm_PositivityTheory_Mix_Adapt_glue_map
import Theorems.hex_1b.hex_32.Thm_PositivityTheory_Mix_Adapt_slice_mem_SB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
variable [Fintype κ] [Fintype κ₁]
variable {F : Type} [Field F] [NumberField F]
theorem solution (a : κ₀ → AF F) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    (fun b => Φ (glue ε a b)) ∈ schA F κ₁ := by
  classical
  haveI : T2Space (Af F) := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  induction hΦ using Submodule.span_induction with
  | mem Φ hΦ =>
    obtain ⟨f, g, hg, rfl⟩ := hΦ
    obtain ⟨T, hT⟩ := exists_slice ε fun k => InfiniteAdeleRing.ringEquiv_mixedSpace F (a k).1
    refine Submodule.subset_span ⟨T f, _, slice_mem_SB ε (fun k => (a k).2) hg, funext fun b => ?_⟩
    simp only [pureA, hT]
    rw [glue_map ε (fun z : AF F => InfiniteAdeleRing.ringEquiv_mixedSpace F z.1), glue_map ε (fun z : AF F => z.2)]
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
