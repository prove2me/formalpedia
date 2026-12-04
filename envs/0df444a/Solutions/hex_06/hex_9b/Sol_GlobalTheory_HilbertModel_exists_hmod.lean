-- Prove2me | solution 1 for GlobalTheory.HilbertModel.exists_hmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:56:57.619795+00:00
-- url     : https://prove2.me/submissions/0ef017cc-177c-4926-a1b6-b33f9dc393d0

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Theorems.hex_e0.hex_98.Thm_GlobalTheory_HilbertModel_Syn_range_incl
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Links
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbertModel
namespace GlobalTheory.HilbertModel
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) (ip : X → X → ℂ), FiniteDimensional ℂ V → (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∀ c : ℂ, ip x (y + c • z) = ip x y + c * ip x z ∧ ip y x = star (ip x y)) → (∀ x ∈ V, x ≠ 0 → 0 < (ip x x).re) → ∃ M : HMod X, M.Is V ip := by
  intro X _ _ V ip hf h hp
  let cd : InnerProductSpace.Core ℂ (Syn V) := core V ip h hp
  let nH : NormedAddCommGroup (Syn V) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (cd := cd)
  let iH : InnerProductSpace ℂ (Syn V) := InnerProductSpace.ofCore cd.toCore
  exact ⟨@Formalism.IndefR.Links.HMod.mk X _ _ (Syn V) nH iH hf (Syn.incl V), Syn.incl_injective V, Syn.range_incl V, fun _ _ => rfl⟩
end GlobalTheory.HilbertModel
