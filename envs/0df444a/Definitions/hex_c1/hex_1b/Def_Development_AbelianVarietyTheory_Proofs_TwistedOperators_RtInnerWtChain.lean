-- Prove2me | Definitions.hex_c1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RtInnerWtChain
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RtInnerWtChain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:34:34.015432+00:00
-- url     : https://prove2.me/theorems/c11b06a9-6b0c-52b0-871f-5c495b78a5b3
-- title:
--   Rt Inner Wt Chain
-- statement:
--   Definitions and structural lemmas for Rt Inner Wt Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RtInnerWtChain.lean

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Chamber_IsPar_wt_ne_zero
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU GlobalTheory.TruncKer GlobalTheory.Orb
open Finset
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Chamber
theorem rt_inner_wt_chain : ∀ {k : ℕ} {P S : Finset (SV k)}, IsPar P → S ⊆ P →
    (∀ u ∈ P \ S, ∀ v ∈ P \ S, u ≠ v → ⟪rt P u, wt S v⟫_ℝ = 0) ∧ ∀ u ∈ P \ S, 0 < ⟪rt P u, wt S u⟫_ℝ := by
  intro k P S hP hS
  have orth : ∀ u : SV k, ∀ x ∈ aP (P.erase u), ⟪rt P u, x⟫_ℝ = 0 := fun u x hx => by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := aP (P.erase u)) (vec u)
    rw [Submodule.mem_orthogonal] at h
    rw [real_inner_comm]
    exact h x hx
  have sub : ∀ u, u ∉ S → S ⊆ P.erase u := fun u hu w hw =>
    mem_erase.2 ⟨fun e => hu (e ▸ hw), hS hw⟩
  have prmem : ∀ u, u ∉ S → ∀ x, pr S x ∈ aP (P.erase u) := fun u hu x =>
    vecSpan_mono (sub u hu) (Submodule.starProjection_apply_mem _ _)
  refine ⟨fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · have hvm : vec v ∈ aP (P.erase u) :=
      Submodule.subset_span ⟨v, mem_erase.2 ⟨Ne.symm huv, (mem_sdiff.1 hv).1⟩, rfl⟩
    exact orth u _ (sub_mem hvm (prmem u (mem_sdiff.1 hu).2 _))
  · have h1 : ⟪rt P u, wt S u⟫_ℝ = ⟪rt P u, vec u⟫_ℝ := by
      rw [wt, inner_sub_right, orth u _ (prmem u (mem_sdiff.1 hu).2 _), sub_zero]
    have h2 : ⟪rt P u, rt P u⟫_ℝ = ⟪rt P u, vec u⟫_ℝ := by
      have e : rt P u = vec u - pr (P.erase u) (vec u) := rfl
      have hm : pr (P.erase u) (vec u) ∈ aP (P.erase u) := Submodule.starProjection_apply_mem _ _
      nth_rewrite 2 [e]
      rw [inner_sub_right, orth u _ hm, sub_zero]
    rw [h1, ← h2]
    exact real_inner_self_pos.2 (hP.wt_ne_zero (erase_subset u P)
      (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, fun h => (notMem_erase u P) h⟩))
example : ∀ {k : ℕ} {P S : Finset (SV k)}, IsPar P → S ⊆ P →
    (∀ u ∈ P \ S, ∀ v ∈ P \ S, u ≠ v → ⟪rt P u, wt S v⟫_ℝ = 0) ∧ ∀ u ∈ P \ S, 0 < ⟪rt P u, wt S u⟫_ℝ := @rt_inner_wt_chain
end GlobalTheory.Chamber


