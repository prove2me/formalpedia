-- Prove2me | solution 1 for GlobalTheory.exists_finite_affine_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:53:29.884964+00:00
-- url     : https://prove2.me/submissions/0d564d81-92fa-4da1-ab08-7800035b1922

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] {M : LB X} (hM : M.IsLB) :
    ∃ (α : Type) (_ : Fintype α) (W : α → X.Opens) (i : α → M.ι),
      (∀ a, IsAffineOpen (W a)) ∧ (∀ a, W a ≤ M.U (i a)) ∧ ∀ y : X, ∃ a, y ∈ W a := by
  have hcov : ∀ y : X, ∃ k, y ∈ M.U k := fun y => by
    have hy : y ∈ (⨆ k, M.U k) := by rw [hM.cover]; simp
    exact Opens.mem_iSup.1 hy
  choose k hk using hcov
  have hV : ∀ y : X, ∃ V : X.Opens, IsAffineOpen V ∧ y ∈ V ∧ V ≤ M.U (k y) := fun y => by
    obtain ⟨V, hVa, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (hk y)
    exact ⟨V, hVa, hyV, hVU⟩
  choose V hVa hyV hVU using hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (V y : Set X)) (fun y => (V y).isOpen)
    (fun y _ => Set.mem_iUnion.2 ⟨y, hyV y⟩)
  refine ⟨t, inferInstance, fun a => V a.1, fun a => k a.1, fun a => hVa a.1, fun a => hVU a.1, fun y => ?_⟩
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨z, hz⟩, hyz⟩
end GlobalTheory
