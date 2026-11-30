-- Prove2me | solution 1 for GlobalTheory.SNCComp.CompAtlas.exists_isSNCAtlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:38.671133+00:00
-- url     : https://prove2.me/submissions/34181d2d-394d-4002-8908-12f19f6e047a

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
import Theorems.hex_c0.hex_ef.Thm_GlobalTheory_SNCComp_CompAtlas_coe_dropC
import Theorems.hex_e1.hex_a7.Thm_GlobalTheory_SNCComp_CompAtlas_restrChart_symm_val
import Theorems.hex_20.hex_14.Thm_GlobalTheory_SNCComp_CompAtlas_analyticAt_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
namespace GlobalTheory.SNCComp.CompAtlas
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas (n + 1) Y) (X : Type) [TopologicalSpace X] (μ : Y → X) (q r : ℕ)
    (L : Fin q → LocPot X) (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ),
    IsJointSNC B μ L t W e → ∀ k, ∃ C : FinHolAtlas n (W k), HoloMap C B Subtype.val ∧
      GlobalTheory.SNCComp.IsSNCAtlas B μ L t W e k C := by
  intro n Y _ _ _ B X _ μ q r L t W e hJ k
  choose χ hχB hyχ κ hκinj hκW hκt using hJ
  have hmem : ∀ y, ∀ w ∈ (χ y).source, w ∈ W k ↔ ∃ a, κ y k = some a ∧ χ y w a = 0 := by
    intro y w hw
    constructor
    · intro hwk
      have h : w ∈ W k ∩ (χ y).source := ⟨hwk, hw⟩
      rw [hκW y k] at h
      exact h.2
    · intro hex
      have h : w ∈ {w ∈ (χ y).source | ∃ a, κ y k = some a ∧ χ y w a = 0} := ⟨hw, hex⟩
      rw [← hκW y k] at h
      exact h.1
  have hclosed : IsClosed (W k) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    cases hk : κ y k with
    | none =>
      refine ⟨(χ y).source, ?_, (χ y).open_source, hyχ y⟩
      intro w hw hwk
      obtain ⟨a, ha, -⟩ := (hmem y w hw).1 hwk
      rw [hk] at ha
      cases ha
    | some a =>
      refine ⟨(χ y).source ∩ χ y ⁻¹' {p | p a ≠ 0}, ?_,
        (χ y).continuousOn.isOpen_inter_preimage (χ y).open_source
          (isOpen_ne_fun (continuous_apply a) continuous_const), hyχ y, ?_⟩
      · rintro w ⟨hw, hwa⟩ hwk
        obtain ⟨a', ha', h0⟩ := (hmem y w hw).1 hwk
        rw [hk] at ha'
        cases Option.some_injective _ ha'
        exact hwa h0
      · intro h0
        exact hy ((hmem y y (hyχ y)).2 ⟨a, hk, h0⟩)
  obtain ⟨T, hTW, hcov⟩ := hclosed.isCompact.elim_nhds_subcover (fun y => (χ y).source)
    fun y _ => (χ y).open_source.mem_nhds (hyχ y)
  let y : Fin T.card → Y := fun j => (T.equivFin.symm j).1
  have hyW : ∀ j, y j ∈ W k := fun j => hTW _ (T.equivFin.symm j).2
  have hA : ∀ j, ∃ a, κ (y j) k = some a := fun j => by
    obtain ⟨a, ha, -⟩ := (hmem (y j) (y j) (hyχ _)).1 (hyW j)
    exact ⟨a, ha⟩
  choose a ha using hA
  have hS : ∀ j, ∀ w ∈ (χ (y j)).source, w ∈ W k ↔ χ (y j) w (a j) = 0 := by
    intro j w hw
    rw [hmem _ w hw]
    constructor
    · rintro ⟨a', ha', h0⟩
      rw [ha j] at ha'
      cases Option.some_injective _ ha'
      exact h0
    · intro h0
      exact ⟨a j, ha j, h0⟩
  let c : Fin T.card → OpenPartialHomeomorph (W k) (Fin n → ℂ) := fun j =>
    restrChart (χ (y j)) (a j) (W k) (hS j) ⟨y j, hyW j⟩
  have hc_symm : ∀ j, ∀ z ∈ (c j).target, ((c j).symm z).1 = (χ (y j)).symm (ins (a j) z) :=
    fun j z hz => restrChart_symm_val _ _ _ _ _ hz
  have hc_nhds : ∀ j, ∀ z ∈ (c j).target,
      ∀ᶠ z' in 𝓝 z, ((c j).symm z').1 = (χ (y j)).symm (ins (a j) z') := fun j z hz => by
    filter_upwards [(c j).open_target.mem_nhds hz] with z' hz'
    exact hc_symm j z' hz'
  let C : FinHolAtlas n (W k) :=
    { n := T.card
      chart := c
      cover := by
        intro v
        have hv := hcov v.2
        simp only [mem_iUnion, exists_prop] at hv
        obtain ⟨x, hx, hvx⟩ := hv
        refine ⟨T.equivFin ⟨x, hx⟩, ?_⟩
        show v.1 ∈ (χ (y (T.equivFin ⟨x, hx⟩))).source
        simpa [y] using hvx
      holo := by
        rintro j j' z ⟨hz, hz'⟩
        have hzt : ins (a j) z ∈ (χ (y j)).target := hz
        have hz's : (χ (y j)).symm (ins (a j) z) ∈ (χ (y j')).source := by
          have : ((c j).symm z).1 ∈ (χ (y j')).source := hz'
          rwa [hc_symm j z hz] at this
        have han := (dropC (a j')).analyticAt _ |>.comp
          ((analyticAt_trans B (hχB _) (hχB _) hzt hz's).comp ((insZero (a j)).analyticAt z))
        refine han.congr ?_
        filter_upwards [hc_nhds j z hz] with z' hz'
        simp only [Function.comp_apply, coe_dropC, coe_insZero]
        show _ = fun b => χ (y j') ((c j).symm z').1 ((a j').succAbove b)
        rw [hz'] }
  refine ⟨C, ⟨continuous_subtype_val, ?_⟩, ?_⟩
  · rintro j j' z ⟨hz, hz'⟩
    have hzt : ins (a j) z ∈ (χ (y j)).target := hz
    have hz's : (χ (y j)).symm (ins (a j) z) ∈ (B.chart j').source := by
      have : ((c j).symm z).1 ∈ (B.chart j').source := hz'
      rwa [hc_symm j z hz] at this
    have han := ((hχB (y j) j').2 _ ⟨hzt, hz's⟩).comp ((insZero (a j)).analyticAt z)
    refine han.congr ?_
    filter_upwards [hc_nhds j z hz] with z' hz'
    simp only [Function.comp_apply, coe_insZero]
    show _ = B.chart j' ((c j).symm z').1
    rw [hz']
  · intro j
    refine ⟨y j, χ (y j), κ (y j), a j, hχB _, hyχ _, ha j, hκinj _, hκW _, ?_, rfl,
      fun w _ => rfl, rfl, fun z hz => hc_symm j z hz⟩
    intro i
    obtain ⟨h1, u, hu, hu0, hut⟩ := hκt (y j) i
    refine ⟨h1, u, hu, hu0, fun w hw => ?_⟩
    rw [hut w hw]
    congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    cases κ (y j) k' <;> rfl
end GlobalTheory.SNCComp.CompAtlas
