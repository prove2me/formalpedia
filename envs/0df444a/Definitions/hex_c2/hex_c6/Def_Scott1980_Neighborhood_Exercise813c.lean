-- Prove2me | Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
-- name    : Scott1980_Neighborhood_Exercise813c
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T01:24:12.677505+00:00
-- url     : https://prove2.me/theorems/c2c6f94c-7a4d-4e21-b896-5642ed981161
-- title:
--   Exercise813c
-- statement:
--   Definitions and structural lemmas for Exercise813c, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Theorems.hex_39.hex_e3.Thm_Domain_Recursive_REPred_and
import Theorems.hex_d5.hex_c2.Thm_Domain_Recursive_REPred_or
import Theorems.hex_ce.hex_87.Thm_Domain_Recursive_RecDecidable_and
import Theorems.hex_fe.hex_fa.Thm_Domain_Recursive_RecDecidable_or
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_ed.hex_a9.Thm_Scott1980_Neighborhood_Lindenbaum_toSet_mk
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_83.hex_82.Thm_Scott1980_Neighborhood_V_mem_iff_generatedBy
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_fc.hex_6c.Thm_Scott1980_Neighborhood_decodeInt_encodeInt
import Theorems.hex_8c.hex_f8.Thm_Scott1980_Neighborhood_decodeQPairList_encodeQPairList
import Theorems.hex_1e.hex_a5.Thm_Scott1980_Neighborhood_decodeRatPair_encodeRatPair
import Theorems.hex_1f.hex_ee.Thm_Scott1980_Neighborhood_decodeRat_encodeRat
import Theorems.hex_88.hex_94.Thm_Scott1980_Neighborhood_decodeRat_oneCode
import Theorems.hex_75.hex_e1.Thm_Scott1980_Neighborhood_decodeRat_zeroCode
import Theorems.hex_0d.hex_27.Thm_Scott1980_Neighborhood_entails_iff_evalSet_subset
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_b5.hex_20.Thm_Scott1980_Neighborhood_generatedBy_iff_exists_evalSet
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_c6.hex_21.Thm_Scott1980_Neighborhood_iterPresentation_X
import Theorems.hex_cb.hex_f4.Thm_Scott1980_Neighborhood_mem_generator
import Theorems.hex_42.hex_49.Thm_Scott1980_Neighborhood_projN_rel
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
import Theorems.hex_56.hex_3f.Thm_Scott1980_Neighborhood_testBit_bitmaskOf
import Theorems.hex_bc.hex_8e.Thm_Scott1980_Neighborhood_toElementMap_projN
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.Lindenbaum.toSet_mk
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.atomU_zero
attribute [local simp] Scott1980.Neighborhood.decodeInt_encodeInt
attribute [local simp] Scott1980.Neighborhood.decodeQPairList_encodeQPairList
attribute [local simp] Scott1980.Neighborhood.decodeRatPair_encodeRatPair
attribute [local simp] Scott1980.Neighborhood.decodeRat_encodeRat
attribute [local simp] Scott1980.Neighborhood.decodeRat_oneCode
attribute [local simp] Scott1980.Neighborhood.decodeRat_zeroCode
attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap
attribute [local simp] Scott1980.Neighborhood.iterPresentation_X
attribute [local simp] Scott1980.Neighborhood.mem_generator
attribute [local simp] Scott1980.Neighborhood.projN_rel
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X
attribute [local simp] Scott1980.Neighborhood.testBit_bitmaskOf
attribute [local simp] Scott1980.Neighborhood.toElementMap_projN
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal


set_option autoImplicit true
namespace Scott1980.Neighborhood
def genPoint (i : ℕ) : Set (ℕ → Bool) := (fun x : ℕ → Bool => x i) ⁻¹' {true}
@[simp] theorem mem_genPoint {i : ℕ} {x : ℕ → Bool} : x ∈ genPoint i ↔ x i = true := Iff.rfl
theorem generatedBy_genPoint_empty : GeneratedBy genPoint (∅ : Set (ℕ → Bool)) := by
  simpa using GeneratedBy.univ.compl
def box (I : Finset ℕ) (f : ℕ → Bool) : Set (ℕ → Bool) := {x | ∀ i ∈ I, x i = f i}
@[simp] theorem mem_box {I : Finset ℕ} {f x : ℕ → Bool} :
    x ∈ box I f ↔ ∀ i ∈ I, x i = f i := Iff.rfl
def evalSet' : Formula → Set (ℕ → Bool)
  | .var i => genPoint i
  | .bot => ∅
  | .top => Set.univ
  | .neg φ => (evalSet' φ)ᶜ
  | .and φ ψ => evalSet' φ ∩ evalSet' ψ
  | .or φ ψ => evalSet' φ ∪ evalSet' ψ
theorem mem_evalSet'_iff (x : ℕ → Bool) (φ : Formula) :
    x ∈ evalSet' φ ↔ evalV x φ = true := by
  induction φ with
  | var i => simp [evalSet', evalV]
  | bot => simp [evalSet', evalV]
  | top => simp [evalSet', evalV]
  | neg φ ih => simp [evalSet', evalV, ih]
  | and φ ψ ihφ ihψ => simp [evalSet', evalV, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [evalSet', evalV, ihφ, ihψ]
theorem generatedBy_iff_exists_evalSet' {Y : Set (ℕ → Bool)} :
    GeneratedBy genPoint Y ↔ ∃ φ : Formula, evalSet' φ = Y := by
  constructor
  · intro h
    induction h with
    | of i => exact ⟨.var i, rfl⟩
    | univ => exact ⟨.top, rfl⟩
    | @inter X Y _ _ ih1 ih2 =>
      obtain ⟨φ, rfl⟩ := ih1; obtain ⟨ψ, rfl⟩ := ih2
      exact ⟨.and φ ψ, rfl⟩
    | @union X Y _ _ ih1 ih2 =>
      obtain ⟨φ, rfl⟩ := ih1; obtain ⟨ψ, rfl⟩ := ih2
      exact ⟨.or φ ψ, rfl⟩
    | @compl X _ ih =>
      obtain ⟨φ, rfl⟩ := ih
      exact ⟨.neg φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    induction φ with
    | var i => exact GeneratedBy.of i
    | bot => simpa [evalSet'] using GeneratedBy.univ.compl
    | top => exact GeneratedBy.univ
    | neg φ ih => exact ih.compl
    | and φ ψ ihφ ihψ => exact ihφ.inter ihψ
    | or φ ψ ihφ ihψ => exact ihφ.union ihψ
theorem semanticEquiv_iff_evalSet'_eq {φ ψ : Formula} :
    SemanticEquiv φ ψ ↔ evalSet' φ = evalSet' ψ := by
  constructor
  · intro h
    ext x
    rw [mem_evalSet'_iff, mem_evalSet'_iff, h]
  · intro h v
    have hmem : v ∈ evalSet' φ ↔ v ∈ evalSet' ψ := by rw [h]
    rw [mem_evalSet'_iff, mem_evalSet'_iff] at hmem
    rcases hφ : evalV v φ with - | - <;> rcases hψ : evalV v ψ with - | - <;> simp_all
theorem entails_iff_evalSet'_subset {φ ψ : Formula} :
    Entails φ ψ ↔ evalSet' φ ⊆ evalSet' ψ := by
  constructor
  · intro h x hx
    rw [mem_evalSet'_iff] at hx ⊢
    exact h _ hx
  · intro h v hv
    exact (mem_evalSet'_iff v ψ).mp (h ((mem_evalSet'_iff v φ).mpr hv))
def Lindenbaum.toSet' : Lindenbaum → Set (ℕ → Bool) :=
  Quotient.lift evalSet' fun _ _ h => semanticEquiv_iff_evalSet'_eq.mp h
@[simp] theorem Lindenbaum.toSet'_mk (φ : Formula) :
    Lindenbaum.toSet' ⟦φ⟧ = evalSet' φ := rfl
def Corresponds (X : Set ℕ) (Y : Set (ℕ → Bool)) : Prop :=
  ∃ φ : Formula, evalSet φ = X ∧ evalSet' φ = Y
theorem Corresponds.subset_iff {X₁ X₂ : Set ℕ} {Y₁ Y₂ : Set (ℕ → Bool)}
    (h1 : Corresponds X₁ Y₁) (h2 : Corresponds X₂ Y₂) : X₁ ⊆ X₂ ↔ Y₁ ⊆ Y₂ := by
  obtain ⟨φ, hφX, hφY⟩ := h1
  obtain ⟨ψ, hψX, hψY⟩ := h2
  subst hφX; subst hφY; subst hψX; subst hψY
  exact ⟨fun hsub => entails_iff_evalSet'_subset.mp (entails_iff_evalSet_subset.mpr hsub),
    fun hsub => entails_iff_evalSet_subset.mp (entails_iff_evalSet'_subset.mpr hsub)⟩
theorem Corresponds.generatedBy_left {X : Set ℕ} {Y : Set (ℕ → Bool)} (h : Corresponds X Y) :
    GeneratedBy generator X := by
  obtain ⟨φ, rfl, -⟩ := h; exact generatedBy_iff_exists_evalSet.mpr ⟨φ, rfl⟩
theorem Corresponds.generatedBy_right {X : Set ℕ} {Y : Set (ℕ → Bool)} (h : Corresponds X Y) :
    GeneratedBy genPoint Y := by
  obtain ⟨φ, -, rfl⟩ := h; exact generatedBy_iff_exists_evalSet'.mpr ⟨φ, rfl⟩
theorem Corresponds.nonempty_iff {X : Set ℕ} {Y : Set (ℕ → Bool)} (h : Corresponds X Y) :
    X.Nonempty ↔ Y.Nonempty := by
  obtain ⟨φ, rfl, rfl⟩ := h
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨fun i => n.testBit i, (mem_evalSet'_iff _ φ).mpr ((mem_evalSet_iff n φ).mp hn)⟩
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := exists_bitsOf_agree (vars φ) v
    refine ⟨n, (mem_evalSet_iff n φ).mpr ?_⟩
    rw [evalV_eq_of_agree hn]
    exact (mem_evalSet'_iff v φ).mp hv
theorem Corresponds.inter {X₁ X₂ : Set ℕ} {Y₁ Y₂ : Set (ℕ → Bool)}
    (h1 : Corresponds X₁ Y₁) (h2 : Corresponds X₂ Y₂) :
    Corresponds (X₁ ∩ X₂) (Y₁ ∩ Y₂) := by
  obtain ⟨φ, hφX, hφY⟩ := h1
  obtain ⟨ψ, hψX, hψY⟩ := h2
  refine ⟨.and φ ψ, ?_, ?_⟩
  · show evalSet φ ∩ evalSet ψ = X₁ ∩ X₂; rw [hφX, hψX]
  · show evalSet' φ ∩ evalSet' ψ = Y₁ ∩ Y₂; rw [hφY, hψY]
def dualFilter {α : Type*} (x : Set (Set α)) : Set (Set α) := {Y | Yᶜ ∈ x}
@[simp] theorem mem_dualFilter {α : Type*} {x : Set (Set α)} {Y : Set α} :
    Y ∈ dualFilter x ↔ Yᶜ ∈ x := Iff.rfl
@[simp] theorem dualFilter_dualFilter {α : Type*} (x : Set (Set α)) :
    dualFilter (dualFilter x) = x := by
  ext Y; simp [dualFilter]
theorem univ_mem_dualFilter {α : Type*} {x : Set (Set α)} (h : (∅ : Set α) ∈ x) :
    Set.univ ∈ dualFilter x := by simpa [dualFilter] using h
theorem not_empty_mem_dualFilter {α : Type*} {x : Set (Set α)} (h : Set.univ ∉ x) :
    (∅ : Set α) ∉ dualFilter x := by simpa [dualFilter] using h
theorem inter_mem_dualFilter {α : Type*} {x : Set (Set α)}
    (hx : ∀ Y ∈ x, ∀ Z ∈ x, Y ∪ Z ∈ x) {Y Z : Set α}
    (hY : Y ∈ dualFilter x) (hZ : Z ∈ dualFilter x) : Y ∩ Z ∈ dualFilter x := by
  have h := hx _ hY _ hZ
  simpa [dualFilter, Set.compl_inter] using h
theorem up_mem_dualFilter {α : Type*} {g : ℕ → Set α} {x : Set (Set α)}
    (hx : ∀ Y ∈ x, ∀ Z, GeneratedBy g Z → Z ⊆ Y → Z ∈ x) {Y Z : Set α}
    (hY : Y ∈ dualFilter x) (hZg : GeneratedBy g Z) (hYZ : Y ⊆ Z) : Z ∈ dualFilter x := by
  have hcompl : Zᶜ ⊆ Yᶜ := Set.compl_subset_compl.mpr hYZ
  simpa [dualFilter] using hx _ hY _ hZg.compl hcompl
def idealOf (O : Set (ℕ → Bool)) : Set (Set (ℕ → Bool)) := {Y | GeneratedBy genPoint Y ∧ Y ⊆ O}
theorem empty_mem_idealOf (O : Set (ℕ → Bool)) : (∅ : Set (ℕ → Bool)) ∈ idealOf O :=
  ⟨generatedBy_genPoint_empty, Set.empty_subset _⟩
theorem univ_not_mem_idealOf {O : Set (ℕ → Bool)} (hO : O ≠ Set.univ) : Set.univ ∉ idealOf O :=
  fun h => hO (Set.univ_subset_iff.mp h.2)
theorem union_mem_idealOf {O Y Z : Set (ℕ → Bool)} (hY : Y ∈ idealOf O) (hZ : Z ∈ idealOf O) :
    Y ∪ Z ∈ idealOf O := ⟨hY.1.union hZ.1, Set.union_subset hY.2 hZ.2⟩
theorem down_mem_idealOf {O Y Z : Set (ℕ → Bool)} (hY : Y ∈ idealOf O)
    (hZg : GeneratedBy genPoint Z) (hZY : Z ⊆ Y) : Z ∈ idealOf O := ⟨hZg, hZY.trans hY.2⟩
def elementOfOpen {O : Set (ℕ → Bool)} (hO : O ≠ Set.univ) : V.Element where
  mem X := ∃ Y, Y ∈ dualFilter (idealOf O) ∧ Corresponds X Y
  sub := by
    rintro X ⟨Y, hY, hCorr⟩
    have hYne : Y ≠ ∅ := fun hYe =>
      not_empty_mem_dualFilter (univ_not_mem_idealOf hO) (hYe ▸ hY)
    exact V_mem_iff_generatedBy.mpr ⟨hCorr.generatedBy_left,
      hCorr.nonempty_iff.mpr (Set.nonempty_iff_ne_empty.mpr hYne)⟩
  master_mem := ⟨Set.univ, univ_mem_dualFilter (empty_mem_idealOf O), .top, rfl, rfl⟩
  inter_mem := by
    rintro X₁ X₂ ⟨Y₁, hY₁, hC₁⟩ ⟨Y₂, hY₂, hC₂⟩
    exact ⟨Y₁ ∩ Y₂,
      inter_mem_dualFilter (fun Y hY Z hZ => union_mem_idealOf hY hZ) hY₁ hY₂, hC₁.inter hC₂⟩
  up_mem := by
    rintro X₁ X₂ ⟨Y₁, hY₁, hC₁⟩ hX₂mem hX₁X₂
    obtain ⟨hX₂gen, -⟩ := V_mem_iff_generatedBy.mp hX₂mem
    obtain ⟨ψ, hψ⟩ := generatedBy_iff_exists_evalSet.mp hX₂gen
    have hC₂ : Corresponds X₂ (evalSet' ψ) := ⟨ψ, hψ, rfl⟩
    refine ⟨evalSet' ψ,
      up_mem_dualFilter (fun Y hY Z hZg hZY => down_mem_idealOf hY hZg hZY) hY₁
        hC₂.generatedBy_right ((hC₁.subset_iff hC₂).mp hX₁X₂),
      hC₂⟩
end Scott1980.Neighborhood


