-- Prove2me | Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
-- name    : SquareMaximality_Rectangle_Spectral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:30:56.95969+00:00
-- url     : https://prove2.me/theorems/4be90f27-b285-59da-b0c0-0c4cdd95f9fa
-- title:
--   Spectral
-- statement:
--   Definitions and structural lemmas for Spectral, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
noncomputable local instance pathAdjDecidable (n : ℕ) :
    DecidableRel (pathGraph n).Adj := Classical.decRel _
noncomputable local instance rectangleAdjDecidable (a t : ℕ) :
    DecidableRel (pathGraph a □ pathGraph t).Adj := Classical.decRel _
noncomputable def pathEigenvalue (n j : ℕ) : ℝ :=
  2 - 2 * Real.cos (Real.pi * ((j : ℝ) / (n : ℝ)))
noncomputable def pathCosineMode (n : ℕ) (j x : Fin n) : ℝ :=
  Real.cos (Real.pi * ((j : ℝ) / (n : ℝ)) * ((x : ℝ) + 1 / 2))
theorem path_neighborFinset_singleton_zero
    {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter
        (fun y => (pathGraph n).Adj (⟨0, by omega⟩ : Fin n) y) =
      {⟨1, by omega⟩} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj,
    Finset.mem_singleton]
  apply Iff.intro
  · intro h
    apply Fin.ext
    change y.1 = 1
    omega
  · intro h
    subst y
    simp
theorem path_neighborFinset_singleton_last
    {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter
        (fun y => (pathGraph n).Adj (⟨n - 1, by omega⟩ : Fin n) y) =
      {⟨n - 2, by omega⟩} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj,
    Finset.mem_singleton]
  apply Iff.intro
  · intro h
    apply Fin.ext
    change y.1 = n - 2
    omega
  · intro h
    subst y
    change n - 1 + 1 = n - 2 ∨ n - 2 + 1 = n - 1
    omega
theorem path_neighborFinset_pair
    {n : ℕ} (x : Fin n) (hx0 : 0 < x.1) (hxn : x.1 + 1 < n) :
    Finset.univ.filter (fun y => (pathGraph n).Adj x y) =
      {⟨x.1 - 1, by omega⟩, ⟨x.1 + 1, hxn⟩} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with h | h
    · right
      apply Fin.ext
      change y.1 = x.1 + 1
      omega
    · left
      apply Fin.ext
      change y.1 = x.1 - 1
      omega
  · intro h
    rcases h with h | h
    · subst y
      right
      change x.1 - 1 + 1 = x.1
      omega
    · subst y
      left
      change x.1 + 1 = x.1 + 1
      rfl
theorem path_lapMatrix_mulVec_zero
    {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ((pathGraph n).lapMatrix ℝ *ᵥ f) (⟨0, by omega⟩ : Fin n) =
      f ⟨0, by omega⟩ - f ⟨1, by omega⟩ := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hneighbors : Finset.univ.filter (fun y => (pathGraph n).Adj z y) = {o} :=
    path_neighborFinset_singleton_zero hn
  change ((pathGraph n).lapMatrix ℝ *ᵥ f) z = f z - f o
  rw [lapMatrix_mulVec_apply]
  simp only [SimpleGraph.degree, neighborFinset_eq_filter, hneighbors,
    Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton]
theorem path_lapMatrix_mulVec_last
    {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ((pathGraph n).lapMatrix ℝ *ᵥ f) (⟨n - 1, by omega⟩ : Fin n) =
      f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ := by
  let z : Fin n := ⟨n - 1, by omega⟩
  let p : Fin n := ⟨n - 2, by omega⟩
  have hneighbors : Finset.univ.filter (fun y => (pathGraph n).Adj z y) = {p} :=
    path_neighborFinset_singleton_last hn
  change ((pathGraph n).lapMatrix ℝ *ᵥ f) z = f z - f p
  rw [lapMatrix_mulVec_apply]
  simp only [SimpleGraph.degree, neighborFinset_eq_filter, hneighbors,
    Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton]
theorem path_lapMatrix_mulVec_interior
    {n : ℕ} (x : Fin n) (hx0 : 0 < x.1) (hxn : x.1 + 1 < n)
    (f : Fin n → ℝ) :
    ((pathGraph n).lapMatrix ℝ *ᵥ f) x =
      2 * f x - f ⟨x.1 - 1, by omega⟩ - f ⟨x.1 + 1, hxn⟩ := by
  let p : Fin n := ⟨x.1 - 1, by omega⟩
  let q : Fin n := ⟨x.1 + 1, hxn⟩
  have hpq : p ≠ q := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [p, q] at hval
    omega
  have hneighbors : Finset.univ.filter (fun y => (pathGraph n).Adj x y) = {p, q} :=
    path_neighborFinset_pair x hx0 hxn
  change ((pathGraph n).lapMatrix ℝ *ᵥ f) x =
    2 * f x - f p - f q
  rw [lapMatrix_mulVec_apply]
  simp only [SimpleGraph.degree, neighborFinset_eq_filter, hneighbors]
  rw [Finset.card_insert_of_notMem (by simpa using hpq), Finset.card_singleton]
  rw [Finset.sum_insert (by simpa using hpq), Finset.sum_singleton]
  norm_num
  ring
theorem path_lapMatrix_mulVec_one (f : Fin 1 → ℝ) :
    (pathGraph 1).lapMatrix ℝ *ᵥ f = 0 := by
  ext x
  have hneighbors : Finset.univ.filter (fun y => (pathGraph 1).Adj x y) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj,
      Finset.notMem_empty, iff_false]
    omega
  change ((pathGraph 1).lapMatrix ℝ *ᵥ f) x = 0
  rw [lapMatrix_mulVec_apply]
  simp only [SimpleGraph.degree, neighborFinset_eq_filter, hneighbors,
    Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, sub_zero]
theorem cosine_second_difference (φ u : ℝ) :
    2 * Real.cos (φ * u) - Real.cos (φ * (u - 1)) -
        Real.cos (φ * (u + 1)) =
      (2 - 2 * Real.cos φ) * Real.cos (φ * u) := by
  rw [show φ * (u - 1) = φ * u - φ by ring,
    show φ * (u + 1) = φ * u + φ by ring,
    Real.cos_sub, Real.cos_add]
  ring
theorem cosine_left_boundary (φ : ℝ) :
    Real.cos (φ * (1 / 2)) - Real.cos (φ * (1 + 1 / 2)) =
      (2 - 2 * Real.cos φ) * Real.cos (φ * (1 / 2)) := by
  have h := cosine_second_difference φ (1 / 2)
  have hneg : Real.cos (φ * (1 / 2 - 1)) = Real.cos (φ * (1 / 2)) := by
    rw [show φ * (1 / 2 - 1) = -(φ * (1 / 2)) by ring, Real.cos_neg]
  rw [hneg] at h
  linarith
theorem cosine_right_boundary (φ N : ℝ)
    (hsin : Real.sin (N * φ) = 0) :
    Real.cos (φ * (N - 1 + 1 / 2)) -
        Real.cos (φ * (N - 2 + 1 / 2)) =
      (2 - 2 * Real.cos φ) * Real.cos (φ * (N - 1 + 1 / 2)) := by
  have hghost : Real.cos (φ * (N - 1 + 1 / 2 + 1)) =
      Real.cos (φ * (N - 1 + 1 / 2)) := by
    rw [show φ * (N - 1 + 1 / 2 + 1) = N * φ + φ / 2 by ring,
      show φ * (N - 1 + 1 / 2) = N * φ - φ / 2 by ring,
      Real.cos_add, Real.cos_sub, hsin]
    ring
  have h := cosine_second_difference φ (N - 1 + 1 / 2)
  rw [hghost] at h
  have hprev : N - 1 + 1 / 2 - 1 = N - 2 + 1 / 2 := by ring
  rw [hprev] at h
  linarith
theorem pathCosineMode_mulVec {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ pathCosineMode n j =
      pathEigenvalue n j • pathCosineMode n j := by
  by_cases hn1 : n = 1
  · subst n
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rw [path_lapMatrix_mulVec_one]
    ext x
    simp [pathEigenvalue, pathCosineMode]
  · have hn2 : 2 ≤ n := by omega
    ext x
    let φ : ℝ := Real.pi * ((j : ℝ) / (n : ℝ))
    by_cases hx0 : x.1 = 0
    · have hx : x = (⟨0, by omega⟩ : Fin n) := Fin.ext hx0
      subst x
      rw [path_lapMatrix_mulVec_zero hn2]
      have h := cosine_left_boundary φ
      simpa only [pathCosineMode, pathEigenvalue, φ, Fin.val_zero,
        Nat.cast_zero, Nat.cast_one, Pi.smul_apply, smul_eq_mul,
        zero_add, one_div] using h
    · by_cases hxlast : x.1 + 1 = n
      · have hx : x = (⟨n - 1, by omega⟩ : Fin n) := by
          apply Fin.ext
          change x.1 = n - 1
          omega
        rw [hx]
        rw [path_lapMatrix_mulVec_last hn2]
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hphase : (n : ℝ) * φ = (j : ℝ) * Real.pi := by
          dsimp only [φ]
          field_simp
        have hsin : Real.sin ((n : ℝ) * φ) = 0 := by
          rw [hphase]
          exact Real.sin_nat_mul_pi j
        have h := cosine_right_boundary φ (n : ℝ) hsin
        simpa only [pathCosineMode, pathEigenvalue, φ, Pi.smul_apply,
          smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one,
          Nat.cast_ofNat] using h
      · have hxpos : 0 < x.1 := Nat.pos_of_ne_zero hx0
        have hxnext : x.1 + 1 < n := by omega
        rw [path_lapMatrix_mulVec_interior x hxpos hxnext]
        have h := cosine_second_difference φ ((x : ℝ) + 1 / 2)
        have hprev : ((x.1 - 1 : ℕ) : ℝ) + 1 / 2 =
            (x : ℝ) + 1 / 2 - 1 := by
          have hnat : x.1 - 1 + 1 = x.1 := by omega
          have hreal := congrArg (fun m : ℕ => (m : ℝ)) hnat
          push_cast at hreal
          linarith
        have hnext : ((x.1 + 1 : ℕ) : ℝ) + 1 / 2 =
            (x : ℝ) + 1 / 2 + 1 := by
          push_cast
          ring
        simpa only [pathCosineMode, pathEigenvalue, φ, Pi.smul_apply,
          smul_eq_mul, hprev, hnext] using h
theorem pathEigenvalue_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun j : Fin n => pathEigenvalue n j) := by
  intro j k hjk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let θ : Fin n → ℝ := fun i => Real.pi * ((i : ℝ) / (n : ℝ))
  have hθmem (i : Fin n) : θ i ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · exact mul_nonneg Real.pi_pos.le (div_nonneg (Nat.cast_nonneg _) hnR.le)
    · have hi : (i : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_of_lt i.2)
      have hratio : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one₀ hnR).2 hi
      nlinarith [Real.pi_pos]
  have hcos : Real.cos (θ j) = Real.cos (θ k) := by
    dsimp only [pathEigenvalue, θ] at hjk ⊢
    linarith
  have hθ := Real.strictAntiOn_cos.injOn (hθmem j) (hθmem k) hcos
  apply Fin.ext
  dsimp only [θ] at hθ
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hn0, hpi0] at hθ
  exact_mod_cast hθ
theorem pathCosineMode_ne_zero {n : ℕ} (hn : 0 < n) (j : Fin n) :
    pathCosineMode n j ≠ 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let z : Fin n := ⟨0, hn⟩
  let θ : ℝ := Real.pi * ((j : ℝ) / (n : ℝ)) * (1 / 2)
  have hjR : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.2
  have hratio : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one₀ hnR).2 hjR
  have hθ0 : 0 ≤ θ := by
    exact mul_nonneg
      (mul_nonneg Real.pi_pos.le (div_nonneg (Nat.cast_nonneg _) hnR.le))
      (by norm_num)
  have hθhalf : θ < Real.pi / 2 := by
    have hmul : Real.pi * ((j : ℝ) / (n : ℝ)) < Real.pi :=
      by simpa using mul_lt_mul_of_pos_left hratio Real.pi_pos
    dsimp only [θ]
    nlinarith
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθhalf⟩
  intro hzero
  have hz : Real.cos θ = 0 := by
    simpa [pathCosineMode, z, θ] using congrFun hzero z
  linarith
theorem pathCosineMode_hasEigenvector {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Module.End.HasEigenvector
      (Matrix.toLin' ((pathGraph n).lapMatrix ℝ) : Module.End ℝ (Fin n → ℝ))
      (pathEigenvalue n j) (pathCosineMode n j) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact pathCosineMode_mulVec hn j
  · exact pathCosineMode_ne_zero hn j
theorem pathCosineMode_linearIndependent {n : ℕ} (hn : 0 < n) :
    LinearIndependent ℝ (pathCosineMode n) := by
  exact Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' ((pathGraph n).lapMatrix ℝ) : Module.End ℝ (Fin n → ℝ))
    (fun j : Fin n => pathEigenvalue n j) (pathEigenvalue_injective hn) (pathCosineMode n)
    (pathCosineMode_hasEigenvector hn)
noncomputable def pathCosineBasis (n : ℕ) (hn : 0 < n) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (pathCosineMode_linearIndependent hn)
def uncurryLinearEquiv (α β : Type*) :
    (β → α → ℝ) ≃ₗ[ℝ] (α × β → ℝ) where
  toFun f p := f p.2 p.1
  invFun f y x := f (x, y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def rectangleTensorEquiv (a t : ℕ) :
    ((Fin a → ℝ) ⊗[ℝ] (Fin t → ℝ)) ≃ₗ[ℝ] (Fin a × Fin t → ℝ) :=
  (TensorProduct.piScalarRight ℝ ℝ (Fin a → ℝ) (Fin t)).trans
    (uncurryLinearEquiv (Fin a) (Fin t))
noncomputable def rectangleCosineMode (a t : ℕ)
    (jk xy : Fin a × Fin t) : ℝ :=
  pathCosineMode a jk.1 xy.1 * pathCosineMode t jk.2 xy.2
noncomputable def rectangleCosineBasis (a t : ℕ) (ha : 0 < a) (ht : 0 < t) :
    Module.Basis (Fin a × Fin t) ℝ (Fin a × Fin t → ℝ) :=
  ((pathCosineBasis a ha).tensorProduct (pathCosineBasis t ht)).map
    (rectangleTensorEquiv a t)
end
end SquareMaximality.Rectangle.Spectral


