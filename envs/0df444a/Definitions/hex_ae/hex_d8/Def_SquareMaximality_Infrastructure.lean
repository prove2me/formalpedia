-- Prove2me | Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
-- name    : SquareMaximality_Infrastructure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:59:05.780909+00:00
-- url     : https://prove2.me/theorems/aed84faa-6ac1-5467-b7d2-2f54cc121267
-- title:
--   Infrastructure
-- statement:
--   Definitions and structural lemmas for Infrastructure, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
open SimpleGraph
theorem manhattanDist_eq_one_iff (p q : Point) :
    manhattanDist p q = 1 ↔
      (((p.1 + 1 = q.1) ∨ (q.1 + 1 = p.1)) ∧ p.2 = q.2) ∨
      (((p.2 + 1 = q.2) ∨ (q.2 + 1 = p.2)) ∧ p.1 = q.1) := by
  rw [manhattanDist, Nat.add_eq_one_iff]
  simp only [Int.natAbs_eq_iff]
  omega
section TreeCount
universe u v
variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
theorem transport_le_iff (f : G ≃g H) (T : SimpleGraph V) :
    f.toEquiv.simpleGraph T ≤ H ↔ T ≤ G := by
  constructor
  · intro h u v huv
    apply f.map_adj_iff.mp
    apply h
    change T.Adj (f.symm (f u)) (f.symm (f v))
    simpa
  · intro h u v huv
    change T.Adj (f.symm u) (f.symm v) at huv
    have hG := h huv
    have hH := f.map_adj_iff.mpr hG
    simpa using hH
theorem transport_isTree_iff (e : V ≃ W) (T : SimpleGraph V) :
    (e.simpleGraph T).IsTree ↔ T.IsTree :=
  (SimpleGraph.Iso.comap e.symm T).isTree_iff
theorem treeCount_congr [Finite V] [Finite W] (f : G ≃g H) :
    treeCount G = treeCount H := by
  unfold treeCount
  apply Nat.card_congr
  apply f.toEquiv.simpleGraph.subtypeEquiv
  intro T
  constructor
  · rintro ⟨hTG, hT⟩
    exact ⟨(transport_le_iff f T).mpr hTG,
      (transport_isTree_iff f.toEquiv T).mpr hT⟩
  · rintro ⟨hTH, hT⟩
    exact ⟨(transport_le_iff f T).mp hTH,
      (transport_isTree_iff f.toEquiv T).mp hT⟩
end TreeCount
section Translation
def pointTranslation (a b : ℤ) : Point ≃ Point where
  toFun p := (p.1 + a, p.2 + b)
  invFun p := (p.1 - a, p.2 - b)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
@[simp]
theorem pointTranslation_apply (a b : ℤ) (p : Point) :
    pointTranslation a b p = (p.1 + a, p.2 + b) :=
  rfl
@[simp]
theorem manhattanDist_pointTranslation (a b : ℤ) (p q : Point) :
    manhattanDist (pointTranslation a b p) (pointTranslation a b q) =
      manhattanDist p q := by
  simp only [manhattanDist, pointTranslation_apply]
  congr 1
  · congr 1
    ring
  · congr 1
    ring
def translateFinset (a b : ℤ) (S : Finset Point) : Finset Point :=
  S.map (pointTranslation a b).toEmbedding
@[simp]
theorem mem_translateFinset (a b : ℤ) (S : Finset Point) (p : Point) :
    pointTranslation a b p ∈ translateFinset a b S ↔ p ∈ S := by
  rw [translateFinset, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have : q = p := (pointTranslation a b).injective hqp
    simpa [this] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩
def translateFinsetEquiv (a b : ℤ) (S : Finset Point) :
    {p : Point // p ∈ S} ≃ {p : Point // p ∈ translateFinset a b S} :=
  (pointTranslation a b).subtypeEquiv fun p => by
    simp only [mem_translateFinset]
@[simp]
theorem translateFinsetEquiv_apply (a b : ℤ) (S : Finset Point)
    (p : {p : Point // p ∈ S}) :
    (translateFinsetEquiv a b S p : Point) = pointTranslation a b p :=
  rfl
def inducedGridTranslationIso (a b : ℤ) (S : Finset Point) :
    inducedGrid S ≃g inducedGrid (translateFinset a b S) where
  __ := translateFinsetEquiv a b S
  map_rel_iff' := by
    intro p q
    simp only [inducedGrid_adj_iff, translateFinsetEquiv_apply,
      manhattanDist_pointTranslation]
@[simp]
theorem tau_translateFinset (a b : ℤ) (S : Finset Point) :
    tau (translateFinset a b S) = tau S :=
  (treeCount_congr (inducedGridTranslationIso a b S)).symm
def rectangleTranslationEquiv (a b : ℤ) (r s : ℕ) :
    {p : Point // p ∈ rectangle 0 0 r s} ≃
      {p : Point // p ∈ rectangle a b r s} :=
  (pointTranslation a b).subtypeEquiv fun p => by
    simp [rectangle, pointTranslation]
    omega
@[simp]
theorem rectangleTranslationEquiv_apply (a b : ℤ) (r s : ℕ)
    (p : {p : Point // p ∈ rectangle 0 0 r s}) :
    (rectangleTranslationEquiv a b r s p : Point) = pointTranslation a b p :=
  rfl
def rectangleTranslationIso (a b : ℤ) (r s : ℕ) :
    inducedGrid (rectangle 0 0 r s) ≃g inducedGrid (rectangle a b r s) where
  __ := rectangleTranslationEquiv a b r s
  map_rel_iff' := by
    intro p q
    simp only [inducedGrid_adj_iff, rectangleTranslationEquiv_apply,
      manhattanDist_pointTranslation]
end Translation
section CoordinateSwap
def pointSwap : Point ≃ Point where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl
@[simp]
theorem pointSwap_apply (p : Point) : pointSwap p = (p.2, p.1) :=
  rfl
@[simp]
theorem manhattanDist_pointSwap (p q : Point) :
    manhattanDist (pointSwap p) (pointSwap q) = manhattanDist p q := by
  simp only [manhattanDist, pointSwap_apply]
  rw [Nat.add_comm]
def rectangleSwapEquiv (r s : ℕ) :
    {p : Point // p ∈ rectangle 0 0 r s} ≃
      {p : Point // p ∈ rectangle 0 0 s r} :=
  pointSwap.subtypeEquiv fun p => by
    simp [rectangle, pointSwap, and_comm, and_left_comm]
@[simp]
theorem rectangleSwapEquiv_apply (r s : ℕ)
    (p : {p : Point // p ∈ rectangle 0 0 r s}) :
    (rectangleSwapEquiv r s p : Point) = pointSwap p :=
  rfl
def rectangleSwapIso (r s : ℕ) :
    inducedGrid (rectangle 0 0 r s) ≃g inducedGrid (rectangle 0 0 s r) where
  __ := rectangleSwapEquiv r s
  map_rel_iff' := by
    intro p q
    simp only [inducedGrid_adj_iff, rectangleSwapEquiv_apply,
      manhattanDist_pointSwap]
end CoordinateSwap
section RectangleConnectivity
def standardRectangleEquivFin (r s : ℕ) :
    {p : Point // p ∈ rectangle 0 0 r s} ≃ Fin r × Fin s where
  toFun p :=
    (⟨p.1.1.toNat, by
        have hp := p.2
        simp [rectangle] at hp
        omega⟩,
      ⟨p.1.2.toNat, by
        have hp := p.2
        simp [rectangle] at hp
        omega⟩)
  invFun p :=
    ⟨((p.1.1 : ℤ), (p.2.1 : ℤ)), by
      simp [rectangle]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change ((p.1.1.toNat : ℕ) : ℤ) = p.1.1
      have hp := p.2
      simp [rectangle] at hp
      omega
    · change ((p.1.2.toNat : ℕ) : ℤ) = p.1.2
      have hp := p.2
      simp [rectangle] at hp
      omega
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp
@[simp]
theorem standardRectangleEquivFin_apply_val (r s : ℕ)
    (p : {p : Point // p ∈ rectangle 0 0 r s}) :
    (standardRectangleEquivFin r s p).1.1 = p.1.1.toNat ∧
      (standardRectangleEquivFin r s p).2.1 = p.1.2.toNat :=
  ⟨rfl, rfl⟩
@[simp]
theorem standardRectangleEquivFin_apply_fst (r s : ℕ)
    (p : {p : Point // p ∈ rectangle 0 0 r s}) :
    (standardRectangleEquivFin r s p).1.1 = p.1.1.toNat :=
  rfl
@[simp]
theorem standardRectangleEquivFin_apply_snd (r s : ℕ)
    (p : {p : Point // p ∈ rectangle 0 0 r s}) :
    (standardRectangleEquivFin r s p).2.1 = p.1.2.toNat :=
  rfl
def standardRectangleGridIso (r s : ℕ) :
    inducedGrid (rectangle 0 0 r s) ≃g pathGraph r □ pathGraph s where
  __ := standardRectangleEquivFin r s
  map_rel_iff' := by
    intro p q
    have hp := p.2
    have hq := q.2
    simp [rectangle] at hp hq
    simp only [boxProd_adj, pathGraph_adj, inducedGrid_adj_iff,
      manhattanDist_eq_one_iff, standardRectangleEquivFin_apply_fst,
      standardRectangleEquivFin_apply_snd, Fin.ext_iff]
    omega
end RectangleConnectivity
end SquareMaximality


