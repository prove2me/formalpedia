-- Prove2me | Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
-- name    : MoserTardos_WitnessTree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:37:20.344236+00:00
-- url     : https://prove2.me/theorems/4d73e0ef-3eb6-4fb6-8561-ef2c8f7c35bc
-- title:
--   Witness Tree
-- statement:
--   Definitions and structural lemmas for Witness Tree, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset Pseudorandom
namespace Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
noncomputable def verts : (d : ℕ) → (j : Fin n) → I.Tr d j → ℕ → Multiset (Fin n × ℕ)
  | 0, _, τ, _ => PEmpty.elim τ
  | d + 1, j, τ, δ => (j, δ) ::ₘ (univ : Finset (I.nbrIncl j)).val.bind fun k =>
      match τ k with
      | none => 0
      | some σ => verts d k σ (δ + 1)
def Good {d : ℕ} {j : Fin n} (τ : I.Tr d j) : Prop :=
  (I.verts d j τ 0).Nodup ∧ ∀ v ∈ I.verts d j τ 0, ∀ w ∈ I.verts d j τ 0, v ≠ w → v.2 = w.2 →
    v.1 ∉ I.nbrIncl w.1
def idx (V : Finset (Fin n × ℕ)) (v : Fin n × ℕ) (i : ι) : ℕ :=
  (V.filter fun w => v.2 < w.2 ∧ i ∈ I.vbl w.1).card
def Check (a₀ : α) {L d : ℕ} {j : Fin n} (τ : I.Tr d j) (T : ι × Fin L → α) : Prop :=
  I.Good τ ∧ Multiset.card (I.verts d j τ 0) ≤ L ∧
    ∀ v ∈ I.verts d j τ 0, I.ev v.1 fun i => extend a₀ T i (I.idx (I.verts d j τ 0).toFinset v i)
end Inst
namespace Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
end Inst
end MoserTardos


