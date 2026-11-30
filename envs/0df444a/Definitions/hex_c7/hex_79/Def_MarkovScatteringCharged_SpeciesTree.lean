-- Prove2me | Definitions.hex_c7.hex_79.Def_MarkovScatteringCharged_SpeciesTree
-- name    : MarkovScatteringCharged_SpeciesTree
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:51:29.434242+00:00
-- url     : https://prove2.me/theorems/c7797f8c-4c98-59cb-aa72-ca415c01d555
-- title:
--   Shared-site coefficient context · SpeciesTree
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpeciesTree.lean

import Definitions.hex_e9.hex_11.Def_MarkovScatteringCharged_WordPlanarTrees
import Mathlib.Data.Complex.Basic

/-! Finite species currents for ordered cubic trees. Leaves carry arbitrary
external vectors. The vertex tensor is ordered in its two inputs, and every
internal edge can mix the species through a full matrix. -/

namespace MarkovScattering.SpeciesTree

open WordPlanarTrees WordGeometry

noncomputable section

variable {m : ℕ} {A : Type*} [Fintype A]

/-- Each vertex sees its three species, the two ordered channels, and the
split label. This permits channel-dependent momentum and tensor data. -/
structure LocalData (m : ℕ) (A : Type*) where
  external : ℕ → A → ℂ
  vertex : Fin m → Finset (Fin m) → Finset (Fin m) → A → A → A → ℂ
  propagator : Finset (Fin m) → A → A → ℂ

/-- A tree's amputated current before adding its incoming propagator. -/
def diagramCurrent (d : LocalData m A) : Tree m → ℕ → A → ℂ
  | .tip, i, a => d.external i a
  | .node j L R, i, a =>
    ∑ b, ∑ c, d.vertex j L.gaps R.gaps a b c *
      (if L = .tip then diagramCurrent d L i b else
        ∑ e, d.propagator L.gaps b e * diagramCurrent d L i e) *
      (if R = .tip then diagramCurrent d R (i+L.tips) c else
        ∑ e, d.propagator R.gaps c e * diagramCurrent d R (i+L.tips) e)

def branchCurrent (d : LocalData m A) (T : Tree m) (i : ℕ) (a : A) : ℂ :=
  if T = .tip then diagramCurrent d T i a else
    ∑ e, d.propagator T.gaps a e * diagramCurrent d T i e

theorem diagramCurrent_node (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) (a : A) :
    diagramCurrent d (.node j L R) i a =
      ∑ b, ∑ c, d.vertex j L.gaps R.gaps a b c *
        branchCurrent d L i b * branchCurrent d R (i+L.tips) c := rfl

theorem branchCurrent_tip (d : LocalData m A) (i : ℕ) (a : A) :
    branchCurrent d .tip i a = d.external i a := by simp [branchCurrent,diagramCurrent]

theorem branchCurrent_node (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) (a : A) :
    branchCurrent d (.node j L R) i a =
      ∑ e, d.propagator (Tree.node j L R).gaps a e * diagramCurrent d (.node j L R) i e := by
  simp [branchCurrent]

def treeSum (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  ∑ T ∈ trees S, diagramCurrent d T i a

def branchSum (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  ∑ T ∈ trees S, branchCurrent d T i a

private theorem sum_trees_node (f : Tree m → ℂ) (S : Finset (Fin m)) (hS : S.Nonempty) :
    (∑ T ∈ trees S, f T) =
      ∑ j ∈ S, ∑ L ∈ trees (left S j), ∑ R ∈ trees (right S j), f (.node j L R) := by
  rw [trees, if_pos hS, Finset.sum_biUnion]
  · simp only [Finset.sum_map, Finset.sum_product]
    exact Finset.sum_attach S (fun a => ∑ L ∈ trees (left S a),
      ∑ R ∈ trees (right S a), f (.node a L R))
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    obtain ⟨⟨L, R⟩, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨⟨L', R'⟩, _, h⟩ := Finset.mem_map.mp hT'
    change Tree.node b.val L' R' = Tree.node a.val L R at h
    exact hab (Subtype.ext (Tree.node.inj h).1.symm)


theorem treeSum_nonempty (d : LocalData m A) (S : Finset (Fin m)) (hS : S.Nonempty)
    (i : ℕ) (a : A) :
    treeSum d S i a =
      ∑ j ∈ S, ∑ b, ∑ c, d.vertex j (left S j) (right S j) a b c *
        branchSum d (left S j) i b * branchSum d (right S j) (i+(left S j).card+1) c := by
  rw [treeSum, sum_trees_node _ _ hS]
  apply Finset.sum_congr rfl
  intro j _
  have hsplit : ∀ L ∈ trees (left S j), ∀ R ∈ trees (right S j),
      diagramCurrent d (.node j L R) i a =
        ∑ b, ∑ c, d.vertex j (left S j) (right S j) a b c *
          branchCurrent d L i b * branchCurrent d R (i+(left S j).card+1) c := by
    intro L hL R hR
    let h₁ := (mem_trees L _).1 hL
    let h₂ := (mem_trees R _).1 hR
    rw [diagramCurrent_node,h₁.gaps,h₂.gaps,L.tips_eq,h₁.junctions,← Nat.add_assoc]
  simp_rw [Finset.sum_congr rfl fun L hL => Finset.sum_congr rfl fun R hR => hsplit L hL R hR]
  unfold branchSum
  simp only [Finset.mul_sum,Finset.sum_mul]
  let F (L R : Tree m) (b c : A) :=
    d.vertex j (left S j) (right S j) a b c * branchCurrent d L i b *
      branchCurrent d R (i+(left S j).card+1) c
  let U := trees (left S j)
  let V := trees (right S j)
  change (∑ L ∈ U, ∑ R ∈ V, ∑ b, ∑ c, F L R b c) =
    ∑ b, ∑ c, ∑ R ∈ V, ∑ L ∈ U, F L R b c
  calc
    _ = ∑ L ∈ U, ∑ b, ∑ R ∈ V, ∑ c, F L R b c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ b, ∑ L ∈ U, ∑ R ∈ V, ∑ c, F L R b c := Finset.sum_comm
    _ = ∑ b, ∑ L ∈ U, ∑ c, ∑ R ∈ V, F L R b c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ b, ∑ c, ∑ L ∈ U, ∑ R ∈ V, F L R b c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

theorem branchSum_nonempty (d : LocalData m A) (S : Finset (Fin m)) (hS : S.Nonempty)
    (i : ℕ) (a : A) :
    branchSum d S i a = ∑ b, d.propagator S a b * treeSum d S i b := by
  simp_rw [branchSum,treeSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  have h := (mem_trees T S).1 hT
  cases T with
  | tip => exact (hS.ne_empty h).elim
  | node j L R => rw [branchCurrent_node,h.gaps]

/-- Perturbiner current defined by strictly smaller ordered intervals. The
non-tip currents include their own propagator and the external vectors do not. -/
def current (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  if S.Nonempty then
    ∑ b, d.propagator S a b * ∑ j ∈ S.attach, ∑ l, ∑ r,
      d.vertex j.val (left S j.val) (right S j.val) b l r *
        current d (left S j.val) i l *
        current d (right S j.val) (i+(left S j.val).card+1) r
  else d.external i a
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (left_ssubset j.property)
  · exact Finset.card_lt_card (right_ssubset j.property)

/-- Amputation omits the propagator above the top vertex. -/
def amputated (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  if S.Nonempty then
    ∑ j ∈ S, ∑ l, ∑ r, d.vertex j (left S j) (right S j) a l r *
      current d (left S j) i l * current d (right S j) (i+(left S j).card+1) r
  else d.external i a

theorem current_eq_branchSum (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) :
    current d S i a = branchSum d S i a := by
  rw [current]
  split_ifs with hS
  · rw [branchSum_nonempty d S hS]
    apply Finset.sum_congr rfl
    intro b _
    rw [treeSum_nonempty d S hS]
    refine congrArg (fun z => d.propagator S a b * z) ?_
    refine Eq.trans ?_ (Finset.sum_attach S _)
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    rw [current_eq_branchSum d (left S j.val) i l,
      current_eq_branchSum d (right S j.val) (i+(left S j.val).card+1) r]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [branchSum,branchCurrent_tip]
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (left_ssubset j.property)
  · exact Finset.card_lt_card (right_ssubset j.property)

theorem amputated_eq_treeSum (d : LocalData m A) (S : Finset (Fin m)) (i : ℕ) (a : A) :
    amputated d S i a = treeSum d S i a := by
  unfold amputated
  split_ifs with hS
  · rw [treeSum_nonempty d S hS]
    simp_rw [current_eq_branchSum]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [treeSum,diagramCurrent]

end

end MarkovScattering.SpeciesTree


