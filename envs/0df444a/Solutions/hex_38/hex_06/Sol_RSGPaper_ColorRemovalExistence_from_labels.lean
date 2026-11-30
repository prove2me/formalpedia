-- Prove2me | solution 1 for RSGPaper.ColorRemovalExistence.from_labels
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:15:19.985322+00:00
-- url     : https://prove2.me/submissions/533951e2-af7f-4cac-8cd5-4873a142c249

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_5c.hex_7a.Thm_RSGPaper_ColorRemovalCompatible_has_system_iff
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

def common (S : Finset (Pos t)) (x y : Pos t) : ℕ :=
  (Finset.univ.filter (fun z => x + z ∈ S ∧ y + z ∈ S)).card

theorem common_overlap (S : Finset (Pos t)) (x y : Pos t) :
    common S x y = overlap S (x + y) := by
  unfold common overlap
  let shift (z : Pos t) := x + z
  have combined (z : Pos t) : (x + z) + (x + y) = y + z := by
    calc
      _ = (x + x) + (y + z) := by abel
      _ = _ := by rw [add_self, zero_add]
  apply Finset.card_bij (fun z _ => shift z)
  · intro z hz
    obtain ⟨_, u, v⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨u, by simpa only [shift, combined] using v⟩
  · intro z _ z' _ eq
    exact add_left_cancel eq
  · intro z hz
    obtain ⟨u, v⟩ := Finset.mem_filter.mp hz
    refine ⟨shift z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, cancel_twice x z⟩
    · simpa only [shift, cancel_twice] using u
    · have hv : y + (x + z) = z + (x + y) := by abel
      exact hv.symm ▸ v

def Preserves (S : Finset (Pos t)) (g h : Equiv.Perm (Pos t)) : Prop :=
  ∀ x y, g x + h y ∈ S ↔ x + y ∈ S

theorem preserve_symm {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)} (pres : Preserves S g h) :
    Preserves S h g := by
  intro y x
  simpa only [add_comm (h y) (g x), add_comm y x] using pres x y

theorem preserve_common {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)} (pres : Preserves S g h)
    (x y : Pos t) : common S (g x) (g y) = common S x y := by
  unfold common
  symm
  apply Finset.card_bij (fun z _ => h z)
  · intro z hz
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pres x z).mpr a, (pres y z).mpr b⟩
  · intro z _ z' _ eq
    exact h.injective eq
  · intro z hz
    obtain ⟨_, a, b⟩ := Finset.mem_filter.mp hz
    refine ⟨h.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, h.apply_symm_apply z⟩
    · apply (pres x (h.symm z)).mp
      rwa [h.apply_symm_apply]
    · apply (pres y (h.symm z)).mp
      rwa [h.apply_symm_apply]

theorem commutes_basis {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)}
    (pres : Preserves S g h) (iso : IsolatedDirections S) (j : Fin t) (x : Pos t) :
    g (x + basisDir j) = g x + basisDir j := by
  have card := preserve_common pres x (x + basisDir j)
  rw [common_overlap, common_overlap, cancel_twice] at card
  have difference := iso j _ card
  calc
    g (x + basisDir j) = g x + (g x + g (x + basisDir j)) := (cancel_twice _ _).symm
    _ = _ := by rw [difference]

theorem translation_of_commutes {g : Equiv.Perm (Pos t)}
    (step : ∀ (j : Fin t) (x : Pos t), g (x + basisDir j) = g x + basisDir j) :
    ∀ x, g x = x + g 0 := by
  let stable : Submodule (ZMod 2) (Pos t) :=
    { carrier := { a | ∀ x, g (x + a) = g x + a }
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb x
        rw [← add_assoc, hb, ha, add_assoc]
      smul_mem' := by
        intro c a ha
        have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases bit c with rfl | rfl
        · simp
        · simpa only [one_smul] using ha }
  have all (a : Pos t) : a ∈ stable := by
    have total : (∑ j : Fin t, a j • basisDir j) = a := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [basisDir]
      · intro j _ ne
        simp [basisDir, Pi.single_eq_of_ne ne.symm]
      · simp
    rw [← total]
    exact Submodule.sum_mem stable (fun j _ => stable.smul_mem _ (step j))
  intro x
  have hx : ∀ y, g (y + x) = g y + x := all x
  simpa only [zero_add, add_comm (g 0) x] using hx 0

theorem common_translation {S : Finset (Pos t)} {g h : Equiv.Perm (Pos t)}
    (pres : Preserves S g h) (isolated : IsolatedDirections S)
    (period : ∀ a, (∀ x, x + a ∈ S ↔ x ∈ S) → a = 0) :
    ∃ a : Pos t, (∀ x, g x = x + a) ∧ ∀ y, h y = y + a := by
  have left := translation_of_commutes (commutes_basis pres isolated)
  have right := translation_of_commutes (commutes_basis (preserve_symm pres) isolated)
  have eq : g 0 + h 0 = 0 := period _ (fun x => by
    have relation := pres x 0
    rw [left x, add_assoc, add_zero] at relation
    exact relation)
  have same : h 0 = g 0 := by
    rw [← cancel_twice (g 0) (h 0), eq, add_zero]
  exact ⟨g 0, left, fun y => (right y).trans (congrArg (y + ·) same)⟩

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalGraph

open RSGRecognition
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ}

def point (f : Fiber U) (p : Pos t) : Vertex U t := (f.1,f.2,p)

theorem opposite_same {x y : Vertex U t} (h : opposite x = opposite y) : fiber x = fiber y := by
  apply Prod.ext
  · have base : x.1 = y.1 := congrArg (fun f : Fiber U => f.1) h
    exact base
  · have sides : (!x.2.1) = (!y.2.1) := congrArg (fun f : Fiber U => f.2) h
    change x.2.1 = y.2.1
    simpa only [Bool.not_not] using congrArg (!·) sides

theorem graph_point_adj (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) (z : Pos t) :
    (graph B S).Adj x (point f z) ↔
      f = opposite x ∨ (x.2.1 = f.2 ∧ ∃ i, B.color x.1 f.1 = some i ∧ x.2.2 + z ∈ S i) :=
  Iff.rfl

variable [Fintype U]

noncomputable def neighborSlice (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) : Finset (Pos t) := by
  classical
  exact Finset.univ.filter fun z => (graph B S).Adj x (point f z)

theorem neighborSlice_mem (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x : Vertex U t) (f : Fiber U) (z : Pos t) :
    z ∈ neighborSlice B S x f ↔ (graph B S).Adj x (point f z) := by
  classical
  simp [neighborSlice]

theorem external_bound (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (x : Vertex U t) (f : Fiber U) (outside : f ≠ opposite x) :
    (neighborSlice B S x f).card ≤ M := by
  classical
  cases col : B.color x.1 f.1 with
  | none =>
    have empty : neighborSlice B S x f = ∅ := by
      ext z
      simp [neighborSlice_mem, graph_point_adj, outside, col]
    simp [empty]
  | some i =>
    let translate : Pos t ↪ Pos t := ⟨fun z => x.2.2 + z, fun _ _ h => add_left_cancel h⟩
    have sub : (neighborSlice B S x f).map translate ⊆ S i := by
      intro z inside
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp inside
      have law := (graph_point_adj B S x f p).mp ((neighborSlice_mem B S x f p).mp hp)
      rcases law.resolve_left outside with ⟨_,i',eq,labels⟩
      have same : i = i' := Option.some.inj (col.symm.trans eq)
      change x.2.2 + p ∈ S i
      rwa [← same] at labels
    have card := (Finset.card_le_card sub).trans (sizes i)
    rwa [Finset.card_map] at card

noncomputable def common (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x y : Vertex U t) : Finset (Vertex U t) := by
  classical
  exact Finset.univ.filter fun z => (graph B S).Adj x z ∧ (graph B S).Adj y z

noncomputable def commonSlice (B : Palette U c) (S : Fin c → Finset (Pos t))
    (x y : Vertex U t) (f : Fiber U) : Finset (Pos t) :=
  neighborSlice B S x f ∩ neighborSlice B S y f

theorem common_mem (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y z : Vertex U t) :
    z ∈ common B S x y ↔ (graph B S).Adj x z ∧ (graph B S).Adj y z := by
  classical
  simp [common]

theorem commonSlice_mem (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t)
    (f : Fiber U) (p : Pos t) :
    p ∈ commonSlice B S x y f ↔ point f p ∈ common B S x y := by
  classical
  simp only [commonSlice, Finset.mem_inter, neighborSlice_mem, common_mem]

noncomputable def sliceEquiv (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) :
    (↥(common B S x y)) ≃ (Σ f : Fiber U, ↥(commonSlice B S x y f)) where
  toFun v := ⟨fiber v.val, ⟨v.val.2.2, (commonSlice_mem B S x y _ _).mpr v.property⟩⟩
  invFun v := ⟨point v.1 v.2.val, (commonSlice_mem B S x y _ _).mp v.2.property⟩
  left_inv v := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨u,s⟩,⟨p,h⟩⟩
    rfl

theorem common_card (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t) :
    (common B S x y).card = ∑ f : Fiber U, (commonSlice B S x y f).card := by
  classical
  simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_congr (sliceEquiv B S x y)

theorem different_bound (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (x y : Vertex U t) (different : fiber x ≠ fiber y) :
    (common B S x y).card ≤ 2 * Fintype.card U * M := by
  classical
  rw [common_card]
  have per (f : Fiber U) : (commonSlice B S x y f).card ≤ M := by
    by_cases same : f = opposite x
    · have notY : f ≠ opposite y := fun hh => different (opposite_same (same.symm.trans hh))
      exact (Finset.card_le_card Finset.inter_subset_right).trans (external_bound B S M sizes y f notY)
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (external_bound B S M sizes x f same)
  calc
    _ ≤ ∑ _ : Fiber U, M := Finset.sum_le_sum fun f _ => per f
    _ = _ := by simp [Fiber, Fintype.card_prod, Nat.mul_left_comm, Nat.mul_comm]

theorem same_lower (B : Palette U c) (S : Fin c → Finset (Pos t)) (x y : Vertex U t)
    (same : fiber x = fiber y) : Fintype.card (Pos t) ≤ (common B S x y).card := by
  classical
  have base : x.1 = y.1 := congrArg (fun f : Fiber U => f.1) same
  have side : (!x.2.1) = (!y.2.1) := congrArg (fun f : Fiber U => !f.2) same
  have opp : opposite x = opposite y := Prod.ext base side
  have all : ∀ p : Pos t, point (opposite x) p ∈ common B S x y := by
    intro p
    exact (common_mem B S x y _).mpr ⟨Or.inl rfl, Or.inl opp⟩
  have inj : Function.Injective (fun p : Pos t => (⟨point (opposite x) p, all p⟩ : ↥(common B S x y))) :=
    fun a b eq => congrArg (fun v : ↥(common B S x y) => v.val.2.2) eq
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem intrinsic (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (x y : Vertex U t) : fiber x = fiber y ↔ Fintype.card (Pos t) ≤ (common B S x y).card := by
  constructor
  · exact same_lower B S x y
  · intro large
    by_contra different
    exact (not_le_of_gt gap) (large.trans (different_bound B S M sizes x y different))

theorem common_preserved (B : Palette U c) (S : Fin c → Finset (Pos t))
    (g : GraphAut (graph B S)) (x y : Vertex U t) :
    (common B S (g.val x) (g.val y)).card = (common B S x y).card := by
  classical
  let equiv : ↥(common B S (g.val x) (g.val y)) ≃ ↥(common B S x y) :=
    g.val.symm.subtypeEquiv fun z => by
      rw [common_mem, common_mem]
      have left := g.property x (g.val.symm z)
      have right := g.property y (g.val.symm z)
      rw [g.val.apply_symm_apply] at left right
      exact and_congr left right
  simpa only [Fintype.card_coe] using Fintype.card_congr equiv

theorem fiber_preserved (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
    (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (g : GraphAut (graph B S)) (x y : Vertex U t) :
    fiber (g.val x) = fiber (g.val y) ↔ fiber x = fiber y := by
  rw [intrinsic B S M sizes gap, intrinsic B S M sizes gap, common_preserved]

end RSGPaper.ColorRemovalGraph

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalFibers

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def flip (f : Fiber U) : Fiber U := (f.1,!f.2)

def rep (f : Fiber U) : Vertex U t := point f 0

include gap in
theorem label_room (f : Fiber U) : M < Fintype.card (Pos t) := by
  have pos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨f.1⟩
  have first : M ≤ 2 * Fintype.card U * M := by
    simpa only [one_mul] using Nat.mul_le_mul_right M (by omega : 1 ≤ 2 * Fintype.card U)
  exact first.trans_lt gap

def completeBetween (f f' : Fiber U) : Prop :=
  ∀ x y : Pos t, (graph B S).Adj (point f x) (point f' y)

include sizes gap in
theorem complete_iff (f f' : Fiber U) : completeBetween B S f f' ↔ f' = flip f := by
  constructor
  · intro h
    by_contra different
    have outside : f' ≠ opposite (rep (t := t) f) := different
    have bound := external_bound B S M sizes (rep f) f' outside
    have whole : neighborSlice B S (rep f) f' = Finset.univ := by
      classical
      ext p
      simp only [neighborSlice_mem, Finset.mem_univ, iff_true]
      exact h 0 p
    rw [whole, Finset.card_univ] at bound
    exact (not_le_of_gt (label_room (t := t) M gap f)) bound
  · intro same x y
    exact Or.inl same

def fiberMap (g : GraphAut (graph B S)) (f : Fiber U) : Fiber U := fiber (g.val (rep f))

include sizes gap in
theorem map_fiber (g : GraphAut (graph B S)) (x : Vertex U t) :
    fiberMap B S g (fiber x) = fiber (g.val x) := by
  apply (fiber_preserved B S M sizes gap g _ _).mpr
  rfl

include sizes gap in
theorem fiberMap_inv (g : GraphAut (graph B S)) (f : Fiber U) :
    fiberMap B S g⁻¹ (fiberMap B S g f) = f := by
  change fiberMap B S g⁻¹ (fiber (g.val (rep f))) = f
  rw [map_fiber B S M sizes gap]
  change fiber (g.val.symm (g.val (rep f))) = f
  rw [Equiv.symm_apply_apply]
  rfl

include sizes gap in
theorem fiberMap_complete (g : GraphAut (graph B S)) (f f' : Fiber U)
    (all : completeBetween B S f f') :
    completeBetween B S (fiberMap B S g f) (fiberMap B S g f') := by
  intro x y
  let a := point (fiberMap B S g f) x
  let b := point (fiberMap B S g f') y
  have first : fiber (g.val.symm a) = f := by
    change fiber ((g⁻¹ : GraphAut (graph B S)).val a) = f
    rw [← map_fiber B S M sizes gap]
    change fiberMap B S g⁻¹ (fiberMap B S g f) = f
    exact fiberMap_inv B S M sizes gap g f
  have second : fiber (g.val.symm b) = f' := by
    change fiber ((g⁻¹ : GraphAut (graph B S)).val b) = f'
    rw [← map_fiber B S M sizes gap]
    change fiberMap B S g⁻¹ (fiberMap B S g f') = f'
    exact fiberMap_inv B S M sizes gap g f'
  have xshape : g.val.symm a = point f (g.val.symm a).2.2 := by
    rw [← first]
    rfl
  have yshape : g.val.symm b = point f' (g.val.symm b).2.2 := by
    rw [← second]
    rfl
  have rel := g.property (g.val.symm a) (g.val.symm b)
  rw [g.val.apply_symm_apply, g.val.apply_symm_apply] at rel
  apply rel.mpr
  rw [xshape,yshape]
  exact all _ _

include sizes gap in
theorem fiberMap_flip (g : GraphAut (graph B S)) (f : Fiber U) :
    fiberMap B S g (flip f) = flip (fiberMap B S g f) :=
  (complete_iff B S M sizes gap _ _).mp
    (fiberMap_complete B S M sizes gap g _ _ ((complete_iff B S M sizes gap f (flip f)).mpr rfl))

def baseMap (g : GraphAut (graph B S)) (u : U) : U :=
  (fiberMap B S g (u,false)).1

def sideFlag (g : GraphAut (graph B S)) (u : U) : Bool :=
  (fiberMap B S g (u,false)).2

include sizes gap in
theorem fiberMap_decompose (g : GraphAut (graph B S)) (u : U) (side : Bool) :
    fiberMap B S g (u,side) = (baseMap B S g u, side ^^ sideFlag B S g u) := by
  cases side with
  | false => simp [baseMap, sideFlag]
  | true =>
    rw [show (u,true) = flip (u,false) from rfl, fiberMap_flip B S M sizes gap g]
    simp [flip, baseMap, sideFlag]

include sizes gap in
theorem baseMap_inv (g : GraphAut (graph B S)) (u : U) :
    baseMap B S g⁻¹ (baseMap B S g u) = u := by
  have roots := fiberMap_inv B S M sizes gap g (u,false)
  rw [fiberMap_decompose B S M sizes gap g u false,
    fiberMap_decompose B S M sizes gap g⁻¹] at roots
  exact congrArg (fun f : Fiber U => f.1) roots

include sizes gap in
def basePerm (g : GraphAut (graph B S)) : Equiv.Perm U where
  toFun := baseMap B S g
  invFun := baseMap B S g⁻¹
  left_inv := baseMap_inv B S M sizes gap g
  right_inv u := by simpa only [inv_inv] using baseMap_inv B S M sizes gap g⁻¹ u

end RSGPaper.ColorRemovalFibers

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalProjection

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalFibers
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

def labelMap (g : GraphAut (graph B S)) (f : Fiber U) (x : Pos t) : Pos t :=
  (g.val (point f x)).2.2

include sizes gap in
theorem image_point (g : GraphAut (graph B S)) (f : Fiber U) (x : Pos t) :
    g.val (point f x) = point (fiberMap B S g f) (labelMap B S g f x) := by
  have h := map_fiber B S M sizes gap g (point f x)
  change fiberMap B S g f = _ at h
  rw [h]
  rfl

include sizes gap in
theorem labelMap_injective (g : GraphAut (graph B S)) (f : Fiber U) :
    Function.Injective (labelMap B S g f) := by
  intro x y same
  have vertices : g.val (point f x) = g.val (point f y) := by
    rw [image_point B S M sizes gap, image_point B S M sizes gap, same]
  exact congrArg (fun q : Vertex U t => q.2.2) (g.val.injective vertices)

noncomputable def labelPerm (g : GraphAut (graph B S)) (f : Fiber U) : Equiv.Perm (Pos t) :=
  Equiv.ofBijective (labelMap B S g f) ⟨labelMap_injective B S M sizes gap g f,
    Finite.surjective_of_injective (labelMap_injective B S M sizes gap g f)⟩

include sizes gap in
theorem neighbor_card_preserved (g : GraphAut (graph B S)) (x : Vertex U t) (f : Fiber U) :
    (neighborSlice B S x f).card = (neighborSlice B S (g.val x) (fiberMap B S g f)).card := by
  classical
  let maps := labelPerm B S M sizes gap g f
  have preserves (p : Pos t) : p ∈ neighborSlice B S x f ↔
      maps p ∈ neighborSlice B S (g.val x) (fiberMap B S g f) := by
    rw [neighborSlice_mem, neighborSlice_mem]
    change (graph B S).Adj x (point f p) ↔
      (graph B S).Adj (g.val x) (point (fiberMap B S g f) (labelMap B S g f p))
    rw [← image_point B S M sizes gap]
    exact (g.property x (point f p)).symm
  let e := maps.subtypeEquiv preserves
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem neighbor_card_color (u v : U) (side : Bool) (p : Pos t) (color : Fin c)
    (edge : B.color u v = some color) :
    (neighborSlice B S (point (u,side) p) (v,side)).card = (S color).card := by
  classical
  have outside : (v,side) ≠ opposite (point (u,side) p) := by
    intro eq
    have bad : side = (!side) := congrArg (fun f : Fiber U => f.2) eq
    cases side <;> simp at bad
  let translation : Equiv.Perm (Pos t) := Equiv.addLeft p
  have hits (w : Pos t) : w ∈ neighborSlice B S (point (u,side) p) (v,side) ↔ translation w ∈ S color := by
    rw [neighborSlice_mem, graph_point_adj, or_iff_right outside]
    change (side = side ∧ ∃ i, B.color u v = some i ∧ p + w ∈ S i) ↔ p + w ∈ S color
    rw [edge]
    simp
  let e := translation.subtypeEquiv hits
  simpa only [Fintype.card_coe] using Fintype.card_congr e

include sizes gap in
theorem projected_adjacent (zero : ∀ i, 0 ∈ S i) (g : GraphAut (graph B S))
    {u v : U} {i : Fin c} (edge : B.color u v = some i) :
    sideFlag B S g u = sideFlag B S g v ∧
      ∃ j, B.color (baseMap B S g u) (baseMap B S g v) = some j := by
  let a := point (u,false) (0 : Pos t)
  let b := point (v,false) (0 : Pos t)
  have u_ne_v : u ≠ v := by
    rintro rfl
    rw [B.diagonal] at edge
    contradiction
  have adj : (graph B S).Adj a b := Or.inr ⟨rfl,i,edge,by simpa [a,b,point] using zero i⟩
  have mapped := (g.property a b).mpr adj
  rw [image_point B S M sizes gap, image_point B S M sizes gap] at mapped
  rw [fiberMap_decompose B S M sizes gap g u false,
    fiberMap_decompose B S M sizes gap g v false] at mapped
  have different : baseMap B S g u ≠ baseMap B S g v :=
    fun eq => u_ne_v ((basePerm B S M sizes gap g).injective eq)
  rcases mapped with inside | outside
  · have same := congrArg (fun f : Fiber U => f.1) inside
    change baseMap B S g v = baseMap B S g u at same
    exact (different same.symm).elim
  · obtain ⟨same,j,col,_⟩ := outside
    change (false ^^ sideFlag B S g u) = (false ^^ sideFlag B S g v) at same
    exact ⟨by simpa using same, j, col⟩

include sizes gap in
theorem projected_color_forward (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (g : GraphAut (graph B S)) {u v : U} {i : Fin c} (edge : B.color u v = some i) :
    B.color (baseMap B S g u) (baseMap B S g v) = some i := by
  obtain ⟨same,j,col⟩ := projected_adjacent B S M sizes gap zero g edge
  have preserves := neighbor_card_preserved B S M sizes gap g (point (u,false) (0 : Pos t)) (v,false)
  rw [image_point B S M sizes gap, fiberMap_decompose B S M sizes gap,
    fiberMap_decompose B S M sizes gap, same] at preserves
  have before := neighbor_card_color B S u v false (0 : Pos t) i edge
  have after := neighbor_card_color B S (baseMap B S g u) (baseMap B S g v)
    (false ^^ sideFlag B S g v) (labelMap B S g (u,false) 0) j col
  have cards : (S i).card = (S j).card := before.symm.trans (preserves.trans after)
  rwa [distinct cards]

include sizes gap in
theorem projected_color (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (g : GraphAut (graph B S)) (u v : U) :
    B.color (baseMap B S g u) (baseMap B S g v) = B.color u v := by
  cases old : B.color u v with
  | some i =>
    exact projected_color_forward B S M sizes gap zero distinct g old
  | none =>
    cases new : B.color (baseMap B S g u) (baseMap B S g v) with
    | none => rfl
    | some i =>
      have source := projected_color_forward B S M sizes gap zero distinct g⁻¹ new
      rw [baseMap_inv B S M sizes gap, baseMap_inv B S M sizes gap, old] at source
      cases source

end RSGPaper.ColorRemovalProjection

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAutomorphisms

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalFibers
open ColorRemovalProjection
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} [Fintype U]
variable (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))

theorem values_along_edges {V : Type} (G : SimpleGraph V) (connected : G.Connected)
    {A : Type} (f : V → A) (preserves : ∀ u v, G.Adj u v → f u = f v) :
    ∀ u v : V, f u = f v := by
  have walk {u v : V} (p : G.Walk u v) : f u = f v := by
    induction p with
    | nil => rfl
    | cons edge tail ih => exact (preserves _ _ edge).trans ih
  intro u v
  obtain ⟨w⟩ := connected.preconnected u v
  exact walk w

theorem adj_same_side {u v : U} {color : Fin c} (edge : B.color u v = some color)
    (side : Bool) (x y : Pos t) :
    (graph B S).Adj (point (u,side) x) (point (v,side) y) ↔ x + y ∈ S color := by
  have no : (v,side) ≠ opposite (point (u,side) x) := by
    intro eq
    have bad : side = (!side) := congrArg (fun f : Fiber U => f.2) eq
    cases side <;> simp at bad
  rw [graph_point_adj, or_iff_right no]
  change (side = side ∧ ∃ i, B.color u v = some i ∧ x + y ∈ S i) ↔ _
  simp [edge]

include sizes gap in
theorem side_uniform (zero : ∀ i, 0 ∈ S i) (connected : (baseGraph B).Connected)
    (g : GraphAut (graph B S)) : ∀ u v, sideFlag B S g u = sideFlag B S g v := by
  apply values_along_edges (baseGraph B) connected
  rintro u v ⟨i,edge⟩
  exact (projected_adjacent B S M sizes gap zero g edge).1

include sizes gap in
theorem labels_translate_along (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (g : GraphAut (graph B S)) {u v : U} {i : Fin c} (edge : B.color u v = some i)
    (side : Bool) : ∃ a : Pos t,
      (∀ x, labelMap B S g (u,side) x = x+a) ∧
      ∀ y, labelMap B S g (v,side) y = y+a := by
  have flags := (projected_adjacent B S M sizes gap zero g edge).1
  have color := projected_color_forward B S M sizes gap zero distinct g edge
  have relation : Preserves (S i) (labelPerm B S M sizes gap g (u,side)) (labelPerm B S M sizes gap g (v,side)) := by
    intro x y
    have h := g.property (point (u,side) x) (point (v,side) y)
    rw [image_point B S M sizes gap g (u,side) x, image_point B S M sizes gap g (v,side) y,
      fiberMap_decompose B S M sizes gap g u side, fiberMap_decompose B S M sizes gap g v side, flags] at h
    rw [adj_same_side B S color, adj_same_side B S edge] at h
    exact h
  exact common_translation relation (isolated i) (period i)

include sizes gap in
theorem labels_uniform (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (g : GraphAut (graph B S)) (root : U) (side : Bool) :
    ∀ u x, labelMap B S g (u,side) x = x + labelMap B S g (root,side) 0 := by
  have along {u v : U} (adjacent : (baseGraph B).Adj u v) :=
    Exists.elim adjacent (fun i edge => labels_translate_along B S M sizes gap zero distinct isolated period g edge side)
  have all : ∀ u v, labelMap B S g (u,side) 0 = labelMap B S g (v,side) 0 := by
    apply values_along_edges (baseGraph B) connected
    intro u v edge
    obtain ⟨a,first,second⟩ := along edge
    rw [first 0, second 0]
  intro u x
  obtain ⟨v,edge⟩ := neighbors u
  obtain ⟨a,ux,vx⟩ := along edge
  have zero_atU : labelMap B S g (u,side) 0 = a := by rw [ux 0,zero_add]
  rw [← all u root, zero_atU]
  exact ux x

include sizes gap in
theorem restrict (zero : ∀ i, 0 ∈ S i)
    (distinct : Function.Injective (fun i : Fin c => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i))
    (period : ∀ i a, (∀ x, x + a ∈ S i ↔ x ∈ S i) → a = 0)
    (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (g : GraphAut (graph B S)) (root : U) :
    ∃ (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t),
      (∀ u v, B.color (π u) (π v) = B.color u v) ∧
      ∀ (u : U) (side : Bool) (x : Pos t), g.val (u,side,x) = (π u,side ^^ flipSide,x+shift side) := by
  refine ⟨basePerm B S M sizes gap g, sideFlag B S g root,
    fun side => labelMap B S g (root,side) 0, projected_color B S M sizes gap zero distinct g, ?_⟩
  intro u side x
  change g.val (point (u,side) x) = _
  rw [image_point B S M sizes gap, fiberMap_decompose B S M sizes gap g u side,
    side_uniform B S M sizes gap zero connected g u root,
    labels_uniform B S M sizes gap zero distinct isolated period connected neighbors g root side]
  rfl

end RSGPaper.ColorRemovalAutomorphisms

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalAction

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

private theorem xor_side_eq (a b t : Bool) : ((a ^^ t) = (b ^^ t)) ↔ a = b := by
  cases a <;> cases b <;> cases t <;> decide

private theorem xor_opp_eq (a b t : Bool) : ((b ^^ t) = (!(a ^^ t))) ↔ b = (!a) := by
  cases a <;> cases b <;> cases t <;> decide

theorem action_automorphism (B : Palette U c) (S : Fin c → Finset (Pos t))
    (π : Equiv.Perm U) (flipSide : Bool) (shift : Bool → Pos t) (hπ : π ∈ colored B) :
    action π flipSide shift ∈ GraphAut (graph B S) := by
  rintro ⟨u,a,x⟩ ⟨v,b,y⟩
  change ((π v, b ^^ flipSide) = (π u, !(a ^^ flipSide)) ∨
    ((a ^^ flipSide) = (b ^^ flipSide) ∧
      ∃ i, B.color (π u) (π v) = some i ∧ (x+shift a) + (y+shift b) ∈ S i)) ↔
    ((v,b) = (u,!a) ∨ (a = b ∧ ∃ i, B.color u v = some i ∧ x+y ∈ S i))
  apply or_congr
  · rw [Prod.mk.injEq, Prod.mk.injEq, π.injective.eq_iff, xor_opp_eq]
  · rw [xor_side_eq, hπ u v]
    by_cases same : a = b
    · subst b
      have unchanged : (x+shift a) + (y+shift a) = x+y := by
        calc
          _ = x+y+(shift a+shift a) := by abel
          _ = _ := by rw [add_self,add_zero]
      rw [unchanged]
    · simp [same]

end RSGPaper.ColorRemovalAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.ColorRemovalGroup

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalRigidity
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

namespace SideAction

variable {t : ℕ}

end SideAction

def productAction (B : Palette U c) (S : Fin c → Finset (Pos t)) :
    colored B × SideAction t →* GraphAut (graph B S) where
  toFun q := ⟨q.2.on q.1.val, action_automorphism B S _ _ _ q.1.property⟩
  map_one' := Subtype.ext SideAction.one_on
  map_mul' a b := Subtype.ext (SideAction.mul_on a.2 b.2 a.1.val b.1.val)

theorem product_injective [Nonempty U] (B : Palette U c) (S : Fin c → Finset (Pos t)) :
    Function.Injective (productAction B S) := by
  rintro ⟨π,⟨a,f⟩⟩ ⟨σ,⟨b,g⟩⟩ eq
  have perm : action π.val a f = action σ.val b g := congrArg Subtype.val eq
  obtain ⟨proj,rfl,rfl⟩ := action_parameters perm
  exact Prod.ext (Subtype.ext proj) rfl

section Full

open ColorRemovalRigidity

variable [Fintype U] (B : Palette U c) (S : Fin c → Finset (Pos t)) (M : ℕ)
variable (sizes : ∀ i, (S i).card ≤ M) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
variable (zero : ∀ i, 0 ∈ S i) (distinct : Function.Injective (fun i : Fin c => (S i).card))
variable (isolated : ∀ i, IsolatedDirections (S i))
variable (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
variable (connected : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)

include sizes gap zero distinct isolated period connected neighbors in
theorem product_surjective : Function.Surjective (productAction B S) := by
  intro g
  obtain ⟨root⟩ := connected.nonempty
  obtain ⟨π,b,f,hπ,agrees⟩ := restrict B S M sizes gap zero distinct isolated period connected neighbors g root
  refine ⟨(⟨π,hπ⟩,⟨b,f⟩),?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨u,s,x⟩
  exact (agrees u s x).symm

noncomputable def productEquiv : colored B × SideAction t ≃* GraphAut (graph B S) := by
  letI : Nonempty U := connected.nonempty
  exact MulEquiv.ofBijective (productAction B S) ⟨product_injective B S,
    product_surjective B S M sizes gap zero distinct isolated period connected neighbors⟩

end Full

end RSGPaper.ColorRemovalGroup

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalProperties

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))

theorem internal (u : U) (s : Bool) (x y : Pos t) :
    (graph B S).Adj (u,s,x) (u,!s,y) := Or.inl rfl

private theorem reachable_same (u : U) (s r : Bool) (x y : Pos t) :
    (graph B S).Reachable (u,s,x) (u,r,y) := by
  cases s <;> cases r
  · exact (internal B S u false x 0).reachable.trans (internal B S u true 0 y).reachable
  · exact (internal B S u false x y).reachable
  · exact (internal B S u true x y).reachable
  · exact (internal B S u true x 0).reachable.trans (internal B S u false 0 y).reachable

theorem connected (zero : ∀ i, 0 ∈ S i) (base : (baseGraph B).Connected) :
    (graph B S).Connected := by
  let lift (u : U) : Vertex U t := (u,false,0)
  have lifts {u v : U} (edge : (baseGraph B).Adj u v) : (graph B S).Adj (lift u) (lift v) := by
    obtain ⟨i,col⟩ := edge
    exact Or.inr ⟨rfl,i,col,by change (0 : Pos t) + 0 ∈ S i; simpa only [zero_add] using zero i⟩
  have reachable (u v : U) : (graph B S).Reachable (lift u) (lift v) := by
    have path := base.preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (lifts edge).reachable
  obtain ⟨root⟩ := base.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨lift root,?_⟩
  rintro ⟨v,r,y⟩
  exact (reachable root v).trans (reachable_same B S v false r 0 y)

def shade (f : U → Bool) (x : Vertex U t) : Bool := f x.1 ^^ x.2.1

theorem shade_ne (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v)
    {x y : Vertex U t} (adjacent : (graph B S).Adj x y) : shade f x ≠ shade f y := by
  rcases x with ⟨u,s,p⟩
  rcases y with ⟨v,r,q⟩
  rcases adjacent with pair | ⟨same,i,color,_⟩
  · change (v,r) = (u,!s) at pair
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    cases s <;> cases h : f v <;> simp [shade,h]
  · change s = r at same
    subst r
    have colors := proper u v ⟨i,color⟩
    change (f u ^^ s) ≠ (f v ^^ s)
    cases s <;> simpa using colors

theorem bipartite (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v) :
    (graph B S).IsBipartite := by
  let color : Bool ≃ Fin 2 := finTwoEquiv.symm
  refine ⟨SimpleGraph.Coloring.mk (fun x => color (shade f x)) ?_⟩
  intro x y h
  exact color.injective.ne (shade_ne B S f proper h)

section Finite

variable [Fintype U]

theorem same_neighbors (M : ℕ) (sizes : ∀ i, (S i).card ≤ M)
    (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (period : ∀ i a, (∀ p, p+a ∈ S i ↔ p ∈ S i) → a = 0)
    (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v)
    (x y : Vertex U t) (same : ∀ z, (graph B S).Adj x z ↔ (graph B S).Adj y z) :
    x = y := by
  have common_eq : common B S x y = common B S x x := by
    ext z
    simp only [common_mem, ← same z]
  have sameFiber : fiber x = fiber y := (intrinsic B S M sizes gap x y).mpr
    (common_eq.symm ▸ same_lower B S x x rfl)
  rcases x with ⟨u,s,p⟩
  rcases y with ⟨v,r,q⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj sameFiber
  obtain ⟨w,i,edge⟩ := neighbors u
  have translation := period i (p+q) (fun a => by
    have atPoint := same (point (w,s) (p+a))
    change (graph B S).Adj (point (u,s) p) (point (w,s) (p+a)) ↔
      (graph B S).Adj (point (u,s) q) (point (w,s) (p+a)) at atPoint
    rw [adj_same_side B S edge, adj_same_side B S edge] at atPoint
    have first : p+(p+a) = a := by rw [← add_assoc, add_self, zero_add]
    have second : q+(p+a) = a+(p+q) := by abel
    rw [first,second] at atPoint
    exact atPoint.symm)
  have eq : p = q := by
    calc
      p = (p+q)+q := by rw [add_assoc, add_self, add_zero]
      _ = q := by rw [translation,zero_add]
  rw [eq]

theorem no_module (zero : ∀ i, 0 ∈ S i) (base : (baseGraph B).Connected)
    (f : U → Bool) (proper : ∀ u v, (baseGraph B).Adj u v → f u ≠ f v)
    (M : ℕ) (sizes : ∀ i, (S i).card ≤ M)
    (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (period : ∀ i a, (∀ p, p+a ∈ S i ↔ p ∈ S i) → a = 0)
    (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v) :
    NoNontrivialModule (graph B S) := by
  intro C module
  by_cases occupied : C.Nonempty
  · obtain ⟨u,uC⟩ := occupied
    by_cases mixed : ∃ v ∈ C, shade f v ≠ shade f u
    · obtain ⟨v,vC,other⟩ := mixed
      have stays {x y : Vertex U t} (edge : (graph B S).Adj x y) (inside : x ∈ C) : y ∈ C := by
        by_contra outside
        rcases module y outside with all | none
        · have xside := shade_ne B S f proper (all u uC)
          have yside := shade_ne B S f proper (all v vC)
          exact other (by cases hu : shade f u <;> cases hv : shade f v <;>
            cases hy : shade f y <;> simp_all)
        · exact none x inside ((graph B S).adj_symm edge)
      right
      apply Set.eq_univ_of_forall
      intro z
      have path := (connected B S zero base).preconnected u z
      rw [SimpleGraph.reachable_eq_reflTransGen] at path
      induction path with
      | refl => exact uC
      | tail _ edge ih => exact stays edge ih
    · left
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x xC y yC
      apply same_neighbors B S M sizes gap period neighbors
      intro z
      by_cases inside : z ∈ C
      · have sides (w : Vertex U t) (wC : w ∈ C) : shade f w = shade f u := by
          by_contra ne
          exact mixed ⟨w,wC,ne⟩
        have noX : ¬ (graph B S).Adj x z := fun edge =>
          shade_ne B S f proper edge ((sides x xC).trans (sides z inside).symm)
        have noY : ¬ (graph B S).Adj y z := fun edge =>
          shade_ne B S f proper edge ((sides y yC).trans (sides z inside).symm)
        simp [noX,noY]
      · rcases module z inside with all | none
        · simp [(graph B S).adj_symm (all x xC), (graph B S).adj_symm (all y yC)]
        · have noX : ¬ (graph B S).Adj x z := fun edge => none x xC ((graph B S).adj_symm edge)
          have noY : ¬ (graph B S).Adj y z := fun edge => none y yC ((graph B S).adj_symm edge)
          simp [noX,noY]
  · left
    simp [Set.not_nonempty_iff_eq_empty.mp occupied]

end Finite

end RSGPaper.ColorRemovalProperties

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {V : Type}

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem add_pair (x y : Pos t) : x+(x+y) = y := by rw [← add_assoc,add_self,zero_add]

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false

noncomputable section

namespace RSGPaper.ColorRemovalCompatible

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalRigidity
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {U : Type} {c t : ℕ}

theorem transitive (B : Palette U c) (S : Fin c → Finset (Pos t))
    (coloredTransitive : ∀ u v, ∃ π : colored B, π.val u = v) : IsVertexTransitive (graph B S) := by
  rintro ⟨u,s,x⟩ ⟨v,r,y⟩
  obtain ⟨π,maps⟩ := coloredTransitive u v
  let a : SideAction t := ⟨s ^^ r,fun _ => x+y⟩
  refine ⟨productAction B S (π,a),?_⟩
  change (π.val u,s ^^ (s ^^ r),x+(x+y)) = (v,r,y)
  rw [maps,add_pair]
  cases s <;> cases r <;> rfl

end RSGPaper.ColorRemovalCompatible

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.ColorRemovalSchedule

open RSGRecognition
open ColorRemovalRigidity

variable {t : ℕ}

theorem basis_nonzero (i : Fin t) : basisDir i ≠ 0 := by
  intro h
  have eq := congrFun h i
  have impossible : (1 : ZMod 2) = 0 := by simpa [basisDir] using eq
  exact one_ne_zero impossible

end RSGPaper.ColorRemovalSchedule

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.ColorRemovalExistence

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalProperties
open ColorRemovalSchedule
open ColorRemovalCompatible
open ColorRemovalRigidity

variable {U : Type} [Fintype U] {c : ℕ}

theorem from_labels_proved (B : Palette U c) {t : ℕ} (S : Fin c → Finset (Pos t)) (M : ℕ)
    (dimension : 0 < t) (gap : 2 * Fintype.card U * M < Fintype.card (Pos t))
    (zero : ∀ i, 0 ∈ S i) (sizes : ∀ i, (S i).card ≤ M) (distinct : Function.Injective (fun i => (S i).card))
    (isolated : ∀ i, IsolatedDirections (S i)) (period : ∀ i a, (∀ x, x+a ∈ S i ↔ x ∈ S i) → a = 0)
    (connectedBase : (baseGraph B).Connected) (neighbors : ∀ u, ∃ v, (baseGraph B).Adj u v) :
    (graph B S).Connected ∧
      ((baseGraph B).IsBipartite → (graph B S).IsBipartite ∧ NoNontrivialModule (graph B S)) ∧
      (∃ e : colored B × SideAction t ≃* GraphAut (graph B S), ∀ p, (e p).val = p.2.on p.1.val) ∧
      ((∀ u v, ∃ π : colored B, π.val u = v) → IsVertexTransitive (graph B S)) ∧
      ∀ k : IndexKind, HasSystem (graph B S) k ↔
        ∃ σ : IdxType (baseGraph B) k → GraphAut (baseGraph B),
          IsSystem (baseGraph B) k σ ∧ ∀ a, (σ a).val ∈ colored B := by
  let w : Fin t := ⟨0,dimension⟩
  have flag : basisDir w ≠ 0 := basis_nonzero w
  refine ⟨ColorRemovalProperties.connected B S zero connectedBase,?_,?_,ColorRemovalCompatible.transitive B S,?_⟩
  · rintro ⟨χ⟩
    let f (u : U) : Bool := finTwoEquiv (χ u)
    have proper (u v : U) (edge : (baseGraph B).Adj u v) : f u ≠ f v :=
      finTwoEquiv.injective.ne (χ.valid edge)
    exact ⟨bipartite B S f proper,no_module B S zero connectedBase f proper _ sizes gap period neighbors⟩
  · exact ⟨productEquiv B S _ sizes gap zero distinct isolated period connectedBase neighbors,fun _ => rfl⟩
  · exact has_system_iff B S _ sizes gap zero distinct isolated period connectedBase neighbors (basisDir w) flag

end RSGPaper.ColorRemovalExistence

end

theorem solution :
∀ {U : Type} [inst : Fintype U] {c : ℕ} (B : RSGPaper.ColorRemovalGraph.Palette U c) {t : ℕ}
  (S : Fin c → Finset (RSGPaper.Pos t)) (M : ℕ),
  0 < t →
    2 * Fintype.card U * M < Fintype.card (RSGPaper.Pos t) →
      (∀ (i : Fin c), 0 ∈ S i) →
        (∀ (i : Fin c), (S i).card ≤ M) →
          (Function.Injective fun (i : Fin c) => (S i).card) →
            (∀ (i : Fin c), RSGPaper.ColorRemovalRigidity.IsolatedDirections (S i)) →
              (∀ (i : Fin c) (a : RSGPaper.Pos t), (∀ (x : RSGPaper.Pos t), x + a ∈ S i ↔ x ∈ S i) → a = 0) →
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
                  (∀ (u : U), ∃ (v : U), (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
                    (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                      ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                          (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                            RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                        (∃ (e :
                            ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction t ≃*
                              ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S))),
                            ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction t),
                              (e p).val = p.2.on p.1.val) ∧
                          ((∀ (u v : U), ∃ (π : ↥(RSGPaper.ColorRemovalAction.colored B)), π.val u = v) →
                              RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                            ∀ (k : RSGPaper.IndexKind),
                              RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                                ∃ (σ :
                                  RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k →
                                    ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph B))),
                                  RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                                    ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                      ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by
  exact RSGPaper.ColorRemovalExistence.from_labels_proved
#print axioms solution
