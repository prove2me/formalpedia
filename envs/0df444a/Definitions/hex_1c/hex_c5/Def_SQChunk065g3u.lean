-- Prove2me | Definitions.hex_1c.hex_c5.Def_SQChunk065g3u
-- name    : SQChunk065g3u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:41:55.146532+00:00
-- url     : https://prove2.me/theorems/1cc5f919-5f97-5e62-943b-510802efac7b
-- title:
--   SQChunk065g3u
-- statement:
--   SQChunk065g3u is a chunk in the square-exp development, successor of the published SQChunk065h1 and SQChunk065g2 chunks. It gives the information a station may read (Reads/Controls) and propagation of ordinary information through steps and reachability.

import Definitions.hex_da.hex_82.Def_SQChunk065h1
import Definitions.hex_13.hex_15.Def_SQChunk065g2

set_option autoImplicit false

/-! # Information that a station may read -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ}

def base : (ns : List ℕ) → Stack X t ns → X
  | [], x => x
  | _ :: ns, x => base ns x.1

/-- Agreement on one ordinary key. Natural-number keys are introduced
sequentially and their values are homogeneous states. -/
def Observe (keys : V → X → X → Prop) :
    (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Stack X t ns → Prop
  | [], .inl i, x, y => keys i x y
  | [], .inr _, _, _ => True
  | _ :: ns, j, x, y => Observe keys ns j x.1 y.1 ∧ (j = .inr ns.length → x.2 = y.2)

structure Reads (keys : V → X → X → Prop) (ext : T → X → X → Prop)
    (l : List ℕ) (seen : Finset (V ⊕ ℕ)) (a : Station F r t (Tag V T) (Stack X t l)) : Prop where
  named : a.label.name ≠ none → a.label.role = .collector
  within : a.label.reads ⊆ seen
  respects : ∀ x y, (∀ j ∈ a.label.reads, Observe keys l j x y) →
    (∀ i, a.label.name = some i → ext i (base l x) (base l y)) → a.table x = a.table y

def Controls (s : Stage F r t T V E X) (keys : V → X → X → Prop) (ext : T → X → X → Prop) : Prop :=
  ∀ v, ∀ a ∈ (s.scene.cell v).stations, Reads keys ext s.hidden (s.footprint v) a

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# Propagation of ordinary information

Merging takes the union of the reads. A crossing transfers those reads
and creates one independent key for the mover's former private state.
The near-side residue needs only that new key.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P g H U : ℕ}
  {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}
  {l : List ℕ} {u v : Station F r t (Tag V T) (Stack X t l)} {seen : Finset (V ⊕ ℕ)}

omit [Field F] in
theorem Reads.unnamed (h : Reads keys ext l seen u) (h' : u.label.role ≠ .collector) :
    u.label.name = none := by
  by_contra hn
  exact h' (h.named hn)

omit [Field F] in
theorem Reads.join_name (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) : (u.label.join v.label).name = u.label.name := by
  unfold Tag.join
  split_ifs with hu
  · rfl
  · exact (k.unnamed hv).trans (h.unnamed hu).symm

theorem Reads.merge (h : Reads keys ext l seen u) (k : Reads keys ext l seen v)
    (hv : v.label.role ≠ .collector) (q : ℤ × ℤ) :
    Reads keys ext l seen (mergeAt u v (u.label.join v.label) q) := by
  have join := h.join_name k hv
  have union : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.label.join v.label).name ≠ none → (u.label.join v.label).role = .collector
    rw [join]
    intro hn
    simp [Tag.join, h.named hn]
  · change (u.label.join v.label).reads ⊆ seen
    rw [union]
    exact union_subset h.within k.within
  · intro x y hr he
    change ∀ j ∈ (u.label.join v.label).reads, _ at hr
    rw [union] at hr
    change ∀ i, (u.label.join v.label).name = some i → _ at he
    rw [join] at he
    have h₁ := h.respects x y (fun j hj => hr j (mem_union_left _ hj)) he
    have h₂ := k.respects x y (fun j hj => hr j (mem_union_right _ hj))
      (by simp [k.unnamed hv])
    unfold mergeAt Surface.merge
    simp only [jointWeight, h₁, h₂]

theorem Step.controls (h : Step P g H U s s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  cases h with
  | perm v ls hv => exact all_put hc (fun a ha => hc v a (hv.mem_iff.mpr ha))
  | expire v c u hv ha ready =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) (c := c.insert {u with label := {u.label with role := .collector}}) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨⟨fun _ => rfl, h.1.within, h.1.respects⟩, h.2⟩
  | merge v c a b n hv ha ready j q hq bound =>
    refine all_put (Q := fun z => Reads keys ext s.hidden (s.footprint z)) hc ?_
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h ⊢
    exact ⟨h.1.merge h.2.1 (by simp [ha]) q, h.2.2⟩
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    let f := carry s.footprint s.hidden.length u.label.reads v w
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn' := hu.unnamed (by simp [ha])
    refine all_advance hv hw (Q := fun z => Reads keys ext (u.b :: s.hidden) (f z)) ?_ ?_ ?_
    · intro z b hb
      have h := hc z b hb
      refine ⟨h.named, h.within.trans (carry_mono z), ?_⟩
      intro x y hr he
      exact h.respects x.1 y.1 (fun j hj => (hr j hj).1) he
    · refine ⟨fun h => (h rfl).elim, ?_, ?_⟩
      · change {Sum.inr s.hidden.length} ⊆ f v
        simp [f, carry]
      · intro x y hr _
        have e := (hr (.inr s.hidden.length) (mem_singleton_self _)).2 rfl
        unfold Passage.leaves residue
        simp only [e]
    · refine ⟨fun h => (h hn').elim, ?_, ?_⟩
      · change insert (.inr s.hidden.length) u.label.reads ⊆ f w
        simp [f, carry]
      · intro x y hr he
        have e := (hr (.inr s.hidden.length) (mem_insert_self _ _)).2 rfl
        have e' := hu.respects x.1 y.1 (fun j hj => (hr j (mem_insert_of_mem hj)).1) he
        unfold Passage.arrives transfer
        simp only [e, e']

theorem Step.tracks {src dst : E → V} (h : Step P g H U s s')
    (hs : s.Layout src dst g) (hc : s.Controls keys ext)
    (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  cases h with
  | perm => exact hp
  | expire => exact hp
  | merge => exact hp
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    apply hp.carry hu.within j
    have hl := (hs.incident v j).mp (by simp [ports, hv, Cell.insert, Socket.plug])
    have hr := (hs.incident w j).mp (by simp [ports, hw, Socket.plug])
    grind

theorem Reach.controls (h : s.Reach P g H U s') (hc : s.Controls keys ext) :
    s'.Controls keys ext := by
  induction h with
  | refl => exact hc
  | tail _ step ih => exact step.controls ih

theorem Reach.tracks {src dst : E → V} (h : s.Reach P g H U s') (hs : s.Layout src dst g)
    (hc : s.Controls keys ext) (hp : Tracks src dst s.footprint s.hidden.length) :
    Tracks src dst s'.footprint s'.hidden.length := by
  suffices s'.Layout src dst g ∧ Tracks src dst s'.footprint s'.hidden.length from this.2
  induction h with
  | refl => exact ⟨hs, hp⟩
  | tail h step ih => exact ⟨step.layout ih.1, step.tracks ih.1 (Reach.controls h hc) ih.2⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end


