-- Prove2me | Definitions.hex_13.hex_15.Def_SQChunk065g2
-- name    : SQChunk065g2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:34:46.492969+00:00
-- url     : https://prove2.me/theorems/131590c4-2c29-5958-a3cb-874e72e8705e
-- title:
--   SQChunk065g2
-- statement:
--   SQChunk065g2 is a chunk in the square-exponent development, the second piece of the 065g-lineage split of the burned 065f4 chunk, branching off the published Def_SQChunk065f3 and following the published SQChunk065h1 (g1-repair) development. It defines numbering by a local key and transporting stationwise properties through a scene update.

import Definitions.hex_04.hex_07.Def_SQChunk065f3

set_option autoImplicit false

/-! # Numbering a finite set by a local key -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid

open Finset
open scoped Classical
variable {A B : Type}

/-- Use increasing key order where the keys distinguish the elements.
Unordered inputs still allow the same contraction proofs. -/
def number (f : A → ℕ) (s : Finset A) : Fin s.card ≃ ↥s :=
  if h : Function.Injective (fun v : s => f v.val) then
    letI := LinearOrder.lift' (fun v : s => f v.val) h
    (Fintype.orderIsoFinOfCardEq s (by simp)).toEquiv
  else Fintype.equivOfCardEq (by simp)

theorem number_lt {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) (i j : Fin s.card) :
    f (number f s i).val < f (number f s j).val ↔ i < j := by
  have h : Function.Injective (fun v : s => f v.val) :=
    fun i j e => Subtype.ext (hf i.property j.property e)
  unfold number
  rw [dif_pos h]
  let _ := LinearOrder.lift' (fun v : s => f v.val) h
  exact (Fintype.orderIsoFinOfCardEq s (by simp)).lt_iff_lt

/-- Absolute element names disappear after numbering. The ordered
list of keys depends only on the unordered set of keys. -/
theorem number_keys {f : A → ℕ} {s : Finset A} (hf : Set.InjOn f s) :
    List.ofFn (fun i => f (number f s i).val) = (s.image f).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · rw [List.pairwise_ofFn]
    intro i j h
    exact ((number_lt hf i j).mpr h).le
  · exact pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup ?_ (sort_nodup _ _)).mpr
    · intro k
      simp only [List.mem_ofFn, mem_sort, mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (number f s i).property, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨(number f s).symm ⟨x, hx⟩, by simp⟩
    exact List.nodup_ofFn.mpr fun i j h => (number f s).injective
      (Subtype.ext (hf (number f s i).property (number f s j).property h))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

section
/-! # Transporting stationwise properties through a scene update -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Function
open scoped Classical
variable {F T V E X : Type} [Field F] {r t P : ℕ} {s : Stage F r t T V E X}

omit [Field F] in
theorem all_put {v : V} {c : s.Ct} {Q : V → s.St → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z x)
    (new : ∀ x ∈ c.stations, Q v x) :
    ∀ z, ∀ x ∈ ((s.put v c).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update s.scene.cell v c z).stations, Q z x
  by_cases h : z = v
  · subst z; rw [update_self]; exact new
  · rw [update_of_ne h]; exact old z

theorem all_advance {u : s.St} {a : Passage P u} {v w : V} {j : E} {L R : s.Sock}
    {S : Lower F r} {i : a.Branch}
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    {Q : V → Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b) → Prop}
    (old : ∀ z, ∀ x ∈ (s.scene.cell z).stations, Q z (x.pull Prod.fst id))
    (leave : Q v (a.leaves (Tag.leave s.hidden.length) i))
    (take : Q w (a.arrives (u.label.take s.hidden.length) S i)) :
    ∀ z, ∀ x ∈ ((s.advance a v w j L R S i).scene.cell z).stations, Q z x := by
  intro z
  change ∀ x ∈ (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
    (a.left L j (Tag.leave s.hidden.length) i)) w
    (a.right R j (u.label.take s.hidden.length) S i) z).stations, Q z x
  by_cases h : z = w
  · subst z
    rw [update_self]
    simp only [Passage.right, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨take, fun x hx => old w x (by rwa [hw])⟩
  rw [update_of_ne h]
  by_cases h' : z = v
  · subst z
    rw [update_self]
    simp only [Passage.left, Cell.insert, Cell.pull, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨leave, fun x hx => old v x (by rw [hv]; exact List.mem_cons_of_mem _ hx)⟩
  simp only [update_of_ne h', Cell.pull, List.forall_mem_map]
  exact old z

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end


