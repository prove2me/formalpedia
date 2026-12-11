-- Prove2me | Definitions.hex_e0.hex_52.Def_SQChunk065g5u
-- name    : SQChunk065g5u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:44:44.020713+00:00
-- url     : https://prove2.me/theorems/e052427e-e4f1-50d7-aa08-29c50c3ca2a1
-- title:
--   SQChunk065g5u
-- statement:
--   SQChunk065g5u is a chunk in the square-exponent development, successor of the published SQChunk065g3u chunk. It states that station names stay in their original cells: only collectors carry names, and moving a station cannot displace a name or duplicate one.

import Definitions.hex_1c.hex_c5.Def_SQChunk065g3u

set_option autoImplicit false

/-!
# Station names stay in their original cells

Only collectors carry names. Moving a station can therefore neither
displace a name nor duplicate one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Function
open scoped Classical

variable {F T V E X Y : Type} {r t P g H U : ℕ}

private def labels (c : Cell F r t (Tag V T) E X) :=
  c.stations.filterMap (fun a => a.label.name)

private theorem labels_insert (c : Cell F r t (Tag V T) E X) (a : Station F r t (Tag V T) X) :
    labels (c.insert a) = a.label.name.toList ++ labels c := by
  unfold labels Cell.insert
  simp only [List.filterMap_cons]
  cases a.label.name <;> rfl

private theorem labels_pull (c : Cell F r t (Tag V T) E X) (π : Y → X) :
    labels (c.pull π id) = labels c := by
  simp only [labels, Cell.pull, List.filterMap_map]
  rfl

def names (s : Stage F r t T V E X) (v : V) := labels (s.scene.cell v)

theorem mem_names (s : Stage F r t T V E X) (v : V) (i : T) :
    i ∈ s.names v ↔ ∃ a ∈ (s.scene.cell v).stations, a.label.name = some i :=
  List.mem_filterMap

variable {s s' : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

private theorem names_put {v : V} {c : s.Ct} (z : V)
    (h : (labels c).Perm (s.names v)) : ((s.put v c).names z).Perm (s.names z) := by
  change (labels (update s.scene.cell v c z)).Perm _
  by_cases e : z = v
  · subst z; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _

variable [Field F]

theorem Step.names (h : s.Step P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  cases h with
  | perm v ls hl =>
    apply names_put
    exact hl.symm.filterMap _
  | expire v c u hv ha ready =>
    change ((s.put v _).names z).Perm _
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert]
  | merge v c a b n hv ha ready j q hq bound =>
    have h := hc v
    rw [hv] at h
    simp only [Cell.insert, List.forall_mem_cons] at h
    have hn := h.2.1.unnamed (by simp [ha])
    have hj := h.1.join_name h.2.1 (by simp [ha])
    apply names_put
    rw [Stage.names, hv, labels_insert, labels_insert, labels_insert]
    change ((a.label.join b.label).name.toList ++ _).Perm _
    rw [hj, hn]
    rfl
  | cross v w j L R u a S i n hv hw ne he hh ha hn ready =>
    have hu := hc v u (by simp [hv, Cell.insert])
    have hn := hu.unnamed (by simp [ha])
    change (labels (update (update (fun z => (s.scene.cell z).pull Prod.fst id) v
      (a.left L j (Tag.leave s.hidden.length) i)) w
      (a.right R j (u.label.take s.hidden.length) S i) z)).Perm (labels (s.scene.cell z))
    by_cases h : z = w
    · subst z
      rw [update_self, hw, Passage.right, labels_insert, labels_pull]
      change (u.label.name.toList ++ _).Perm _
      rw [hn]
      rfl
    rw [update_of_ne h]
    by_cases h' : z = v
    · subst z
      rw [update_self, hv, Passage.left, labels_insert, labels_insert, labels_pull, hn]
      rfl
    · rw [update_of_ne h', labels_pull]

theorem Reach.names (h : s.Reach P g H U s') (hc : s.Controls keys ext) (z : V) :
    (s'.names z).Perm (s.names z) := by
  induction h with
  | refl => exact .refl _
  | tail h step ih => exact (step.names (Reach.controls h hc) z).trans ih

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end


