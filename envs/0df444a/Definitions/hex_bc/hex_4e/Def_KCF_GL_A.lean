-- Prove2me | Definitions.hex_bc.hex_4e.Def_KCF_GL_A
-- name    : KCF_GL_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:50:53.042389+00:00
-- url     : https://prove2.me/theorems/bc4e9493-c313-4bf0-ae6e-ec0e1355b33e
-- title:
--   From graphs to list instances: the encoding
-- statement:
--   For a graph $G$ on $n$ vertices and $k\in\mathbb N$, the list instance $(G,L)$ with $L(v)=\{0,\dots,k-1\}$ for all $v$ is list-colorable if and only if $G$ is $k$-colorable, and all its lists have size $k$. This file describes the encoding of $(G,L)$ in terms of the encoding of $G$: it is the graph encoding followed by $n$ copies of the list $k,0,1,\dots,k-1$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_30.hex_55.Def_KCF_Sim_G
import Definitions.hex_6b.hex_32.Def_KCF_Enc

open Classical

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def listify (k : ℕ) (g : GraphInstance) : ListInstance := ⟨g.n, g.G, fun _ => Finset.range k⟩

theorem listify_colorable (k : ℕ) (g : GraphInstance) :
    ListColorable (listify k g) ↔ g.KColorable k := by
  constructor
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨fun v => ⟨c v, by simpa [listify] using hc1 v⟩, fun u v huv e => hc2 u v huv ?_⟩
    simpa using congrArg Fin.val e
  · rintro ⟨c, hc⟩
    refine ⟨fun v => (c v).val, fun v => by simp [listify], fun u v huv e => hc u v huv (Fin.ext e)⟩

theorem listify_max (k : ℕ) (g : GraphInstance) : MaxListLE k (listify k g) := fun v => by
  simp [listify]

def gL (g : GraphInstance) : ℕ := 1 + g.n * g.n

def gB (g : GraphInstance) : ℕ := inBase (gL g) + gL g + 16

theorem length_encGraph (g : GraphInstance) : (encGraph g).length = gL g := by
  simp [encGraph, length_adjBits, gL]; ring

theorem encGraph_zero (g : GraphInstance) : (encGraph g).getD 0 0 = g.n := by
  simp [encGraph]

theorem encList_listify (k : ℕ) (g : GraphInstance) :
    encList (listify k g) = encGraph g ++
      (List.finRange g.n).flatMap fun v => encFinset ((listify k g).L v) := rfl

theorem gy_prefix (k : ℕ) (g : GraphInstance) (i : ℕ) (hi : i < gL g) :
    (encList (listify k g)).getD i 0 = (encGraph g).getD i 0 := by
  rw [encList_listify, List.getD_append _ _ _ _ (by rw [length_encGraph]; exact hi)]

theorem szN_listify (k : ℕ) (g : GraphInstance) (v : ℕ) (hv : v < g.n) : szN (listify k g) v = k := by
  simp [szN, LN, listify, hv]

theorem offN_listify (k : ℕ) (g : GraphInstance) : ∀ v, v ≤ g.n →
    offN (listify k g) v = gL g + v * (k + 1)
  | 0, _ => by simp [offN, gL, listify]
  | v + 1, h => by
    rw [offN_succ, offN_listify k g v (by omega), szN_listify k g v (by omega)]; ring

theorem gy_length (k : ℕ) (g : GraphInstance) :
    (encList (listify k g)).length = gL g + g.n * (k + 1) := by
  rw [encList_length]; exact offN_listify k g g.n le_rfl

theorem gy_size (k : ℕ) (g : GraphInstance) (v : ℕ) (hv : v < g.n) :
    (encList (listify k g)).getD (gL g + v * (k + 1)) 0 = k := by
  have := encList_size (listify k g) v hv
  rw [offN_listify k g v hv.le, szN_listify k g v hv] at this; exact this

theorem gy_col (k : ℕ) (g : GraphInstance) (v w : ℕ) (hv : v < g.n) (hw : w < k) :
    (encList (listify k g)).getD (gL g + v * (k + 1) + 1 + w) 0 = w := by
  have := encList_col (listify k g) v w hv (by rw [szN_listify k g v hv]; exact hw)
  rw [offN_listify k g v hv.le] at this
  rw [this]
  simp [colN, LN, listify, hv, Finset.sort_range, hw]

def GF (g : GraphInstance) (σ : ℕ → ℤ) : Prop :=
  σ 16 = gL g ∧ σ 17 = inBase (gL g) ∧ σ 18 = inBase (gL g) + gL g ∧ σ 20 = gB g ∧
    ∀ j, j < gL g → σ (inBase (gL g) + j) = (encGraph g).getD j 0

def GR (k : ℕ) (g : GraphInstance) (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ i, i < m → σ (gB g + 1 + i) = (encList (listify k g)).getD i 0) ∧
    ∀ a, gB g + 1 + m ≤ a → σ a = 0

theorem GF_upd (g : GraphInstance) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (h : GF g σ)
    (ha : 21 ≤ a) (ha' : a < 64 ∨ gB g ≤ a) : GF g (Function.update σ a z) := by
  obtain ⟨h16, h17, h18, h20, hin⟩ := h
  have hB : gB g = 16 * gL g + 64 + gL g + 16 := rfl
  have hiB : inBase (gL g) = 16 * gL g + 64 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h16
  · rw [Function.update_of_ne (by omega)]; exact h17
  · rw [Function.update_of_ne (by omega)]; exact h18
  · rw [Function.update_of_ne (by omega)]; exact h20
  · rw [Function.update_of_ne (by omega)]; exact hin j hj

theorem GR_upd_low (k : ℕ) (g : GraphInstance) (m : ℕ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (h : GR k g m σ)
    (ha : a < gB g) : GR k g m (Function.update σ a z) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun i hi => by rw [Function.update_of_ne (by omega)]; exact h1 i hi,
    fun b hb => by rw [Function.update_of_ne (by omega)]; exact h2 b hb⟩

theorem GR_write (k : ℕ) (g : GraphInstance) (m : ℕ) (σ : ℕ → ℤ) (h : GR k g m σ) :
    GR k g (m + 1) (Function.update σ (gB g + 1 + m) ((encList (listify k g)).getD m 0)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun b hb => ?_⟩
  · by_cases him : i = m
    · subst him; simp
    · rw [Function.update_of_ne (by omega)]; exact h1 i (by omega)
  · rw [Function.update_of_ne (by omega)]; exact h2 b (by omega)

end KColoringFaster.ListBootstrap


