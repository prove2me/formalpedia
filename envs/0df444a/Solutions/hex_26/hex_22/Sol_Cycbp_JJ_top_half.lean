-- Prove2me | solution 1 for Cycbp.JJ_top_half
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:45:40.408202+00:00
-- url     : https://prove2.me/submissions/61bf464f-bedc-40e1-9778-daf34c9d81fb

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_f2.hex_5b.Thm_Cycbp_Cl_one_two
import Theorems.hex_a4.hex_b3.Thm_Cycbp_stepE
import Theorems.hex_2b.hex_48.Thm_Cycbp_stepF
import Theorems.hex_97.hex_c3.Thm_Cycbp_Bip_one
import Theorems.hex_dc.hex_4d.Thm_Cycbp_stepP
import Theorems.hex_17.hex_1e.Thm_Cycbp_stepP_hub
import Theorems.hex_f9.hex_4a.Thm_Cycbp_stepK_cl
import Theorems.hex_91.hex_f6.Thm_Cycbp_stepK_top
import Theorems.hex_cb.hex_08.Thm_Cycbp_Arc_one_three
import Theorems.hex_d1.hex_4c.Thm_Cycbp_Arc_finish
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Mathlib.Data.Int.ModEq

open SimpleGraph
open Cycbp

universe u v

lemma auxJJ_step_mono {V : Type u} {k : Nat} {G H : SimpleGraph V} (h : G ≤ H) :
    step k G ≤ step k H := by
  intro a b hab
  rcases hab with hab | ⟨hne, p, hp, hl⟩
  · exact Or.inl (h hab)
  · exact Or.inr ⟨hne, p.mapLe h, hp.mapLe h, by rw [Walk.length_mapLe]; exact hl⟩

lemma auxJJ_proc_succ {V : Type u} {k : Nat} (G : SimpleGraph V) (i : Nat) :
    proc k G (i + 1) = step k (proc k G i) := by
  simp [proc, Function.iterate_succ_apply']

lemma auxJJ_proc_add {V : Type u} {k : Nat} (G : SimpleGraph V) (i j : Nat) :
    proc k G (i + j) = proc k (proc k G i) j := by
  simp only [proc]
  rw [add_comm i j, Function.iterate_add_apply]

lemma auxJJ_proc_mono {V : Type u} {k : Nat} {G H : SimpleGraph V} (h : G ≤ H) (i : Nat) :
    proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [auxJJ_proc_succ, auxJJ_proc_succ]
    exact auxJJ_step_mono ih

lemma auxJJ_step_top {V : Type u} {k : Nat} : step k (⊤ : SimpleGraph V) = ⊤ := by
  ext x y
  show ((⊤ : SimpleGraph V).Adj x y ∨ (x ≠ y ∧ HasKPath (⊤ : SimpleGraph V) k x y))
    ↔ (⊤ : SimpleGraph V).Adj x y
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact (top_adj x y).mpr h
  · intro h
    exact Or.inl h

lemma auxJJ_proc_top {V : Type u} {k : Nat} (i : Nat) :
    proc k (⊤ : SimpleGraph V) i = ⊤ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [auxJJ_proc_succ, ih, auxJJ_step_top]

lemma auxJJ_top_of_le {V : Type u} {k : Nat} {G : SimpleGraph V} {i t : Nat}
    (h : proc k G i = ⊤) (hit : i ≤ t) : proc k G t = ⊤ := by
  have e : t = i + (t - i) := by omega
  rw [e, auxJJ_proc_add, h]
  exact auxJJ_proc_top (t - i)

lemma auxJJ_adj_of_adj_proc {V : Type u} {k : Nat} {G : SimpleGraph V} {i : Nat}
    {x y : V} (h : G.Adj x y) : (proc k G i).Adj x y := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [auxJJ_proc_succ]
    exact Or.inl ih

lemma auxJJ_proc_map {V : Type u} {W : Type v} (f : V ↪ W) (G : SimpleGraph V) (k i : Nat) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => simp [proc]
  | succ i ih =>
    rw [auxJJ_proc_succ, auxJJ_proc_succ, ih, step_map]

lemma auxJJ_eq_top_of_map_eq_top {V : Type u} {W : Type v} (e : V ≃ W) {G : SimpleGraph V}
    (h : G.map e.toEmbedding = ⊤) : G = ⊤ := by
  ext x y
  constructor
  · intro hab
    exact (top_adj x y).mpr (G.ne_of_adj hab)
  · intro hxy
    have hne : x ≠ y := (top_adj x y).mp hxy
    have h1 : (G.map e.toEmbedding).Adj (e x) (e y) := by
      rw [h]
      exact (top_adj _ _).mpr (fun he => hne (e.injective he))
    rw [map_adj] at h1
    obtain ⟨x', y', hxy', hx, hy⟩ := h1
    have ex : x' = x := e.injective hx
    have ey : y' = y := e.injective hy
    subst ex; subst ey
    exact hxy'

lemma auxJJ_cl_finish {k j : Nat} (hk5 : 5 ≤ k) (hj2 : 2 ≤ j) (hjk : j < k)
    (hje : j % 2 = 0) :
    ∀ (n i : Nat), 1 ≤ i → j + 2 * i + 1 + 2 * n = k → HoldsCl k j i (by omega) →
      JJ k j (i + n + 1) = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro i hi hN H
    have hN' : j + 2 * i + 1 = k := by omega
    simpa using stepF hk5 hj2 hjk hN' H
  | succ n ih =>
    intro i hi hN H
    have hY : j + 2 * i + 3 ≤ k := by omega
    have H' := stepE hk5 hj2 hje hi hY H
    have h2 := ih (i + 1) (by omega) (by omega) H'
    have e : i + (n + 1) + 1 = (i + 1) + n + 1 := by ring
    rw [e]
    exact h2

lemma auxJJ_bip_iter_odd {k j : Nat} (hk5 : 5 ≤ k) (hjh : 2 * j + 1 ≤ k) :
    ∀ (n i : Nat), 1 ≤ i → HoldsBip k j i (by omega) → 2 * i + 1 + 2 * n = j →
      HoldsBip k j (i + n) (by omega) := by
  intro n
  induction n with
  | zero =>
    intro i hi H hN
    simpa using H
  | succ n ih =>
    intro i hi H hN
    have H' := stepP hk5 hi (by omega) hjh H (by omega)
    have h2 := ih (i + 1) (by omega) H' (by omega)
    have e : i + (n + 1) = (i + 1) + n := by ring
    rw [e]
    exact h2

lemma auxJJ_bip_iter_even {k j : Nat} (hk5 : 5 ≤ k) (hjh : 2 * j + 1 ≤ k) :
    ∀ (n i : Nat), 1 ≤ i → HoldsBip k j i (by omega) → 2 * i + 2 + 2 * n = j →
      HoldsBip k j (i + n) (by omega) := by
  intro n
  induction n with
  | zero =>
    intro i hi H hN
    simpa using H
  | succ n ih =>
    intro i hi H hN
    have H' := stepP hk5 hi (by omega) hjh H (by omega)
    have h2 := ih (i + 1) (by omega) H' (by omega)
    have e : i + (n + 1) = (i + 1) + n := by ring
    rw [e]
    exact h2

lemma auxJJ_cyc_succ {k j : Nat} (hk : 2 ≤ k) (x : Int) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  have hkpos : 0 < k := by omega
  have hmod : (((cv hkpos (x + 1)).val : Int) - (cv hkpos x).val) % (k : Int) = 1 := by
    rw [cv_val, cv_val, ← Int.sub_emod]
    have e : (x + 1) - x = (1 : Int) := by ring
    rw [e]
    exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1 < k by omega))
  have hne : cv hkpos x ≠ cv hkpos (x + 1) := by
    intro he
    have hv : ((cv hkpos (x + 1)).val : Int) = ((cv hkpos x).val : Int) := by
      have h2 := congrArg Fin.val he
      exact_mod_cast h2.symm
    rw [hv, sub_self, Int.zero_emod] at hmod
    exact absurd hmod (by norm_num)
  exact ⟨hne, Or.inl hmod⟩

lemma auxJJ_arc_of_bip {k j i : Nat} (hk5 : 5 ≤ k) (hji : j = 2 * i + 1)
    (H : HoldsBip k j i (by omega)) : HoldsArc k j i (by omega) := by
  have hkpos : 0 < k := by omega
  have hjiZ : (j : Int) = 2 * (i : Int) + 1 := by exact_mod_cast hji
  intro x y hxy
  obtain ⟨hx0, hx1, hy0, hy1, hpar, n1, n2, n3, n4, n5, n6⟩ := hxy
  by_cases hpair : (x = (i : Int) ∧ y = (i : Int) + 1) ∨ (y = (i : Int) ∧ x = (i : Int) + 1)
  · rcases hpair with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hx, hy]
      exact auxJJ_adj_of_adj_proc (auxJJ_cyc_succ (j := j) (by omega) (i : Int))
    · rw [hx, hy]
      exact (auxJJ_adj_of_adj_proc (auxJJ_cyc_succ (j := j) (by omega) (i : Int))).symm
  · apply H x y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Wm j i x
      unfold Wm
      by_cases hx : x ≤ (i : Int)
      · exact Or.inl ⟨hx0, hx⟩
      · exact Or.inr ⟨by omega, hx1⟩
    · show Wm j i y
      unfold Wm
      by_cases hy : y ≤ (i : Int)
      · exact Or.inl ⟨hy0, hy⟩
      · exact Or.inr ⟨by omega, hy1⟩
    · show BicP j x y
      unfold BicP
      have hxne : 2 * x ≠ (j : Int) := by omega
      have hyne : 2 * y ≠ (j : Int) := by omega
      by_cases hxlt : 2 * x < (j : Int) <;> by_cases hylt : 2 * y < (j : Int)
      · exact Or.inl ⟨Or.inl ⟨hxlt, hylt⟩, hpar⟩
      · exact Or.inr ⟨Or.inl ⟨hxlt, by omega⟩, by omega⟩
      · exact Or.inr ⟨Or.inr ⟨by omega, hylt⟩, by omega⟩
      · exact Or.inl ⟨Or.inr ⟨by omega, by omega⟩, hpar⟩
    · show ¬ Gap j (i : Int) x y
      intro hg
      unfold Gap at hg
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair (Or.inl ⟨h1, by omega⟩)
      · exact hpair (Or.inr ⟨h1, by omega⟩)
      · exact n1 ⟨h1, h2⟩
      · exact n2 ⟨h1, h2⟩
    · show ¬ Gap j ((i : Int) - 1) x y
      intro hg
      unfold Gap at hg
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact n5 ⟨by omega, h1, by omega⟩
      · exact n6 ⟨by omega, h1, by omega⟩
      · exact n3 ⟨by omega, by omega⟩
      · exact n4 ⟨by omega, by omega⟩

lemma auxJJ_int_eq_of_modEq_of_mem {x y k : Int} (h : Int.ModEq k x y)
    (hx0 : 0 ≤ x) (hxk : x < k) (hy0 : 0 ≤ y) (hyk : y < k) : x = y := by
  have h2 : x % k = y % k := h
  rwa [Int.emod_eq_of_lt hx0 hxk, Int.emod_eq_of_lt hy0 hyk] at h2

lemma auxJJ_cv_modEq {k : Nat} (hk : 0 < k) (t : Int) :
    Int.ModEq (k : Int) (((cv hk t).val : Nat) : Int) t := by
  rw [cv_val]
  exact Int.emod_emod t (k : Int)

def auxJJ_neg {k : Nat} (hk : 0 < k) (x : Fin k) : Fin k := cv hk (-(x.val : Int))

lemma auxJJ_neg_modEq {k : Nat} (hk : 0 < k) (x : Fin k) :
    Int.ModEq (k : Int) (((auxJJ_neg hk x).val : Nat) : Int) (-(x.val : Int)) :=
  auxJJ_cv_modEq hk _

lemma auxJJ_neg_neg {k : Nat} (hk : 0 < k) (x : Fin k) :
    auxJJ_neg hk (auxJJ_neg hk x) = x := by
  apply Fin.ext
  have hmem : ∀ z : Fin k, (0 : Int) ≤ (z.val : Int) ∧ (z.val : Int) < (k : Int) := by
    intro z
    have hz := z.isLt
    constructor <;> omega
  have hm : Int.ModEq (k : Int) (((auxJJ_neg hk (auxJJ_neg hk x)).val : Int)) (x.val : Int) := by
    have h := (auxJJ_cv_modEq hk (-((auxJJ_neg hk x).val : Int))).trans
      (auxJJ_neg_modEq hk x).neg
    rw [neg_neg] at h
    exact h
  have heq := auxJJ_int_eq_of_modEq_of_mem hm (hmem _).1 (hmem _).2 (hmem x).1 (hmem x).2
  exact_mod_cast heq

def auxJJ_negE {k : Nat} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun := auxJJ_neg hk
  invFun := auxJJ_neg hk
  left_inv := auxJJ_neg_neg hk
  right_inv := auxJJ_neg_neg hk

lemma auxJJ_neg_val_eq_zero {k : Nat} (hk : 0 < k) (x : Fin k) :
    (auxJJ_neg hk x).val = 0 ↔ x.val = 0 := by
  have hmem : ∀ z : Fin k, (0 : Int) ≤ (z.val : Int) ∧ (z.val : Int) < (k : Int) := by
    intro z
    have hz := z.isLt
    constructor <;> omega
  constructor
  · intro h
    have hm : Int.ModEq (k : Int) (x.val : Int) 0 := by
      have h1 := (auxJJ_neg_modEq hk x).neg
      rw [h] at h1
      simpa using h1.symm
    have heq := auxJJ_int_eq_of_modEq_of_mem hm (hmem x).1 (hmem x).2 (by norm_num)
      (by omega)
    exact_mod_cast heq
  · intro h
    have hm : Int.ModEq (k : Int) (((auxJJ_neg hk x).val : Int)) 0 := by
      have h1 := auxJJ_neg_modEq hk x
      rw [h] at h1
      simpa using h1
    have heq := auxJJ_int_eq_of_modEq_of_mem hm (hmem _).1 (hmem _).2 (by norm_num)
      (by omega)
    exact_mod_cast heq

lemma auxJJ_neg_val_eq {k j : Nat} (hk : 0 < k) (hj : j < k) (hj0 : 0 < j) (x : Fin k) :
    (auxJJ_neg hk x).val = k - j ↔ x.val = j := by
  have hmem : ∀ z : Fin k, (0 : Int) ≤ (z.val : Int) ∧ (z.val : Int) < (k : Int) := by
    intro z
    have hz := z.isLt
    constructor <;> omega
  have hkj : Int.ModEq (k : Int) (((k - j : Nat)) : Int) (-(j : Int)) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have hcast : (((k - j : Nat)) : Int) = (k : Int) - (j : Int) := by omega
    rw [hcast]
    ring
  constructor
  · intro h
    have hm : Int.ModEq (k : Int) (x.val : Int) (j : Int) := by
      have h1 := auxJJ_neg_modEq hk x
      rw [h] at h1
      have h2 := (hkj.symm.trans h1).neg
      simpa using h2.symm
    have heq := auxJJ_int_eq_of_modEq_of_mem hm (hmem x).1 (hmem x).2 (by positivity)
      (by exact_mod_cast hj)
    exact_mod_cast heq
  · intro h
    have hm : Int.ModEq (k : Int) (((auxJJ_neg hk x).val : Int)) (((k - j : Nat)) : Int) := by
      have hm2 : Int.ModEq (k : Int) (-(x.val : Int)) (-(j : Int)) := by rw [h]
      have h1 := (auxJJ_neg_modEq hk x).trans hm2
      exact h1.trans hkj.symm
    have heq := auxJJ_int_eq_of_modEq_of_mem hm (hmem _).1 (hmem _).2 (by positivity)
      (by exact_mod_cast (show k - j < k by omega))
    exact_mod_cast heq

lemma auxJJ_neg_adj {k j : Nat} (hk : 0 < k) (hj : j < k) (hj0 : 0 < j) {a b : Fin k}
    (h : (Jg k j).Adj a b) :
    (Jg k (k - j)).Adj (auxJJ_neg hk a) (auxJJ_neg hk b) := by
  obtain ⟨hne, hor⟩ := h
  have hne' : auxJJ_neg hk a ≠ auxJJ_neg hk b := by
    intro he
    have h2 := congrArg (auxJJ_neg hk) he
    rw [auxJJ_neg_neg, auxJJ_neg_neg] at h2
    exact hne h2
  refine ⟨hne', ?_⟩
  rcases hor with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- ((b-a)%k)=1 gives ((neg a - neg b)%k)=1
    refine Or.inr (Or.inl ?_)
    have hm := (auxJJ_neg_modEq hk a).sub (auxJJ_neg_modEq hk b)
    have e : (-(a.val : Int)) - (-(b.val : Int)) = (b.val : Int) - (a.val : Int) := by ring
    rw [e] at hm
    exact hm.eq.trans h1
  · refine Or.inl ?_
    have hm := (auxJJ_neg_modEq hk b).sub (auxJJ_neg_modEq hk a)
    have e : (-(b.val : Int)) - (-(a.val : Int)) = (a.val : Int) - (b.val : Int) := by ring
    rw [e] at hm
    exact hm.eq.trans h1
  · exact Or.inr (Or.inr (Or.inl ⟨(auxJJ_neg_val_eq_zero hk a).mpr h1,
      (auxJJ_neg_val_eq hk hj hj0 b).mpr h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(auxJJ_neg_val_eq hk hj hj0 a).mpr h1,
      (auxJJ_neg_val_eq_zero hk b).mpr h2⟩))

lemma auxJJ_map_neg {k j : Nat} (hk : 0 < k) (hj : j < k) (hj0 : 0 < j) :
    (Jg k j).map (auxJJ_negE hk).toEmbedding = Jg k (k - j) := by
  ext a b
  constructor
  · intro h
    rw [map_adj] at h
    obtain ⟨a', b', hab, ha, hb⟩ := h
    rw [← ha, ← hb]
    exact auxJJ_neg_adj hk hj hj0 hab
  · intro h
    rw [map_adj]
    refine ⟨auxJJ_neg hk a, auxJJ_neg hk b, ?_, ?_, ?_⟩
    · have h2 := auxJJ_neg_adj hk (j := k - j) (by omega) (by omega) h
      rwa [show k - (k - j) = j by omega] at h2
    · exact auxJJ_neg_neg hk a
    · exact auxJJ_neg_neg hk b

lemma auxJJ_transfer {k j t : Nat} (hk : 0 < k) (hj : j < k) (hj0 : 0 < j)
    (h : proc k (Jg k (k - j)) t = ⊤) : proc k (Jg k j) t = ⊤ := by
  have hmap : (proc k (Jg k j) t).map (auxJJ_negE hk).toEmbedding = ⊤ := by
    have step1 : ∀ i : Nat, proc k ((Jg k j).map (auxJJ_negE hk).toEmbedding) i
        = (proc k (Jg k j) i).map (auxJJ_negE hk).toEmbedding :=
      fun i => auxJJ_proc_map (auxJJ_negE hk).toEmbedding (Jg k j) k i
    rw [← step1 t, auxJJ_map_neg hk hj hj0]
    exact h
  exact auxJJ_eq_top_of_map_eq_top (auxJJ_negE hk) hmap

lemma auxJJ_cl_case {k j : Nat} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hj2 : 2 ≤ j)
    (hje : j % 2 = 0) (hjk : j + 2 ≤ k) (H : HoldsCl k j 1 (by omega)) :
    ∃ t ≤ (k - 1) / 2, JJ k j t = ⊤ := by
  refine ⟨1 + (k - j - 3) / 2 + 1, by omega, ?_⟩
  exact auxJJ_cl_finish hk5 hj2 (by omega) hje ((k - j - 3) / 2) 1 (by norm_num)
    (by omega) H

lemma auxJJ_hub_case {k j g : Nat} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hg2 : 2 ≤ g)
    (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k) (H : HoldsHub k j g (by omega)) :
    ∃ t ≤ (k - 1) / 2, JJ k j t = ⊤ := by
  by_cases htopcase : k = 2 * j + 1
  · exact ⟨g + 1, by omega, stepK_top hk5 hg2 hj hjh H htopcase⟩
  · have hY : 2 * j + 3 ≤ k := by omega
    have Hcl := stepK_cl hk5 hg2 hj hjh H hY
    refine ⟨(g + 1) + (k - j - 2 * (g + 1) - 1) / 2 + 1, by omega, ?_⟩
    exact auxJJ_cl_finish hk5 (by omega) (by omega) (by omega) _ (g + 1) (by omega)
      (by omega) Hcl

lemma auxJJ_even_short {k j : Nat} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hj2 : 2 ≤ j)
    (hje : j % 2 = 0) (hjk : j + 2 ≤ k) (hjh : 2 * j + 1 ≤ k) :
    ∃ t ≤ (k - 1) / 2, JJ k j t = ⊤ := by
  by_cases hjj : j = 2
  · subst hjj
    exact auxJJ_cl_case hk5 hko hj2 hje hjk (Cl_one_two hk5)
  · have hj4 : 4 ≤ j := by omega
    have Hb := Bip_one hk5 hj4 hjk
    have Hb1 := auxJJ_bip_iter_even hk5 hjh ((j - 4) / 2) 1 (by norm_num) Hb (by omega)
    have Hhub := stepP_hub hk5 (i := 1 + (j - 4) / 2) (by omega) (by omega) hjh Hb1
    exact auxJJ_hub_case hk5 hko (by omega) (by omega) hjh Hhub

lemma auxJJ_odd_short {k j : Nat} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hj3 : 3 ≤ j)
    (hjo : j % 2 = 1) (hjk : j + 2 ≤ k) (hjh : 2 * j + 1 ≤ k) :
    ∃ t ≤ (k - 1) / 2, JJ k j t = ⊤ := by
  by_cases hjj : j = 3
  · subst hjj
    have H := Arc_one_three hk5
    have hfin := Arc_finish hk5 hko (by norm_num) (by norm_num) (i₀ := 1) (by norm_num)
      (by omega) H
    exact ⟨(k - 2 - 3) / 2 + 2, by omega, hfin⟩
  · have hj5 : 5 ≤ j := by omega
    have hj4 : 4 ≤ j := by omega
    have Hb := Bip_one hk5 hj4 hjk
    have Hb1 := auxJJ_bip_iter_odd hk5 hjh ((j - 3) / 2) 1 (by norm_num) Hb (by omega)
    have Ha := auxJJ_arc_of_bip hk5 (show j = 2 * (1 + (j - 3) / 2) + 1 by omega) Hb1
    have hfin := Arc_finish hk5 hko hj3 hjo (i₀ := 1 + (j - 3) / 2) (by omega) (by omega) Ha
    exact ⟨(k - 2 - j) / 2 + 2, by omega, hfin⟩

theorem solution {k j : Nat} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hj2 : 2 ≤ j)
    (hjk : j + 2 ≤ k) : proc k (Jg k j) ((k - 1) / 2) = ⊤ := by
  have hkpos : 0 < k := by omega
  obtain ⟨t, htle, htop⟩ : ∃ t ≤ (k - 1) / 2, proc k (Jg k j) t = ⊤ := by
    by_cases hje : j % 2 = 0
    · by_cases hjh : 2 * j + 1 ≤ k
      · exact auxJJ_even_short hk5 hko hj2 hje hjk hjh
      · obtain ⟨t, htle, htop⟩ := auxJJ_odd_short hk5 hko (j := k - j) (by omega)
          (by omega) (by omega) (by omega)
        exact ⟨t, htle, auxJJ_transfer hkpos (by omega) (by omega) htop⟩
    · have hjo : j % 2 = 1 := by omega
      by_cases hjh : 2 * j + 1 ≤ k
      · exact auxJJ_odd_short hk5 hko (by omega) hjo hjk hjh
      · obtain ⟨t, htle, htop⟩ := auxJJ_even_short hk5 hko (j := k - j) (by omega)
          (by omega) (by omega) (by omega)
        exact ⟨t, htle, auxJJ_transfer hkpos (by omega) (by omega) htop⟩
  exact auxJJ_top_of_le htop htle
