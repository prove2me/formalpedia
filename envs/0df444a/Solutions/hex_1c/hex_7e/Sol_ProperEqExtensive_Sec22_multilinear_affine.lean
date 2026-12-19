-- Prove2me | solution 1 for ProperEqExtensive.Sec22.multilinear_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:13:24.346482+00:00
-- url     : https://prove2.me/submissions/d82a4e95-cc0c-4cf3-9b3b-bd2834107ec6

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem ml_foldl_len {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih => simp [List.foldl_cons, ih]; omega

theorem ml_foldl_prefix {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    ∃ r, l.foldl (fun vals g => vals ++ [f vals g]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [f acc g])
    exact ⟨[f acc g] ++ r, by simp [List.foldl_cons, hr]⟩

theorem ml_foldl_get {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α)
    (j : ℕ) (hj : j < l.length) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc)[acc.length + j]? =
      some (f ((l.foldl (fun vals g => vals ++ [f vals g]) acc).take (acc.length + j)) l[j]) := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons g l ih =>
    cases j with
    | zero =>
      obtain ⟨r, hr⟩ := ml_foldl_prefix f l (acc ++ [f acc g])
      rw [List.foldl_cons, hr]
      simp
    | succ j =>
      have := ih (acc ++ [f acc g]) j (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      have e : acc.length + (j + 1) = acc.length + 1 + j := by omega
      rw [List.foldl_cons, e, this]
      simp

theorem ml_values_get (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (C.values inp)[j]? = some (C.gates[j].eval inp ((C.values inp).take j)) := by
  have := ml_foldl_get (fun vals g => Gate.eval inp vals g) C.gates [] j hj
  simpa [Circuit.values] using this

theorem ml_supports_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.supports[j]? = some (C.gates[j].supp (C.supports.take j)) := by
  have := ml_foldl_get (fun acc g => Gate.supp acc g) C.gates [] j hj
  simpa [Circuit.supports] using this

theorem ml_vstep (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (C.values inp).getD j 0 = g.eval inp (C.values inp) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_values_get C inp j hj, hgj]
  cases g <;> simp_all [Gate.eval, Gate.args, List.getD_eq_getElem?_getD]

theorem ml_sstep (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.supports.getD j ∅ = g.supp C.supports := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_supports_get C j hj, hgj]
  cases g <;> simp_all [Gate.supp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]


theorem ml_len (C : Circuit) (inp : ℕ → ℝ) : (C.values inp).length = C.gates.length := by
  have := ml_foldl_len (fun vals g => Gate.eval inp vals g) C.gates []
  simpa [Circuit.values] using this

theorem multilinear_affine' (C : Circuit) (blk : ℕ → ℕ) (hW : C.WellFormed)
    (hC : C.IsMultilinear blk) (n p b : ℕ) (x y : Fin n → ℝ)
    (hxy : ∀ k : Fin n, blk k ≠ b → x k = y k) (t : ℝ) (o : Fin p) :
    C.toFun p (fun k => (1 - t) * x k + t * y k) o =
      (1 - t) * C.toFun p x o + t * C.toFun p y o := by
  set z : Fin n → ℝ := fun k => (1 - t) * x k + t * y k with hz
  set Vx := C.values (Circuit.extend x)
  set Vy := C.values (Circuit.extend y)
  set Vz := C.values (Circuit.extend z)
  set S := C.supports
  have key : ∀ j, Vz.getD j 0 = (1 - t) * Vx.getD j 0 + t * Vy.getD j 0 ∧
      (b ∉ (S.getD j ∅).image blk → Vx.getD j 0 = Vy.getD j 0) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j < C.gates.length
    · have hargs := (hW.1 j hj).2
      have hg : C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj
      rw [ml_vstep C _ j _ hg hargs, ml_vstep C _ j _ hg hargs, ml_vstep C _ j _ hg hargs,
        ml_sstep C j _ hg hargs]
      rcases hC j hj with ⟨k, hk⟩ | ⟨q, hq⟩ | ⟨a, c, hac⟩ | ⟨a, c, hac, hdis⟩
      · rw [hk]
        simp only [Gate.eval, Gate.supp, Finset.image_singleton, Finset.mem_singleton]
        unfold Circuit.extend
        by_cases hkn : k < n
        · simp only [hkn, dite_true, hz]
          refine ⟨trivial, fun hb => hxy ⟨k, hkn⟩ (Ne.symm hb)⟩
        · simp [hkn]
      · rw [hq]; simp only [Gate.eval]; exact ⟨by ring, fun _ => trivial⟩
      · rw [hac] at hargs ⊢
        have ha : a < j := hargs a (by simp [Gate.args])
        have hc : c < j := hargs c (by simp [Gate.args])
        simp only [Gate.eval, Gate.supp, Gate.args, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, Finset.union_empty, Finset.image_union, Finset.mem_union, not_or]
        obtain ⟨h1a, h2a⟩ := ih a ha
        obtain ⟨h1c, h2c⟩ := ih c hc
        refine ⟨by rw [h1a, h1c]; ring, fun ⟨hba, hbc⟩ => by rw [h2a hba, h2c hbc]⟩
      · rw [hac] at hargs ⊢
        have ha : a < j := hargs a (by simp [Gate.args])
        have hc : c < j := hargs c (by simp [Gate.args])
        simp only [Gate.eval, Gate.supp, Gate.args, List.map_cons, List.map_nil, List.foldr_cons,
          List.foldr_nil, Finset.union_empty, Finset.image_union, Finset.mem_union, not_or]
        obtain ⟨h1a, h2a⟩ := ih a ha
        obtain ⟨h1c, h2c⟩ := ih c hc
        refine ⟨?_, fun ⟨hba, hbc⟩ => by rw [h2a hba, h2c hbc]⟩
        by_cases hba : b ∈ (S.getD a ∅).image blk
        · have hbc : b ∉ (S.getD c ∅).image blk := Finset.disjoint_left.1 hdis hba
          have e := h2c hbc
          rw [h1a, h1c, e]; ring
        · have e := h2a hba
          rw [h1a, h1c, e]; ring
    · have hx : ∀ inp : ℕ → ℝ, (C.values inp).getD j 0 = 0 := fun inp => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ml_len]; omega)]; rfl
      rw [hx, hx, hx]
      exact ⟨by ring, fun _ => rfl⟩
  exact (key (C.outs.getD o 0)).1

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (blk : ℕ → ℕ) (hW : C.WellFormed)
    (hC : C.IsMultilinear blk) (n p b : ℕ) (x y : Fin n → ℝ)
    (hxy : ∀ k : Fin n, blk k ≠ b → x k = y k) (t : ℝ) (o : Fin p) :
    C.toFun p (fun k => (1 - t) * x k + t * y k) o =
      (1 - t) * C.toFun p x o + t * C.toFun p y o :=
  ProperEqExtensive.Sec22.multilinear_affine' C blk hW hC n p b x y hxy t o
