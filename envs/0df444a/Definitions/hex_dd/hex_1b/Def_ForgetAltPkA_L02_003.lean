-- Prove2me | Definitions.hex_dd.hex_1b.Def_ForgetAltPkA_L02_003
-- name    : ForgetAltPkA_L02_003
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:56:06.433475+00:00
-- url     : https://prove2.me/theorems/dd1b2229-7867-5149-9231-cb6d9f791d79
-- title:
--   Forgetting Alternation packaged proof, part 02_003
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L02_003` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem eV_orig {N0 i : ℕ} (hi : i < N0) : eV N0 i = .orig ⟨i, hi⟩ := by
  unfold eV; rw [dif_pos (by omega)]; unfold extOfIdx; simp [hi]
theorem eV_aux {N0 i : ℕ} (h1 : N0 ≤ i) (h2 : i < 2 * N0) :
    eV N0 i = .aux ⟨i - N0, by omega⟩ := by
  unfold eV; rw [dif_pos (by omega)]; unfold extOfIdx
  simp only [Fin.val_mk]
  rw [dif_neg (by omega), dif_pos h2]
theorem eV_f {N0 i : ℕ} (h1 : 2 * N0 ≤ i) : eV N0 i = .f := by
  unfold eV; split_ifs with h
  · unfold extOfIdx; simp only [Fin.val_mk]; rw [dif_neg (by omega), dif_neg (by omega)]
  · rfl
theorem extIdx_eV {N0 i : ℕ} (hi : i < 2 * N0 + 1) : extIdx (eV N0 i) = i := by
  by_cases h1 : i < N0
  · rw [eV_orig h1]; rfl
  · by_cases h2 : i < 2 * N0
    · rw [eV_aux (by omega) h2]; simp [extIdx]; omega
    · rw [eV_f (by omega)]; simp [extIdx]; omega
theorem eV_inj {N0 i j : ℕ} (hi : i < 2 * N0 + 1) (hj : j < 2 * N0 + 1)
    (h : eV N0 i = eV N0 j) : i = j := by
  rw [← extIdx_eV hi, ← extIdx_eV hj, h]
theorem parCode_inj {a b : Parity} (h : parCode a = parCode b) : a = b := by
  cases a <;> cases b <;> simp_all [parCode]
theorem parCode_flip (a : Parity) : parCode a.flip = 1 - parCode a := by
  cases a <;> simp [parCode, Parity.flip]
theorem parCode_nonneg (a : Parity) : 0 ≤ parCode a := by cases a <;> simp [parCode]
theorem parCode_le (a : Parity) : parCode a ≤ 1 := by cases a <;> simp [parCode]
def alphaC (de dO : ℤ) : ℤ := if dO = 0 then 0 else if de = 0 then 1 else if dO < de then 1 else 0
theorem alphaC_eq {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (v : ExtV V) :
    alphaC (enatCode (dist G M .even v)) (enatCode (dist G M .odd v)) = parCode (alpha G M v) := by
  unfold alphaC alpha enatCode
  generalize dist G M .even v = a
  generalize dist G M .odd v = b
  induction a with
  | top =>
    induction b with
    | top => simp [parCode]
    | coe b => simp [parCode]; omega
  | coe a =>
    induction b with
    | top => simp [parCode]
    | coe b =>
      simp only [ENat.natCast_ne_top, if_false, ENat.toNat_natCast, Nat.cast_lt]
      split_ifs <;> simp_all [parCode] <;> omega
theorem pw_or {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _ => by simp
  | c :: l, h => by
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (h.1 b hb)
    · exact Or.inr (h.1 a ha)
    · exact pw_or h.2 a ha b hb hab
section x0
variable {n : ℕ} (x : AugInstance n)
theorem rl_inj {u w : Fin n} (hu : u ∈ vertsOf x) (h : rl x u = rl x w) : u = w :=
  (List.idxOf_inj hu).mp h
theorem M0_adj_iff (a b : Fin (n0 x)) : (M0 x).Adj a b ↔ a ≠ b ∧ ∃ e ∈ x.edges, e.2.2 = true ∧
    ((rl x e.1 = a.1 ∧ rl x e.2.1 = b.1) ∨ (rl x e.1 = b.1 ∧ rl x e.2.1 = a.1)) := by
  show (x0 x).matchGraph.Adj a b ↔ _
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj, x0, List.mem_map, List.mem_attach,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨hne, ⟨d, ⟨e, he, rfl⟩, h2, h3, h4⟩ | ⟨d, ⟨e, he, rfl⟩, h2, h3, h4⟩⟩
    · exact ⟨hne, e, he, h2, Or.inl ⟨by rw [← h3], by rw [← h4]⟩⟩
    · exact ⟨hne, e, he, h2, Or.inr ⟨by rw [← h3], by rw [← h4]⟩⟩
  · rintro ⟨hne, e, he, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact ⟨hne, Or.inl ⟨_, ⟨e, he, rfl⟩, h2, Fin.ext h3, Fin.ext h4⟩⟩
    · exact ⟨hne, Or.inr ⟨_, ⟨e, he, rfl⟩, h2, Fin.ext h3, Fin.ext h4⟩⟩
theorem M0_adj_unique (hv : x.Valid) {a b b' : Fin (n0 x)} (h1 : (M0 x).Adj a b)
    (h2 : (M0 x).Adj a b') : b = b' := by
  rw [M0_adj_iff] at h1 h2
  obtain ⟨hab, e, he, hf, he1⟩ := h1
  obtain ⟨hab', e', he', hf', he2⟩ := h2
  have hab1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hab1' : a.1 ≠ b'.1 := fun h => hab' (Fin.ext h)
  apply Fin.ext
  by_cases hee : e = e'
  · subst hee; omega
  · have hm : e ∈ x.edges.filter (fun e => e.2.2) := by simp [he, hf]
    have hm' : e' ∈ x.edges.filter (fun e => e.2.2) := by simp [he', hf']
    have hR := pw_or hv.2.2 e hm e' hm' hee
    have v1 := mem_vertsOf_of_edge he
    have v2 := mem_vertsOf_of_edge he'
    have i11 := fun h => rl_inj x v1.1 (w := e'.1) h
    have i12 := fun h => rl_inj x v1.1 (w := e'.2.1) h
    have i21 := fun h => rl_inj x v1.2 (w := e'.1) h
    have i22 := fun h => rl_inj x v1.2 (w := e'.2.1) h
    exfalso
    rcases hR with ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩
    · rcases he1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases he2 with ⟨q3, q4⟩ | ⟨q3, q4⟩
      · exact r1 (i11 (by omega))
      · exact r2 (i12 (by omega))
      · exact r3 (i21 (by omega))
      · exact r4 (i22 (by omega))
    · rcases he1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases he2 with ⟨q3, q4⟩ | ⟨q3, q4⟩
      · exact r1 (i11 (by omega)).symm
      · exact r3 (i12 (by omega)).symm
      · exact r2 (i21 (by omega)).symm
      · exact r4 (i22 (by omega)).symm
theorem not_neutral_of_adj {a b : Fin (n0 x)} (h : (M0 x).Adj a b) : ¬ IsNeutral (M0 x) a := by
  intro hn
  exact hn s(a, b) ((M0 x).mem_edgeSet.mpr h) (Sym2.mem_mk_left a b)
theorem foldl_addV_len : ∀ (l acc : List (Fin n)), (l.foldl addV acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_addV_len l (addV acc a)
    have h2 : (addV acc a).length ≤ acc.length + 1 := by
      unfold addV; split_ifs <;> simp
    omega
theorem n0_le : n0 x ≤ 2 * x.edges.length := by
  have := foldl_addV_len (endpts x) []
  have h2 : (endpts x).length = 2 * x.edges.length := by
    unfold endpts
    induction x.edges with
    | nil => simp
    | cons e l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; ring
  unfold n0 vertsOf; simp at this; omega
end x0
section ext
variable {V : Type} (G : SimpleGraph V) (M : G.Subgraph)
theorem em_oo (a b : V) : s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ M.Adj a b := by
  unfold extMatching
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨u, _, he⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; exact h
      · cases h1; cases h2; exact h.symm
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · intro h; exact Or.inl ⟨a, b, h, rfl⟩
theorem em_oa (a u : V) : s(ExtV.orig a, ExtV.aux u) ∈ extMatching G M ↔ u = a ∧ IsNeutral M u := by
  unfold extMatching
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨u', hu, he⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1
      · cases h1; cases h2; exact ⟨rfl, hu⟩
  · rintro ⟨rfl, hu⟩; exact Or.inr ⟨u, hu, Sym2.eq_swap⟩
theorem em_ao (a u : V) : s(ExtV.aux u, ExtV.orig a) ∈ extMatching G M ↔ u = a ∧ IsNeutral M u := by
  rw [Sym2.eq_swap]; exact em_oa G M a u
theorem em_none (y z : ExtV V) (h : ¬ ((∃ a b, y = .orig a ∧ z = .orig b) ∨ (∃ a u, y = .orig a ∧ z = .aux u) ∨
    (∃ a u, y = .aux u ∧ z = .orig a))) : s(y, z) ∉ extMatching G M := by
  unfold extMatching
  simp only [Set.mem_setOf_eq, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, _, he⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h (Or.inl ⟨a, b, h1, h2⟩)
    · exact h (Or.inl ⟨b, a, h1, h2⟩)
  · rintro ⟨u, _, he⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h (Or.inr (Or.inr ⟨u, u, h1, h2⟩))
    · exact h (Or.inr (Or.inl ⟨u, u, h1, h2⟩))
end ext
def rhoC (N0 : ℕ) (mate : ℕ → ℤ) (y z : ℕ) : ℤ :=
  if y < N0 then
    (if z < N0 then (if mate y = z + 1 then 1 else 0)
     else if z = N0 + y then (if mate y = 0 then 1 else 0) else 0)
  else if z < N0 then (if y = N0 + z then (if mate z = 0 then 1 else 0) else 0) else 0
theorem rhoC_eq {N0 : ℕ} (G : SimpleGraph (Fin N0)) (M : G.Subgraph) (mate : ℕ → ℤ)
    (hmate : ∀ a b : ℕ, a < N0 → b < N0 → (mate a = b + 1 ↔ ∃ ha hb, M.Adj ⟨a, ha⟩ ⟨b, hb⟩))
    (hfree : ∀ u < N0, (mate u = 0 ↔ ∃ hu, IsNeutral M ⟨u, hu⟩))
    {y z : ℕ} (hy : y < 2 * N0 + 1) (hz : z < 2 * N0 + 1) :
    rhoC N0 mate y z = parCode (rho G M s(eV N0 y, eV N0 z)) := by
  unfold rhoC rho
  by_cases h1 : y < N0
  · rw [if_pos h1, eV_orig h1]
    by_cases h2 : z < N0
    · rw [if_pos h2, eV_orig h2]
      have := em_oo G M ⟨y, h1⟩ ⟨z, h2⟩
      by_cases h3 : mate y = z + 1
      · rw [if_pos h3, if_pos (this.mpr (by obtain ⟨_, _, h⟩ := (hmate y z h1 h2).mp h3; exact h))]
        rfl
      · rw [if_neg h3, if_neg (fun h => h3 ((hmate y z h1 h2).mpr ⟨h1, h2, this.mp h⟩))]; rfl
    · rw [if_neg h2]
      by_cases h4 : z = N0 + y
      · rw [if_pos h4, eV_aux (i := z) (by omega) (by omega)]
        have := em_oa G M ⟨y, h1⟩ ⟨z - N0, by omega⟩
        have hzz : (⟨z - N0, by omega⟩ : Fin N0) = ⟨y, h1⟩ := Fin.ext (by simp; omega)
        rw [hzz] at this ⊢
        by_cases h3 : mate y = 0
        · rw [if_pos h3, if_pos (this.mpr ⟨rfl, by obtain ⟨_, h⟩ := (hfree y h1).mp h3; exact h⟩)]; rfl
        · rw [if_neg h3, if_neg (fun h => h3 ((hfree y h1).mpr ⟨h1, (this.mp h).2⟩))]; rfl
      · rw [if_neg h4]
        by_cases h5 : z < 2 * N0
        · rw [eV_aux (i := z) (by omega) h5]
          have := em_oa G M ⟨y, h1⟩ ⟨z - N0, by omega⟩
          rw [if_neg (fun h => by have := congrArg Fin.val (this.mp h).1; simp at this; omega)]; rfl
        · rw [eV_f (i := z) (by omega), if_neg (em_none G M _ _ (by simp))]; rfl
  · rw [if_neg h1]
    by_cases h2 : z < N0
    · rw [if_pos h2, eV_orig h2]
      by_cases h4 : y = N0 + z
      · rw [if_pos h4, eV_aux (i := y) (by omega) (by omega)]
        have := em_ao G M ⟨z, h2⟩ ⟨y - N0, by omega⟩
        have hzz : (⟨y - N0, by omega⟩ : Fin N0) = ⟨z, h2⟩ := Fin.ext (by simp; omega)
        rw [hzz] at this ⊢
        by_cases h3 : mate z = 0
        · rw [if_pos h3, if_pos (this.mpr ⟨rfl, by obtain ⟨_, h⟩ := (hfree z h2).mp h3; exact h⟩)]; rfl
        · rw [if_neg h3, if_neg (fun h => h3 ((hfree z h2).mpr ⟨h2, (this.mp h).2⟩))]; rfl
      · rw [if_neg h4]
        by_cases h5 : y < 2 * N0
        · rw [eV_aux (i := y) (by omega) h5]
          have := em_ao G M ⟨z, h2⟩ ⟨y - N0, by omega⟩
          rw [if_neg (fun h => by have := congrArg Fin.val (this.mp h).1; simp at this; omega)]; rfl
        · rw [eV_f (i := y) (by omega), if_neg (em_none G M _ _ (by simp))]; rfl
    · rw [if_neg h2]
      have hy' : eV N0 y = .f ∨ ∃ u, eV N0 y = .aux u := by
        by_cases h5 : y < 2 * N0
        · exact Or.inr ⟨_, eV_aux (by omega) h5⟩
        · exact Or.inl (eV_f (by omega))
      have hz' : eV N0 z = .f ∨ ∃ u, eV N0 z = .aux u := by
        by_cases h5 : z < 2 * N0
        · exact Or.inr ⟨_, eV_aux (by omega) h5⟩
        · exact Or.inl (eV_f (by omega))
      rw [if_neg (em_none G M _ _ (by
        rcases hy' with h | ⟨u, h⟩ <;> rcases hz' with h' | ⟨u', h'⟩ <;> simp [h, h']))]
      rfl
theorem pcG_len {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V)
    (ori : ExtV V → ExtV V × ExtV V) :
    ∀ fuel s t θ yz L, pcG G M par ori fuel s t θ yz = some L → 1 ≤ L.length
  | 0, _, _, _, _, _, h => by simp [pcG] at h
  | fuel + 1, s, t, θ, yz, L, h => by
    rw [pcG] at h
    split_ifs at h with h1 h2
    · cases h; simp
    · obtain ⟨L', _, rfl⟩ := Option.map_eq_some_iff.mp h; simp
    · split at h
      · rename_i Y Z hY hZ
        cases h
        have := pcG_len G M par ori fuel _ _ _ _ Y hY
        simp; omega
      · simp at h
theorem filterMap_unOrig {n : ℕ} (x : AugInstance n) (g : ExtV (Fin (n0 x)) → ℤ)
    (hg : ∀ w : Fin (n0 x), g (.orig w) = ((il x w : ℕ) : ℤ)) :
    ∀ L : List (ExtV (Fin (n0 x))), (∀ v ∈ L, ∃ w, v = .orig w) →
      (L.filterMap (unOrig x)).length = L.length ∧
      (L.filterMap (unOrig x)).map (fun v : Fin n => ((v : ℕ) : ℤ)) = L.map g
  | [], _ => by simp
  | v :: L, h => by
    obtain ⟨w, rfl⟩ := h v (by simp)
    have := filterMap_unOrig x g hg L (fun v hv => h v (by simp [hv]))
    refine ⟨by simp only [List.filterMap_cons, unOrig, List.length_cons, this.1], ?_⟩
    simp only [List.filterMap_cons, unOrig, List.map_cons, hg, this.2]
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
def alphaB : Stmt :=
  .seq (.set 0 (C 0)) (.seq (.set 2 (rdE 17 (V 1))) (.seq (.set 3 (rdE 16 (V 1)))
    (.ite (.eq (V 2) (C 0)) .skip
      (.ite (.eq (V 3) (C 0)) (.set 0 (C 1)) (.ite (.lt (V 2) (V 3)) (.set 0 (C 1)) .skip)))))
def rhoB : Stmt :=
  .seq (.set 3 (hdE 5)) (.seq (.set 0 (C 0))
    (.ite (.lt (V 1) (V 3))
      (.ite (.lt (V 2) (V 3))
        (.ite (.eq (rdE 5 (V 1)) (addE (V 2) (C 1))) (.set 0 (C 1)) .skip)
        (.ite (.eq (V 2) (addE (V 3) (V 1)))
          (.ite (.eq (rdE 5 (V 1)) (C 0)) (.set 0 (C 1)) .skip) .skip))
      (.ite (.lt (V 2) (V 3))
        (.ite (.eq (V 1) (addE (V 3) (V 2)))
          (.ite (.eq (rdE 5 (V 2)) (C 0)) (.set 0 (C 1)) .skip) .skip)
        .skip)))
def pcLeaf : Stmt := .seq (wr 59 (V 7) (rdE 4 (V 2))) (.set 0 (addE (V 7) (C 1)))
def pcAF : Stmt :=
  .seq (.call 81 [C 0, V 1, V 9, subE (C 1) (V 3), rdE 41 (V 9), rdE 42 (V 9), C 0, V 7] 12)
    (.seq (wr 59 (V 12) (rdE 4 (V 2))) (.set 0 (addE (V 12) (C 1))))
def pcAR : Stmt :=
  .seq (wr 59 (V 7) (rdE 4 (V 2)))
    (.call 81 [C 0, V 1, V 9, subE (C 1) (V 3), rdE 41 (V 9), rdE 42 (V 9), C 1, addE (V 7) (C 1)] 0)
def pcAlpha : Stmt := .seq (.set 9 (rdE 36 (V 2))) (.ite (.eq (V 6) (C 0)) pcAF pcAR)
def pcSel : Stmt :=
  .ite (.eq (V 6) (C 0))
    (.seq (.set 10 (V 1)) (.seq (.set 11 (V 4)) (.seq (.set 12 (V 2)) (.set 13 (V 5)))))
    (.seq (.set 10 (V 2)) (.seq (.set 11 (V 5)) (.seq (.set 12 (V 1)) (.set 13 (V 4)))))
def pcTwo : Stmt :=
  .seq (.call 81 [C 0, V 10, V 11, V 9, rdE 41 (V 11), rdE 42 (V 11), C 0, V 7] 14)
    (.call 81 [C 0, V 12, V 13, V 9, rdE 41 (V 13), rdE 42 (V 13), C 1, V 14] 0)
def pcElse : Stmt := .seq (.call 83 [C 0, V 4, V 5] 9) (.seq pcSel pcTwo)
def pcB : Stmt :=
  .ite (.eq (V 1) (V 2)) pcLeaf
    (.seq (.call 82 [C 0, V 2] 8) (.ite (.eq (V 3) (V 8)) pcAlpha pcElse))
def cmx : Expr → ℕ
  | .const n => n
  | .var _ => 0
  | .load a => cmx a
  | .op _ a b => max (cmx a) (cmx b)
theorem cle_of_cmx {B : ℤ} (hB : 0 ≤ B) : ∀ e : Expr, (cmx e : ℤ) ≤ B → e.eclCLe B
  | .const n, h => h
  | .var _, _ => trivial
  | .load a, h => cle_of_cmx hB a h
  | .op _ a b, h => by
    simp only [cmx, Nat.cast_max, max_le_iff] at h
    exact ⟨cle_of_cmx hB a h.1, cle_of_cmx hB b h.2⟩
theorem safeE (c : Ctx) {σ : State} (h : PB c.B σ) (e : Expr) (he : e.faOK = true)
    (hc : cmx e ≤ 2048) : e.Safe c.lim σ :=
  Expr.safe h c.hl e he (cle_of_cmx c.B_nonneg e (by have := c.B_ge; push_cast; omega))
theorem safeL (c : Ctx) {σ : State} (h : PB c.B σ) (es : List Expr)
    (he : es.all (fun e => e.faOK && decide (cmx e ≤ 2048)) = true) : ∀ e ∈ es, e.Safe c.lim σ := by
  intro e hm
  have := List.all_eq_true.mp he e hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact safeE c h e this.1 this.2
theorem safeC (c : Ctx) {σ : State} (h : PB c.B σ) (a b : Expr)
    (he : (a.faOK && decide (cmx a ≤ 2048) && b.faOK && decide (cmx b ≤ 2048)) = true) :
    a.Safe c.lim σ ∧ b.Safe c.lim σ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨safeE c h a he.1.1.1 he.1.1.2, safeE c h b he.1.2 he.2⟩
structure EM (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) : Prop where
  h5 : μ 5 = (n0 x : ℤ)
  de : ∀ i < 2 * n0 x + 1, ar c.m μ rDE i = enatCode (dist (G0 x) (M0 x) .even (eV (n0 x) i))
  dO : ∀ i < 2 * n0 x + 1, ar c.m μ rDO i = enatCode (dist (G0 x) (M0 x) .odd (eV (n0 x) i))
  par : ∀ i < 2 * n0 x + 1, 0 ≤ ar c.m μ rPAR2 i ∧ ar c.m μ rPAR2 i ≤ 2 * n0 x
  ori : ∀ i < 2 * n0 x + 1, (0 ≤ ar c.m μ rORIY i ∧ ar c.m μ rORIY i ≤ 2 * n0 x) ∧
    (0 ≤ ar c.m μ rORIZ i ∧ ar c.m μ rORIZ i ≤ 2 * n0 x)
  mate : ∀ a b : ℕ, a < n0 x → b < n0 x →
    (ar c.m μ rMATE a = b + 1 ↔ ∃ ha hb, (M0 x).Adj ⟨a, ha⟩ ⟨b, hb⟩)
  free : ∀ u < n0 x, (ar c.m μ rMATE u = 0 ↔ ∃ hu, IsNeutral (M0 x) ⟨u, hu⟩)
  nB : 4 * (n0 x : ℤ) + 8 ≤ c.B
theorem EM.of_ar {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} (h : EM c x μ)
    (h5 : μ' 5 = μ 5) (har : ∀ r < 64, r ≠ 59 → ∀ i, ar c.m μ' r i = ar c.m μ r i) : EM c x μ' := by
  have e16 := har 16 (by norm_num) (by norm_num)
  have e17 := har 17 (by norm_num) (by norm_num)
  have e36 := har 36 (by norm_num) (by norm_num)
  have e41 := har 41 (by norm_num) (by norm_num)
  have e42 := har 42 (by norm_num) (by norm_num)
  have e5 := har 5 (by norm_num) (by norm_num)
  refine ⟨by rw [h5, h.h5], fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun a b ha hb => ?_, fun u hu => ?_, h.nB⟩
  · rw [rDE, e16]; exact h.de i hi
  · rw [rDO, e17]; exact h.dO i hi
  · rw [rPAR2, e36]; exact h.par i hi
  · rw [rORIY, rORIZ, e41, e42]; exact h.ori i hi
  · rw [rMATE, e5]; exact h.mate a b ha hb
  · rw [rMATE, e5]; exact h.free u hu
theorem par2_eV {c : Ctx} {x : AugInstance c.n} {μ : ℕ → ℤ} {t : ℕ} (ht : t < 2 * n0 x + 1) :
    par2 c x μ (eV (n0 x) t) = eV (n0 x) (ar c.m μ rPAR2 t).toNat := by
  simp only [par2, parOf, extIdx_eV ht]
theorem ori2_eV {c : Ctx} {x : AugInstance c.n} {μ : ℕ → ℤ} {t : ℕ} (ht : t < 2 * n0 x + 1) :
    ori2 c x μ (eV (n0 x) t) =
      (eV (n0 x) (ar c.m μ rORIY t).toNat, eV (n0 x) (ar c.m μ rORIZ t).toNat) := by
  simp only [ori2, oriOf, extIdx_eV ht]
def Out (c : Ctx) (p l : ℕ) (a : ℕ) : Prop := ∃ i, p ≤ i ∧ i < p + l ∧ a = cell c.m 59 i
def pcPost (c : Ctx) (p : ℕ) (out : List ℤ) (μ μ' : ℕ → ℤ) (r : ℤ) : Prop :=
  r = (p : ℤ) + out.length ∧ Same c [] [] (Out c p out.length) μ μ' ∧
    ∀ i (hi : i < out.length), ar c.m μ' 59 (p + i) = out[i]
theorem same_ar {c : Ctx} {p l : ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] [] (Out c p l) μ μ') {r : ℕ}
    (hr : r < 64) (hr' : r ≠ 59) (i : ℕ) : ar c.m μ' r i = ar c.m μ r i := by
  apply h
  · simp
  · simp
  · rintro ⟨j, _, _, hj⟩
    have := cell_inj hr (by norm_num) hj
    omega
theorem same_hdr {c : Ctx} {p l : ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] [] (Out c p l) μ μ') {a : ℕ}
    (ha : a < 7 * c.m + 200) : μ' a = μ a := by
  apply h
  · simp
  · simp
  · rintro ⟨j, _, _, rfl⟩
    have := @cell_ge c.m 59 j
    omega
theorem same_out {c : Ctx} {p l : ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] [] (Out c p l) μ μ') {i : ℕ}
    (hi : i < p ∨ p + l ≤ i) : ar c.m μ' 59 i = ar c.m μ 59 i := by
  apply h
  · simp
  · simp
  · rintro ⟨j, h1, h2, hj⟩
    have := cell_inj (by norm_num) (by norm_num) hj
    omega
theorem same_mono {c : Ctx} {p l p' l' : ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] [] (Out c p l) μ μ')
    (h1 : p' ≤ p) (h2 : p + l ≤ p' + l') : Same c [] [] (Out c p' l') μ μ' :=
  Same.mono h (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ => ⟨i, by omega, by omega, hi3⟩)
theorem EM.of_same {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {p l : ℕ} (h : EM c x μ)
    (hs : Same c [] [] (Out c p l) μ μ') : EM c x μ' :=
  h.of_ar (same_hdr hs (by omega)) (fun r hr hr' i => same_ar hs hr hr' i)
theorem par2_same {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {p l : ℕ}
    (hs : Same c [] [] (Out c p l) μ μ') : par2 c x μ' = par2 c x μ := by
  unfold par2; congr 1; funext i; exact same_ar hs (by norm_num [rPAR2]) (by norm_num [rPAR2]) i
theorem ori2_same {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {p l : ℕ}
    (hs : Same c [] [] (Out c p l) μ μ') : ori2 c x μ' = ori2 c x μ := by
  unfold ori2
  have e1 : ar c.m μ' rORIY = ar c.m μ rORIY := funext (same_ar hs (by norm_num [rORIY]) (by norm_num [rORIY]))
  have e2 : ar c.m μ' rORIZ = ar c.m μ rORIZ := funext (same_ar hs (by norm_num [rORIZ]) (by norm_num [rORIZ]))
  rw [e1, e2]
theorem post_append {c : Ctx} {p : ℕ} {A B : List ℤ} {μ μ1 μ2 : ℕ → ℤ}
    (h1 : Same c [] [] (Out c p A.length) μ μ1) (h1' : ∀ i (hi : i < A.length), ar c.m μ1 59 (p + i) = A[i])
    (h2 : Same c [] [] (Out c (p + A.length) B.length) μ1 μ2)
    (h2' : ∀ i (hi : i < B.length), ar c.m μ2 59 (p + A.length + i) = B[i]) :
    Same c [] [] (Out c p (A ++ B).length) μ μ2 ∧
      ∀ i (hi : i < (A ++ B).length), ar c.m μ2 59 (p + i) = (A ++ B)[i] := by
  refine ⟨(same_mono h1 le_rfl (by simp)).trans (same_mono h2 (by omega) (by simp; omega)), ?_⟩
  intro i hi
  by_cases hiA : i < A.length
  · rw [List.getElem_append_left hiA, same_out h2 (by omega)]; exact h1' i hiA
  · rw [List.getElem_append_right (by omega)]
    have := h2' (i - A.length) (by simp at hi; omega)
    rw [show p + A.length + (i - A.length) = p + i by omega] at this
    exact this
theorem post_one {c : Ctx} (μ : ℕ → ℤ) (q : ℕ) (v : ℤ) :
    Same c [] [] (Out c q [v].length) μ (Function.update μ (cell c.m 59 q) v) ∧
      ∀ i (hi : i < [v].length), ar c.m (Function.update μ (cell c.m 59 q) v) 59 (q + i) = [v][i] := by
  refine ⟨Same.store_extra ⟨q, le_rfl, by simp, rfl⟩ μ v, ?_⟩
  intro i hi
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simp [ar]
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem PB_set {B : ℤ} {σ : State} (h : PB B σ) (x : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B { σ with loc := Function.update σ.loc x v } :=
  ⟨locs_update h.1 x h0 h1, h.2⟩
theorem PB_frame (c : Ctx) (args : List ℤ) (h : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) (μ : ℕ → ℤ)
    (hm : Std c μ) : PB c.B ⟨frame (0 :: args), μ⟩ := by
  refine ⟨frame_bnd _ ?_ c.B_nonneg, hm.1⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨le_rfl, c.B_nonneg⟩
  · exact h a ha
theorem set_v {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T x : ℕ} {e : Expr}
    {Q : State → Prop} (v : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = v) (hT : e.cost + 1 ≤ T)
    (hQ : Q { σ with loc := Function.update σ.loc x v }) : Ends lim P d (.set x e) σ T Q :=
  Ends.set' hs hT (by rw [hv]; exact hQ)
theorem alpha_ok (c : Ctx) (x : AugInstance c.n) (P : Program) (t : ℕ) (ht : t < 2 * n0 x + 1) :
    SpecP c P 0 alphaB [(t : ℤ)] (EM c x) (fun _ => 100)
      (fun μ μ' r => μ' = μ ∧ r = parCode (alpha (G0 x) (M0 x) (eV (n0 x) t))) := by
  intro hargs d μ _ hstd hem
  have hB0 := c.B_nonneg
  have hB1 : (1 : ℤ) ≤ c.B := by have := c.B_ge; omega
  have hPB := PB_frame c _ hargs μ hstd
  have h4 := hstd.2
  have hres := alphaC_eq (G0 x) (M0 x) (eV (n0 x) t)
  rw [← hem.de t ht, ← hem.dO t ht] at hres
  simp only [rDE, rDO] at hres
  have bO := hstd.1 (cell c.m 17 t)
  have bE := hstd.1 (cell c.m 16 t)
  simp only [ar] at hres
  unfold alphaB
  refine Ends.seq' 2 98 (set_v 0 (safeE c hPB _ rfl (by decide)) (by simp) (by decide) ?_) (by norm_num)
  have hPB1 := PB_set hPB 0 (v := 0) le_rfl hB0
  refine Ends.seq' 11 87 (set_v (μ (cell c.m 17 t)) (safeE c hPB1 _ rfl (by decide))
    (val_rdE h4 17 (V 1) t (by simp [Function.update_apply])) (by decide) ?_) (by norm_num)
  have hPB2 := PB_set hPB1 2 bO.1 bO.2
  refine Ends.seq' 11 76 (set_v (μ (cell c.m 16 t)) (safeE c hPB2 _ rfl (by decide))
    (val_rdE h4 16 (V 1) t (by simp [Function.update_apply])) (by decide) ?_) (by norm_num)
  have hPB3 := PB_set hPB2 3 bE.1 bE.2
  refine Ends.ite' 70 ⟨safeE c hPB3 _ rfl (by decide), safeE c hPB3 _ rfl (by decide)⟩ ?_ ?_
    (by decide)
  · intro hc
    simp [Function.update_apply] at hc
    refine Ends.skip' ⟨hstd, by simp, by simp; omega, rfl, ?_⟩
    simp only [Function.update_apply]; simp
    rw [← hres]; unfold alphaC; rw [if_pos hc]
  · intro hc
    simp [Function.update_apply] at hc
    refine Ends.ite' 60 ⟨safeE c hPB3 _ rfl (by decide), safeE c hPB3 _ rfl (by decide)⟩ ?_ ?_
      (by decide)
    · intro hc2
      simp [Function.update_apply] at hc2
      refine Ends.set' (safeE c hPB3 _ rfl (by decide)) (by decide) ⟨hstd, by simp, by simp; omega, rfl, ?_⟩
      simp
      rw [← hres]; unfold alphaC; rw [if_neg hc, if_pos hc2]
    · intro hc2
      simp [Function.update_apply] at hc2
      refine Ends.ite' 50 ⟨safeE c hPB3 _ rfl (by decide), safeE c hPB3 _ rfl (by decide)⟩ ?_ ?_
        (by decide)
      · intro hc3
        simp [Function.update_apply] at hc3
        refine Ends.set' (safeE c hPB3 _ rfl (by decide)) (by decide) ⟨hstd, by simp, by simp; omega, rfl, ?_⟩
        simp
        rw [← hres]; unfold alphaC; rw [if_neg hc, if_neg hc2, if_pos hc3]
      · intro hc3
        simp [Function.update_apply] at hc3
        refine Ends.skip' ⟨hstd, by simp, by simp; omega, rfl, ?_⟩
        simp
        rw [← hres]; unfold alphaC; rw [if_neg hc, if_neg hc2, if_neg (by omega)]
theorem rho_ok (c : Ctx) (x : AugInstance c.n) (P : Program) (y z : ℕ) (hy : y < 2 * n0 x + 1)
    (hz : z < 2 * n0 x + 1) :
    SpecP c P 0 rhoB [(y : ℤ), (z : ℤ)] (EM c x) (fun _ => 200)
      (fun μ μ' r => μ' = μ ∧ r = parCode (rho (G0 x) (M0 x) s(eV (n0 x) y, eV (n0 x) z))) := by
  intro hargs d μ _ hstd hem
  have hB0 := c.B_nonneg
  have hB1 : (1 : ℤ) ≤ c.B := by have := c.B_ge; omega
  have hPB := PB_frame c _ hargs μ hstd
  have h4 := hstd.2
  have hres := rhoC_eq (G0 x) (M0 x) (ar c.m μ rMATE) hem.mate hem.free hy hz
  simp only [rMATE] at hres
  have hN := hem.h5
  have hNB := hem.nB
  have b5 := hstd.1 5
  unfold rhoB
  refine Ends.seq' 3 197 (set_v (n0 x) (safeE c hPB _ rfl (by decide)) (by simp [hN]) (by decide) ?_)
    (by norm_num)
  have hPB1 := PB_set hPB 3 (v := (n0 x : ℤ)) (by positivity) (by omega)
  refine Ends.seq' 2 195 (set_v 0 (safeE c hPB1 _ rfl (by decide)) (by simp) (by decide) ?_)
    (by norm_num)
  have hPB2 := PB_set hPB1 0 (v := 0) le_rfl hB0
  have my := val_rdE (σ := { loc := Function.update (Function.update (frame [0, (y : ℤ), (z : ℤ)]) 3 (n0 x : ℤ)) 0 0, mem := μ }) h4 5 (V 1) y (by simp [Function.update_apply])
  have mz := val_rdE (σ := { loc := Function.update (Function.update (frame [0, (y : ℤ), (z : ℤ)]) 3 (n0 x : ℤ)) 0 0, mem := μ }) h4 5 (V 2) z (by simp [Function.update_apply])
  have fin : ∀ v : ℤ, v = rhoC (n0 x) (ar c.m μ 5) y z → ∀ L : ℕ → ℤ, L 0 = v →
      (0 ≤ v ∧ v ≤ 1) → Std c μ ∧ 0 ≤ L 0 ∧ L 0 ≤ c.B ∧ μ = μ ∧
        L 0 = parCode (rho (G0 x) (M0 x) s(eV (n0 x) y, eV (n0 x) z)) := by
    intro v hv L hL hb
    refine ⟨hstd, by omega, by omega, rfl, by rw [hL, hv, hres]⟩
  refine Ends.ite' 185 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
  · intro c1
    simp [Function.update_apply] at c1
    refine Ends.ite' 175 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
    · intro c2
      simp [Function.update_apply] at c2
      refine Ends.ite' 150 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
      · intro c3
        simp only [Cond.Holds] at c3; rw [my] at c3; simp [Function.update_apply] at c3
        refine Ends.set' (safeE c hPB2 _ rfl (by decide)) (by decide)
          (fin 1 ?_ _ (by simp) (by norm_num))
        unfold rhoC; rw [if_pos c1, if_pos c2, if_pos (by simpa [ar] using c3)]
      · intro c3
        simp only [Cond.Holds] at c3; rw [my] at c3; simp [Function.update_apply] at c3
        refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
        unfold rhoC; rw [if_pos c1, if_pos c2, if_neg (by simpa [ar] using c3)]
    · intro c2
      simp [Function.update_apply] at c2
      refine Ends.ite' 165 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
      · intro c3
        simp [Function.update_apply] at c3
        have c3' : z = n0 x + y := by omega
        refine Ends.ite' 150 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
        · intro c4
          simp only [Cond.Holds] at c4; rw [my] at c4; simp [Function.update_apply] at c4
          refine Ends.set' (safeE c hPB2 _ rfl (by decide)) (by decide)
            (fin 1 ?_ _ (by simp) (by norm_num))
          unfold rhoC; rw [if_pos c1, if_neg (by omega), if_pos c3', if_pos (by simpa [ar] using c4)]
        · intro c4
          simp only [Cond.Holds] at c4; rw [my] at c4; simp [Function.update_apply] at c4
          refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
          unfold rhoC; rw [if_pos c1, if_neg (by omega), if_pos c3', if_neg (by simpa [ar] using c4)]
      · intro c3
        simp [Function.update_apply] at c3
        refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
        unfold rhoC; rw [if_pos c1, if_neg (by omega), if_neg (by omega)]
  · intro c1
    simp [Function.update_apply] at c1
    refine Ends.ite' 175 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
    · intro c2
      simp [Function.update_apply] at c2
      refine Ends.ite' 165 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
      · intro c3
        simp [Function.update_apply] at c3
        have c3' : y = n0 x + z := by omega
        refine Ends.ite' 150 (safeC c hPB2 _ _ rfl) ?_ ?_ (by decide)
        · intro c4
          simp only [Cond.Holds] at c4; rw [mz] at c4; simp [Function.update_apply] at c4
          refine Ends.set' (safeE c hPB2 _ rfl (by decide)) (by decide)
            (fin 1 ?_ _ (by simp) (by norm_num))
          unfold rhoC; rw [if_neg (by omega), if_pos c2, if_pos c3', if_pos (by simpa [ar] using c4)]
        · intro c4
          simp only [Cond.Holds] at c4; rw [mz] at c4; simp [Function.update_apply] at c4
          refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
          unfold rhoC; rw [if_neg (by omega), if_pos c2, if_pos c3', if_neg (by simpa [ar] using c4)]
      · intro c3
        simp [Function.update_apply] at c3
        refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
        unfold rhoC; rw [if_neg (by omega), if_pos c2, if_neg (by omega)]
    · intro c2
      simp [Function.update_apply] at c2
      refine Ends.skip' (fin 0 ?_ _ (by simp) (by norm_num))
      unfold rhoC; rw [if_neg (by omega), if_neg (by omega)]
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
def pcOut (c : Ctx) (μ : ℕ → ℤ) {N0 : ℕ} (rev : Bool) (L : List (ExtV (Fin N0))) : List ℤ :=
  (if rev then L.reverse else L).map (fun v => ar c.m μ rINV (extIdx v))
def revC (rev : Bool) : ℤ := if rev then 1 else 0
def pcSpec (c : Ctx) (x : AugInstance c.n) (P : Program) (fuel : ℕ) : Prop :=
  ∀ (s t y z : ℕ) (θ : Parity) (rev : Bool) (p : ℕ) (L : List (ExtV (Fin (n0 x)))),
    s < 2 * n0 x + 1 → t < 2 * n0 x + 1 → y < 2 * n0 x + 1 → z < 2 * n0 x + 1 →
    SpecP c P (2 * L.length) pcB [(s : ℤ), (t : ℤ), parCode θ, (y : ℤ), (z : ℤ), revC rev, (p : ℤ)]
      (fun μ => EM c x μ ∧
        pcG (G0 x) (M0 x) (par2 c x μ) (ori2 c x μ) fuel (eV (n0 x) s) (eV (n0 x) t) θ
          (eV (n0 x) y, eV (n0 x) z) = some L ∧ (p : ℤ) + L.length ≤ c.B)
      (fun _ => 1000 * (2 * L.length - 1))
      (fun μ μ' r => pcPost c p (pcOut c μ rev L) μ μ' r)
theorem pcOut_same {c : Ctx} {μ μ' : ℕ → ℤ} {p l : ℕ} (hs : Same c [] [] (Out c p l) μ μ')
    {N0 : ℕ} (rev : Bool) (L : List (ExtV (Fin N0))) : pcOut c μ' rev L = pcOut c μ rev L := by
  unfold pcOut
  congr 1; funext v; exact same_ar hs (by norm_num [rINV]) (by norm_num [rINV]) _
theorem wr_v {c : Ctx} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {r : ℕ} {e v : Expr}
    {Q : State → Prop} (hPB : PB c.B σ) (h4 : σ.mem 4 = BASE c.m) (hr : r < 64) (i : ℕ)
    (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B) (w : ℤ) (hw : v.val σ = w)
    (hsafe : ((A r e).faOK && decide (cmx (A r e) ≤ 2048) && v.faOK && decide (cmx v ≤ 2048)) = true)
    (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : Q { σ with mem := Function.update σ.mem (cell c.m r i) w }) :
    Ends c.lim P d (wr r e v) σ T Q := by
  have hs := safeC c hPB _ _ hsafe
  unfold wr
  refine Ends.store' hs.1 hs.2 (by rw [val_A h4 r e i hi]; exact c.addr hr hiB) hT ?_
  rw [val_A h4 r e i hi, hw, Int.toNat_natCast]; exact hQ
theorem args_ok (c : Ctx) (x : AugInstance c.n) {μ : ℕ → ℤ} (hEM : EM c x μ) {s t y z p : ℕ}
    (θ : Parity) (rev : Bool) (hs : s < 2 * n0 x + 1) (ht : t < 2 * n0 x + 1) (hy : y < 2 * n0 x + 1)
    (hz : z < 2 * n0 x + 1) (hp : (p : ℤ) ≤ c.B) :
    ∀ a ∈ [(s : ℤ), (t : ℤ), parCode θ, (y : ℤ), (z : ℤ), revC rev, (p : ℤ)], 0 ≤ a ∧ a ≤ c.B := by
  have := hEM.nB
  have := parCode_nonneg θ
  have := parCode_le θ
  have : 0 ≤ revC rev ∧ revC rev ≤ 1 := by unfold revC; split_ifs <;> norm_num
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> constructor <;> first | positivity | omega
theorem pc_call {c : Ctx} {x : AugInstance c.n} {P : Program} {fuel : ℕ} (hS : pcSpec c x P fuel)
    (hp : P[81]? = some pcB) {d : ℕ} {σ : State} {argsE : List Expr} {xv : ℕ} {Q : State → Prop}
    {TT : ℕ} (s t y z : ℕ) (θ : Parity) (rev : Bool) (p : ℕ) (L : List (ExtV (Fin (n0 x))))
    (hs : s < 2 * n0 x + 1) (ht : t < 2 * n0 x + 1) (hy : y < 2 * n0 x + 1) (hz : z < 2 * n0 x + 1)
    (hd : d + 1 + 2 * L.length ≤ c.lim.depth)
    (hPB : PB c.B σ) (hstd : Std c σ.mem) (hEM : EM c x σ.mem)
    (hsafe : (argsE.all (fun e => e.faOK && decide (cmx e ≤ 2048))) = true)
    (hvals : argsE.map (·.val σ) = [(s : ℤ), (t : ℤ), parCode θ, (y : ℤ), (z : ℤ), revC rev, (p : ℤ)])
    (hpc : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) s) (eV (n0 x) t) θ
          (eV (n0 x) y, eV (n0 x) z) = some L)
    (hpB : (p : ℤ) + L.length ≤ c.B)
    (hc : (argsE.map Expr.cost).sum ≤ 60)
    (hT : 63 + 1000 * (2 * L.length - 1) ≤ TT)
    (hQ : ∀ μ' r, Std c μ' → 0 ≤ r → r ≤ c.B → pcPost c p (pcOut c σ.mem rev L) σ.mem μ' r →
      Q ⟨Function.update σ.loc xv r, μ'⟩) :
    Ends c.lim P d (.call 81 (C 0 :: argsE) xv) σ TT Q := by
  have hL0 : (0 : ℤ) ≤ L.length := by positivity
  exact SpecP.call (hS s t y z θ rev p L hs ht hy hz) hp (by omega) (by omega) (safeL c hPB argsE hsafe)
    hvals (args_ok c x hEM θ rev hs ht hy hz (by omega)) hstd ⟨hEM, hpc, hpB⟩ hQ (by omega)
def Qf (c : Ctx) (μ : ℕ → ℤ) (p : ℕ) (out : List ℤ) : State → Prop := fun σ' =>
  Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ pcPost c p out μ σ'.mem (σ'.loc 0)
theorem pc_two {c : Ctx} {x : AugInstance c.n} {P : Program} {fuel : ℕ} (hS : pcSpec c x P fuel)
    (hp : P[81]? = some pcB) {d : ℕ} {σ : State} (s1 t1 s2 t2 p : ℕ) (ρ : Parity)
    (L1 L2 : List (ExtV (Fin (n0 x))))
    (hs1 : s1 < 2 * n0 x + 1) (ht1 : t1 < 2 * n0 x + 1) (hs2 : s2 < 2 * n0 x + 1)
    (ht2 : t2 < 2 * n0 x + 1)
    (hl9 : σ.loc 9 = parCode ρ) (hl10 : σ.loc 10 = s1) (hl11 : σ.loc 11 = t1) (hl12 : σ.loc 12 = s2)
    (hl13 : σ.loc 13 = t2) (hl7 : σ.loc 7 = p)
    (hd1 : d + 1 + 2 * L1.length ≤ c.lim.depth) (hd2 : d + 1 + 2 * L2.length ≤ c.lim.depth)
    (hPB : PB c.B σ) (hstd : Std c σ.mem) (hEM : EM c x σ.mem)
    (hpc1 : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) s1) (eV (n0 x) t1) ρ
      (ori2 c x σ.mem (eV (n0 x) t1)) = some L1)
    (hpc2 : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) s2) (eV (n0 x) t2) ρ
      (ori2 c x σ.mem (eV (n0 x) t2)) = some L2)
    (hpB : (p : ℤ) + L1.length + L2.length ≤ c.B) :
    Ends c.lim P d pcTwo σ (126 + 1000 * (2 * L1.length - 1) + 1000 * (2 * L2.length - 1))
      (Qf c σ.mem p (pcOut c σ.mem false L1 ++ pcOut c σ.mem true L2)) := by
  have h4 := hstd.2
  obtain ⟨⟨o1a, o1b⟩, ⟨o1c, o1d⟩⟩ := hEM.ori t1 ht1
  obtain ⟨⟨o2a, o2b⟩, ⟨o2c, o2d⟩⟩ := hEM.ori t2 ht2
  rw [ori2_eV ht1] at hpc1
  rw [ori2_eV ht2] at hpc2
  have hL1 : (0 : ℤ) ≤ L1.length := by positivity
  have hL2 : (0 : ℤ) ≤ L2.length := by positivity
  unfold pcTwo
  refine Ends.seq' (63 + 1000 * (2 * L1.length - 1)) (63 + 1000 * (2 * L2.length - 1)) ?_ (by omega)
  refine pc_call hS hp s1 t1 (ar c.m σ.mem rORIY t1).toNat (ar c.m σ.mem rORIZ t1).toNat ρ false p L1
    hs1 ht1 (by omega) (by omega) hd1 hPB hstd hEM rfl ?_ hpc1 (by omega) (by decide) le_rfl ?_
  · simp only [List.map_cons, List.map_nil, val_V, val_C, hl10, hl11, hl9, hl7, revC]
    rw [val_rdE h4 41 (V 11) t1 (by simp [hl11]), val_rdE h4 42 (V 11) t1 (by simp [hl11])]
    simp [rORIY, rORIZ]; exact ⟨o1a, o1c⟩
  intro μ1 r1 hstd1 hr0 hrB ⟨hr1, hsame1, hout1⟩
  have hEM1 := hEM.of_same hsame1
  have hPB1 : PB c.B ⟨Function.update σ.loc 14 r1, μ1⟩ := ⟨locs_update hPB.1 14 hr0 hrB, hstd1.1⟩
  have e41 := same_ar hsame1 (r := 41) (by norm_num) (by norm_num)
  have e42 := same_ar hsame1 (r := 42) (by norm_num) (by norm_num)
  simp only [pcOut, if_false, List.length_map] at hr1
  refine pc_call hS hp s2 t2 (ar c.m σ.mem rORIY t2).toNat (ar c.m σ.mem rORIZ t2).toNat ρ true
    (p + L1.length) L2 hs2 ht2 (by omega) (by omega) hd2 hPB1 hstd1 hEM1 rfl ?_ ?_ (by push_cast; omega)
    (by decide) le_rfl ?_
  · simp only [List.map_cons, List.map_nil, val_V, val_C, Function.update_apply, revC]
    simp only [show (12 : ℕ) ≠ 14 by norm_num, show (13 : ℕ) ≠ 14 by norm_num,
      show (9 : ℕ) ≠ 14 by norm_num, if_false, if_true, hl12, hl13, hl9, hr1]
    rw [val_rdE hstd1.2 41 (V 13) t2 (by simp [hl13]), val_rdE hstd1.2 42 (V 13) t2 (by simp [hl13])]
    simp [rORIY, rORIZ, e41, e42]; exact ⟨o2a, o2c⟩
  · show pcG (G0 x) (M0 x) (par2 c x μ1) (ori2 c x μ1) fuel _ _ _ _ = _
    rw [par2_same hsame1, ori2_same hsame1]; exact hpc2
  intro μ2 r2 hstd2 hr0' hrB' ⟨hr2, hsame2, hout2⟩
  rw [pcOut_same hsame1] at hsame2 hout2 hr2
  refine ⟨hstd2, by simpa using hr0', by simpa using hrB', ?_⟩
  have hl1 : (pcOut c σ.mem false L1).length = L1.length := by simp [pcOut]
  rw [← hl1] at hsame2 hout2
  obtain ⟨hA, hB⟩ := post_append hsame1 hout1 hsame2 hout2
  refine ⟨?_, hA, hB⟩
  simp only [Function.update_self, hr2, List.length_append, hl1]
  simp [pcOut]; ring
theorem pc_zero (c : Ctx) (x : AugInstance c.n) (P : Program) : pcSpec c x P 0 := by
  intro s t y z θ rev p L _ _ _ _ _ d μ _ _ hpre
  obtain ⟨_, hpc, _⟩ := hpre
  simp [pcG] at hpc
theorem pcOut_snoc (c : Ctx) (μ : ℕ → ℤ) {N0 : ℕ} (L : List (ExtV (Fin N0))) (v : ExtV (Fin N0)) :
    pcOut c μ false (L ++ [v]) = pcOut c μ false L ++ [ar c.m μ rINV (extIdx v)] ∧
    pcOut c μ true (L ++ [v]) = [ar c.m μ rINV (extIdx v)] ++ pcOut c μ true L := by
  simp [pcOut]
theorem pcOut_two (c : Ctx) (μ : ℕ → ℤ) {N0 : ℕ} (Y Z : List (ExtV (Fin N0))) :
    pcOut c μ false (Y ++ Z.reverse) = pcOut c μ false Y ++ pcOut c μ true Z ∧
    pcOut c μ true (Y ++ Z.reverse) = pcOut c μ false Z ++ pcOut c μ true Y := by
  simp [pcOut]
theorem pcOut_len (c : Ctx) (μ : ℕ → ℤ) {N0 : ℕ} (rev : Bool) (L : List (ExtV (Fin N0))) :
    (pcOut c μ rev L).length = L.length := by
  unfold pcOut; split_ifs <;> simp
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem pc_leaf {c : Ctx} {P : Program} {d : ℕ} {σ : State} (hPB : PB c.B σ) (hstd : Std c σ.mem)
    (t p : ℕ) (hl2 : σ.loc 2 = t) (hl7 : σ.loc 7 = p) (hpB : (p : ℤ) + 1 ≤ c.B) :
    Ends c.lim P d pcLeaf σ 40 (Qf c σ.mem p [ar c.m σ.mem rINV t]) := by
  have h4 := hstd.2
  have bv := hstd.1 (cell c.m 4 t)
  unfold pcLeaf
  refine Ends.seq' 20 20 (wr_v hPB h4 (by norm_num) p (by simp [hl7]) (by omega) (ar c.m σ.mem 4 t)
    (val_rdE h4 4 (V 2) t (by simp [hl2])) rfl (by decide) ?_) (by norm_num)
  have hPBs : PB c.B ⟨σ.loc, Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩ :=
    ⟨hPB.1, (Std.store_arr hstd bv.1 bv.2).1⟩
  refine set_v ((p : ℤ) + 1) (safeE c hPBs (addE (V 7) (C 1)) rfl (by decide))
    (by simp [hl7]) (by decide) ?_
  have hp0 : (0 : ℤ) ≤ p := by positivity
  refine ⟨Std.store_arr hstd bv.1 bv.2, by simp; omega, by simp; omega, ?_⟩
  obtain ⟨h1, h2⟩ := post_one (c := c) σ.mem p (ar c.m σ.mem 4 t)
  exact ⟨by simp, h1, h2⟩
theorem pc_alpha {c : Ctx} {x : AugInstance c.n} {P : Program} {fuel : ℕ} (hS : pcSpec c x P fuel)
    (hp : P[81]? = some pcB) {d : ℕ} {σ : State} (s t p : ℕ) (θ : Parity) (rev : Bool)
    (L' : List (ExtV (Fin (n0 x)))) (hs : s < 2 * n0 x + 1) (ht : t < 2 * n0 x + 1)
    (hl1 : σ.loc 1 = s) (hl2 : σ.loc 2 = t) (hl3 : σ.loc 3 = parCode θ) (hl6 : σ.loc 6 = revC rev)
    (hl7 : σ.loc 7 = p) (hPB : PB c.B σ) (hstd : Std c σ.mem) (hEM : EM c x σ.mem)
    (hd : d + 1 + 2 * L'.length ≤ c.lim.depth)
    (hpc : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) s)
      (par2 c x σ.mem (eV (n0 x) t)) θ.flip (ori2 c x σ.mem (par2 c x σ.mem (eV (n0 x) t))) = some L')
    (hpB : (p : ℤ) + L'.length + 1 ≤ c.B) :
    Ends c.lim P d pcAlpha σ (1000 * (2 * L'.length - 1) + 200)
      (Qf c σ.mem p (pcOut c σ.mem rev (L' ++ [eV (n0 x) t]))) := by
  have h4 := hstd.2
  have hnB := hEM.nB
  obtain ⟨hpt0, hptB⟩ := hEM.par t ht
  have hpt : (ar c.m σ.mem rPAR2 t).toNat < 2 * n0 x + 1 := by omega
  obtain ⟨⟨o1a, o1b⟩, ⟨o1c, o1d⟩⟩ := hEM.ori _ hpt
  rw [par2_eV ht, ori2_eV hpt] at hpc
  have hv := hstd.1 (cell c.m 4 t)
  have hL0 : (0 : ℤ) ≤ L'.length := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  unfold pcAlpha
  refine Ends.seq' 11 (1000 * (2 * L'.length - 1) + 189)
    (set_v (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ) (safeE c hPB _ rfl (by decide)) ?_ (by decide) ?_) (by omega)
  · rw [val_rdE h4 36 (V 2) t (by simp [hl2]), Int.toNat_of_nonneg hpt0]; rfl
  have hPB1 := PB_set hPB 9 (v := (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ)) (by positivity) (by omega)
  cases rev
  · 
    refine Ends.ite' (1000 * (2 * L'.length - 1) + 180) (safeC c hPB1 _ _ rfl) (fun _ => ?_)
      (fun hc => absurd (by simp [Function.update_apply, hl6, revC]) hc) (by simp [V, C, Expr.cost]; omega)
    unfold pcAF
    refine Ends.seq' (63 + 1000 * (2 * L'.length - 1)) 40 ?_ (by omega)
    refine pc_call hS hp s _ (ar c.m σ.mem rORIY (ar c.m σ.mem rPAR2 t).toNat).toNat
      (ar c.m σ.mem rORIZ (ar c.m σ.mem rPAR2 t).toNat).toNat θ.flip false p L' hs hpt (by omega) (by omega) hd hPB1 hstd hEM rfl
      ?_ hpc (by omega) (by decide) le_rfl ?_
    · have v41 : (rdE 41 (V 9)).val ⟨Function.update σ.loc 9
          (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), σ.mem⟩ =
          ar c.m σ.mem 41 (ar c.m σ.mem rPAR2 t).toNat :=
        val_rdE (σ := ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), σ.mem⟩)
          h4 41 (V 9) _ (by simp)
      have v42 : (rdE 42 (V 9)).val ⟨Function.update σ.loc 9
          (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), σ.mem⟩ =
          ar c.m σ.mem 42 (ar c.m σ.mem rPAR2 t).toNat :=
        val_rdE (σ := ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), σ.mem⟩)
          h4 42 (V 9) _ (by simp)
      simp only [List.map_cons, List.map_nil]
      rw [v41, v42]
      simp only [val_V, val_C, Function.update_apply, revC]
      simp only [show (1 : ℕ) ≠ 9 by norm_num, show (3 : ℕ) ≠ 9 by norm_num,
        show (7 : ℕ) ≠ 9 by norm_num, if_false, if_true, hl1, hl3, hl7, parCode_flip]
      simp [subE, Expr.val, Op.eval, hl3, rORIY, rORIZ]
      exact ⟨o1a, o1c⟩
    intro μ1 r1 hstd1 hr0 hrB ⟨hr1, hsame1, hout1⟩
    rw [pcOut_len] at hr1
    have hPB2 : PB c.B ⟨Function.update (Function.update σ.loc 9
        (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ)) 12 r1, μ1⟩ := ⟨locs_update hPB1.1 12 hr0 hrB, hstd1.1⟩
    have e4 := same_ar hsame1 (r := 4) (by norm_num) (by norm_num) t
    refine Ends.seq' 20 20 (wr_v hPB2 hstd1.2 (by norm_num) (p + L'.length) (by simp [hr1])
      (by push_cast; omega) (ar c.m σ.mem 4 t) ?_ rfl (by decide) ?_) (by norm_num)
    · rw [val_rdE hstd1.2 4 (V 2) t (by simp [Function.update_apply, hl2]), e4]
    have hPBs : PB c.B ⟨Function.update (Function.update σ.loc 9
        (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ)) 12 r1,
        Function.update μ1 (cell c.m 59 (p + L'.length)) (ar c.m σ.mem 4 t)⟩ :=
      ⟨hPB2.1, (Std.store_arr hstd1 hv.1 hv.2).1⟩
    refine set_v (r1 + 1) (safeE c hPBs (addE (V 12) (C 1)) rfl (by decide))
      (by simp) (by decide) ?_
    refine ⟨Std.store_arr hstd1 hv.1 hv.2, by simp; omega, by simp; push_cast at hr1; omega, ?_⟩
    have hlen := pcOut_len c σ.mem false L'
    obtain ⟨h1, h2⟩ := post_one (c := c) μ1 (p + (pcOut c σ.mem false L').length) (ar c.m σ.mem 4 t)
    obtain ⟨hA, hB⟩ := post_append hsame1 hout1 h1 h2
    rw [(pcOut_snoc c σ.mem L' (eV (n0 x) t)).1]
    rw [hlen] at hA hB
    refine ⟨?_, ?_, ?_⟩
    · simp [hr1, pcOut_len]; ring
    · convert hA using 4; simp [extIdx_eV ht, rINV]
    · intro i hi
      convert hB i (by simpa [pcOut_len] using hi) using 2; simp [extIdx_eV ht, rINV]
  · 
    refine Ends.ite' (1000 * (2 * L'.length - 1) + 180) (safeC c hPB1 _ _ rfl)
      (fun hc => absurd hc (by simp [Function.update_apply, hl6, revC])) (fun _ => ?_) (by simp [V, C, Expr.cost]; omega)
    unfold pcAR
    refine Ends.seq' 20 (63 + 1000 * (2 * L'.length - 1)) (wr_v hPB1 h4 (by norm_num) p
      (by simp [hl7]) (by omega) (ar c.m σ.mem 4 t) ?_ rfl (by decide) ?_) (by omega)
    · exact val_rdE (σ := ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), σ.mem⟩)
        h4 4 (V 2) t (by simp [Function.update_apply, hl2])
    obtain ⟨h1, h2⟩ := post_one (c := c) σ.mem p (ar c.m σ.mem 4 t)
    have hEM1 := hEM.of_same h1
    have hstd1 := Std.store_arr hstd hv.1 hv.2 (r := 59) (i := p)
    have e41 := same_ar h1 (r := 41) (by norm_num) (by norm_num)
    have e42 := same_ar h1 (r := 42) (by norm_num) (by norm_num)
    have hPB2 : PB c.B ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ),
        Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩ := ⟨hPB1.1, hstd1.1⟩
    refine pc_call hS hp s _ (ar c.m σ.mem rORIY (ar c.m σ.mem rPAR2 t).toNat).toNat
      (ar c.m σ.mem rORIZ (ar c.m σ.mem rPAR2 t).toNat).toNat θ.flip true (p + 1) L' hs hpt (by omega) (by omega) hd hPB2 hstd1
      hEM1 rfl ?_ ?_ (by push_cast; omega) (by decide) le_rfl ?_
    · have v41 : (rdE 41 (V 9)).val ⟨Function.update σ.loc 9
          (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩ =
          ar c.m σ.mem 41 (ar c.m σ.mem rPAR2 t).toNat := by
        rw [val_rdE (σ := ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ),
          Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩) hstd1.2 41 (V 9) (ar c.m σ.mem rPAR2 t).toNat (by simp), e41]
      have v42 : (rdE 42 (V 9)).val ⟨Function.update σ.loc 9
          (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ), Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩ =
          ar c.m σ.mem 42 (ar c.m σ.mem rPAR2 t).toNat := by
        rw [val_rdE (σ := ⟨Function.update σ.loc 9 (((ar c.m σ.mem rPAR2 t).toNat : ℕ) : ℤ),
          Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)⟩) hstd1.2 42 (V 9) (ar c.m σ.mem rPAR2 t).toNat (by simp), e42]
      simp only [List.map_cons, List.map_nil]
      rw [v41, v42]
      simp only [val_V, val_C, Function.update_apply, revC]
      simp only [show (1 : ℕ) ≠ 9 by norm_num, show (3 : ℕ) ≠ 9 by norm_num,
        show (7 : ℕ) ≠ 9 by norm_num, if_false, if_true, hl1, hl3, hl7, parCode_flip]
      simp [subE, addE, Expr.val, Op.eval, hl3, hl7, rORIY, rORIZ]
      exact ⟨o1a, o1c⟩
    · show pcG (G0 x) (M0 x) (par2 c x _) (ori2 c x _) fuel _ _ _ _ = _
      rw [par2_same h1, ori2_same h1]; exact hpc
    intro μ2 r2 hstd2 hr0 hrB ⟨hr2, hsame2, hout2⟩
    rw [pcOut_same h1] at hsame2 hout2 hr2
    rw [pcOut_len] at hr2
    refine ⟨hstd2, by simpa using hr0, by simpa using hrB, ?_⟩
    have hsame2' : Same c [] [] (Out c (p + [ar c.m σ.mem 4 t].length)
        (pcOut c σ.mem true L').length) (Function.update σ.mem (cell c.m 59 p) (ar c.m σ.mem 4 t)) μ2 := by
      simpa using hsame2
    have hout2' : ∀ i (hi : i < (pcOut c σ.mem true L').length),
        ar c.m μ2 59 (p + [ar c.m σ.mem 4 t].length + i) = (pcOut c σ.mem true L')[i] := by
      simpa using hout2
    obtain ⟨hA, hB⟩ := post_append h1 h2 hsame2' hout2'
    rw [(pcOut_snoc c σ.mem L' (eV (n0 x) t)).2]
    refine ⟨?_, ?_, ?_⟩
    · simp [hr2, pcOut_len]; ring
    · convert hA using 4; simp [extIdx_eV ht, rINV]
    · intro i hi
      convert hB i (by simpa [pcOut_len] using hi) using 2; simp [extIdx_eV ht, rINV]
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem pc_else {c : Ctx} {x : AugInstance c.n} {P : Program} {fuel : ℕ} (hS : pcSpec c x P fuel)
    (hp : P[81]? = some pcB) (hp83 : P[83]? = some rhoB) {d : ℕ} {σ : State} (s t y z p : ℕ)
    (rev : Bool) (Y Z : List (ExtV (Fin (n0 x)))) (hs : s < 2 * n0 x + 1) (ht : t < 2 * n0 x + 1)
    (hy : y < 2 * n0 x + 1) (hz : z < 2 * n0 x + 1)
    (hl1 : σ.loc 1 = s) (hl2 : σ.loc 2 = t) (hl4 : σ.loc 4 = y) (hl5 : σ.loc 5 = z)
    (hl6 : σ.loc 6 = revC rev) (hl7 : σ.loc 7 = p) (hPB : PB c.B σ) (hstd : Std c σ.mem)
    (hEM : EM c x σ.mem) (hd : d + 2 * (Y.length + Z.length) ≤ c.lim.depth) (hY1 : 1 ≤ Y.length)
    (hZ1 : 1 ≤ Z.length)
    (hY : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) s) (eV (n0 x) y)
      (rho (G0 x) (M0 x) s(eV (n0 x) y, eV (n0 x) z)) (ori2 c x σ.mem (eV (n0 x) y)) = some Y)
    (hZ : pcG (G0 x) (M0 x) (par2 c x σ.mem) (ori2 c x σ.mem) fuel (eV (n0 x) t) (eV (n0 x) z)
      (rho (G0 x) (M0 x) s(eV (n0 x) y, eV (n0 x) z)) (ori2 c x σ.mem (eV (n0 x) z)) = some Z)
    (hpB : (p : ℤ) + Y.length + Z.length ≤ c.B) :
    Ends c.lim P d pcElse σ (400 + 1000 * (2 * Y.length - 1) + 1000 * (2 * Z.length - 1))
      (Qf c σ.mem p (pcOut c σ.mem rev (Y ++ Z.reverse))) := by
  have hnB := hEM.nB
  have hB0 := c.B_nonneg
  unfold pcElse
  refine Ends.seq' 205 (195 + 1000 * (2 * Y.length - 1) + 1000 * (2 * Z.length - 1)) ?_ (by omega)
  refine SpecP.call (rho_ok c x P y z hy hz) hp83 (by omega) (by omega) (safeL c hPB [V 4, V 5] rfl)
    (by simp [hl4, hl5]) (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> constructor <;> first | positivity | omega) hstd hEM ?_
    (by simp [Expr.cost, V])
  intro μ' r hstd' hr0 hrB ⟨hμ, hr⟩
  subst hμ
  have P9 := PB_set hPB 9 hr0 hrB
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hz0 : (0 : ℤ) ≤ z := by positivity
  have hs0 : (0 : ℤ) ≤ s := by positivity
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have hd1 : d + 1 + 2 * Y.length ≤ c.lim.depth := by omega
  have hd2 : d + 1 + 2 * Z.length ≤ c.lim.depth := by omega
  cases rev
  · refine Ends.seq' 20 (126 + 1000 * (2 * Y.length - 1) + 1000 * (2 * Z.length - 1)) ?_ (by omega)
    refine Ends.ite' 15 (safeC c P9 _ _ rfl) (fun _ => ?_)
      (fun hc => absurd hc (by simp [Function.update_apply, hl6, revC])) (by simp [Expr.cost, V, C])
    refine Ends.seq' 2 13 (set_v s trivial (by simp [Function.update_apply, hl1]) (by decide) ?_)
      (by norm_num)
    refine Ends.seq' 2 11 (set_v y trivial (by simp [Function.update_apply, hl4]) (by decide) ?_)
      (by norm_num)
    refine Ends.seq' 2 9 (set_v t trivial (by simp [Function.update_apply, hl2]) (by decide) ?_)
      (by norm_num)
    refine set_v z trivial (by simp [Function.update_apply, hl5]) (by decide) ?_
    have P13 := PB_set (PB_set (PB_set (PB_set P9 10 hs0 (by omega)) 11 hy0 (by omega))
      12 ht0 (by omega)) 13 hz0 (by omega)
    refine Ends.mono' (pc_two hS hp s y t z p _ Y Z hs hy ht hz (by simp [hr]) (by simp)
      (by simp) (by simp) (by simp) (by simp [hl7]) hd1 hd2 P13 hstd' hEM hY hZ (by omega)) le_rfl ?_
    intro σ' h
    rwa [(pcOut_two c σ.mem Y Z).1]
  · refine Ends.seq' 20 (126 + 1000 * (2 * Y.length - 1) + 1000 * (2 * Z.length - 1)) ?_ (by omega)
    refine Ends.ite' 15 (safeC c P9 _ _ rfl)
      (fun hc => absurd hc (by simp [Function.update_apply, hl6, revC])) (fun _ => ?_)
      (by simp [Expr.cost, V, C])
    refine Ends.seq' 2 13 (set_v t trivial (by simp [Function.update_apply, hl2]) (by decide) ?_)
      (by norm_num)
    refine Ends.seq' 2 11 (set_v z trivial (by simp [Function.update_apply, hl5]) (by decide) ?_)
      (by norm_num)
    refine Ends.seq' 2 9 (set_v s trivial (by simp [Function.update_apply, hl1]) (by decide) ?_)
      (by norm_num)
    refine set_v y trivial (by simp [Function.update_apply, hl4]) (by decide) ?_
    have P13 := PB_set (PB_set (PB_set (PB_set P9 10 ht0 (by omega)) 11 hz0 (by omega))
      12 hs0 (by omega)) 13 hy0 (by omega)
    refine Ends.mono' (pc_two hS hp t z s y p _ Z Y ht hz hs hy (by simp [hr]) (by simp)
      (by simp) (by simp) (by simp) (by simp [hl7]) hd2 hd1 P13 hstd' hEM hZ hY (by omega))
      (by omega) ?_
    intro σ' h
    rwa [(pcOut_two c σ.mem Y Z).2]
theorem pc_succ {c : Ctx} {x : AugInstance c.n} {P : Program} {fuel : ℕ}
    (hp : P[81]? = some pcB) (hp82 : P[82]? = some alphaB) (hp83 : P[83]? = some rhoB)
    (hS : pcSpec c x P fuel) : pcSpec c x P (fuel + 1) := by
  intro s t y z θ rev p L hs ht hy hz hargs d μ hd hstd hpre
  obtain ⟨hem, hpc, hpB⟩ := hpre
  have hL1 := pcG_len _ _ _ _ _ _ _ _ _ _ hpc
  have hPB := PB_frame c _ hargs μ hstd
  have hnB := hem.nB
  rw [pcG] at hpc
  unfold pcB
  refine Ends.ite' (1000 * (2 * L.length - 1) - 4) (safeC c hPB _ _ rfl) ?_ ?_
    (by simp [Expr.cost, V]; omega)
  · intro hc
    simp at hc
    have hst : s = t := by exact_mod_cast hc
    subst hst
    rw [if_pos rfl] at hpc
    cases hpc
    refine Ends.mono' (pc_leaf hPB hstd s p (by simp) (by simp) (by simp at hpB; omega))
      (by simp <;> omega) ?_
    intro σ' h
    simpa [pcOut, extIdx_eV hs, Qf] using h
  · intro hc
    simp at hc
    have hst : s ≠ t := fun h => hc (by rw [h])
    rw [if_neg (fun h => hst (eV_inj hs ht h))] at hpc
    refine Ends.seq' 104 (1000 * (2 * L.length - 1) - 108) ?_ (by omega)
    refine SpecP.call (alpha_ok c x P t ht) hp82 (by omega) (by omega) (safeL c hPB [V 2] rfl)
      (by simp) (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha; exact ⟨by positivity, by omega⟩) hstd hem ?_ (by simp [Expr.cost, V])
    intro μ' r hstd' hr0 hrB ⟨hμ, hr⟩
    subst hμ
    have P8 := PB_set hPB 8 hr0 hrB
    refine Ends.ite' (1000 * (2 * L.length - 1) - 112) (safeC c P8 _ _ rfl) ?_ ?_
      (by simp [Expr.cost, V]; omega)
    · intro hc2
      simp [Function.update_apply] at hc2
      have hθ : θ = alpha (G0 x) (M0 x) (eV (n0 x) t) := parCode_inj (by rw [hc2, hr])
      rw [if_pos hθ] at hpc
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp hpc
      simp only [List.length_append, List.length_singleton] at hd hpB ⊢
      refine Ends.mono' (pc_alpha hS hp s t p θ rev L' hs ht (by simp) (by simp) (by simp)
        (by simp) (by simp) P8 hstd' hem (by omega) hL' (by push_cast at hpB ⊢; omega))
        (by omega) (fun _ h => h)
    · intro hc2
      simp [Function.update_apply] at hc2
      have hθ : θ ≠ alpha (G0 x) (M0 x) (eV (n0 x) t) := fun h => hc2 (by rw [h, hr])
      rw [if_neg hθ] at hpc
      split at hpc
      · rename_i Y Z hY hZ
        injection hpc with hpc
        subst hpc
        have hY1 := pcG_len _ _ _ _ _ _ _ _ _ _ hY
        have hZ1 := pcG_len _ _ _ _ _ _ _ _ _ _ hZ
        simp only [List.length_append, List.length_reverse] at hd hpB ⊢
        refine Ends.mono' (pc_else hS hp hp83 s t y z p rev Y Z hs ht hy hz (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) P8 hstd' hem (by omega) hY1 hZ1 hY hZ
          (by push_cast at hpB ⊢; omega)) (by omega) (fun _ h => h)
      · simp at hpc
theorem pc_all {c : Ctx} {x : AugInstance c.n} {P : Program}
    (hp : P[81]? = some pcB) (hp82 : P[82]? = some alphaB) (hp83 : P[83]? = some rhoB) :
    ∀ fuel, pcSpec c x P fuel
  | 0 => pc_zero c x P
  | fuel + 1 => pc_succ hp hp82 hp83 (pc_all hp hp82 hp83 fuel)
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
def loop1B : Stmt :=
  .seq (.call 81 [C 0, rdE 37 (V 2), rdE 38 (V 2), C 1, rdE 39 (V 2), rdE 40 (V 2), C 0,
      addE (V 3) (C 1)] 4)
    (.seq (wr 59 (V 3) (subE (subE (V 4) (V 3)) (C 1))) (.set 3 (V 4)))
def loop2B : Stmt := .store (addE (V 5) (V 6)) (rdE 59 (V 6))
def mainB : Stmt :=
  .seq (.set 1 (hdE 14)) (.seq (wr 59 (C 0) (V 1)) (.seq (.set 3 (C 1))
    (.seq (forL 2 (C 0) (V 1) loop1B)
    (.seq (.set 5 (addE (mulE (C 3) (hdE 3)) (C 2)))
    (.seq (forL 6 (C 0) (V 3) loop2B) (.set 0 (C 0)))))))
def bodies : List (ℕ × Stmt) := [(80, mainB), (81, pcB), (82, alphaB), (83, rhoB)]
section lists
variable {α : Type}
def encK (ND : ℕ) (g : α → ℤ) (Ls : List (List α)) (k : ℕ) : List ℤ :=
  (ND : ℤ) :: (Ls.take k).flatMap (fun L => (L.length : ℤ) :: L.map g)
theorem encK_succ (ND : ℕ) (g : α → ℤ) (Ls : List (List α)) (k : ℕ) (hk : k < Ls.length) :
    encK ND g Ls (k + 1) = encK ND g Ls k ++ ((Ls[k].length : ℤ) :: Ls[k].map g) := by
  unfold encK
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.flatMap_append, List.cons_append]
  simp
theorem flatMap_len (g : α → ℤ) : ∀ Ls : List (List α),
    (Ls.flatMap (fun L => (L.length : ℤ) :: L.map g)).length = (Ls.map List.length).sum + Ls.length
  | [] => by simp
  | L :: Ls => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
      flatMap_len g Ls, List.map_cons, List.sum_cons]
    ring
theorem encK_len_le (ND : ℕ) (g : α → ℤ) (Ls : List (List α)) (k : ℕ) :
    (encK ND g Ls k).length ≤ 1 + (Ls.map List.length).sum + Ls.length := by
  have h := congrArg (fun l => (l.flatMap (fun L => (L.length : ℤ) :: L.map g)).length)
    (List.take_append_drop k Ls)
  simp only [List.flatMap_append, List.length_append] at h
  simp only [encK, List.length_cons]
  have := flatMap_len g Ls
  omega
theorem len_le_sum : ∀ Ls : List (List α), (∀ L ∈ Ls, 1 ≤ L.length) →
    Ls.length ≤ (Ls.map List.length).sum
  | [], _ => by simp
  | L :: Ls, h => by
    have := len_le_sum Ls (fun L' hL' => h L' (by simp [hL']))
    have := h L (by simp)
    simp; omega
theorem mem_le_sum : ∀ (Ls : List (List α)) (L : List α), L ∈ Ls → L.length ≤ (Ls.map List.length).sum
  | [], _, h => by simp at h
  | L' :: Ls, L, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := mem_le_sum Ls L h; omega
theorem sum_getD : ∀ Ls : List (List α),
    ∑ j ∈ Finset.range Ls.length, (Ls.getD j []).length = (Ls.map List.length).sum
  | [] => by simp
  | L :: Ls => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_getD Ls, List.map_cons, List.sum_cons]
    ring
end lists
theorem encPaths_eq {n : ℕ} (x : AugInstance n) (g : ExtV (Fin (n0 x)) → ℤ)
    (hg : ∀ w : Fin (n0 x), g (.orig w) = ((il x w : ℕ) : ℤ)) :
    ∀ Ls : List (List (ExtV (Fin (n0 x)))), (∀ L ∈ Ls, ∀ v ∈ L, ∃ w, v = .orig w) →
      (Ls.map (·.filterMap (unOrig x))).flatMap
          (fun l => (l.length : ℤ) :: l.map (fun v : Fin n => ((v : ℕ) : ℤ))) =
        Ls.flatMap (fun L => (L.length : ℤ) :: L.map g)
  | [], _ => by simp
  | L :: Ls, h => by
    have h1 := filterMap_unOrig x g hg L (h L (by simp))
    have h2 := encPaths_eq x g hg Ls (fun L' hL' => h L' (by simp [hL']))
    simp only [List.map_cons, List.flatMap_cons, h1.1, h1.2, h2]
theorem block_ok {c : Ctx} {μ σm μ1 : ℕ → ℤ} {A out : List ℤ} (v : ℤ)
    (h0 : Same c [] [] (Out c 0 A.length) μ σm) (h0' : ∀ i (hi : i < A.length), ar c.m σm 59 i = A[i])
    (h1 : Same c [] [] (Out c (A.length + 1) out.length) σm μ1)
    (h1' : ∀ i (hi : i < out.length), ar c.m μ1 59 (A.length + 1 + i) = out[i]) :
    Same c [] [] (Out c 0 (A ++ v :: out).length) μ (Function.update μ1 (cell c.m 59 A.length) v) ∧
      ∀ i (hi : i < (A ++ v :: out).length),
        ar c.m (Function.update μ1 (cell c.m 59 A.length) v) 59 i = (A ++ v :: out)[i] := by
  refine ⟨((same_mono h0 le_rfl (by simp)).trans (same_mono h1 (by omega) (by simp; omega))).trans
    (Same.store_extra ⟨A.length, by omega, by simp, rfl⟩ _ _), ?_⟩
  intro i hi
  simp only [List.length_append, List.length_cons] at hi
  rcases lt_trichotomy i A.length with h | h | h
  · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), same_out h1 (by omega),
      h0' i h, List.getElem_append_left h]
  · subst h
    rw [ar_update_same, List.getElem_append_right (by omega)]
    simp
  · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), List.getElem_append_right (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = A.length + 1 + j := ⟨i - A.length - 1, by omega⟩
    rw [h1' j (by omega)]
    simp [show A.length + 1 + j - A.length = j + 1 by omega]
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.EMIT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem encPaths_unfold {n : ℕ} (A : List (List (Fin n))) : encPaths A = (A.length : ℤ) :: A.flatMap (fun l => (l.length : ℤ) :: l.map (fun v : Fin n => ((v : ℕ) : ℤ))) := by
  unfold encPaths
  simp only [List.cons.injEq, true_and]
  congr 1; funext l
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' : List.map (fun v : ℕ => (v : ℤ)) (List.flatMap (fun a : Fin n => [(a : ℕ)]) l) = List.map (fun v : Fin n => ((v : ℕ) : ℤ)) l := ih
    simp [ih']
theorem em_of (c : Ctx) (x : AugInstance c.n) (hv : x.Valid) (hm : c.m = x.edges.length)
    {D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))} {μ : ℕ → ℤ}
    (h5 : St5 c x D μ) (hmie : MIEok c x μ) (hstd : Std c μ) : EM c x μ := by
  obtain ⟨⟨⟨hS1, hdist, _, _⟩, _, _⟩, _, _, hpar2b, _⟩ := h5
  obtain ⟨_, _, _, h5', _, _, _, hmate, _, _⟩ := hS1
  have hn0 := n0_le x
  have hB := c.hB
  refine ⟨h5', fun i hi => (hdist i hi).1, fun i hi => (hdist i hi).2, hpar2b, fun i hi => ?_,
    fun a b ha hb => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hmie.1 i hi
    exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  · constructor
    · intro h
      exact (hmate a ha).2.2 b h
    · rintro ⟨ha', hb', hadj⟩
      have hm0 := (hstd.1 (cell c.m 5 a)).1
      by_cases h0 : ar c.m μ rMATE a = 0
      · exfalso
        obtain ⟨_, hn⟩ := (hmate a ha).1.mp h0
        exact not_neutral_of_adj x hadj hn
      · have hw : ar c.m μ rMATE a = (((ar c.m μ rMATE a - 1).toNat : ℕ) : ℤ) + 1 := by
          simp only [ar, rMATE] at h0 hm0 ⊢; omega
        obtain ⟨_, hw', hadj'⟩ := (hmate a ha).2.2 _ hw
        have := congrArg Fin.val (M0_adj_unique x hv hadj hadj')
        simp only at this
        rw [hw, ← this]
  · exact (hmate u hu).1
  · push_cast; omega
def I1 (c : Ctx) (μ : ℕ → ℤ) (ND : ℕ) (enc : ℕ → List ℤ) (k : ℕ) (σ : State) : Prop :=
  σ.loc 2 = k ∧ σ.loc 1 = ND ∧ σ.loc 3 = (enc k).length ∧ (∀ i, 0 ≤ σ.loc i ∧ σ.loc i ≤ c.B) ∧
    Std c σ.mem ∧ Same c [] [] (Out c 0 (enc k).length) μ σ.mem ∧
    ∀ i (hi : i < (enc k).length), ar c.m σ.mem 59 i = (enc k)[i]
theorem step1 {c : Ctx} {x : AugInstance c.n} {P : Program} (hp : P[81]? = some pcB)
    (hS : ∀ fuel, pcSpec c x P fuel) {μ : ℕ → ℤ} (hEM : EM c x μ)
    (Ls : List (List (ExtV (Fin (n0 x))))) (g : ExtV (Fin (n0 x)) → ℤ)
    (hg : g = fun v => ar c.m μ rINV (extIdx v)) {d : ℕ} (k : ℕ) (hk : k < Ls.length)
    (sv tv yv zv : ℕ) (hsv : sv < n0 x) (htv : tv < n0 x) (hyv : yv < n0 x) (hzv : zv < n0 x)
    (hDS : ar c.m μ rDS k = sv) (hDT : ar c.m μ rDT k = tv) (hDY : ar c.m μ rDY k = yv)
    (hDZ : ar c.m μ rDZ k = zv) (fuel : ℕ)
    (hpc : pcG (G0 x) (M0 x) (par2 c x μ) (ori2 c x μ) fuel (eV (n0 x) sv) (eV (n0 x) tv) .odd
      (eV (n0 x) yv, eV (n0 x) zv) = some Ls[k])
    (hd : d + 1 + 2 * Ls[k].length ≤ c.lim.depth)
    (hB : ((encK Ls.length g Ls (k + 1)).length : ℤ) ≤ c.B) (hkB : (Ls.length : ℤ) ≤ c.B) (σ : State)
    (hI : I1 c μ Ls.length (encK Ls.length g Ls) k σ) :
    Ends c.lim P d loop1B σ (2000 * Ls[k].length + 100) (fun σ'' => σ''.loc 2 = k ∧
      I1 c μ Ls.length (encK Ls.length g Ls) (k + 1)
        { σ'' with loc := Function.update σ''.loc 2 ((k : ℤ) + 1) }) := by
  obtain ⟨hl2, hl1, hl3, hloc, hstdσ, hsame, hout⟩ := hI
  have hPB : PB c.B σ := ⟨hloc, hstdσ.1⟩
  have hEMσ := hEM.of_same hsame
  have hnB := hEM.nB
  have hencS := encK_succ Ls.length g Ls k hk
  have hlenS : (encK Ls.length g Ls (k + 1)).length =
      (encK Ls.length g Ls k).length + 1 + Ls[k].length := by
    rw [hencS]; simp; ring
  have hL1 : (0 : ℤ) ≤ Ls[k].length := by positivity
  have e37 : ar c.m σ.mem 37 k = sv := by rw [same_ar hsame (by norm_num) (by norm_num)]; exact hDS
  have e38 : ar c.m σ.mem 38 k = tv := by rw [same_ar hsame (by norm_num) (by norm_num)]; exact hDT
  have e39 : ar c.m σ.mem 39 k = yv := by rw [same_ar hsame (by norm_num) (by norm_num)]; exact hDY
  have e40 : ar c.m σ.mem 40 k = zv := by rw [same_ar hsame (by norm_num) (by norm_num)]; exact hDZ
  unfold loop1B
  refine Ends.seq' (63 + 1000 * (2 * Ls[k].length - 1)) 30 ?_ (by omega)
  refine pc_call (hS fuel) hp sv tv yv zv .odd false ((encK Ls.length g Ls k).length + 1) Ls[k]
    (by omega) (by omega) (by omega) (by omega) hd hPB hstdσ hEMσ rfl ?_ ?_ (by push_cast; omega)
    (by decide) le_rfl ?_
  · simp only [List.map_cons, List.map_nil]
    rw [val_rdE hstdσ.2 37 (V 2) k (by simp [hl2]), val_rdE hstdσ.2 38 (V 2) k (by simp [hl2]),
      val_rdE hstdσ.2 39 (V 2) k (by simp [hl2]), val_rdE hstdσ.2 40 (V 2) k (by simp [hl2]),
      e37, e38, e39, e40]
    simp [hl3, parCode, revC]
  · rw [par2_same hsame, ori2_same hsame]; exact hpc
  intro μ1 r1 hstd1 hr0 hrB ⟨hr1, hsame1, hout1⟩
  rw [pcOut_len] at hr1
  have hpo : pcOut c σ.mem false Ls[k] = Ls[k].map g := by
    rw [hg]; simp only [pcOut, Bool.false_eq_true, if_false]
    congr 1; funext v; exact same_ar hsame (by norm_num [rINV]) (by norm_num [rINV]) _
  rw [hpo] at hsame1 hout1
  have hPB1 : PB c.B ⟨Function.update σ.loc 4 r1, μ1⟩ := ⟨locs_update hloc 4 hr0 hrB, hstd1.1⟩
  refine Ends.seq' 20 10 (wr_v hPB1 hstd1.2 (by norm_num) (encK Ls.length g Ls k).length
    (by simp [Function.update_apply, hl3]) (by omega) (Ls[k].length : ℤ) ?_ (by decide)
    (by decide) ?_) (by norm_num)
  · simp [subE, Function.update_apply, hl3, hr1]; ring
  refine set_v r1 trivial (by simp [Function.update_apply]) (by decide) ?_
  obtain ⟨hA, hBv⟩ := block_ok (Ls[k].length : ℤ) hsame hout hsame1 hout1
  refine ⟨by simp [Function.update_apply, hl2], by simp, by simp [Function.update_apply, hl1], ?_,
    ?_, Std.store_arr hstd1 hL1 (by omega), ?_, ?_⟩
  · simp [Function.update_apply, hr1, hlenS]
  · exact locs_update (locs_update (locs_update hloc 4 hr0 hrB) 3 hr0 hrB) 2 (by positivity)
      (by push_cast; omega)
  · rw [hencS]; exact hA
  · rw [hencS]; exact hBv
def I2 (c : Ctx) (μ1 : ℕ → ℤ) (E : List ℤ) (a : ℕ) (σ : State) : Prop :=
  σ.loc 6 = a ∧ σ.loc 3 = E.length ∧ σ.loc 5 = 3 * c.m + 2 ∧ (∀ i, 0 ≤ σ.loc i ∧ σ.loc i ≤ c.B) ∧
    Std c σ.mem ∧ (∀ i, ar c.m σ.mem 59 i = ar c.m μ1 59 i) ∧
    ∀ i (hi : i < E.length), i < a → σ.mem (3 * c.m + 2 + i) = E[i]
theorem step2 {c : Ctx} {P : Program} {d : ℕ} (μ1 : ℕ → ℤ) (E : List ℤ)
    (hE1 : ∀ i (hi : i < E.length), ar c.m μ1 59 i = E[i]) (hm1 : 1 ≤ c.m)
    (hEL : E.length ≤ 4 * c.m + 1) (a : ℕ) (ha : a < E.length) (σ : State) (hI : I2 c μ1 E a σ) :
    Ends c.lim P d loop2B σ 20 (fun σ'' => σ''.loc 6 = a ∧
      I2 c μ1 E (a + 1) { σ'' with loc := Function.update σ''.loc 6 ((a : ℤ) + 1) }) := by
  obtain ⟨hl6, hl3, hl5, hloc, hstdσ, h59, hout⟩ := hI
  have hPB : PB c.B σ := ⟨hloc, hstdσ.1⟩
  have hB := c.hB
  have hadr : (addE (V 5) (V 6)).val σ = ((3 * c.m + 2 + a : ℕ) : ℤ) := by
    simp [hl5, hl6]
  have hval : (rdE 59 (V 6)).val σ = E[a] := by
    rw [val_rdE hstdσ.2 59 (V 6) a (by simp [hl6]), h59, hE1]
  have hvb := hstdσ.1 (cell c.m 59 a)
  unfold loop2B
  refine Ends.store' (safeE c hPB _ rfl (by decide)) (safeE c hPB _ rfl (by decide))
    (by rw [hadr]; exact c.addr_lt (by push_cast; omega)) (by decide) ?_
  rw [hadr, hval, Int.toNat_natCast]
  have hEa : 0 ≤ E[a] ∧ E[a] ≤ c.B := by rw [← hE1 a ha, ← h59]; exact hvb
  refine ⟨hl6, by simp, by simp [Function.update_apply, hl3], by simp [Function.update_apply, hl5],
    locs_update hloc 6 (by positivity) (by push_cast; omega),
    ⟨hstdσ.1.store _ hEa.1 hEa.2, ?_⟩, fun i => ?_, fun i hi hia => ?_⟩
  · show Function.update σ.mem (3 * c.m + 2 + a) E[a] 4 = _
    rw [Function.update_of_ne (by omega)]; exact hstdσ.2
  · rw [ar_update_hdr (by omega)]; exact h59 i
  · by_cases h : i = a
    · subst h; simp
    · show Function.update σ.mem (3 * c.m + 2 + a) E[a] (3 * c.m + 2 + i) = E[i]
      rw [Function.update_of_ne (by omega)]; exact hout i hi (by omega)
theorem sum_lin (n a b : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Ico 0 n, (1 + 3 + (b * f j + a + 4)) =
      (a + 8) * n + b * ∑ j ∈ Finset.range n, f j := by
  rw [← Finset.range_eq_Ico]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
theorem main_ok (c : Ctx) (P : Program) (x : AugInstance c.n) (hv : x.Valid)
    (hm : c.m = x.edges.length) (hm1 : 1 ≤ c.m) (hP : HasBodies P bodies)
    (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x)))
    (Ls : List (List (ExtV (Fin (n0 x))))) :
    SpecP c P (8 * c.m + 16) mainB []
        (fun μ => St5 c x D μ ∧ MIEok c x μ ∧ Ls.length = D.length ∧
          (∀ k (hk : k < Ls.length), ∃ fuel, pcCall c x μ fuel k = some Ls[k]) ∧
          (Ls.map List.length).sum ≤ n0 x ∧ (∀ L ∈ Ls, ∀ v ∈ L, ∃ w, v = .orig w))
        (fun _ => 10000 * (c.m + 1))
        (fun μ μ' _ => μ' 4 = μ 4 ∧
          ∀ a (ha : a < (encPaths (Ls.map (·.filterMap (unOrig x)))).length),
            μ' (3 * c.m + 2 + a) = (encPaths (Ls.map (·.filterMap (unOrig x))))[a]) := by
  intro hargs d μ hd hstd hpre
  obtain ⟨hS5, hmie, hlen, hcalls, hsum, horig⟩ := hpre
  have hEM := em_of c x hv hm hS5 hmie hstd
  have hp81 : P[81]? = some pcB := hP (81, pcB) (by simp [bodies])
  have hp82 : P[82]? = some alphaB := hP (82, alphaB) (by simp [bodies])
  have hp83 : P[83]? = some rhoB := hP (83, rhoB) (by simp [bodies])
  have hS := pc_all (c := c) (x := x) hp81 hp82 hp83
  have hn0 : n0 x ≤ 2 * c.m := hm ▸ n0_le x
  have hB := c.hB
  have hB0 := c.B_nonneg
  have h4 := hstd.2
  obtain ⟨⟨⟨hS1, _, _, _⟩, _, _⟩, h14, _, _, hends⟩ := hS5
  obtain ⟨_, h3, _, _, _, _, hinv, _, _, _⟩ := hS1
  have hlens : ∀ k (hk : k < Ls.length), 1 ≤ Ls[k].length := by
    intro k hk
    obtain ⟨fuel, hf⟩ := hcalls k hk
    exact pcG_len _ _ _ _ _ _ _ _ _ _ hf
  have hND : Ls.length ≤ (Ls.map List.length).sum := len_le_sum Ls (fun L hL => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL; exact hlens k hk)
  obtain ⟨g, hgdef⟩ : ∃ g : ExtV (Fin (n0 x)) → ℤ, g = fun v => ar c.m μ rINV (extIdx v) :=
    ⟨_, rfl⟩
  have hE : encPaths (Ls.map (·.filterMap (unOrig x))) = encK Ls.length g Ls Ls.length := by
    have hg : ∀ w : Fin (n0 x), g (.orig w) = ((il x w : ℕ) : ℤ) := fun w => by
      rw [hgdef]; exact hinv w.1 w.2
    rw [encPaths_unfold, encPaths_eq x g hg Ls horig]
    unfold encK
    rw [List.take_length, List.length_map]
  have hencB : ∀ k, (encK Ls.length g Ls k).length ≤ 1 + 2 * n0 x := by
    intro k; have := encK_len_le Ls.length g Ls k; omega
  rw [hE]
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := PB_frame c [] (by simp) μ hstd
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun j => (Ls.getD j []).length := ⟨_, rfl⟩
  have hfS : ∑ j ∈ Finset.range Ls.length, f j = (Ls.map List.length).sum := by
    rw [hf]; exact sum_getD Ls
  obtain ⟨E, hEdef⟩ : ∃ E, E = encK Ls.length g Ls Ls.length := ⟨_, rfl⟩
  rw [← hEdef]
  have hEL : E.length ≤ 1 + 2 * n0 x := hEdef ▸ hencB _
  have hND14 : μ 14 = Ls.length := by rw [h14, hlen]
  have hm3 : μ 3 = c.m := by rw [h3, hm]
  have hNDB : (Ls.length : ℤ) ≤ c.B := by push_cast; omega
  have hNDB' : (Ls.length : ℤ) + 1 ≤ c.B := by push_cast; omega
  unfold mainB
  refine Ends.mono' (T := 3 + (10 + (2 + (((C 0).cost + 1 + (∑ j ∈ Finset.Ico 0 Ls.length,
      ((V 1).cost + 3 + ((2000 * f j + 100) + 4))) + ((V 1).cost + 3)) + (7 + (((C 0).cost + 1 +
      (∑ j ∈ Finset.Ico 0 E.length, ((V 3).cost + 3 + (20 + 4))) + ((V 3).cost + 3)) + 2))))))
    ?_ ?_ (fun _ h => h)
  · refine Ends.seq' 3 _ (set_v (Ls.length : ℤ) (safeE c hPB0 _ rfl (by decide)) (by simp [hND14])
      (by decide) ?_) le_rfl
    have hPB1 := PB_set hPB0 1 (v := (Ls.length : ℤ)) (by positivity) hNDB
    refine Ends.seq' 10 _ (wr_v hPB1 h4 (by norm_num) 0 (by simp) (by simp; omega) (Ls.length : ℤ)
      (by simp) (by decide) (by decide) ?_) le_rfl
    have hstd2 := Std.store_arr hstd (r := 59) (i := 0) (by positivity) hNDB
    have hPB2 : PB c.B ⟨Function.update (frame [0]) 1 (Ls.length : ℤ),
        Function.update μ (cell c.m 59 0) (Ls.length : ℤ)⟩ := ⟨hPB1.1, hstd2.1⟩
    refine Ends.seq' 2 _ (set_v 1 (safeE c hPB2 _ rfl (by decide)) (by simp) (by decide) ?_) le_rfl
    have hPB3 := PB_set hPB2 3 (v := 1) (by norm_num) (by have := c.B_ge; omega)
    refine Ends.seq' _ _ (Ends.forL' 0 Ls.length (Nat.zero_le _)
      (I1 c μ Ls.length (encK Ls.length g Ls)) (fun j => 2000 * f j + 100)
      (safeE c hPB3 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ le_rfl) le_rfl
    · 
      have he0 : encK Ls.length g Ls 0 = [(Ls.length : ℤ)] := by simp [encK]
      refine ⟨by simp, by simp [Function.update_apply], by simp [Function.update_apply, he0],
        locs_update hPB3.1 2 (by simp) (by simp; omega), hstd2, ?_, ?_⟩
      · rw [he0]; exact Same.store_extra ⟨0, le_rfl, by simp, rfl⟩ μ _
      · intro i hi
        have hi0 : i = 0 := by simp [he0] at hi; omega
        subst hi0
        simp [ar, encK]
    · intro j σ' _ _ hI
      exact ⟨hI.1, trivial, by simp [hI.2.1]⟩
    · intro j σ' _ hj _
      exact c.small_word (by push_cast; omega)
    · intro k σ' _ hk hI
      have hkD : k < D.length := hlen ▸ hk
      obtain ⟨hDY, hDZ, ⟨sv, _, hDS⟩, ⟨tv, _, hDT⟩⟩ := hends k hkD
      obtain ⟨fuel, hfuel⟩ := hcalls k hk
      unfold pcCall at hfuel
      rw [hDS, hDT, hDY, hDZ] at hfuel
      simp only [Int.toNat_natCast] at hfuel
      have hLk := mem_le_sum Ls Ls[k] (List.getElem_mem hk)
      have hfk : f k = Ls[k].length := by
        rw [hf]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      refine Ends.mono' (step1 hp81 hS hEM Ls g hgdef k hk sv tv _ _ sv.2 tv.2 (Fin.isLt _)
        (Fin.isLt _) hDS hDT hDY hDZ fuel hfuel (by omega)
        (by have := hencB (k + 1); push_cast; omega) hNDB σ' hI) (by rw [hfk]) (fun _ h => h)
    · intro σ' hI
      obtain ⟨_, _, hl3, hloc, hstd', hsame', hout'⟩ := hI
      rw [← hEdef] at hl3 hout'
      have hm3' : σ'.mem 3 = c.m := by rw [same_hdr hsame' (by omega), hm3]
      have hPBs : PB c.B σ' := ⟨hloc, hstd'.1⟩
      refine Ends.seq' 7 _ (set_v (3 * (c.m : ℤ) + 2) (safeE c hPBs _ rfl (by decide))
        (by simp [hm3']) (by decide) ?_) le_rfl
      have hPB5 := PB_set hPBs 5 (v := 3 * (c.m : ℤ) + 2) (by positivity) (by omega)
      have hEL' : E.length ≤ 4 * c.m + 1 := by omega
      refine Ends.seq' _ 2 (Ends.forL' 0 E.length (Nat.zero_le _) (I2 c σ'.mem E) (fun _ => 20)
        (safeE c hPB5 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ le_rfl) le_rfl
      · refine ⟨by simp, by simp [Function.update_apply, hl3], by simp [Function.update_apply],
          locs_update hPB5.1 6 (by simp) (by simp; omega), hstd', fun i => rfl,
          fun i _ h => absurd h (Nat.not_lt_zero _)⟩
      · intro j σ'' _ _ hI
        exact ⟨hI.1, trivial, by simp [hI.2.1]⟩
      · intro j σ'' _ hj _
        exact c.small_word (by push_cast; omega)
      · intro a σ'' _ ha hI
        exact step2 σ'.mem E hout' hm1 hEL' a ha σ'' hI
      · intro σ'' hI
        obtain ⟨_, _, _, hloc'', hstd'', _, hout''⟩ := hI
        refine set_v 0 (safeE c ⟨hloc'', hstd''.1⟩ _ rfl (by decide)) (by simp) (by decide) ?_
        refine ⟨hstd'', by simp, by simp; exact c.B_nonneg, ?_, fun a ha => hout'' a ha ha⟩
        exact hstd''.2.trans hstd.2.symm
  · have e1 : (V 1).cost = 1 := rfl
    have e3 : (V 3).cost = 1 := rfl
    have e0 : (C 0).cost = 1 := rfl
    show _ ≤ 10000 * (c.m + 1)
    rw [e1, e3, e0, sum_lin Ls.length 100 2000 f, hfS, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have := hsum
    have := hND
    omega
theorem ok : M_extRep → S_EMIT bodies := by
  intro _
  refine ⟨?_, 10000, mainB, by simp [bodies], ?_⟩
  · intro p hp
    simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · intro c P x hv hm hm1 hP D Ls
    exact main_ok c P x hv hm hm1 hP D Ls
end ForgetAlt.FA.EMIT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MG2
open ForgetAlt BergeMatching.Core
variable {V : Type} [DecidableEq V]
theorem setAlong_apply_of_not_mem (p : ExtV V → ExtV V) (l : List V) (w : ExtV V)
    (hw : ∀ a ∈ l, w ≠ .orig a) : setAlong p l w = p w := by
  induction l generalizing p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      simp only [setAlong]
      rw [ih _ (fun c hc => hw c (List.mem_cons_of_mem _ hc))]
      exact Function.update_of_ne (hw a List.mem_cons_self) _ _
omit [DecidableEq V] in
theorem respectsPath_congr {p q : ExtV V → ExtV V} (l : List (ExtV V))
    (h : ∀ w ∈ l, p w = q w) (hp : RespectsPath p l) : RespectsPath q l := by
  unfold RespectsPath at *
  induction l with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b rest =>
      rw [List.isChain_cons_cons] at hp ⊢
      refine ⟨?_, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) hp.2⟩
      rw [← h a List.mem_cons_self]; exact hp.1
theorem setAlong_respects (p : ExtV V → ExtV V) (l : List V) (hl : l.Nodup) :
    RespectsPath (setAlong p l) (l.map .orig) := by
  induction l generalizing p with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons b rest =>
      simp only [setAlong, List.map_cons]
      have hl' := List.nodup_cons.1 hl
      have := ih (Function.update p (.orig a) (.orig b)) hl'.2
      simp only [List.map_cons, RespectsPath] at this ⊢
      rw [List.isChain_cons_cons]
      refine ⟨?_, this⟩
      rw [setAlong_apply_of_not_mem]
      · simp
      · intro c hc h
        cases h
        exact hl'.1 hc
theorem setAlong_isABT (G : SimpleGraph V) (M : G.Subgraph) (p : ExtV V → ExtV V)
    (hp : IsABT G M p) (l : List V) (hl : l.IsChain (h0Adj G M)) :
    IsABT G M (setAlong p l) := by
  induction l generalizing p with
  | nil => exact hp
  | cons a rest ih =>
    cases rest with
    | nil => exact hp
    | cons b rest =>
      simp only [setAlong]
      rw [List.isChain_cons_cons] at hl
      apply ih _ _ hl.2
      intro v hv hr
      by_cases hva : v = .orig a
      · subst hva; rw [Function.update_self]; exact hl.1.2
      · rw [Function.update_of_ne hva]; exact hp v hv hr
theorem modPar_isABT (G : SimpleGraph V) (M : G.Subgraph) (B : V → V → Prop)
    (D : List (List V × List V × V × V)) (hD : ∀ d ∈ D, IsDoublePathABD G M B d) :
    ∀ (p : ExtV V → ExtV V), IsABT G M p → IsABT G M (modPar p D) := by
  induction D with
  | nil => intro p hp; exact hp
  | cons d D ih =>
    intro p hp
    simp only [modPar, List.foldl_cons]
    have hd := hD d List.mem_cons_self
    apply ih (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))
    exact setAlong_isABT G M _ (setAlong_isABT G M _ hp _ hd.2.1.1.2.2) _ hd.2.2.1.1.2.2
theorem modPar_apply_of_not_mem (p : ExtV V → ExtV V) (D : List (List V × List V × V × V))
    (w : ExtV V) (hw : ∀ d ∈ D, ∀ a ∈ dpVerts d, w ≠ .orig a) : modPar p D w = p w := by
  induction D generalizing p with
  | nil => rfl
  | cons d D ih =>
    simp only [modPar, List.foldl_cons]
    change modPar _ D w = _
    rw [ih _ (fun d' hd' => hw d' (List.mem_cons_of_mem _ hd'))]
    have h := hw d List.mem_cons_self
    rw [setAlong_apply_of_not_mem _ _ _ (fun a ha => h a (List.mem_append_right _ ha)),
      setAlong_apply_of_not_mem _ _ _ (fun a ha => h a (List.mem_append_left _ ha))]
theorem modPar_respects (G : SimpleGraph V) (M : G.Subgraph) (B : V → V → Prop)
    (D : List (List V × List V × V × V)) (hD : IsDisjointDPFamilyABD G M B D) :
    ∀ (p : ExtV V → ExtV V), ∀ d ∈ D, RespectsDP (modPar p D) d := by
  induction D with
  | nil => intro p d hd; simp at hd
  | cons d D ih =>
    intro p d' hd'
    have hD' : IsDisjointDPFamilyABD G M B D :=
      ⟨fun d'' h => hD.1 d'' (List.mem_cons_of_mem _ h), (List.pairwise_cons.1 hD.2).2⟩
    simp only [modPar, List.foldl_cons]
    rcases List.mem_cons.1 hd' with rfl | hd'
    · have hdp := hD.1 d' List.mem_cons_self
      have hdisj := (List.pairwise_cons.1 hD.2).1
      set q := setAlong (setAlong p d'.1) d'.2.1
      have hagree : ∀ a ∈ dpVerts d', modPar q D (.orig a) = q (.orig a) := by
        intro a ha
        apply modPar_apply_of_not_mem
        intro d'' hd'' b hb h
        cases h
        exact hdisj d'' hd'' ha hb
      have h1 : RespectsPath q (d'.1.map .orig) := by
        apply respectsPath_congr _ _ (setAlong_respects p d'.1 hdp.2.1.1.2.1)
        intro w hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        symm
        apply setAlong_apply_of_not_mem
        intro c hc h
        cases h
        exact hdp.2.2.2 ha hc
      have h2 : RespectsPath q (d'.2.1.map .orig) := setAlong_respects _ _ hdp.2.2.1.1.2.1
      constructor
      · apply respectsPath_congr _ _ h1
        intro w hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        exact (hagree a (List.mem_append_left _ ha)).symm
      · apply respectsPath_congr _ _ h2
        intro w hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        exact (hagree a (List.mem_append_right _ ha)).symm
    · exact ih hD' _ d' hd'
theorem modParOk : M_modPar := by
  intro V _ _ G M _ B par hT D hD
  exact ⟨modPar_isABT G M B D hD.1 par hT, modPar_respects G M B D hD par⟩
end ForgetAlt.FA.MG2
end


