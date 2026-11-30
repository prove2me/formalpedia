-- Prove2me | Definitions.hex_4d.hex_3c.Def_ShiAuthentication_BA_PolyMML
-- name    : ShiAuthentication_BA_PolyMML
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:23:02.208639+00:00
-- url     : https://prove2.me/theorems/4d3c8f12-6abd-5496-ad9a-4cd42322afd0
-- title:
--   Polynomial-time evaluation of the fractional matching functional
-- statement:
--   A list-level Complexitylib polynomial-time function computing $\mathrm{fracMM}(E)$ from a vertex bound $N$ and a list of edges with all endpoints below $N$, together with the proof that it agrees with $\mathrm{fracMM}$ applied to the list's underlying finset. The running time is polynomial in the encoded input, so maximum bipartite matching on the double cover is computed in polynomial time.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Theorem 4.6 (p. 21), proof p. 22 ("Checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_c5.hex_5b.Def_ShiAuthentication_BA_PolyA

set_option autoImplicit false


namespace ShiAuthMML
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime
open ShiAuthentication.BA.FracMatch

abbrev eE : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary
abbrev eEL : List (ℕ × ℕ) ↪ List Bool := encList eE
abbrev eR : ℕ × List (ℕ × ℕ) ↪ List Bool := encPair encUnary eEL
abbrev eRL : List (ℕ × List (ℕ × ℕ)) ↪ List Bool := encList eR

theorem mml_find_pt : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.find? (fun q => q.2 == p.2))
    (encPair eEL encUnary) (encOption eE) := by
  exact findWithInput (fst _ _) (by fun_prop)

theorem mml_mateR_pt : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × ℕ => mateR p.1 p.2)
    (encPair eEL encUnary) (encOption encUnary) := by
  have h : (fun p : List (ℕ × ℕ) × ℕ => mateR p.1 p.2) =
      fun p => (p.1.find? (fun q => q.2 == p.2)).elim none (fun e => some e.1) := by
    funext p; unfold mateR; cases p.1.find? (fun q => q.2 == p.2) <;> rfl
  rw [h]
  exact optionElimWithInput mml_find_pt (const none) (by fun_prop)

theorem mml_augment_pt : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => augment p.1 p.2)
    (encPair eEL eEL) eEL := by
  unfold augment
  fun_prop

@[fun_prop] theorem mml_mateR_pt' {γ : Type} {encIn : γ ↪ List Bool} {M : γ → List (ℕ × ℕ)} {r : γ → ℕ}
    (hM : ComputableTidilyInPolyTime M encIn eEL) (hr : ComputableTidilyInPolyTime r encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => mateR (M a) (r a)) encIn (encOption encUnary) :=
  mml_mateR_pt.comp (hM.prod hr)

theorem mml_actives_eq (V : List ℕ) (M : List (ℕ × ℕ)) (reach : List (ℕ × List (ℕ × ℕ))) :
    actives V M reach = (V.filter (fun l => !(M.any (fun p => p.1 == l)))).map (fun l => (l, [])) ++
      reach.flatMap (fun q => (mateR M q.1).elim [] (fun l => [(l, q.2)])) := by
  unfold actives
  congr 1
  induction reach with
  | nil => rfl
  | cons q rs ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    cases h : mateR M q.1 <;> simp [ih]

theorem mml_actives_pt : ComputableTidilyInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ)) => actives p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encUnary) eEL) eRL) eRL := by
  simp only [mml_actives_eq]
  fun_prop

def adjL (C : List (ℕ × ℕ)) (a b : ℕ) : Bool := decide ((a, b) ∈ C) || decide ((b, a) ∈ C)

def innerStep (C : List (ℕ × ℕ)) (a : ℕ × List (ℕ × ℕ)) (acc : List (ℕ × List (ℕ × ℕ))) (r : ℕ) :
    List (ℕ × List (ℕ × ℕ)) :=
  if adjL C a.1 r && !(acc.any (fun q => q.1 == r)) then acc ++ [(r, a.2 ++ [(a.1, r)])] else acc

theorem mml_bfsStep_eq (V : List ℕ) (C M : List (ℕ × ℕ)) (reach : List (ℕ × List (ℕ × ℕ))) :
    bfsStep V (adjL C) M reach = (actives V M reach).foldl (fun acc a => V.foldl (innerStep C a) acc) reach := rfl

theorem mml_innerStep_pt : ComputableTidilyInPolyTime
    (fun p : ((List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) × List (ℕ × List (ℕ × ℕ))) × ℕ =>
      innerStep p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair eEL eR) eRL) encUnary) eRL := by
  unfold innerStep adjL
  fun_prop

theorem mml_len_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    2 * (e a).length + 1 ≤ (encList e l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem mml_length_le_enc {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons b l ih => rw [encList_cons, List.length_append, length_frame, List.length_cons]; omega

theorem mml_len_le {α : Type} (e : α ↪ List Bool) (l : List α) (B : ℕ) (h : ∀ a ∈ l, (e a).length ≤ B) :
    (encList e l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h b (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    nlinarith

theorem mml_len_snoc {α : Type} (e : α ↪ List Bool) (l : List α) (a : α) :
    (encList e (l ++ [a])).length = (encList e l).length + 2 * (e a).length + 1 := by
  simp [length_frame]; omega

theorem mml_len_eR (a : ℕ × List (ℕ × ℕ)) : (eR a).length = 2 * a.1 + 1 + (eEL a.2).length := by
  simp [length_frame]

theorem mml_len_eE (a : ℕ × ℕ) : (eE a).length = 2 * a.1 + 1 + a.2 := by
  simp [length_frame]

theorem mml_new_len (a : ℕ × List (ℕ × ℕ)) (r : ℕ) :
    2 * (eR (r, a.2 ++ [(a.1, r)])).length + 1 ≤ 4 * (2 * r + 1) + 4 * (eR a).length + 9 := by
  rw [mml_len_eR, mml_len_eR]; dsimp only [eEL] at *; rw [mml_len_snoc, mml_len_eE]; omega

theorem mml_innerStep_len (C : List (ℕ × ℕ)) (a : ℕ × List (ℕ × ℕ)) (acc : List (ℕ × List (ℕ × ℕ))) (r : ℕ) :
    (eRL (innerStep C a acc r)).length ≤ (eRL acc).length + (4 * (2 * r + 1) + 4 * (eR a).length + 9) := by
  unfold innerStep
  split
  · have := mml_new_len a r; dsimp only [eRL] at *; rw [mml_len_snoc]; omega
  · omega

theorem mml_innerFold_len (V : List ℕ) (C : List (ℕ × ℕ)) (a : ℕ × List (ℕ × ℕ))
    (acc : List (ℕ × List (ℕ × ℕ))) :
    (eRL (V.foldl (innerStep C a) acc)).length ≤
      (eRL acc).length + V.length * (4 * (encList encUnary V).length + 4 * (eR a).length + 9) := by
  have key : ∀ (W : List ℕ) (acc : List (ℕ × List (ℕ × ℕ))), (∀ r ∈ W, 2 * r + 1 ≤ (encList encUnary V).length) →
      (eRL (W.foldl (innerStep C a) acc)).length ≤
        (eRL acc).length + W.length * (4 * (encList encUnary V).length + 4 * (eR a).length + 9) := by
    intro W
    induction W with
    | nil => intro acc _; simp
    | cons r W ih =>
      intro acc hW
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (innerStep C a acc r) (fun r' hr' => hW r' (by simp [hr']))
      have h2 := mml_innerStep_len C a acc r
      have h3 := hW r (by simp)
      nlinarith
  exact key V acc (fun r hr => by have := mml_len_mem encUnary hr; simpa using this)

theorem mml_innerFold_pt : ComputableTidilyInPolyTime
    (fun p : ((List ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) × List (ℕ × List (ℕ × ℕ)) =>
      p.1.1.1.foldl (innerStep p.1.1.2 p.1.2) p.2)
    (encPair (encPair (encPair (encList encUnary) eEL) eR) eRL) eRL := by
  refine foldlWith_of_bounded_growth (par := fun p => (p.1.1.2, p.1.2))
    (list := fun p => p.1.1.1) (init := fun p => p.2)
    (step := fun q acc r => innerStep q.1 q.2 acc r) (encP := encPair eEL eR) (encA := encUnary)
    (encL := encList encUnary) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    (growth := fun p => 4 * (encPair (encPair (encPair (encList encUnary) eEL) eR) eRL p).length + 9)
    ?_ ?_
  · exact mml_innerStep_pt
  · exact ((PolyBounded.const 4).mul PolyBounded.self).add (PolyBounded.const 9)
  · intro p acc r hr
    have h1 := mml_innerStep_len p.1.1.2 p.1.2 acc r
    have h2 := mml_len_mem encUnary hr
    rw [mml_len_eR] at h1
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate] at h1 h2 ⊢
    omega

abbrev ePar : (List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair (encList encUnary) eEL) eEL

theorem mml_mateR_some {M : List (ℕ × ℕ)} {r l : ℕ} (h : mateR M r = some l) : ∃ e ∈ M, e.1 = l := by
  unfold mateR at h
  cases hf : M.find? (fun p => p.2 == r) with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h
    simp at h
    exact ⟨e, List.mem_of_find?_eq_some hf, h⟩

theorem mml_mem_actives {V : List ℕ} {M : List (ℕ × ℕ)} {reach : List (ℕ × List (ℕ × ℕ))}
    {a : ℕ × List (ℕ × ℕ)} (h : a ∈ actives V M reach) :
    (a.1 ∈ V ∧ a.2 = []) ∨ (∃ e ∈ M, e.1 = a.1) ∧ ∃ q ∈ reach, a.2 = q.2 := by
  unfold actives at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨(List.mem_filter.1 hl).1, rfl⟩
  · obtain ⟨q, hq, hqa⟩ := List.mem_filterMap.1 h
    cases hm : mateR M q.1 with
    | none => rw [hm] at hqa; simp at hqa
    | some l =>
      rw [hm] at hqa
      simp at hqa
      subst hqa
      exact Or.inr ⟨mml_mateR_some hm, q, hq, rfl⟩

theorem mml_actives_len {V : List ℕ} {M : List (ℕ × ℕ)} {reach : List (ℕ × List (ℕ × ℕ))}
    {a : ℕ × List (ℕ × ℕ)} (h : a ∈ actives V M reach) :
    (eR a).length ≤ (encList encUnary V).length + (eEL M).length + (eRL reach).length := by
  rw [mml_len_eR]
  rcases mml_mem_actives h with ⟨h1, h2⟩ | ⟨⟨e, he, he1⟩, q, hq, hq2⟩
  · have := mml_len_mem encUnary h1
    rw [h2]; simp only [encUnary_apply, List.length_replicate] at this; simp; omega
  · have h1 := mml_len_mem eE he
    have h2 := mml_len_mem eR hq
    rw [mml_len_eE] at h1; rw [mml_len_eR] at h2
    rw [hq2]; dsimp only [eEL, eRL] at *; omega

theorem mml_bfsStep_pt : ComputableTidilyInPolyTime
    (fun p : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ)) =>
      bfsStep p.1.1.1 (adjL p.1.1.2) p.1.2 p.2)
    (encPair ePar eRL) eRL := by
  simp only [mml_bfsStep_eq]
  have hstep : ComputableTidilyInPolyTime
      (fun z : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ))) × (ℕ × List (ℕ × ℕ)) =>
        z.1.1.1.foldl (innerStep z.1.1.2 z.2) z.1.2)
      (encPair (encPair (encPair (encList encUnary) eEL) eRL) eR) eRL := by
    have h : ComputableTidilyInPolyTime
        (fun z : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ))) × (ℕ × List (ℕ × ℕ)) =>
          (((z.1.1.1, z.1.1.2), z.2), z.1.2))
        (encPair (encPair (encPair (encList encUnary) eEL) eRL) eR)
        (encPair (encPair (encPair (encList encUnary) eEL) eR) eRL) := by fun_prop
    exact mml_innerFold_pt.comp h
  have hact : ComputableTidilyInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ)) =>
        actives p.1.1.1 p.1.2 p.2) (encPair ePar eRL) eRL := by
    have h : ComputableTidilyInPolyTime
        (fun p : ((List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ)) =>
          ((p.1.1.1, p.1.2), p.2)) (encPair ePar eRL)
        (encPair (encPair (encList encUnary) eEL) eRL) := by fun_prop
    exact mml_actives_pt.comp h
  refine foldlWith_of_bounded_growth (par := fun p => (p.1.1.1, p.1.1.2))
    (list := fun p => actives p.1.1.1 p.1.2 p.2) (init := fun p => p.2)
    (step := fun q acc a => q.1.foldl (innerStep q.2 a) acc) (encP := encPair (encList encUnary) eEL)
    (encA := eR) (encL := eRL) (by fun_prop) hact (by fun_prop) hstep
    (growth := fun p => (encPair ePar eRL p).length * (8 * (encPair ePar eRL p).length + 9)) ?_ ?_
  · exact PolyBounded.self.mul (((PolyBounded.const 8).mul PolyBounded.self).add (PolyBounded.const 9))
  · intro p acc a ha
    dsimp only
    have h1 := mml_innerFold_len p.1.1.1 p.1.1.2 a acc
    have h2 := mml_actives_len ha
    have h3 := mml_length_le_enc encUnary p.1.1.1
    have hS : (encList encUnary p.1.1.1).length + (eEL p.1.2).length + (eRL p.2).length ≤
        (encPair ePar eRL p).length := by
      simp only [ePar, encPair_apply, List.length_append, length_frame]; omega
    have h4 : p.1.1.1.length * (4 * (encList encUnary p.1.1.1).length + 4 * (eR a).length + 9) ≤
        (encPair ePar eRL p).length * (8 * (encPair ePar eRL p).length + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

def BfsInv (V : List ℕ) (M : List (ℕ × ℕ)) (i : ℕ) (reach : List (ℕ × List (ℕ × ℕ))) : Prop :=
  (reach.map Prod.fst).Nodup ∧ ∀ q ∈ reach, q.1 ∈ V ∧ q.2.length ≤ i ∧
    ∀ e ∈ q.2, (e.1 ∈ V ∨ ∃ e' ∈ M, e'.1 = e.1) ∧ e.2 ∈ V

theorem mml_inner_mem (C : List (ℕ × ℕ)) (a : ℕ × List (ℕ × ℕ)) :
    ∀ (W : List ℕ) (acc : List (ℕ × List (ℕ × ℕ))), (acc.map Prod.fst).Nodup →
      ((W.foldl (innerStep C a) acc).map Prod.fst).Nodup ∧
      ∀ q ∈ W.foldl (innerStep C a) acc, q ∈ acc ∨ (q.1 ∈ W ∧ q.2 = a.2 ++ [(a.1, q.1)]) := by
  intro W
  induction W with
  | nil => intro acc h; exact ⟨h, fun q hq => Or.inl hq⟩
  | cons r W ih =>
    intro acc hnd
    rw [List.foldl_cons]
    have hstep : ((innerStep C a acc r).map Prod.fst).Nodup ∧
        ∀ q ∈ innerStep C a acc r, q ∈ acc ∨ (q.1 = r ∧ q.2 = a.2 ++ [(a.1, q.1)]) := by
      unfold innerStep
      split
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro x hx y hy
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          intro h; exact hc.2 q hq h
        · intro q hq
          rcases List.mem_append.1 hq with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
      · exact ⟨hnd, fun q hq => Or.inl hq⟩
    obtain ⟨h1, h2⟩ := ih _ hstep.1
    refine ⟨h1, fun q hq => ?_⟩
    rcases h2 q hq with h | h
    · rcases hstep.2 q h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨by rw [h'.1]; simp, h'.2⟩
    · exact Or.inr ⟨by simp [h.1], h.2⟩

theorem mml_outer_mem (V : List ℕ) (C : List (ℕ × ℕ)) :
    ∀ (A : List (ℕ × List (ℕ × ℕ))) (acc : List (ℕ × List (ℕ × ℕ))), (acc.map Prod.fst).Nodup →
      ((A.foldl (fun acc a => V.foldl (innerStep C a) acc) acc).map Prod.fst).Nodup ∧
      ∀ q ∈ A.foldl (fun acc a => V.foldl (innerStep C a) acc) acc,
        q ∈ acc ∨ ∃ a ∈ A, q.1 ∈ V ∧ q.2 = a.2 ++ [(a.1, q.1)] := by
  intro A
  induction A with
  | nil => intro acc h; exact ⟨h, fun q hq => Or.inl hq⟩
  | cons a A ih =>
    intro acc hnd
    rw [List.foldl_cons]
    have hi := mml_inner_mem C a V acc hnd
    obtain ⟨h1, h2⟩ := ih _ hi.1
    refine ⟨h1, fun q hq => ?_⟩
    rcases h2 q hq with h | ⟨a', ha', h'⟩
    · rcases hi.2 q h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨a, by simp, h⟩
    · exact Or.inr ⟨a', by simp [ha'], h'⟩

theorem mml_bfsInv_step (V : List ℕ) (C M : List (ℕ × ℕ)) (i : ℕ) (reach : List (ℕ × List (ℕ × ℕ)))
    (h : BfsInv V M i reach) : BfsInv V M (i + 1) (bfsStep V (adjL C) M reach) := by
  rw [mml_bfsStep_eq]
  obtain ⟨h1, h2⟩ := mml_outer_mem V C (actives V M reach) reach h.1
  refine ⟨h1, fun q hq => ?_⟩
  rcases h2 q hq with hq | ⟨a, ha, hqV, hq2⟩
  · obtain ⟨a1, a2, a3⟩ := h.2 q hq
    exact ⟨a1, by omega, a3⟩
  · refine ⟨hqV, ?_, ?_⟩
    · rw [hq2]
      rcases mml_mem_actives ha with ⟨_, h0⟩ | ⟨_, q', hq', hq'2⟩
      · rw [h0]; simp
      · rw [hq'2]; have := (h.2 q' hq').2.1; simp; omega
    · intro e he
      rw [hq2] at he
      rcases List.mem_append.1 he with he | he
      · rcases mml_mem_actives ha with ⟨_, h0⟩ | ⟨_, q', hq', hq'2⟩
        · rw [h0] at he; simp at he
        · rw [hq'2] at he; exact (h.2 q' hq').2.2 e he
      · simp only [List.mem_singleton] at he
        subst he
        refine ⟨?_, hqV⟩
        rcases mml_mem_actives ha with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact Or.inl h0
        · exact Or.inr h0

theorem mml_bfsInv_iter (V : List ℕ) (C M : List (ℕ × ℕ)) :
    ∀ i, BfsInv V M i ((bfsStep V (adjL C) M)^[i] []) := by
  intro i
  induction i with
  | zero => exact ⟨by simp, fun q hq => by simp at hq⟩
  | succ i ih => rw [Function.iterate_succ_apply']; exact mml_bfsInv_step V C M i _ ih

theorem mml_bfsInv_len (V : List ℕ) (M : List (ℕ × ℕ)) (i : ℕ) (reach : List (ℕ × List (ℕ × ℕ)))
    (h : BfsInv V M i reach) (T : ℕ) (hT : (encList encUnary V).length + (eEL M).length ≤ T) :
    (eRL reach).length ≤ T * (2 * (T + i * (4 * T + 1)) + 1) := by
  have hlen : reach.length ≤ T := by
    have h1 : (reach.map Prod.fst).Subperm V := h.1.subperm (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (h.2 q hq).1)
    have h2 := h1.length_le
    have h3 := mml_length_le_enc encUnary V
    simp only [List.length_map] at h2; omega
  have hq : ∀ q ∈ reach, (eR q).length ≤ T + i * (4 * T + 1) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := h.2 q hq
    rw [mml_len_eR]
    have hv := mml_len_mem encUnary hq1
    simp only [encUnary_apply, List.length_replicate] at hv
    have he : ∀ e ∈ q.2, (eE e).length ≤ 2 * T := by
      intro e he
      obtain ⟨he1, he2⟩ := hq3 e he
      rw [mml_len_eE]
      have h2 := mml_len_mem encUnary he2
      simp only [encUnary_apply, List.length_replicate] at h2
      rcases he1 with he1 | ⟨e', he', he'1⟩
      · have h1 := mml_len_mem encUnary he1
        simp only [encUnary_apply, List.length_replicate] at h1
        omega
      · have h1 := mml_len_mem eE he'
        rw [mml_len_eE, he'1] at h1
        dsimp only [eEL] at hT
        omega
    have hl := mml_len_le eE q.2 (2 * T) he
    have : q.2.length * (2 * (2 * T) + 1) ≤ i * (4 * T + 1) := Nat.mul_le_mul hq2 (by omega)
    dsimp only [eEL]
    omega
  have := mml_len_le eR reach _ hq
  have : reach.length * (2 * (T + i * (4 * T + 1)) + 1) ≤ T * (2 * (T + i * (4 * T + 1)) + 1) :=
    Nat.mul_le_mul hlen le_rfl
  dsimp only [eRL]
  omega

theorem mml_bfs_pt : ComputableTidilyInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => bfs p.1.1 (adjL p.1.2) p.2) ePar eRL := by
  unfold bfs
  refine (iterateWith_spec (par := fun p => p) (count := fun p => p.1.1.length + 1)
    (init := fun _ => []) (step := fun p reach => bfsStep p.1.1 (adjL p.1.2) p.2 reach)
    (encPar := ePar) id' (by fun_prop) (const _) mml_bfsStep_pt
    (fun p i reach => BfsInv p.1.1 p.2 i reach) (fun p => ⟨by simp, fun q hq => by simp at hq⟩)
    (fun p i reach _ h => mml_bfsInv_step p.1.1 p.1.2 p.2 i reach h)
    (size := fun p => (ePar p).length * (2 * ((ePar p).length + ((ePar p).length + 1) *
      (4 * (ePar p).length + 1)) + 1)) ?_ ?_).1
  · exact PolyBounded.self.mul (((PolyBounded.const 2).mul (PolyBounded.self.add
      ((PolyBounded.self.add (PolyBounded.const 1)).mul (((PolyBounded.const 4).mul PolyBounded.self).add
        (PolyBounded.const 1))))).add (PolyBounded.const 1))
  · intro p i reach hi h
    have hT : (encList encUnary p.1.1).length + (eEL p.2).length ≤ (ePar p).length := by
      simp only [ePar, encPair_apply, List.length_append, length_frame]; omega
    have h1 := mml_bfsInv_len p.1.1 p.2 i reach h _ hT
    have h3 := mml_length_le_enc encUnary p.1.1
    have : i ≤ (ePar p).length + 1 := by omega
    have : (ePar p).length * (2 * ((ePar p).length + i * (4 * (ePar p).length + 1)) + 1) ≤
        (ePar p).length * (2 * ((ePar p).length + ((ePar p).length + 1) * (4 * (ePar p).length + 1)) + 1) :=
      Nat.mul_le_mul le_rfl (by have := Nat.mul_le_mul_right (4 * (ePar p).length + 1) this; omega)
    omega

@[fun_prop] theorem mml_bfs_pt' {γ : Type} {encIn : γ ↪ List Bool} {V : γ → List ℕ} {C M : γ → List (ℕ × ℕ)}
    (hV : ComputableTidilyInPolyTime V encIn (encList encUnary)) (hC : ComputableTidilyInPolyTime C encIn eEL)
    (hM : ComputableTidilyInPolyTime M encIn eEL) :
    ComputableTidilyInPolyTime (fun a => bfs (V a) (adjL (C a)) (M a)) encIn eRL :=
  mml_bfs_pt.comp ((hV.prod hC).prod hM)

theorem mml_augStep_eq (V : List ℕ) (C M : List (ℕ × ℕ)) :
    augStep V (adjL C) M =
      ((bfs V (adjL C) M).find? (fun q => (mateR M q.1).isNone)).elim M (fun q => augment M q.2) := by
  unfold augStep
  cases (bfs V (adjL C) M).find? (fun q => (mateR M q.1).isNone) <;> rfl

@[fun_prop] theorem mml_augment_pt' {γ : Type} {encIn : γ ↪ List Bool} {M P : γ → List (ℕ × ℕ)}
    (hM : ComputableTidilyInPolyTime M encIn eEL) (hP : ComputableTidilyInPolyTime P encIn eEL) :
    ComputableTidilyInPolyTime (fun a => augment (M a) (P a)) encIn eEL :=
  mml_augment_pt.comp (hM.prod hP)

@[fun_prop] theorem mml_isNone {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {v : γ → Option β} (hv : ComputableTidilyInPolyTime v encIn (encOption encB)) :
    ComputableTidilyInPolyTime (fun a => (v a).isNone) encIn encBool := by
  have : (fun a => (v a).isNone) = fun a => !(v a).isSome := by
    funext a; cases v a <;> rfl
  rw [this]
  exact bool_not.comp (optionIsSome hv)

theorem mml_augStep_pt : ComputableTidilyInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => augStep p.1.1 (adjL p.1.2) p.2) ePar eEL := by
  simp only [mml_augStep_eq]
  refine optionElimWithInput (findWithInput (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

def MInv (V : List ℕ) (i : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  M.length ≤ i * (V.length + 2) ∧ ∀ e ∈ M, e.1 ∈ V ∧ e.2 ∈ V

theorem mml_mInv_step (V : List ℕ) (C : List (ℕ × ℕ)) (i : ℕ) (M : List (ℕ × ℕ)) (h : MInv V i M) :
    MInv V (i + 1) (augStep V (adjL C) M) := by
  rw [mml_augStep_eq]
  cases hf : (bfs V (adjL C) M).find? (fun q => (mateR M q.1).isNone) with
  | none => simp only [Option.elim]; exact ⟨by have := h.1; nlinarith, h.2⟩
  | some q =>
    have hq : q ∈ bfs V (adjL C) M := List.mem_of_find?_eq_some hf
    have hinv := (mml_bfsInv_iter V C M (V.length + 1)).2 q hq
    simp only [Option.elim]
    unfold augment
    refine ⟨?_, ?_⟩
    · rw [List.length_append]
      have := List.length_filter_le (fun e => !(q.2.any (fun p => p.2 == e.2))) M
      have := hinv.2.1
      have := h.1
      nlinarith
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h.2 e (List.mem_filter.1 he).1
      · obtain ⟨h1, h2⟩ := hinv.2.2 e he
        refine ⟨?_, h2⟩
        rcases h1 with h1 | ⟨e', he', he'1⟩
        · exact h1
        · rw [← he'1]; exact (h.2 e' he').1

theorem mml_bipMatch_pt : ComputableTidilyInPolyTime
    (fun p : List ℕ × List (ℕ × ℕ) => bipMatch p.1 (adjL p.2)) (encPair (encList encUnary) eEL) eEL := by
  unfold bipMatch
  refine (iterateWith_spec (par := fun p => p) (count := fun p => p.1.length)
    (init := fun _ => []) (step := fun p M => augStep p.1 (adjL p.2) M)
    (encPar := encPair (encList encUnary) eEL) id' (by fun_prop) (const _) mml_augStep_pt
    (fun p i M => MInv p.1 i M) (fun p => ⟨by simp, fun e he => by simp at he⟩)
    (fun p i M _ h => mml_mInv_step p.1 p.2 i M h)
    (size := fun p => (encPair (encList encUnary) eEL p).length * ((encPair (encList encUnary) eEL p).length + 2)
      * (4 * (encPair (encList encUnary) eEL p).length + 1)) ?_ ?_).1
  · exact (PolyBounded.self.mul (PolyBounded.self.add (PolyBounded.const 2))).mul
      (((PolyBounded.const 4).mul PolyBounded.self).add (PolyBounded.const 1))
  · intro p i M hi h
    have hT : (encList encUnary p.1).length ≤ (encPair (encList encUnary) eEL p).length := by
      simp only [encPair_apply, List.length_append, length_frame]; omega
    have h3 := mml_length_le_enc encUnary p.1
    have he : ∀ e ∈ M, (eE e).length ≤ 2 * (encPair (encList encUnary) eEL p).length := by
      intro e he
      rw [mml_len_eE]
      obtain ⟨h1, h2⟩ := h.2 e he
      have a1 := mml_len_mem encUnary h1
      have a2 := mml_len_mem encUnary h2
      simp only [encUnary_apply, List.length_replicate] at a1 a2
      omega
    have hl := mml_len_le eE M _ he
    have hM : M.length ≤ (encPair (encList encUnary) eEL p).length * ((encPair (encList encUnary) eEL p).length + 2) :=
      h.1.trans (Nat.mul_le_mul (by omega) (by omega))
    have := Nat.mul_le_mul_right (2 * (2 * (encPair (encList encUnary) eEL p).length) + 1) hM
    dsimp only [eEL]
    nlinarith

def coreL (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter (fun e => !(e.1 == e.2) && !decide ((e.1, e.1) ∈ l) && !decide ((e.2, e.2) ∈ l))

def vertL (N : ℕ) (C : List (ℕ × ℕ)) : List ℕ :=
  (List.range N).filter (fun v => C.any (fun e => e.1 == v || e.2 == v))

def loopL (N : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  ((List.range N).filter (fun v => decide ((v, v) ∈ l))).length

def mmL (p : ℕ × List (ℕ × ℕ)) : ℕ :=
  (bipNu (vertL p.1 (coreL p.2)) (adjL (coreL p.2)) + 1) / 2 + loopL p.1 p.2

theorem mml_mem_loopVs (l : List (ℕ × ℕ)) (v : ℕ) : v ∈ loopVs l.toFinset ↔ (v, v) ∈ l := by
  unfold loopVs
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he, he'⟩, rfl⟩
    have : e = (e.1, e.1) := by ext <;> simp [he']
    rw [this] at he; exact he
  · intro h; exact ⟨(v, v), ⟨h, rfl⟩, rfl⟩

theorem mml_mem_core (l : List (ℕ × ℕ)) (e : ℕ × ℕ) : e ∈ coreE l.toFinset ↔ e ∈ coreL l := by
  unfold coreE coreL
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, mml_mem_loopVs, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_false_iff_not, ne_eq]
  tauto

theorem mml_adj_eq (l : List (ℕ × ℕ)) :
    (fun a b => decide ((a, b) ∈ coreE l.toFinset ∨ (b, a) ∈ coreE l.toFinset)) = adjL (coreL l) := by
  funext a b
  unfold adjL
  rw [Bool.decide_or]
  exact congrArg₂ (· || ·) (decide_eq_decide.2 (mml_mem_core _ _)) (decide_eq_decide.2 (mml_mem_core _ _))

theorem mml_verts_eq (N : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    vertsOf (coreE l.toFinset) = vertL N (coreL l) := by
  unfold vertsOf
  have hfs : ((coreE l.toFinset).image Prod.fst ∪ (coreE l.toFinset).image Prod.snd) =
      (vertL N (coreL l)).toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, mml_mem_core, List.mem_toFinset, vertL,
      List.mem_filter, List.mem_range, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨(hl e (List.mem_filter.1 he).1).1, e, he, Or.inl rfl⟩
      · exact ⟨(hl e (List.mem_filter.1 he).1).2, e, he, Or.inr rfl⟩
    · rintro ⟨_, e, he, h | h⟩
      · exact Or.inl ⟨e, he, h⟩
      · exact Or.inr ⟨e, he, h⟩
  rw [hfs]
  have hnd : (vertL N (coreL l)).Nodup := (List.nodup_range).filter _
  refine (List.toFinset_sort (· ≤ ·) hnd).2 ?_
  have : (vertL N (coreL l)).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  exact this.imp (fun h => le_of_lt h)

theorem mml_loop_eq (N : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    (loopVs l.toFinset).card = loopL N l := by
  unfold loopL
  have hfs : loopVs l.toFinset = ((List.range N).filter (fun v => decide ((v, v) ∈ l))).toFinset := by
    ext v
    simp only [mml_mem_loopVs, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨(hl _ h).1, h⟩
    · intro h; exact h.2
  rw [hfs, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

theorem mml_spec (N : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    mmL (N, l) = fracMM l.toFinset := by
  unfold mmL fracMM
  rw [mml_adj_eq, mml_verts_eq N l hl, mml_loop_eq N l hl]

abbrev eIn : ℕ × List (ℕ × ℕ) ↪ List Bool := encPair encUnary (encList (encPair encUnary encUnary))

theorem mml_core_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => coreL p.2) eIn eEL := by
  unfold coreL; fun_prop

theorem mml_vert_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => vertL p.1 (coreL p.2))
    eIn (encList encUnary) := by
  unfold vertL
  have hany : ComputableTidilyInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => (coreL q.1.2).any (fun e => e.1 == q.2 || e.2 == q.2))
      (encPair eIn encUnary) encBool := by
    have hc : ComputableTidilyInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => coreL q.1.2)
        (encPair eIn encUnary) eEL :=
      mml_core_pt.comp (fst eIn encUnary)
    exact anyWithInput (test := fun (q : (ℕ × List (ℕ × ℕ)) × ℕ) (e : ℕ × ℕ) => e.1 == q.2 || e.2 == q.2)
      hc (by fun_prop)
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1) eIn (encList encUnary) := by
    fun_prop
  exact filterWithInput (test := fun (p : ℕ × List (ℕ × ℕ)) (v : ℕ) => (coreL p.2).any (fun e => e.1 == v || e.2 == v))
    hr hany

theorem mml_loop_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => loopL p.1 p.2) eIn encUnary := by
  unfold loopL
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1) eIn (encList encUnary) := by
    fun_prop
  have ht : ComputableTidilyInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => decide ((q.2, q.2) ∈ q.1.2))
      (encPair eIn encUnary) encBool := by
    fun_prop
  have hf : ComputableTidilyInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => (List.range p.1).filter (fun v => decide ((v, v) ∈ p.2)))
      eIn (encList encUnary) :=
    filterWithInput (test := fun (p : ℕ × List (ℕ × ℕ)) (v : ℕ) => decide ((v, v) ∈ p.2)) hr ht
  exact (length_list encUnary).comp hf

theorem mml_vc_pt : ComputableTidilyInPolyTime (fun p : ℕ × List (ℕ × ℕ) => (vertL p.1 (coreL p.2), coreL p.2))
    eIn (encPair (encList encUnary) eEL) := prod mml_vert_pt mml_core_pt

theorem mml_bm_pt : ComputableTidilyInPolyTime
    (fun p : ℕ × List (ℕ × ℕ) => bipMatch (vertL p.1 (coreL p.2)) (adjL (coreL p.2))) eIn eEL :=
  comp (f := fun p : List ℕ × List (ℕ × ℕ) => bipMatch p.1 (adjL p.2))
    (g := fun p : ℕ × List (ℕ × ℕ) => (vertL p.1 (coreL p.2), coreL p.2)) mml_bipMatch_pt mml_vc_pt

theorem mml_nu_pt : ComputableTidilyInPolyTime
    (fun p : ℕ × List (ℕ × ℕ) => bipNu (vertL p.1 (coreL p.2)) (adjL (coreL p.2))) eIn encUnary :=
  comp (f := List.length) (g := fun p : ℕ × List (ℕ × ℕ) => bipMatch (vertL p.1 (coreL p.2)) (adjL (coreL p.2)))
    (length_list eE) mml_bm_pt

theorem mml_pt : ComputableTidilyInPolyTime mmL eIn encUnary := by
  have h := mml_nu_pt
  have h2 := mml_loop_pt
  have h3 : ComputableTidilyInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => (bipNu (vertL p.1 (coreL p.2)) (adjL (coreL p.2)) + 1) / 2) eIn encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => (bipNu (vertL p.1 (coreL p.2)) (adjL (coreL p.2)) + 1) / 2 + loopL p.1 p.2)
      eIn encUnary := by
    fun_prop
  exact h4

end ShiAuthMML

namespace ShiAuthentication.BA.Poly

open Turing.MultiTapeTM (ComputableTidilyInPolyTime)

theorem mmL_exists : ∃ mmL : ℕ × List (ℕ × ℕ) → ℕ, MMSpec mmL ∧
    ComputableTidilyInPolyTime mmL encMMIn Turing.MultiTapeTM.encUnary :=
  ⟨ShiAuthMML.mmL, fun N l hl => ShiAuthMML.mml_spec N l hl, ShiAuthMML.mml_pt⟩

end ShiAuthentication.BA.Poly


