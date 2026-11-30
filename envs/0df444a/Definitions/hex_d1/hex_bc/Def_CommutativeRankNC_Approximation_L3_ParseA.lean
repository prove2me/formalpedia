-- Prove2me | Definitions.hex_d1.hex_bc.Def_CommutativeRankNC_Approximation_L3_ParseA
-- name    : CommutativeRankNC_Approximation_L3_ParseA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:57:19.108504+00:00
-- url     : https://prove2.me/theorems/d1bc65b0-43ed-56b9-9862-021a719c6774
-- title:
--   Input parsing circuits (part 1)
-- statement:
--   Arrays that parse the input encoding (unary dimensions $n$, $m$, then the rational entries with signed binary numerators and binary denominators): one-hot dimension indicators and the generic parallel-prefix machinery, with value lemmas for the encoding lists.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_6c.hex_a1.Def_CommutativeRankNC_Approximation_UC_Sem
import Definitions.hex_1d.hex_3f.Def_CommutativeRankNC_Approximation_RationalInput
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
def hE : E :=
  .iter (.add .N (.c 2)) (.lt (.pow2 (.v 0)) (.add .N (.c 2)) (.add (.v 0) (.c 1)) (.v 0)) (.c 0)
def hstep (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (if 2 ^ p.1 < N + 2 then p.1 + 1 else p.1, p.2 + 1)
def hgt (N : ℕ) : ℕ := ((hstep N)^[N + 2] (0, 0)).1
theorem hE_eval (N : ℕ) (σ : List ℕ) : hE.eval N σ = hgt N := by
  simp only [hE, E.eval, hgt]
  rfl
theorem hstep_inv (N t : ℕ) :
    let a := ((hstep N)^[t] (0, 0)).1
    a ≤ t ∧ (N + 2 ≤ 2 ^ a ∨ a = t) ∧ (a = 0 ∨ 2 ^ (a - 1) < N + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only at ih ⊢
    rw [Function.iterate_succ_apply']
    generalize ((hstep N)^[t] (0, 0)) = q at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [hstep]
    split_ifs with h
    · refine ⟨by omega, ?_, Or.inr (by simpa using h)⟩
      rcases h2 with h2 | h2
      · omega
      · right; omega
    · refine ⟨by omega, Or.inl (by omega), h3⟩
theorem hgt_spec (N : ℕ) : N + 2 ≤ 2 ^ hgt N ∧ 1 ≤ hgt N ∧ 2 ^ hgt N ≤ 2 * (N + 2) := by
  obtain ⟨h1, h2, h3⟩ := hstep_inv N (N + 2)
  have hA : N + 2 ≤ 2 ^ hgt N := by
    rcases h2 with h2 | h2
    · exact h2
    · unfold hgt; rw [h2]
      exact le_of_lt (Nat.lt_two_pow_self)
  have hpos : 1 ≤ hgt N := by
    by_contra hc
    have : hgt N = 0 := by omega
    rw [this] at hA; simp at hA
  refine ⟨hA, hpos, ?_⟩
  rcases h3 with h3 | h3
  · exfalso; unfold hgt at hpos; omega
  · have : 2 ^ hgt N = 2 * 2 ^ (hgt N - 1) := by
      rw [← pow_succ']; congr 1; omega
    unfold hgt at this ⊢; omega
theorem hgt_le_logBound (N : ℕ) : hgt N ≤ logBound N := by
  obtain ⟨h1, h2, h3⟩ := hgt_spec N
  have : 2 ^ (hgt N - 1) ≤ N + 2 := by
    have : 2 ^ hgt N = 2 * 2 ^ (hgt N - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have := (Nat.le_log2 (by omega : N + 2 ≠ 0)).2 this
  unfold logBound; omega
theorem lt_two_pow_hgt (N : ℕ) : N + 1 < 2 ^ hgt N := by
  have := (hgt_spec N).1; omega
theorem forall₂_app2 {ds p : List ℕ} {A B ℓ i : ℕ} :
    List.Forall₂ (· < ·) (p ++ [ℓ, i]) (ds ++ [A, B]) ↔
      List.Forall₂ (· < ·) p ds ∧ ℓ < A ∧ i < B := by
  induction p generalizing ds with
  | nil =>
    cases ds with
    | nil => simp
    | cons d ds =>
      simp only [List.nil_append, List.cons_append]
      constructor
      · intro h
        have := h.length_eq; simp at this
      · rintro ⟨h, _⟩; cases h
  | cons a p ih =>
    cases ds with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      constructor
      · intro h
        have := h.length_eq; simp at this
      · rintro ⟨h, _⟩; cases h
    | cons d ds =>
      simp only [List.cons_append, List.forall₂_cons, ih]
      tauto
theorem lin_app2 {ds p : List ℕ} {A B ℓ i : ℕ} (h : p.length = ds.length) :
    lin (ds ++ [A, B]) (p ++ [ℓ, i]) = lin ds p * (A * B) + (ℓ * B + i) := by
  induction ds generalizing p with
  | nil =>
    cases p with
    | nil => simp [lin]
    | cons _ _ => simp at h
  | cons d ds ih =>
    cases p with
    | nil => simp at h
    | cons a p =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, lin, List.headD_cons, List.tail_cons, List.prod_cons,
        List.prod_append, ih h]
      simp only [List.prod_nil, mul_one]
      ring
theorem lin_lt_prod {ds idx : List ℕ} (h : List.Forall₂ (· < ·) idx ds) : lin ds idx < ds.prod :=
  (indices_lin ds idx h).1
def pv (L : ℕ) : List E := (List.range L).map E.v
theorem pv_eval (N : ℕ) (p l : List ℕ) : (pv p.length).map (E.eval N (p ++ l)) = p := by
  apply List.ext_getElem
  · simp [pv]
  · intro n h1 h2
    simp only [pv, List.map_map, List.getElem_map, List.getElem_range, Function.comp, E.eval]
    simp at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h2)]
    simp [List.getElem?_eq_getElem h2]
theorem getD_app_len (p l : List ℕ) (k : ℕ) : (p ++ l).getD (p.length + k) 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem getD_app_lt (p l : List ℕ) (k : ℕ) (hk : k < p.length) :
    (p ++ l).getD k 0 = p.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
theorem declAt_of {P : Prog} {a : ℕ} {d : Decl} (hd : P.decls[a]? = some d) : declAt P a = d := by
  simp [declAt, List.getD_eq_getElem?_getD, hd]
theorem lt_len_of {P : Prog} {a : ℕ} {d : Decl} (hd : P.decls[a]? = some d) :
    a < P.decls.length := (List.getElem?_eq_some_iff.mp hd).1
theorem resolve_arr {P : Prog} {N a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E} {d : Decl}
    (hd : P.decls[b]? = some d) (hidx : List.Forall₂ (· < ·) (es.map (E.eval N σ)) (d.dimsN N))
    (hlt : b < a ∨ (b = a ∧ lin (d.dimsN N) (es.map (E.eval N σ)) < cur)) :
    (Ref.arr b es).resolve P N a cur σ =
      some (offN P N b + lin (d.dimsN N) (es.map (E.eval N σ))) := by
  simp only [Ref.resolve, hd]
  rw [if_pos ⟨hidx, hlt⟩]
theorem resolve_arr_none {P : Prog} {N a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E} {d : Decl}
    (hd : P.decls[b]? = some d)
    (hidx : ¬ List.Forall₂ (· < ·) (es.map (E.eval N σ)) (d.dimsN N)) :
    (Ref.arr b es).resolve P N a cur σ = none := by
  simp only [Ref.resolve, hd]
  rw [if_neg (fun h => hidx h.1)]
theorem resolve_inp {P : Prog} {N a cur : ℕ} {σ : List ℕ} {e : E} (h : e.eval N σ < N) :
    (Ref.inp e).resolve P N a cur σ = some (e.eval N σ) := by
  simp [Ref.resolve, h]
theorem resolve_inp_none {P : Prog} {N a cur : ℕ} {σ : List ℕ} {e : E} (h : ¬ e.eval N σ < N) :
    (Ref.inp e).resolve P N a cur σ = none := by
  simp [Ref.resolve, h]
theorem refVal_arr {P : Prog} {x : List Bool} {a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E}
    {d : Decl} (hd : P.decls[b]? = some d)
    (hidx : List.Forall₂ (· < ·) (es.map (E.eval x.length σ)) (d.dimsN x.length))
    (hlt : b < a ∨ (b = a ∧ lin (d.dimsN x.length) (es.map (E.eval x.length σ)) < cur)) :
    refVal P x a cur σ (.arr b es) = val P x b (es.map (E.eval x.length σ)) := by
  simp only [refVal, resolve_arr hd hidx hlt]
  have hb := lt_len_of hd
  have h2 := wires_arr P x b (es.map (E.eval x.length σ)) hb (by rw [declAt_of hd]; exact hidx)
  rw [declAt_of hd] at h2
  exact h2
theorem refVal_arr_none {P : Prog} {x : List Bool} {a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E}
    {d : Decl} (hd : P.decls[b]? = some d)
    (hidx : ¬ List.Forall₂ (· < ·) (es.map (E.eval x.length σ)) (d.dimsN x.length)) :
    refVal P x a cur σ (.arr b es) = false := by
  simp only [refVal, resolve_arr_none hd hidx]
theorem refVal_inp {P : Prog} {x : List Bool} {a cur : ℕ} {σ : List ℕ} {e : E}
    (h : e.eval x.length σ < x.length) :
    refVal P x a cur σ (.inp e) = x.getD (e.eval x.length σ) false := by
  simp only [refVal, resolve_inp h]
  exact wires_input P x _ h
theorem refVal_inp_none {P : Prog} {x : List Bool} {a cur : ℕ} {σ : List ℕ} {e : E}
    (h : ¬ e.eval x.length σ < x.length) : refVal P x a cur σ (.inp e) = false := by
  simp only [refVal, resolve_inp_none h]
theorem bodyVal_and (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (r s : Ref) :
    bodyVal P x a cur σ (.and r s) = (refVal P x a cur σ r && refVal P x a cur σ s) := by
  simp only [bodyVal, refVal]
  cases r.resolve P x.length a cur σ <;> cases s.resolve P x.length a cur σ <;> simp
theorem bodyVal_or (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (r s : Ref)
    (hr : r.resolve P x.length a cur σ ≠ none) (hs : s.resolve P x.length a cur σ ≠ none) :
    bodyVal P x a cur σ (.or r s) = (refVal P x a cur σ r || refVal P x a cur σ s) := by
  simp only [bodyVal, refVal]
  cases h1 : r.resolve P x.length a cur σ <;> cases h2 : s.resolve P x.length a cur σ <;> simp_all
theorem bodyVal_not (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (r : Ref)
    (hr : r.resolve P x.length a cur σ ≠ none) :
    bodyVal P x a cur σ (.not r) = !refVal P x a cur σ r := by
  simp only [bodyVal, refVal]
  cases h1 : r.resolve P x.length a cur σ <;> simp_all
theorem bodyVal_ite (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (e₁ e₂ : E) (t f : Body) :
    bodyVal P x a cur σ (.ite e₁ e₂ t f) =
      if e₁.eval x.length σ < e₂.eval x.length σ then bodyVal P x a cur σ t
      else bodyVal P x a cur σ f := rfl
theorem bodyVal_const (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (b : Bool) :
    bodyVal P x a cur σ (.const b) = b := rfl
theorem refDep_arr_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E} {d : Decl}
    (hd : P.decls[b]? = some d) (D : ℕ)
    (hD : ∀ idx, List.Forall₂ (· < ·) idx (d.dimsN N) → dep P N b idx ≤ D) :
    refDep P N a cur σ (.arr b es) ≤ D := by
  unfold refDep
  simp only [Ref.resolve, hd]
  split_ifs with h
  · simp only
    have h2 := depths_arr P N b (es.map (E.eval N σ)) (lt_len_of hd)
      (by rw [declAt_of hd]; exact h.1)
    rw [declAt_of hd] at h2
    rw [h2]; exact hD _ h.1
  · exact Nat.zero_le _
theorem refDep_inp_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {e : E} :
    refDep P N a cur σ (.inp e) ≤ 0 := by
  unfold refDep
  simp only [Ref.resolve]
  split_ifs with h
  · simp only; rw [depths_input P N _ h]
  · exact le_rfl
theorem bodyDep_and_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {r s : Ref} {D : ℕ}
    (hr : refDep P N a cur σ r ≤ D) (hs : refDep P N a cur σ s ≤ D) :
    bodyDep P N a cur σ (.and r s) ≤ D + 1 := by
  simp only [bodyDep]; omega
theorem bodyDep_or_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {r s : Ref} {D : ℕ}
    (hr : refDep P N a cur σ r ≤ D) (hs : refDep P N a cur σ s ≤ D) :
    bodyDep P N a cur σ (.or r s) ≤ D + 1 := by
  simp only [bodyDep]; omega
theorem bodyDep_not_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {r : Ref} {D : ℕ}
    (hr : refDep P N a cur σ r ≤ D) : bodyDep P N a cur σ (.not r) ≤ D + 1 := by
  simp only [bodyDep]; omega
theorem bodyDep_ite_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {e₁ e₂ : E} {t f : Body} {D : ℕ}
    (ht : e₁.eval N σ < e₂.eval N σ → bodyDep P N a cur σ t ≤ D)
    (hf : ¬ e₁.eval N σ < e₂.eval N σ → bodyDep P N a cur σ f ≤ D) :
    bodyDep P N a cur σ (.ite e₁ e₂ t f) ≤ D := by
  simp only [bodyDep]; split_ifs with h
  · exact ht h
  · exact hf h
theorem bodyDep_const_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {b : Bool} {D : ℕ} :
    bodyDep P N a cur σ (.const b) ≤ D := by
  simp [bodyDep]
theorem refDep_arr_le2 {P : Prog} {N a cur : ℕ} {σ : List ℕ} {b : ℕ} {es : List E} {d : Decl}
    (hd : P.decls[b]? = some d) (D : ℕ)
    (hD : List.Forall₂ (· < ·) (es.map (E.eval N σ)) (d.dimsN N) →
      dep P N b (es.map (E.eval N σ)) ≤ D) :
    refDep P N a cur σ (.arr b es) ≤ D := by
  unfold refDep
  simp only [Ref.resolve, hd]
  split_ifs with h
  · simp only
    have h2 := depths_arr P N b (es.map (E.eval N σ)) (lt_len_of hd)
      (by rw [declAt_of hd]; exact h.1)
    rw [declAt_of hd] at h2
    rw [h2]; exact hD h.1
  · exact Nat.zero_le _
theorem getD_app_len0 (p l : List ℕ) : (p ++ l).getD p.length 0 = l.getD 0 0 := by
  simpa using getD_app_len p l 0
theorem getD_app_len1 (p l : List ℕ) : (p ++ l).getD (p.length + 1) 0 = l.getD 1 0 :=
  getD_app_len p l 1
theorem getD_app_len2 (p l : List ℕ) : (p ++ l).getD (p.length + 2) 0 = l.getD 2 0 :=
  getD_app_len p l 2
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
def chRef (self L k : ℕ) : Ref :=
  .arr self (pv L ++ [.sub (.v L) (.c 1), .add (.mul (.c 2) (.v (L + 1))) (.c k)])
def opB (isOr : Bool) (r s : Ref) : Body := if isOr then .or r s else .and r s
def treeD (pre : List E) (K : E) (isOr : Bool) (leaf : Body) (self : ℕ) : Decl where
  dims := pre ++ [.add hE (.c 1), .pow2 hE]
  body := .ite (.v pre.length) (.c 1)
    (.ite (.v (pre.length + 1)) K leaf (.const (!isOr)))
    (opB isOr (chRef self pre.length 0) (chRef self pre.length 1))
theorem treeD_body (pre : List E) (K : E) (isOr : Bool) (leaf : Body) (self : ℕ) :
    (treeD pre K isOr leaf self).body = .ite (.v pre.length) (.c 1)
      (.ite (.v (pre.length + 1)) K leaf (.const (!isOr)))
      (opB isOr (chRef self pre.length 0) (chRef self pre.length 1)) := rfl
theorem treeD_dimsN (pre : List E) (K : E) (isOr : Bool) (leaf : Body) (self N : ℕ) :
    (treeD pre K isOr leaf self).dimsN N =
      pre.map (E.eval N []) ++ [hgt N + 1, 2 ^ hgt N] := by
  simp [treeD, Decl.dimsN, E.eval, hE_eval]
open Classical in
noncomputable def tv (isOr : Bool) (F : ℕ → Bool) (Kv lo hi : ℕ) : Bool :=
  if isOr then decide (∃ r, lo ≤ r ∧ r < hi ∧ r < Kv ∧ F r = true)
  else decide (∀ r, lo ≤ r → r < hi → r < Kv → F r = true)
theorem tv_split (isOr : Bool) (F : ℕ → Bool) (Kv lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    tv isOr F Kv lo hi =
      (if isOr then (tv isOr F Kv lo mid || tv isOr F Kv mid hi)
       else (tv isOr F Kv lo mid && tv isOr F Kv mid hi)) := by
  cases isOr
  · simp only [tv, Bool.false_eq_true, if_false]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨fun r a b c => h r a (by omega) c, fun r a b c => h r (by omega) b c⟩
    · rintro ⟨ha, hb⟩ r a b c
      by_cases hr : r < mid
      · exact ha r a hr c
      · exact hb r (by omega) b c
  · simp only [tv, if_true]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    constructor
    · rintro ⟨r, a, b, c, d⟩
      by_cases hr : r < mid
      · exact Or.inl ⟨r, a, hr, c, d⟩
      · exact Or.inr ⟨r, by omega, b, c, d⟩
    · rintro (⟨r, a, b, c, d⟩ | ⟨r, a, b, c, d⟩)
      · exact ⟨r, a, by omega, c, d⟩
      · exact ⟨r, by omega, b, c, d⟩
theorem tv_single (isOr : Bool) (F : ℕ → Bool) (Kv i : ℕ) :
    tv isOr F Kv i (i + 1) = if i < Kv then F i else !isOr := by
  apply Bool.eq_iff_iff.2
  cases isOr <;> simp only [tv, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  · by_cases h : i < Kv
    · rw [if_pos h]; constructor
      · intro hh; exact hh i le_rfl (by omega) h
      · intro hh r a b _
        obtain rfl : r = i := by omega
        exact hh
    · rw [if_neg h]; simp only [Bool.not_false, iff_true]; intro r a b c; omega
  · by_cases h : i < Kv
    · rw [if_pos h]; constructor
      · rintro ⟨r, a, b, _, d⟩
        obtain rfl : r = i := by omega
        exact d
      · intro hh; exact ⟨i, le_rfl, by omega, h, hh⟩
    · rw [if_neg h]
      simp only [Bool.not_true, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro r a b c; omega
theorem tv_root (isOr : Bool) (F : ℕ → Bool) (Kv B : ℕ) (h : Kv ≤ B) :
    tv isOr F Kv 0 B = if isOr then decide (∃ r < Kv, F r = true)
      else decide (∀ r < Kv, F r = true) := by
  cases isOr <;> simp only [tv] <;> apply Bool.eq_iff_iff.2 <;> simp
  · constructor
    · intro hh r hr; exact hh r (by omega) hr
    · intro hh r _ hr; exact hh r hr
  · constructor
    · rintro ⟨r, _, hr, d⟩; exact ⟨r, hr, d⟩
    · rintro ⟨r, hr, d⟩; exact ⟨r, by omega, hr, d⟩
theorem bodyVal_opB (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (isOr : Bool) (r s : Ref)
    (hr : r.resolve P x.length a cur σ ≠ none) (hs : s.resolve P x.length a cur σ ≠ none) :
    bodyVal P x a cur σ (opB isOr r s) =
      if isOr then (refVal P x a cur σ r || refVal P x a cur σ s)
      else (refVal P x a cur σ r && refVal P x a cur σ s) := by
  cases isOr
  · simp only [opB, Bool.false_eq_true, if_false]; exact bodyVal_and P x a cur σ r s
  · simp only [opB, if_true]; exact bodyVal_or P x a cur σ r s hr hs
theorem bodyDep_opB_le {P : Prog} {N a cur : ℕ} {σ : List ℕ} {isOr : Bool} {r s : Ref} {D : ℕ}
    (hr : refDep P N a cur σ r ≤ D) (hs : refDep P N a cur σ s ≤ D) :
    bodyDep P N a cur σ (opB isOr r s) ≤ D + 1 := by
  cases isOr
  · exact bodyDep_and_le hr hs
  · exact bodyDep_or_le hr hs
theorem chRef_eval (N : ℕ) (p : List ℕ) (ℓ i k : ℕ) :
    (pv p.length ++ [E.sub (.v p.length) (.c 1), E.add (.mul (.c 2) (.v (p.length + 1))) (.c k)]).map
      (E.eval N (p ++ [ℓ, i])) = p ++ [ℓ - 1, 2 * i + k] := by
  simp only [List.map_append, pv_eval, List.map_cons, List.map_nil, E.eval, getD_app_len0,
    getD_app_len1]
  simp
section tree
variable (P : Prog) (x : List Bool) (a : ℕ) (pre : List E) (K : E) (isOr : Bool) (leaf : Body)
theorem tree_val (hd : P.decls[a]? = some (treeD pre K isOr leaf a))
    (p : List ℕ) (hp : List.Forall₂ (· < ·) p (pre.map (E.eval x.length [])))
    (Kv : ℕ) (hK : ∀ r, K.eval x.length (p ++ [0, r]) = Kv)
    (F : ℕ → Bool)
    (hF : ∀ r < Kv, r < 2 ^ hgt x.length →
      bodyVal P x a (lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [0, r])) (p ++ [0, r])
        leaf = F r) :
    ∀ ℓ i, ℓ ≤ hgt x.length → (i + 1) * 2 ^ ℓ ≤ 2 ^ hgt x.length →
      val P x a (p ++ [ℓ, i]) = tv isOr F Kv (i * 2 ^ ℓ) ((i + 1) * 2 ^ ℓ) := by
  have ha := lt_len_of hd
  have hL : pre.length = p.length := by
    have := hp.length_eq; simpa using this.symm
  have hdims := treeD_dimsN pre K isOr leaf a x.length
  have hplen : p.length = (pre.map (E.eval x.length [])).length := hp.length_eq
  intro ℓ
  induction ℓ with
  | zero =>
    intro i _ hi
    simp only [pow_zero, mul_one] at hi ⊢
    have hidx : p ++ [0, i] ∈ indices ((declAt P a).dimsN x.length) := by
      rw [indices_mem_iff, declAt_of hd, hdims, forall₂_app2]
      exact ⟨hp, by omega, by omega⟩
    rw [val_unfold P x a _ ha hidx, declAt_of hd, tv_single]
    rw [treeD_body, hL]
    simp only [bodyVal_ite, E.eval, getD_app_len0, getD_app_len1]
    simp only [List.getD_cons_zero, List.getD_cons_succ, zero_lt_one, if_true, hK]
    split_ifs with h
    · exact hF i h (by omega)
    · rfl
  | succ ℓ ih =>
    intro i hℓ hi
    have h2 : 2 * i + 2 ≤ 2 ^ hgt x.length := by
      have : (2 * i + 2) * 1 ≤ (2 * i + 2) * 2 ^ ℓ :=
        Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
      have e : (i + 1) * 2 ^ (ℓ + 1) = (2 * i + 2) * 2 ^ ℓ := by ring
      omega
    have hidx : p ++ [ℓ + 1, i] ∈ indices ((declAt P a).dimsN x.length) := by
      rw [indices_mem_iff, declAt_of hd, hdims, forall₂_app2]
      exact ⟨hp, by omega, by omega⟩
    rw [val_unfold P x a _ ha hidx, declAt_of hd]
    have hcur := lin_app2 (ds := pre.map (E.eval x.length [])) (A := hgt x.length + 1)
      (B := 2 ^ hgt x.length) (ℓ := ℓ + 1) (i := i) hplen
    have hres : ∀ k, k < 2 →
        (chRef a p.length k).resolve P x.length a
          (lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [ℓ + 1, i])) (p ++ [ℓ + 1, i]) =
          some (offN P x.length a + lin ((treeD pre K isOr leaf a).dimsN x.length)
            (p ++ [ℓ, 2 * i + k])) ∧
        refVal P x a (lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [ℓ + 1, i]))
          (p ++ [ℓ + 1, i]) (chRef a p.length k) = val P x a (p ++ [ℓ, 2 * i + k]) := by
      intro k hk
      have hev := chRef_eval x.length p (ℓ + 1) i k
      simp only [Nat.add_sub_cancel] at hev
      have hf2 : List.Forall₂ (· < ·) (p ++ [ℓ, 2 * i + k])
          ((treeD pre K isOr leaf a).dimsN x.length) := by
        rw [hdims, forall₂_app2]; exact ⟨hp, by omega, by omega⟩
      have hlin : lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [ℓ, 2 * i + k]) <
          lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [ℓ + 1, i]) := by
        rw [hdims, lin_app2 hplen, lin_app2 hplen]
        have : (ℓ + 1) * 2 ^ hgt x.length = ℓ * 2 ^ hgt x.length + 2 ^ hgt x.length := by ring
        omega
      constructor
      · unfold chRef
        rw [resolve_arr hd (by rw [hev]; exact hf2) (Or.inr ⟨rfl, by rw [hev]; exact hlin⟩), hev]
      · unfold chRef
        rw [refVal_arr hd (by rw [hev]; exact hf2) (Or.inr ⟨rfl, by rw [hev]; exact hlin⟩), hev]
    rw [treeD_body, hL]
    simp only [bodyVal_ite, E.eval, getD_app_len0, List.getD_cons_zero]
    rw [if_neg (by omega)]
    rw [bodyVal_opB _ _ _ _ _ _ _ _ (by rw [(hres 0 (by omega)).1]; simp)
      (by rw [(hres 1 (by omega)).1]; simp), (hres 0 (by omega)).2, (hres 1 (by omega)).2]
    have e1 : (2 * i + 1) * 2 ^ ℓ ≤ 2 ^ hgt x.length := by
      have : (2 * i + 1) * 2 ^ ℓ ≤ (i + 1) * 2 ^ (ℓ + 1) := by
        have : (i + 1) * 2 ^ (ℓ + 1) = (2 * i + 1) * 2 ^ ℓ + 2 ^ ℓ := by ring
        rw [this]; exact Nat.le_add_right _ _
      exact le_trans this hi
    simp only [Nat.add_zero]
    have e2 : (2 * i + 1 + 1) * 2 ^ ℓ ≤ 2 ^ hgt x.length := by
      have : (2 * i + 1 + 1) * 2 ^ ℓ = (i + 1) * 2 ^ (ℓ + 1) := by ring
      omega
    rw [ih _ (by omega) e1, ih _ (by omega) e2]
    have q1 : i * 2 ^ (ℓ + 1) = (2 * i) * 2 ^ ℓ := by ring
    have q2 : (i + 1) * 2 ^ (ℓ + 1) = (2 * i + 1 + 1) * 2 ^ ℓ := by ring
    rw [q1, q2, tv_split isOr F Kv (2 * i * 2 ^ ℓ) ((2 * i + 1) * 2 ^ ℓ) ((2 * i + 1 + 1) * 2 ^ ℓ) (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))]
theorem tree_root (hd : P.decls[a]? = some (treeD pre K isOr leaf a))
    (p : List ℕ) (hp : List.Forall₂ (· < ·) p (pre.map (E.eval x.length [])))
    (Kv : ℕ) (hK : ∀ r, K.eval x.length (p ++ [0, r]) = Kv) (hKv : Kv ≤ 2 ^ hgt x.length)
    (F : ℕ → Bool)
    (hF : ∀ r < Kv,
      bodyVal P x a (lin ((treeD pre K isOr leaf a).dimsN x.length) (p ++ [0, r])) (p ++ [0, r])
        leaf = F r) :
    val P x a (p ++ [hgt x.length, 0]) = if isOr then decide (∃ r < Kv, F r = true)
      else decide (∀ r < Kv, F r = true) := by
  rw [tree_val P x a pre K isOr leaf hd p hp Kv hK F (fun r hr _ => hF r hr) _ 0 le_rfl
    (by simp)]
  simp only [zero_mul, zero_add, one_mul]
  rw [tv_root _ _ _ _ hKv]
theorem tree_dep (N : ℕ) (hd : P.decls[a]? = some (treeD pre K isOr leaf a))
    (p : List ℕ) (hp : List.Forall₂ (· < ·) p (pre.map (E.eval N []))) (D : ℕ)
    (hD : ∀ r, r < 2 ^ hgt N →
      bodyDep P N a (lin ((treeD pre K isOr leaf a).dimsN N) (p ++ [0, r])) (p ++ [0, r]) leaf ≤ D) :
    ∀ ℓ i, ℓ < hgt N + 1 → i < 2 ^ hgt N → dep P N a (p ++ [ℓ, i]) ≤ D + ℓ := by
  have ha := lt_len_of hd
  have hL : pre.length = p.length := by
    have := hp.length_eq; simpa using this.symm
  have hdims := treeD_dimsN pre K isOr leaf a N
  intro ℓ
  induction ℓ with
  | zero =>
    intro i hℓ hi
    have hidx : p ++ [0, i] ∈ indices ((declAt P a).dimsN N) := by
      rw [indices_mem_iff, declAt_of hd, hdims, forall₂_app2]
      exact ⟨hp, by omega, by omega⟩
    refine le_trans (dep_unfold_le P N a _ ha hidx) ?_
    rw [declAt_of hd]
    rw [treeD_body, hL]
    apply bodyDep_ite_le
    · intro _
      apply bodyDep_ite_le
      · intro _; simpa using hD i hi
      · intro _; exact bodyDep_const_le
    · intro h; simp [E.eval, getD_app_len0] at h
  | succ ℓ ih =>
    intro i hℓ hi
    have hidx : p ++ [ℓ + 1, i] ∈ indices ((declAt P a).dimsN N) := by
      rw [indices_mem_iff, declAt_of hd, hdims, forall₂_app2]
      exact ⟨hp, by omega, by omega⟩
    refine le_trans (dep_unfold_le P N a _ ha hidx) ?_
    rw [declAt_of hd]
    rw [treeD_body, hL]
    apply bodyDep_ite_le
    · intro h; simp [E.eval, getD_app_len0] at h
    · intro _
      have hc : ∀ k, refDep P N a (lin ((treeD pre K isOr leaf a).dimsN N) (p ++ [ℓ + 1, i]))
          (p ++ [ℓ + 1, i]) (chRef a p.length k) ≤ D + ℓ := by
        intro k
        unfold chRef
        apply refDep_arr_le2 hd
        rw [chRef_eval]
        simp only [Nat.add_sub_cancel]
        intro hf
        rw [hdims, forall₂_app2] at hf
        exact ih _ (by omega) hf.2.2
      have := bodyDep_opB_le (isOr := isOr) (hc 0) (hc 1)
      omega
end tree
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
open QAlgorithms.LocalHamiltonian
def Occ (x : List Bool) (p : ℕ) (l : List Bool) : Prop :=
  p + l.length ≤ x.length ∧ ∀ k < l.length, x.getD (p + k) false = l.getD k false
theorem Occ_append {x : List Bool} {p : ℕ} {l1 l2 : List Bool} :
    Occ x p (l1 ++ l2) ↔ Occ x p l1 ∧ Occ x (p + l1.length) l2 := by
  unfold Occ
  simp only [List.length_append]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, fun k hk => ?_⟩, ⟨by omega, fun k hk => ?_⟩⟩
    · rw [h2 k (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
    · rw [show p + l1.length + k = p + (l1.length + k) by omega, h2 _ (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨by omega, fun k hk => ?_⟩
    by_cases hk1 : k < l1.length
    · rw [h2 k hk1]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
    · have := h4 (k - l1.length) (by omega)
      rw [show p + l1.length + (k - l1.length) = p + k by omega] at this
      rw [this]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : l1.length ≤ k)]
theorem Occ_of_eq (a l b : List Bool) : Occ (a ++ l ++ b) a.length l := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hk]
def G2 (L : List Bool) : List Bool := L.flatMap (fun β => [true, β]) ++ [false, false]
theorem encBin_eq (a : ℕ) : encBin a = G2 (Nat.bits a) := rfl
theorem G2_cons (b : Bool) (L : List Bool) : G2 (b :: L) = true :: b :: G2 L := by
  simp [G2]
theorem G2_length (L : List Bool) : (G2 L).length = 2 * L.length + 2 := by
  induction L with
  | nil => simp [G2]
  | cons b L ih => rw [G2_cons]; simp [ih]; ring
theorem G2_even (L : List Bool) (β : ℕ) : (G2 L).getD (2 * β) false = decide (β < L.length) := by
  induction L generalizing β with
  | nil =>
    rcases β with _ | _ | β <;> simp [G2, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp)]; rfl
  | cons b L ih =>
    rw [G2_cons]
    rcases β with _ | β
    · simp
    · rw [show 2 * (β + 1) = 2 * β + 2 by ring]
      simp only [List.getD_cons_succ, List.length_cons]
      rw [ih]; simp
theorem G2_odd (L : List Bool) (β : ℕ) : (G2 L).getD (2 * β + 1) false = L.getD β false := by
  induction L generalizing β with
  | nil =>
    rcases β with _ | β <;> simp [G2, List.getD_eq_getElem?_getD]
  | cons b L ih =>
    rw [G2_cons]
    rcases β with _ | β
    · simp
    · rw [show 2 * (β + 1) + 1 = 2 * β + 1 + 2 by ring]
      simp only [List.getD_cons_succ]
      rw [ih]
theorem bits_getD (a β : ℕ) : (Nat.bits a).getD β false = a.testBit β := by
  rw [Nat.testBit_eq_inth]; rfl
def POv (x : List Bool) (p c : ℕ) : Prop := ∀ r < c, x.getD (p + 2 * r) false = true
def FEv (x : List Bool) (p q : ℕ) : Prop :=
  p + 2 ≤ q ∧ (q - p) % 2 = 0 ∧ POv x p ((q - p - 2) / 2) ∧ q - 2 < x.length ∧
    x.getD (q - 2) false = false
theorem field_marks {x : List Bool} {p a : ℕ} (h : Occ x p (encBin a)) :
    ∀ r ≤ (Nat.bits a).length, x.getD (p + 2 * r) false = decide (r < (Nat.bits a).length) := by
  intro r hr
  rw [h.2 (2 * r) (by rw [encBin_eq, G2_length]; omega), encBin_eq, G2_even]
theorem FEv_field {x : List Bool} {p a : ℕ} (h : Occ x p (encBin a)) (q : ℕ) :
    FEv x p q ↔ q = p + (encBin a).length := by
  have hm := field_marks h
  have hlen := h.1
  rw [encBin_eq, G2_length] at hlen ⊢
  set L := (Nat.bits a).length
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    set β := (q - p - 2) / 2 with hβ
    have hq : q - 2 = p + 2 * β := by omega
    rcases lt_trichotomy β L with hl | hl | hl
    · have := hm β hl.le; rw [← hq, h5] at this; simp [hl] at this
    · omega
    · have := h3 L hl; rw [hm L le_rfl] at this; simp at this
  · intro hq
    subst hq
    refine ⟨by omega, by omega, ?_, by omega, ?_⟩
    · intro r hr
      have : (p + (2 * L + 2) - p - 2) / 2 = L := by omega
      rw [this] at hr
      rw [hm r hr.le]; simp [hr]
    · rw [show p + (2 * L + 2) - 2 = p + 2 * L by omega, hm L le_rfl]; simp
theorem FB_field {x : List Bool} {p a : ℕ} (h : Occ x p (encBin a)) (β : ℕ) :
    (POv x p (β + 1) ∧ x.getD (p + 1 + 2 * β) false = true) ↔ a.testBit β = true := by
  have hm := field_marks h
  set L := (Nat.bits a).length with hL
  by_cases hb : β < L
  · have hpo : POv x p (β + 1) := by
      intro r hr; rw [hm r (by omega)]; simp; omega
    have hx : x.getD (p + 1 + 2 * β) false = a.testBit β := by
      rw [show p + 1 + 2 * β = p + (2 * β + 1) by ring,
        h.2 _ (by rw [encBin_eq, G2_length]; omega), encBin_eq, G2_odd, bits_getD]
    rw [hx]; simp [hpo]
  · have hf : a.testBit β = false := by
      rw [← bits_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hf]
    simp only [Bool.false_eq_true, iff_false, not_and]
    intro hpo
    have := hpo L (by omega)
    rw [hm L le_rfl] at this; simp at this
section input
variable {n m : ℕ} (B : Fin m → QMatrix n)
def ents : List ℚ :=
  (List.finRange m).flatMap fun i => (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => B i u v
def entQ (i u v : ℕ) : ℚ :=
  if h : i < m ∧ u < n ∧ v < n then B ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ else 0
def Spos (e : ℕ) : ℕ := n + m + 2 + (((ents B).take e).map fun q => (encRat q).length).sum
theorem encodeInput_eq : encodeInput B =
    (List.replicate n true ++ [false] ++ List.replicate m true ++ [false]) ++
      (ents B).flatMap encRat := by
  simp only [encodeInput, ents, encodeEntries, List.flatMap_assoc, List.flatMap_map]
theorem ents_length : (ents B).length = m * (n * n) := by
  simp [ents, List.length_flatMap]
theorem getElem?_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (L : ℕ)
    (hL : ∀ a ∈ l, (f a).length = L) (i j : ℕ) (hj : j < L) :
    (l.flatMap f)[i * L + j]? = (l[i]?).bind (fun a => (f a)[j]?) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha := hL a (by simp)
    rcases i with _ | i
    · simp [List.getElem?_append_left (by omega : j < (f a).length)]
    · rw [List.getElem?_append_right (by rw [ha]; nlinarith)]
      rw [show (i + 1) * L + j - (f a).length = i * L + j by rw [ha]; ring_nf; omega]
      rw [ih (fun b hb => hL b (by simp [hb])) i]
      simp
theorem ents_get (i u v : ℕ) (hi : i < m) (hu : u < n) (hv : v < n) :
    (ents B)[i * (n * n) + (u * n + v)]? = some (entQ B i u v) := by
  unfold ents
  rw [getElem?_flatMap_unif _ _ (n * n) (by intro a _; simp [List.length_flatMap]) i _
    (by nlinarith)]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp only [Option.bind]
  rw [getElem?_flatMap_unif _ _ n (by intro a _; simp) u _ hv]
  simp [hu, hv, entQ, hi]
theorem len_encRat_pos (q : ℚ) : 1 ≤ (encRat q).length := by
  simp only [encRat, encInt, List.length_append]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
theorem sum_ge_length (l : List ℚ) : l.length ≤ (l.map fun q => (encRat q).length).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := len_encRat_pos a; omega
theorem encodeInput_length :
    (encodeInput B).length = n + m + 2 + ((ents B).map fun q => (encRat q).length).sum := by
  rw [encodeInput_eq]; simp [List.length_flatMap]; ring
theorem Spos_ents : Spos B (ents B).length = (encodeInput B).length := by
  rw [Spos, List.take_length, encodeInput_length]
theorem ents_le : n + m + 2 + (ents B).length ≤ (encodeInput B).length := by
  rw [encodeInput_length]; have := sum_ge_length (ents B); omega
theorem Spos_succ (e : ℕ) (he : e < (ents B).length) :
    Spos B (e + 1) = Spos B e + (encRat (ents B)[e]).length := by
  simp only [Spos, List.take_add_one, List.getElem?_eq_getElem he, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring
theorem Spos_le_succ (e : ℕ) : Spos B e ≤ Spos B (e + 1) := by
  simp only [Spos, List.take_add_one, List.map_append, List.sum_append]
  omega
theorem Spos_mono {e e' : ℕ} (h : e ≤ e') : Spos B e ≤ Spos B e' :=
  monotone_nat_of_le_succ (Spos_le_succ B) h
theorem Spos_le (e : ℕ) : Spos B e ≤ (encodeInput B).length := by
  rw [← Spos_ents]
  by_cases h : e ≤ (ents B).length
  · exact Spos_mono B h
  · unfold Spos; rw [List.take_of_length_le (by omega), List.take_length]
theorem occ_ent (e : ℕ) (he : e < (ents B).length) :
    Occ (encodeInput B) (Spos B e) (encRat (ents B)[e]) := by
  rw [encodeInput_eq]
  set hdr := List.replicate n true ++ [false] ++ List.replicate m true ++ [false]
  have hsplit : (ents B) = (ents B).take e ++ (ents B)[e] :: (ents B).drop (e + 1) := by
    rw [← List.drop_eq_getElem_cons he, List.take_append_drop]
  have key : (ents B).flatMap encRat = ((ents B).take e).flatMap encRat ++
      (encRat (ents B)[e] ++ ((ents B).drop (e + 1)).flatMap encRat) := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have : hdr ++ (ents B).flatMap encRat =
      (hdr ++ ((ents B).take e).flatMap encRat) ++ encRat (ents B)[e] ++
        ((ents B).drop (e + 1)).flatMap encRat := by
    rw [key]; simp only [List.append_assoc]
  rw [this]
  have hl : (hdr ++ ((ents B).take e).flatMap encRat).length = Spos B e := by
    simp [hdr, Spos, List.length_flatMap]; ring
  rw [← hl]
  exact Occ_of_eq _ _ _
theorem occ_hdr : Occ (encodeInput B) 0 (List.replicate n true) ∧
    Occ (encodeInput B) n [false] ∧ Occ (encodeInput B) (n + 1) (List.replicate m true) ∧
    Occ (encodeInput B) (n + 1 + m) [false] := by
  have h0 : Occ (encodeInput B) 0 ((List.replicate n true ++ [false] ++ List.replicate m true ++
      [false]) ++ (ents B).flatMap encRat) := by
    rw [← encodeInput_eq]; exact ⟨by simp, fun k _ => by simp⟩
  simp only [Occ_append, List.length_replicate, List.length_cons, List.length_nil] at h0
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := h0
  refine ⟨h1, ?_, ?_, ?_⟩
  · simpa using h2
  · simpa using h3
  · rw [show n + 1 + m = n + (m + 1) by ring]; simpa using h4
theorem x_getD_lt_n (r : ℕ) (hr : r < n) : (encodeInput B).getD r false = true := by
  have := (occ_hdr B).1.2 r (by simpa using hr)
  simp only [Nat.zero_add] at this
  rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hr]
theorem x_getD_n : (encodeInput B).getD n false = false := by
  have := (occ_hdr B).2.1.2 0 (by simp)
  simpa using this
theorem x_getD_m (r : ℕ) (hr : r < m) : (encodeInput B).getD (n + 1 + r) false = true := by
  have := (occ_hdr B).2.2.1.2 r (by simpa using hr)
  rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hr]
theorem x_getD_nm : (encodeInput B).getD (n + 1 + m) false = false := by
  have := (occ_hdr B).2.2.2.2 0 (by simp)
  simpa using this
theorem hdr_n (j : ℕ) :
    ((∀ r < j, (encodeInput B).getD r false = true) ∧ j < (encodeInput B).length ∧
      (encodeInput B).getD j false = false) ↔ j = n := by
  have hN := ents_le B
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_trichotomy j n with hl | hl | hl
    · rw [x_getD_lt_n B j hl] at h3; simp at h3
    · exact hl
    · have := h1 n hl; rw [x_getD_n] at this; simp at this
  · rintro rfl
    exact ⟨fun r hr => x_getD_lt_n B r hr, by omega, x_getD_n B⟩
theorem hdr_m (j : ℕ) :
    ((∀ r < j, (encodeInput B).getD (n + 1 + r) false = true) ∧ n + 1 + j < (encodeInput B).length ∧
      (encodeInput B).getD (n + 1 + j) false = false) ↔ j = m := by
  have hN := ents_le B
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_trichotomy j m with hl | hl | hl
    · rw [x_getD_m B j hl] at h3; simp at h3
    · exact hl
    · have := h1 m hl; rw [x_getD_nm] at this; simp at this
  · rintro rfl
    exact ⟨fun r hr => x_getD_m B r hr, by omega, x_getD_nm B⟩
theorem Spos_zero : Spos B 0 = n + m + 2 := by simp [Spos]
theorem occ_parts (e : ℕ) (he : e < (ents B).length) :
    (encodeInput B).getD (Spos B e) false = decide ((ents B)[e].num < 0) ∧
    Occ (encodeInput B) (Spos B e + 1) (encBin (ents B)[e].num.natAbs) ∧
    Occ (encodeInput B) (Spos B e + 1 + (encBin (ents B)[e].num.natAbs).length)
      (encBin (ents B)[e].den) := by
  have h := occ_ent B e he
  simp only [encRat, encInt] at h
  rw [List.append_assoc, Occ_append, Occ_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := h1.2 0 (by split_ifs <;> simp)
    simp only [Nat.add_zero] at this
    rw [this]; split_ifs with hn <;> simp [hn]
  · have hl : (if (ents B)[e].num < 0 then [true] else [false]).length = 1 := by split_ifs <;> rfl
    rw [hl] at h2; exact h2
  · have hl : (if (ents B)[e].num < 0 then [true] else [false]).length = 1 := by split_ifs <;> rfl
    rw [hl] at h3; exact h3
def Rnext (x : List Bool) (p q : ℕ) : Prop := ∃ r < x.length + 1, FEv x (p + 1) r ∧ FEv x r q
theorem Rnext_ent (e : ℕ) (he : e < (ents B).length) (q : ℕ) :
    Rnext (encodeInput B) (Spos B e) q ↔ q = Spos B (e + 1) := by
  obtain ⟨_, h2, h3⟩ := occ_parts B e he
  rw [Spos_succ B e he]
  simp only [encRat, encInt, List.length_append]
  have hl : (if (ents B)[e].num < 0 then [true] else [false]).length = 1 := by split_ifs <;> rfl
  rw [hl]
  have hle := h3.1
  constructor
  · rintro ⟨r, _, hr1, hr2⟩
    rw [FEv_field h2] at hr1; subst hr1
    rw [FEv_field h3] at hr2; omega
  · intro hq
    refine ⟨Spos B e + 1 + (encBin (ents B)[e].num.natAbs).length, by omega,
      (FEv_field h2 _).2 rfl, (FEv_field h3 _).2 (by omega)⟩
theorem Rnext_end (q : ℕ) : ¬ Rnext (encodeInput B) (Spos B (ents B).length) q := by
  rintro ⟨r, hr, h1, _⟩
  rw [Spos_ents] at h1
  have := h1.1; omega
end input
section chain
variable (Nb : ℕ) (R : ℕ → ℕ → Prop)
def Pw : ℕ → ℕ → ℕ → Prop
  | 0, p, q => R p q
  | j + 1, p, q => ∃ r < Nb, Pw j p r ∧ Pw j r q
def Ac (S0 : ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, _, q => S0 q
  | j + 1, e, q => if e.testBit j then ∃ r < Nb, Ac S0 j e r ∧ Pw Nb R j r q else Ac S0 j e q
variable (S : ℕ → ℕ) (Emax : ℕ)
  (hS : ∀ e ≤ Emax, S e < Nb)
  (hR : ∀ e < Emax, ∀ q, R (S e) q ↔ q = S (e + 1))
  (hE : ∀ q, ¬ R (S Emax) q)
include hS hR hE
theorem Pw_chain : ∀ j e q, e ≤ Emax → (Pw Nb R j (S e) q ↔ e + 2 ^ j ≤ Emax ∧ q = S (e + 2 ^ j)) := by
  intro j
  induction j with
  | zero =>
    intro e q he
    simp only [Pw, pow_zero]
    rcases lt_or_eq_of_le he with h | h
    · rw [hR e h]; constructor
      · intro hq; exact ⟨by omega, hq⟩
      · exact fun h => h.2
    · subst h; constructor
      · intro hq; exact absurd hq (hE q)
      · intro h; omega
  | succ j ih =>
    intro e q he
    simp only [Pw]
    constructor
    · rintro ⟨r, _, h1, h2⟩
      rw [ih e r he] at h1
      obtain ⟨h1a, rfl⟩ := h1
      rw [ih _ q h1a] at h2
      refine ⟨by rw [pow_succ]; omega, by rw [h2.2, pow_succ]; ring_nf⟩
    · rintro ⟨h1, rfl⟩
      have h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      refine ⟨S (e + 2 ^ j), hS _ (by omega), (ih e _ he).2 ⟨by omega, rfl⟩,
        (ih _ _ (by omega)).2 ⟨by omega, by rw [h2j, add_assoc]⟩⟩
theorem Ac_chain (S0 : ℕ → Prop) (hS0 : ∀ q, S0 q ↔ q = S 0) :
    ∀ j e q, (Ac Nb R S0 j e q ↔ e % 2 ^ j ≤ Emax ∧ q = S (e % 2 ^ j)) := by
  intro j
  induction j with
  | zero => intro e q; simp [Ac, hS0, Nat.mod_one]
  | succ j ih =>
    intro e q
    have hmod : e % 2 ^ (j + 1) = e % 2 ^ j + 2 ^ j * (e / 2 ^ j % 2) := Nat.mod_pow_succ
    have hb := (Nat.testBit_eq_decide_div_mod_eq (i := j) (x := e))
    have h2 : e / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [Ac]
    split_ifs with ht
    · have h1 : e / 2 ^ j % 2 = 1 := by rw [hb] at ht; simpa using ht
      rw [h1, mul_one] at hmod
      rw [hmod]
      constructor
      · rintro ⟨r, _, h1, h2⟩
        rw [ih] at h1
        obtain ⟨h1a, rfl⟩ := h1
        rw [Pw_chain Nb R S Emax hS hR hE j _ q h1a] at h2
        exact h2
      · rintro ⟨h1, rfl⟩
        exact ⟨S (e % 2 ^ j), hS _ (by omega), (ih e _).2 ⟨by omega, rfl⟩,
          (Pw_chain Nb R S Emax hS hR hE j _ _ (by omega)).2 ⟨h1, rfl⟩⟩
    · have h1 : e / 2 ^ j % 2 = 0 := by
        rw [hb] at ht; simp at ht; omega
      rw [h1, mul_zero, add_zero] at hmod
      rw [hmod, ih]
end chain
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
def N1 : E := .add .N (.c 1)
def N2 : E := .add .N (.c 2)
def rootE : List E := [hE, .c 0]
def TRUEr (base : ℕ) : Ref := .arr base [.c 0]
def eIdx (k : ℕ) : E := .add (.mul (.v 0) (.mul (.v k) (.v k))) (.add (.mul (.v 1) (.v k)) (.v 2))
def dTRUE : Decl := ⟨[.c 1], .const true⟩
def dNX : Decl := ⟨[.N], .not (.inp (.v 0))⟩
def dPS (base : ℕ) : Decl :=
  treeD [N2, N1] (.v 1) false (.and (.inp (.add (.v 0) (.v 3))) (TRUEr base)) (base + 2)
def dPO (base : ℕ) : Decl :=
  treeD [N2, N1] (.v 1) false (.and (.inp (.add (.v 0) (.mul (.c 2) (.v 3)))) (TRUEr base)) (base + 3)
def dONE (base : ℕ) : Decl :=
  ⟨[N2, N1], .and (.arr (base + 1) [.add (.v 0) (.v 1)]) (.arr (base + 2) ([.v 0, .v 1] ++ rootE))⟩
def dnOne (base : ℕ) : Decl :=
  ⟨[N1], .and (.arr (base + 1) [.v 0]) (.arr (base + 2) ([.c 0, .v 0] ++ rootE))⟩
def dmOne (base : ℕ) : Decl :=
  treeD [N1] N1 true (.and (.arr (base + 5) [.v 2]) (.arr (base + 4) [.add (.v 2) (.c 1), .v 0]))
    (base + 6)
def dS0 (base : ℕ) : Decl :=
  treeD [N1] N1 true (.ite (.v 0) (.add (.v 2) (.c 2)) (.const false)
    (.and (.arr (base + 5) [.v 2]) (.arr (base + 6) ([.sub (.sub (.v 0) (.v 2)) (.c 2)] ++ rootE))))
    (base + 7)
def dFE (base : ℕ) : Decl :=
  ⟨[N2, N1], .ite (.v 1) (.add (.v 0) (.c 2)) (.const false)
    (.ite (.mod (.sub (.v 1) (.v 0)) (.c 2)) (.c 1)
      (.and (.arr (base + 3) ([.v 0, .div (.sub (.sub (.v 1) (.v 0)) (.c 2)) (.c 2)] ++ rootE))
        (.arr (base + 1) [.sub (.v 1) (.c 2)]))
      (.const false))⟩
def dPOW (base : ℕ) : Decl :=
  treeD [.add hE (.c 1), N1, N1] N1 true
    (.ite (.v 0) (.c 1)
      (.and (.arr (base + 8) [.add (.v 1) (.c 1), .v 4]) (.arr (base + 8) [.v 4, .v 2]))
      (.and (.arr (base + 9) ([.sub (.v 0) (.c 1), .v 1, .v 4] ++ rootE))
        (.arr (base + 9) ([.sub (.v 0) (.c 1), .v 4, .v 2] ++ rootE))))
    (base + 9)
def dACC (base : ℕ) : Decl :=
  treeD [.add hE (.c 1), N1, N1] N1 true
    (.ite (.v 0) (.c 1)
      (.ite (.v 4) (.c 1) (.and (.arr (base + 7) ([.v 2] ++ rootE)) (TRUEr base)) (.const false))
      (.ite (.mod (.div (.v 1) (.pow2 (.sub (.v 0) (.c 1)))) (.c 2)) (.c 1)
        (.ite (.v 4) (.v 2) (.const false) (.ite (.v 2) (.v 4) (.const false)
          (.and (.arr (base + 10) ([.sub (.v 0) (.c 1), .v 1, .v 2] ++ rootE)) (TRUEr base))))
        (.and (.arr (base + 10) ([.sub (.v 0) (.c 1), .v 1, .v 4] ++ rootE))
          (.arr (base + 9) ([.sub (.v 0) (.c 1), .v 4, .v 2] ++ rootE)))))
    (base + 10)
def dSG (base : ℕ) : Decl :=
  treeD [N1] N1 true (.and (.arr (base + 10) ([hE, .v 0, .v 2] ++ rootE)) (.inp (.v 2))) (base + 11)
def dFB (base : ℕ) : Decl :=
  ⟨[N2, .N], .and (.arr (base + 3) ([.v 0, .add (.v 1) (.c 1)] ++ rootE))
    (.inp (.add (.add (.v 0) (.c 1)) (.mul (.c 2) (.v 1))))⟩
def dMAG (base : ℕ) : Decl :=
  treeD [N1, .N] N1 true
    (.and (.arr (base + 10) ([hE, .v 0, .v 3] ++ rootE)) (.arr (base + 12) [.add (.v 3) (.c 1), .v 1]))
    (base + 13)
def dD1 (base : ℕ) : Decl :=
  treeD [N1, N1] N1 true
    (.and (.arr (base + 10) ([hE, .v 0, .v 3] ++ rootE)) (.arr (base + 8) [.add (.v 3) (.c 1), .v 1]))
    (base + 14)
def dDEN (base : ℕ) : Decl :=
  treeD [N1, .N] N1 true
    (.and (.arr (base + 14) ([.v 0, .v 3] ++ rootE)) (.arr (base + 12) [.v 3, .v 1]))
    (base + 15)
def dRI (base : ℕ) : Decl :=
  treeD [.N] N1 true
    (.ite (.v 0) (.v 2) (.and (.arr (base + 6) ([.v 2] ++ rootE)) (TRUEr base)) (.const false))
    (base + 16)
def dRUV (base : ℕ) : Decl :=
  treeD [.N, .N] N1 true
    (.ite (.v 0) (.v 3) (.ite (.v 1) (.v 3) (.and (.arr (base + 5) [.v 3]) (TRUEr base))
      (.const false)) (.const false))
    (base + 17)
def dREAL (base : ℕ) : Decl :=
  ⟨[.N, .N, .N], .and (.arr (base + 16) ([.v 0] ++ rootE)) (.arr (base + 17) ([.v 1, .v 2] ++ rootE))⟩
def dNR (base : ℕ) : Decl := ⟨[.N, .N, .N], .not (.arr (base + 18) [.v 0, .v 1, .v 2])⟩
def dSS (base : ℕ) : Decl :=
  treeD [.N, .N, .N] N1 true
    (.and (.arr (base + 5) [.v 4]) (.arr (base + 11) ([eIdx 4] ++ rootE))) (base + 20)
def dMS (base : ℕ) : Decl :=
  treeD [.N, .N, .N, .N] N1 true
    (.and (.arr (base + 5) [.v 5]) (.arr (base + 13) ([eIdx 5, .v 3] ++ rootE))) (base + 21)
def dDS (base : ℕ) : Decl :=
  treeD [.N, .N, .N, .N] N1 true
    (.and (.arr (base + 5) [.v 5]) (.arr (base + 15) ([eIdx 5, .v 3] ++ rootE))) (base + 22)
def dsgn (base : ℕ) : Decl :=
  ⟨[.N, .N, .N], .and (.arr (base + 18) [.v 0, .v 1, .v 2])
    (.arr (base + 20) ([.v 0, .v 1, .v 2] ++ rootE))⟩
def dmag (base : ℕ) (wE : E) : Decl :=
  ⟨[.N, .N, .N, wE], .and (.arr (base + 18) [.v 0, .v 1, .v 2])
    (.arr (base + 21) ([.v 0, .v 1, .v 2, .v 3] ++ rootE))⟩
def dden (base : ℕ) (wE : E) : Decl :=
  ⟨[.N, .N, .N, wE], .ite (.v 3) (.c 1)
    (.or (.arr (base + 22) ([.v 0, .v 1, .v 2, .v 3] ++ rootE)) (.arr (base + 19) [.v 0, .v 1, .v 2]))
    (.and (.arr (base + 18) [.v 0, .v 1, .v 2])
      (.arr (base + 22) ([.v 0, .v 1, .v 2, .v 3] ++ rootE)))⟩
def dmOneO (base : ℕ) : Decl :=
  ⟨[N1], .and (.arr (base + 6) ([.v 0] ++ rootE)) (TRUEr base)⟩
def parseDecls (base : ℕ) (wE : E) : List Decl :=
  [dTRUE, dNX, dPS base, dPO base, dONE base, dnOne base, dmOne base, dS0 base, dFE base,
   dPOW base, dACC base, dSG base, dFB base, dMAG base, dD1 base, dDEN base, dRI base, dRUV base,
   dREAL base, dNR base, dSS base, dMS base, dDS base, dsgn base, dmag base wE, dden base wE,
   dmOneO base]
theorem parseDecls_length (base : ℕ) (wE : E) : (parseDecls base wE).length = 27 := rfl
def nOneA (base : ℕ) : ℕ := base + 5
def mOneA (base : ℕ) : ℕ := base + 26
def sgnA (base : ℕ) : ℕ := base + 23
def magA (base : ℕ) : ℕ := base + 24
def denA (base : ℕ) : ℕ := base + 25
def Placed (P : Prog) (base : ℕ) (wE : E) : Prop :=
  ∀ i < (parseDecls base wE).length, P.decls[base + i]? = (parseDecls base wE)[i]?
section placed
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE)
include hP
theorem pl (k : ℕ) (hk : k < 27) : P.decls[base + k]? = (parseDecls base wE)[k]? := hP k hk
theorem h0 : P.decls[base]? = some dTRUE := pl hP 0 (by norm_num)
theorem h1 : P.decls[base + 1]? = some dNX := pl hP 1 (by norm_num)
theorem h2 : P.decls[base + 2]? = some (dPS base) := pl hP 2 (by norm_num)
theorem h3 : P.decls[base + 3]? = some (dPO base) := pl hP 3 (by norm_num)
theorem h4 : P.decls[base + 4]? = some (dONE base) := pl hP 4 (by norm_num)
theorem h5 : P.decls[base + 5]? = some (dnOne base) := pl hP 5 (by norm_num)
theorem h6 : P.decls[base + 6]? = some (dmOne base) := pl hP 6 (by norm_num)
theorem h7 : P.decls[base + 7]? = some (dS0 base) := pl hP 7 (by norm_num)
theorem h8 : P.decls[base + 8]? = some (dFE base) := pl hP 8 (by norm_num)
theorem h9 : P.decls[base + 9]? = some (dPOW base) := pl hP 9 (by norm_num)
theorem h10 : P.decls[base + 10]? = some (dACC base) := pl hP 10 (by norm_num)
theorem h11 : P.decls[base + 11]? = some (dSG base) := pl hP 11 (by norm_num)
theorem h12 : P.decls[base + 12]? = some (dFB base) := pl hP 12 (by norm_num)
theorem h13 : P.decls[base + 13]? = some (dMAG base) := pl hP 13 (by norm_num)
theorem h14 : P.decls[base + 14]? = some (dD1 base) := pl hP 14 (by norm_num)
theorem h15 : P.decls[base + 15]? = some (dDEN base) := pl hP 15 (by norm_num)
theorem h16 : P.decls[base + 16]? = some (dRI base) := pl hP 16 (by norm_num)
theorem h17 : P.decls[base + 17]? = some (dRUV base) := pl hP 17 (by norm_num)
theorem h18 : P.decls[base + 18]? = some (dREAL base) := pl hP 18 (by norm_num)
theorem h19 : P.decls[base + 19]? = some (dNR base) := pl hP 19 (by norm_num)
theorem h20 : P.decls[base + 20]? = some (dSS base) := pl hP 20 (by norm_num)
theorem h21 : P.decls[base + 21]? = some (dMS base) := pl hP 21 (by norm_num)
theorem h22 : P.decls[base + 22]? = some (dDS base) := pl hP 22 (by norm_num)
theorem h23 : P.decls[base + 23]? = some (dsgn base) := pl hP 23 (by norm_num)
theorem h24 : P.decls[base + 24]? = some (dmag base wE) := pl hP 24 (by norm_num)
theorem h25 : P.decls[base + 25]? = some (dden base wE) := pl hP 25 (by norm_num)
theorem h26 : P.decls[base + 26]? = some (dmOneO base) := pl hP 26 (by norm_num)
end placed
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
theorem refVal_inp_getD (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (e : E) :
    refVal P x a cur σ (.inp e) = x.getD (e.eval x.length σ) false := by
  by_cases h : e.eval x.length σ < x.length
  · exact refVal_inp h
  · rw [refVal_inp_none h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
theorem dimsN_TRUE (N : ℕ) : dTRUE.dimsN N = [1] := rfl
theorem dimsN_NX (N : ℕ) : dNX.dimsN N = [N] := rfl
theorem dimsN_PS (base N : ℕ) : (dPS base).dimsN N = [N + 2, N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dPS, treeD_dimsN, N1, N2, E.eval]
theorem dimsN_PO (base N : ℕ) : (dPO base).dimsN N = [N + 2, N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dPO, treeD_dimsN, N1, N2, E.eval]
theorem dimsN_ONE (base N : ℕ) : (dONE base).dimsN N = [N + 2, N + 1] := by
  simp [dONE, Decl.dimsN, N1, N2, E.eval]
theorem dimsN_nOne (base N : ℕ) : (dnOne base).dimsN N = [N + 1] := by
  simp [dnOne, Decl.dimsN, N1, E.eval]
theorem dimsN_mOne (base N : ℕ) : (dmOne base).dimsN N = [N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dmOne, treeD_dimsN, N1, E.eval]
theorem dimsN_S0 (base N : ℕ) : (dS0 base).dimsN N = [N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dS0, treeD_dimsN, N1, E.eval]
theorem dimsN_FE (base N : ℕ) : (dFE base).dimsN N = [N + 2, N + 1] := by
  simp [dFE, Decl.dimsN, N1, N2, E.eval]
theorem dimsN_POW (base N : ℕ) :
    (dPOW base).dimsN N = [hgt N + 1, N + 1, N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dPOW, treeD_dimsN, N1, E.eval, hE_eval]
theorem dimsN_ACC (base N : ℕ) :
    (dACC base).dimsN N = [hgt N + 1, N + 1, N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dACC, treeD_dimsN, N1, E.eval, hE_eval]
theorem dimsN_SG (base N : ℕ) : (dSG base).dimsN N = [N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dSG, treeD_dimsN, N1, E.eval]
theorem dimsN_FB (base N : ℕ) : (dFB base).dimsN N = [N + 2, N] := by
  simp [dFB, Decl.dimsN, N2, E.eval]
theorem dimsN_MAG (base N : ℕ) : (dMAG base).dimsN N = [N + 1, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dMAG, treeD_dimsN, N1, E.eval]
theorem dimsN_D1 (base N : ℕ) : (dD1 base).dimsN N = [N + 1, N + 1, hgt N + 1, 2 ^ hgt N] := by
  simp [dD1, treeD_dimsN, N1, E.eval]
theorem dimsN_DEN (base N : ℕ) : (dDEN base).dimsN N = [N + 1, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dDEN, treeD_dimsN, N1, E.eval]
theorem dimsN_RI (base N : ℕ) : (dRI base).dimsN N = [N, hgt N + 1, 2 ^ hgt N] := by
  simp [dRI, treeD_dimsN, E.eval]
theorem dimsN_RUV (base N : ℕ) : (dRUV base).dimsN N = [N, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dRUV, treeD_dimsN, E.eval]
theorem dimsN_REAL (base N : ℕ) : (dREAL base).dimsN N = [N, N, N] := rfl
theorem dimsN_NR (base N : ℕ) : (dNR base).dimsN N = [N, N, N] := rfl
theorem dimsN_SS (base N : ℕ) : (dSS base).dimsN N = [N, N, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dSS, treeD_dimsN, E.eval]
theorem dimsN_MS (base N : ℕ) : (dMS base).dimsN N = [N, N, N, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dMS, treeD_dimsN, E.eval]
theorem dimsN_DS (base N : ℕ) : (dDS base).dimsN N = [N, N, N, N, hgt N + 1, 2 ^ hgt N] := by
  simp [dDS, treeD_dimsN, E.eval]
theorem dimsN_sgn (base N : ℕ) : (dsgn base).dimsN N = [N, N, N] := rfl
theorem dimsN_mag (base : ℕ) (wE : E) (N : ℕ) :
    (dmag base wE).dimsN N = [N, N, N, wE.eval N []] := rfl
theorem dimsN_den (base : ℕ) (wE : E) (N : ℕ) :
    (dden base wE).dimsN N = [N, N, N, wE.eval N []] := rfl
theorem dimsN_mOneO (base N : ℕ) : (dmOneO base).dimsN N = [N + 1] := by
  simp [dmOneO, Decl.dimsN, N1, E.eval]
section vals
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE) (x : List Bool)
include hP
theorem vTRUE : val P x base [0] = true := by
  have hd := h0 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_TRUE]; simp),
    declAt_of hd]
  rfl
theorem refVal_TRUE (a cur : ℕ) (σ : List ℕ) (ha : base < a) :
    refVal P x a cur σ (TRUEr base) = true := by
  unfold TRUEr
  rw [refVal_arr (h0 hP) (by rw [dimsN_TRUE]; simp [E.eval]) (Or.inl ha)]
  simpa [E.eval] using vTRUE hP x
theorem vNX (p : ℕ) (hp : p < x.length) : val P x (base + 1) [p] = !x.getD p false := by
  have hd := h1 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_NX]; simpa),
    declAt_of hd]
  simp only [dNX]
  rw [bodyVal_not _ _ _ _ _ _ (by simp [Ref.resolve, E.eval, hp]), refVal_inp_getD]
  simp [E.eval]
theorem vPS (s j : ℕ) (hs : s < x.length + 2) (hj : j < x.length + 1) :
    val P x (base + 2) [s, j, hgt x.length, 0] = true ↔ ∀ r < j, x.getD (s + r) false = true := by
  have hd := h2 hP
  have hK : j ≤ 2 ^ hgt x.length := by have := lt_two_pow_hgt x.length; omega
  have := tree_root P x (base + 2) _ _ _ _ hd [s, j] (by simp [N1, N2, E.eval, hs, hj]) j
    (fun r => by simp [E.eval]) hK (fun r => x.getD (s + r) false) (by
      intro r _
      rw [bodyVal_and, refVal_inp_getD, refVal_TRUE hP x _ _ _ (by omega)]
      simp [E.eval])
  rw [show [s, j, hgt x.length, 0] = [s, j] ++ [hgt x.length, 0] from rfl, this]
  simp
theorem vPO (p c : ℕ) (hp : p < x.length + 2) (hc : c < x.length + 1) :
    val P x (base + 3) [p, c, hgt x.length, 0] = true ↔ POv x p c := by
  have hd := h3 hP
  have hK : c ≤ 2 ^ hgt x.length := by have := lt_two_pow_hgt x.length; omega
  have := tree_root P x (base + 3) _ _ _ _ hd [p, c] (by simp [N1, N2, E.eval, hp, hc]) c
    (fun r => by simp [E.eval]) hK (fun r => x.getD (p + 2 * r) false) (by
      intro r _
      rw [bodyVal_and, refVal_inp_getD, refVal_TRUE hP x _ _ _ (by omega)]
      simp [E.eval])
  rw [show [p, c, hgt x.length, 0] = [p, c] ++ [hgt x.length, 0] from rfl, this]
  simp [POv]
theorem vONE (s j : ℕ) (hs : s < x.length + 2) (hj : j < x.length + 1) :
    val P x (base + 4) [s, j] = true ↔
      (s + j < x.length ∧ x.getD (s + j) false = false) ∧ ∀ r < j, x.getD (s + r) false = true := by
  have hd := h4 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_ONE]; simp [hs, hj]),
    declAt_of hd]
  simp only [dONE, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h2 hP) (by rw [dimsN_PS]; simp [E.eval, hE_eval, hs, hj])
    (Or.inl (by omega))]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
  rw [Bool.and_eq_true, vPS hP x s j hs hj]
  by_cases h : s + j < x.length
  · rw [refVal_arr (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h]) (Or.inl (by omega))]
    simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ]
    rw [vNX hP x _ h]
    simp [h]
  · rw [refVal_arr_none (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h])]
    simp [h]
theorem vnOne (j : ℕ) (hj : j < x.length + 1) :
    val P x (base + 5) [j] = true ↔
      (j < x.length ∧ x.getD j false = false) ∧ ∀ r < j, x.getD r false = true := by
  have hd := h5 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_nOne]; simp [hj]),
    declAt_of hd]
  simp only [dnOne, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h2 hP) (by rw [dimsN_PS]; simp [E.eval, hE_eval, hj])
    (Or.inl (by omega))]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
  rw [Bool.and_eq_true, vPS hP x 0 j (by omega) hj]
  by_cases h : j < x.length
  · rw [refVal_arr (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h]) (Or.inl (by omega))]
    simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ]
    rw [vNX hP x _ h]
    simp [h]
  · rw [refVal_arr_none (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h])]
    simp [h]
theorem vFE (p q : ℕ) (hp : p < x.length + 2) (hq : q < x.length + 1) :
    val P x (base + 8) [p, q] = true ↔ FEv x p q := by
  have hd := h8 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_FE]; simp [hp, hq]),
    declAt_of hd]
  simp only [dFE, rootE, List.cons_append, List.nil_append, bodyVal_ite, E.eval,
    List.getD_cons_zero, List.getD_cons_succ]
  unfold FEv
  split_ifs with hc1 hc2
  · simp only [bodyVal_const, Bool.false_eq_true, false_iff]; omega
  · rw [bodyVal_and, refVal_arr (h3 hP) (by rw [dimsN_PO]; simp [E.eval, hE_eval, hp]; omega)
      (Or.inl (by omega))]
    simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
    rw [Bool.and_eq_true, vPO hP x _ _ hp (by omega)]
    by_cases h : q - 2 < x.length
    · rw [refVal_arr (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h]) (Or.inl (by omega))]
      simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ]
      rw [vNX hP x _ h]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, by omega, a, h, b⟩
      · rintro ⟨_, _, a, _, b⟩; exact ⟨a, b⟩
    · rw [refVal_arr_none (h1 hP) (by rw [dimsN_NX]; simp [E.eval, h])]
      simp only [Bool.and_false, Bool.false_eq_true, false_iff]; omega
  · simp only [bodyVal_const, Bool.false_eq_true, false_iff]; omega
theorem vFB (p β : ℕ) (hp : p < x.length + 2) (hb : β < x.length) :
    val P x (base + 12) [p, β] = true ↔
      POv x p (β + 1) ∧ x.getD (p + 1 + 2 * β) false = true := by
  have hd := h12 hP
  rw [val_unfold P x _ _ (lt_len_of hd) (by rw [indices_mem_iff, declAt_of hd, dimsN_FB]; simp [hp, hb]),
    declAt_of hd]
  simp only [dFB, rootE, List.cons_append, List.nil_append]
  rw [bodyVal_and, refVal_arr (h3 hP) (by rw [dimsN_PO]; simp [E.eval, hE_eval, hp]; omega)
    (Or.inl (by omega)), refVal_inp_getD]
  simp only [List.map_cons, List.map_nil, E.eval, List.getD_cons_zero, List.getD_cons_succ, hE_eval]
  rw [Bool.and_eq_true, vPO hP x _ _ hp (by omega)]
end vals
end PA
end UC
end CommutativeRankNC.Approximation
end


