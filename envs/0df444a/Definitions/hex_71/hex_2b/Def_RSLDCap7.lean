-- Prove2me | Definitions.hex_71.hex_2b.Def_RSLDCap7
-- name    : RSLDCap7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:18:09.163985+00:00
-- url     : https://prove2.me/theorems/712b24a3-586b-4d2d-a352-910bf8620c1c
-- title:
--   RS list decoding library, part 7
-- statement:
--   Part 7 of a library formalizing the capacity-achieving list decoder for Reed–Solomon codes: Gaussian elimination and root finding.
--
--   1. **Gaussian elimination.** If a matrix over $\mathbb F_q$ (rows of residues) has a nonzero kernel vector, the algorithm's elimination returns a nonzero kernel vector.
--   2. **Certificate.** If $Q\ne0$ has all $Y_j$-degrees below $q$, weighted degree below $D\le q$, and $Q(X,P,\dots,P^{[d]})=0$ for a polynomial $P$ of degree $<K$, then there are exponents $e$, an index $j$ and a point $a<D$ such that $G=\partial_Y^{e}Q$ still vanishes on $P$, no variable $Y_l$ with $l>j$ occurs in $G$, and $(\partial_{Y_j}G)(a,P(a),P^{[1]}(a),\dots,P^{[d]}(a))\ne0$.
--   3. **Lifting.** Under these conditions, writing $P(a+T)=\sum_i f_iT^i$, the coefficients $f_{j+1},f_{j+2},\dots$ are determined by $f_0,\dots,f_j$: the coefficient of $T^{i-j}$ in $G(a+T,P(a+T),\dots)$ equals a function of $f_0,\dots,f_{i-1}$ plus $\binom ij(\partial_{Y_j}G)(\cdot)\,f_i$, with $\binom ij\ne0$ in $\mathbb F_q$ for $i<K\le q$. The algorithm's lifting routine, started from the jet $(f_0,\dots,f_d)$, returns the coefficient list of $P$.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_58.hex_d0.Def_RSLDCap6

section
namespace RSLDAlg

def gs_v (q : ℕ) (r : List ℕ) (j : ℕ) : ZMod q := ((r[j]?.getD 0 : ℕ) : ZMod q)

def gs_D (q N : ℕ) (r : List ℕ) (w : ℕ → ZMod q) : ZMod q :=
  ∑ j ∈ Finset.range N, gs_v q r j * w j

theorem gs_md {q : ℕ} (hq : q ≠ 0) : md q = q := by simp [md, hq]

theorem gs_dotZ (q : ℕ) : ∀ (N : ℕ) (r v : List ℕ), r.length = N → v.length = N →
    dotZ q r v = gs_D q N r (gs_v q v) := by
  intro N r
  induction r generalizing N with
  | nil => intro v h1 h2; subst h1; simp [dotZ, gs_D]
  | cons a r ih =>
    intro v h1 h2
    cases v with
    | nil => simp at h1 h2; omega
    | cons b v =>
      simp at h1 h2
      subst h1
      have := ih r.length v rfl (by omega)
      simp only [dotZ, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      rw [this, gs_D, gs_D, Finset.sum_range_succ']
      simp [gs_v]
      ring

theorem gs_axpy_len (q a : ℕ) (x y : List ℕ) : (axpy q a x y).length = min y.length x.length := by
  simp [axpy]

theorem gs_axpy_lt {q : ℕ} (hq : q ≠ 0) (a : ℕ) (x y : List ℕ) : ∀ b ∈ axpy q a x y, b < q := by
  intro b hb
  simp only [axpy, List.mem_map] at hb
  obtain ⟨p, _, rfl⟩ := hb
  rw [gs_md hq]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)

theorem gs_axpy_v {q : ℕ} (hq : q ≠ 0) (a : ℕ) (x y : List ℕ) (hl : x.length = y.length) (j : ℕ) :
    gs_v q (axpy q a x y) j = gs_v q y j - (a : ZMod q) * gs_v q x j := by
  simp only [gs_v, axpy, List.getElem?_map]
  rw [gs_md hq]
  by_cases hj : j < y.length
  · have hj' : j < x.length := by omega
    rw [List.getElem?_eq_getElem (by simp; omega : j < (y.zip x).length), List.getElem_zip]
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
    simp only [Option.map_some, Option.getD_some]
    have hlt : a * x[j] % q ≤ q := (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast; ring
  · have hj' : ¬ j < x.length := by omega
    rw [List.getElem?_eq_none (by simp [List.length_zip]; omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]
    simp

theorem gs_scale_len (q a : ℕ) (x : List ℕ) : (scaleV q a x).length = x.length := by simp [scaleV]

theorem gs_scale_lt {q : ℕ} (hq : q ≠ 0) (a : ℕ) (x : List ℕ) : ∀ b ∈ scaleV q a x, b < q := by
  intro b hb
  simp only [scaleV, List.mem_map] at hb
  obtain ⟨p, _, rfl⟩ := hb
  rw [gs_md hq]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)

theorem gs_scale_v {q : ℕ} (hq : q ≠ 0) (a : ℕ) (x : List ℕ) (j : ℕ) :
    gs_v q (scaleV q a x) j = (a : ZMod q) * gs_v q x j := by
  simp only [gs_v, scaleV, List.getElem?_map]
  rw [gs_md hq]
  cases x[j]? <;> simp

theorem gs_D_axpy {q : ℕ} (hq : q ≠ 0) (N a : ℕ) (x y : List ℕ) (hl : x.length = y.length)
    (w : ℕ → ZMod q) : gs_D q N (axpy q a x y) w = gs_D q N y w - (a : ZMod q) * gs_D q N x w := by
  simp only [gs_D, gs_axpy_v hq a x y hl, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem gs_D_scale {q : ℕ} (hq : q ≠ 0) (N a : ℕ) (x : List ℕ) (w : ℕ → ZMod q) :
    gs_D q N (scaleV q a x) w = (a : ZMod q) * gs_D q N x w := by
  simp only [gs_D, gs_scale_v hq, Finset.mul_sum, mul_assoc]

theorem gs_red_cons (q : ℕ) (pr : ℕ × List ℕ) (rest : List (ℕ × List ℕ)) (r : List ℕ) :
    reduceRow q (pr :: rest) r = reduceRow q rest (axpy q (r[pr.1]?.getD 0) pr.2 r) := rfl

theorem gs_red_len (q N : ℕ) : ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N) → r.length = N → (reduceRow q piv r).length = N := by
  intro piv
  induction piv with
  | nil => intro r _ h; exact h
  | cons pr rest ih =>
    intro r hp hr
    rw [gs_red_cons]
    apply ih _ (fun x hx => hp x (by simp [hx]))
    rw [gs_axpy_len, hr, hp pr (by simp)]; simp

theorem gs_red_lt {q : ℕ} (hq : q ≠ 0) : ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ b ∈ r, b < q) → ∀ b ∈ reduceRow q piv r, b < q := by
  intro piv
  induction piv with
  | nil => intro r h; exact h
  | cons pr rest ih =>
    intro r _
    rw [gs_red_cons]
    exact ih _ (gs_axpy_lt hq _ _ _)

theorem gs_red_D {q : ℕ} (hq : q ≠ 0) (N : ℕ) (w : ℕ → ZMod q) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N) → r.length = N → (∀ pr ∈ piv, gs_D q N pr.2 w = 0) →
    gs_D q N (reduceRow q piv r) w = gs_D q N r w := by
  intro piv
  induction piv with
  | nil => intro r _ _ _; rfl
  | cons pr rest ih =>
    intro r hp hr hw
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [hp pr (by simp), hr]
    rw [ih _ (fun x hx => hp x (by simp [hx])) (by rw [gs_axpy_len, hr, hp pr (by simp)]; simp)
      (fun x hx => hw x (by simp [hx])), gs_D_axpy hq N _ _ _ hl, hw pr (by simp)]
    ring

theorem gs_red_v {q : ℕ} (hq : q ≠ 0) (N c0 : ℕ) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N) → r.length = N → (∀ pr ∈ piv, gs_v q pr.2 c0 = 0) →
    gs_v q (reduceRow q piv r) c0 = gs_v q r c0 := by
  intro piv
  induction piv with
  | nil => intro r _ _ _; rfl
  | cons pr rest ih =>
    intro r hp hr hw
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [hp pr (by simp), hr]
    rw [ih _ (fun x hx => hp x (by simp [hx])) (by rw [gs_axpy_len, hr, hp pr (by simp)]; simp)
      (fun x hx => hw x (by simp [hx])), gs_axpy_v hq _ _ _ hl, hw pr (by simp)]
    ring

theorem gs_red_zero {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∀ (piv : List (ℕ × List ℕ)) (r : List ℕ),
    (∀ pr ∈ piv, pr.2.length = N ∧ gs_v q pr.2 pr.1 = 1) → (piv.map Prod.fst).Nodup →
    (∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 ≠ pr'.1 → gs_v q pr.2 pr'.1 = 0) →
    r.length = N → ∀ pr ∈ piv, gs_v q (reduceRow q piv r) pr.1 = 0 := by
  intro piv
  induction piv with
  | nil => intro r _ _ _ _ pr h; simp at h
  | cons pr rest ih =>
    intro r hp hnd hc hr pr' hpr'
    rw [gs_red_cons]
    have hl : pr.2.length = r.length := by rw [(hp pr (by simp)).1, hr]
    have hr1 : (axpy q (r[pr.1]?.getD 0) pr.2 r).length = N := by
      rw [gs_axpy_len, hr, (hp pr (by simp)).1]; simp
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hpr' with h | h
    · subst h
      rw [gs_red_v hq N pr'.1 rest _ (fun x hx => (hp x (by simp [hx])).1) hr1]
      · rw [gs_axpy_v hq _ _ _ hl, (hp pr' (by simp)).2]
        simp [gs_v]
      · intro x hx
        apply hc x (by simp [hx]) pr' (by simp)
        intro he
        exact hnd.1 ⟨x, hx, he⟩
    · exact ih _ (fun x hx => hp x (by simp [hx])) hnd.2
        (fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])) hr1 pr' h

theorem gs_inv {q : ℕ} [Fact q.Prime] (pad : List Unit) (hpad : q ≤ pad.length) (a : ℕ)
    (ha : (a : ZMod q) ≠ 0) : ((inv pad q a : ℕ) : ZMod q) * (a : ZMod q) = 1 := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  set x0 := ((a : ZMod q)⁻¹).val with hx0
  have hx0q : x0 < q := ZMod.val_lt _
  have hmem : x0 ∈ (rng pad q).filter (fun x => decide (x * a % md q = 1 % md q)) := by
    simp only [List.mem_filter, rng, List.mem_range, decide_eq_true_eq, gs_md hq]
    refine ⟨⟨by omega, hx0q⟩, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [hx0, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  unfold inv
  cases h : (rng pad q).filter (fun x => decide (x * a % md q = 1 % md q)) with
  | nil => rw [h] at hmem; simp at hmem
  | cons x t =>
    have hx : x ∈ (rng pad q).filter (fun x => decide (x * a % md q = 1 % md q)) := by
      rw [h]; simp
    simp only [List.mem_filter, decide_eq_true_eq, gs_md hq] at hx
    simp only [List.head?_cons, Option.getD_some]
    have := (ZMod.natCast_eq_natCast_iff' (x * a) 1 q).mpr hx.2
    push_cast at this
    exact this

def gs_Ech (q N : ℕ) (piv : List (ℕ × List ℕ)) : Prop :=
  (∀ pr ∈ piv, pr.2.length = N ∧ (∀ a ∈ pr.2, a < q) ∧ pr.1 < N ∧ gs_v q pr.2 pr.1 = 1) ∧
  (piv.map Prod.fst).Nodup ∧
  (∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 ≠ pr'.1 → gs_v q pr.2 pr'.1 = 0)

def gs_Inv (q N : ℕ) (P : List (List ℕ)) (piv : List (ℕ × List ℕ)) : Prop :=
  gs_Ech q N piv ∧
  ∀ w : ℕ → ZMod q, (∀ r ∈ P, gs_D q N r w = 0) ↔ (∀ pr ∈ piv, gs_D q N pr.2 w = 0)

theorem gs_step_pivot {q : ℕ} [Fact q.Prime] (N : ℕ) (piv : List (ℕ × List ℕ)) (r' : List ℕ)
    (p μ : ℕ) (hE : gs_Ech q N piv) (hr'len : r'.length = N) (hp : p < N)
    (hμ : (μ : ZMod q) * gs_v q r' p = 1) (hz : ∀ pr ∈ piv, gs_v q r' pr.1 = 0) :
    gs_Ech q N (piv.map (fun pr => (pr.1, axpy q (pr.2[p]?.getD 0) (scaleV q μ r') pr.2)) ++
        [(p, scaleV q μ r')]) ∧
    ∀ w : ℕ → ZMod q, ((∀ pr ∈ piv, gs_D q N pr.2 w = 0) ∧ gs_D q N r' w = 0 ↔
      ∀ pr ∈ piv.map (fun pr => (pr.1, axpy q (pr.2[p]?.getD 0) (scaleV q μ r') pr.2)) ++
        [(p, scaleV q μ r')], gs_D q N pr.2 w = 0) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  obtain ⟨hA, hB, hC⟩ := hE
  set r'' := scaleV q μ r' with hr''
  have hr''len : r''.length = N := by rw [hr'', gs_scale_len, hr'len]
  have hr''v : ∀ j, gs_v q r'' j = (μ : ZMod q) * gs_v q r' j := fun j => gs_scale_v hq _ _ j
  have hr''p : gs_v q r'' p = 1 := by rw [hr''v, hμ]
  have hr''z : ∀ pr ∈ piv, gs_v q r'' pr.1 = 0 := fun pr h => by rw [hr''v, hz pr h, mul_zero]
  have hr'p : gs_v q r' p ≠ 0 := by
    intro h; rw [h, mul_zero] at hμ; exact zero_ne_one hμ
  have hpn : p ∉ piv.map Prod.fst := by
    simp only [List.mem_map, not_exists, not_and]
    intro pr hpr he; exact hr'p (he ▸ hz pr hpr)
  have hnew_v : ∀ pr ∈ piv, ∀ j, gs_v q (axpy q (pr.2[p]?.getD 0) r'' pr.2) j =
      gs_v q pr.2 j - gs_v q pr.2 p * gs_v q r'' j := by
    intro pr hpr j
    rw [gs_axpy_v hq _ _ _ (by rw [hr''len, (hA pr hpr).1])]; rfl
  have hnew_D : ∀ pr ∈ piv, ∀ w, gs_D q N (axpy q (pr.2[p]?.getD 0) r'' pr.2) w =
      gs_D q N pr.2 w - gs_v q pr.2 p * gs_D q N r'' w := by
    intro pr hpr w
    rw [gs_D_axpy hq _ _ _ _ (by rw [hr''len, (hA pr hpr).1])]; rfl
  have hD'' : ∀ w, gs_D q N r'' w = (μ : ZMod q) * gs_D q N r' w := fun w => gs_D_scale hq _ _ _ w
  have hmu0 : (μ : ZMod q) ≠ 0 := by
    intro h; rw [h, zero_mul] at hμ; exact zero_ne_one hμ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro pr hpr
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
    · obtain ⟨h1, -, h3, h4⟩ := hA pr0 hpr0
      refine ⟨by rw [gs_axpy_len, h1, hr''len]; simp, gs_axpy_lt hq _ _ _, h3, ?_⟩
      simp only
      rw [hnew_v pr0 hpr0, h4, hr''z pr0 hpr0, mul_zero, sub_zero]
    · exact ⟨hr''len, gs_scale_lt hq _ _, hp, hr''p⟩
  · rw [List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · have : (Prod.fst ∘ fun pr : ℕ × List ℕ =>
          (pr.1, axpy q (pr.2[p]?.getD 0) r'' pr.2)) = Prod.fst := by funext x; rfl
      rw [this]; exact hB
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      have : (Prod.fst ∘ fun pr : ℕ × List ℕ =>
          (pr.1, axpy q (pr.2[p]?.getD 0) r'' pr.2)) = Prod.fst := by funext x; rfl
      rw [this] at ha
      intro he
      apply hpn
      rw [← hb, ← he]; exact ha
  · intro pr hpr pr' hpr' hne
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr hpr'
    rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl <;> rcases hpr' with ⟨pr1, hpr1, rfl⟩ | rfl
    · simp only at hne ⊢
      rw [hnew_v pr0 hpr0, hC pr0 hpr0 pr1 hpr1 hne, hr''z pr1 hpr1, mul_zero, sub_zero]
    · simp only
      rw [hnew_v pr0 hpr0, hr''p, mul_one, sub_self]
    · exact hr''z pr1 hpr1
    · exact absurd rfl hne
  · intro w
    constructor
    · rintro ⟨h1, h2⟩ pr hpr
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hpr
      rcases hpr with ⟨pr0, hpr0, rfl⟩ | rfl
      · simp only; rw [hnew_D pr0 hpr0, h1 pr0 hpr0, hD'', h2]; ring
      · simp only; rw [hD'', h2, mul_zero]
    · intro h
      have h2'' : gs_D q N r'' w = 0 := h (p, r'') (by simp)
      have h2 : gs_D q N r' w = 0 := by
        rw [hD''] at h2''
        exact (mul_eq_zero.mp h2'').resolve_left hmu0
      refine ⟨fun pr hpr => ?_, h2⟩
      have := h _ (List.mem_append_left _ (List.mem_map_of_mem hpr))
      simp only at this
      rw [hnew_D pr hpr, h2''] at this
      simpa using this

theorem gs_v_zero_of_all {q : ℕ} (r : List ℕ) (h : ∀ x ∈ r, x = 0) (j : ℕ) : gs_v q r j = 0 := by
  unfold gs_v
  cases hj : r[j]? with
  | none => simp
  | some x =>
    have : x ∈ r := List.mem_of_getElem? hj
    simp [h x this]

theorem gs_step {q : ℕ} [Fact q.Prime] (pad : List Unit) (hpad : q ≤ pad.length) (N : ℕ)
    (P : List (List ℕ)) (piv : List (ℕ × List ℕ)) (r : List ℕ) (hI : gs_Inv q N P piv)
    (hrl : r.length = N) (hrlt : ∀ a ∈ r, a < q) :
    gs_Inv q N (P ++ [r]) (gaussStep pad q piv r) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  obtain ⟨hE, hK⟩ := hI
  have hE0 := hE
  obtain ⟨hA, hB, hC⟩ := hE0
  have hr'len := gs_red_len q N piv r (fun pr h => (hA pr h).1) hrl
  have hr'z := gs_red_zero hq N piv r (fun pr h => ⟨(hA pr h).1, (hA pr h).2.2.2⟩) hB hC hrl
  have hr'D := fun w hw => gs_red_D hq N w piv r (fun pr h => (hA pr h).1) hrl hw
  have hr'lt := gs_red_lt hq piv r hrlt
  have hKP : ∀ w, (∀ x ∈ P ++ [r], gs_D q N x w = 0) ↔
      (∀ pr ∈ piv, gs_D q N pr.2 w = 0) ∧ gs_D q N (reduceRow q piv r) w = 0 := by
    intro w
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h
      have h1 : ∀ pr ∈ piv, gs_D q N pr.2 w = 0 := (hK w).mp (fun x hx => h x (Or.inl hx))
      exact ⟨h1, by rw [hr'D w h1]; exact h r (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases hx with hx | rfl
      · exact (hK w).mpr h1 x hx
      · rw [← hr'D w h1]; exact h2
  simp only [gaussStep]
  split_ifs with hp
  · set r' := reduceRow q piv r with hr'
    set p := r'.findIdx (fun a => decide (a ≠ 0)) with hpdef
    have hget : r'[p]?.getD 0 = r'[p] := by rw [List.getElem?_eq_getElem hp]; rfl
    have hne : r'[p] ≠ 0 := by
      have := List.findIdx_getElem (p := fun a => decide (a ≠ 0)) (xs := r') (w := hp)
      exact of_decide_eq_true this
    have hlt : r'[p] < q := hr'lt _ (List.getElem_mem hp)
    have hv : gs_v q r' p ≠ 0 := by
      unfold gs_v; rw [hget]
      intro h0
      have := ZMod.val_natCast_of_lt hlt
      rw [h0, ZMod.val_zero] at this
      exact hne this.symm
    have hμ : ((inv pad q (r'[p]?.getD 0) : ℕ) : ZMod q) * gs_v q r' p = 1 :=
      gs_inv pad hpad _ hv
    obtain ⟨hE', hiff⟩ := gs_step_pivot N piv r' p (inv pad q (r'[p]?.getD 0)) hE hr'len
      (by omega) hμ hr'z
    exact ⟨hE', fun w => (hKP w).trans (hiff w)⟩
  · refine ⟨hE, fun w => (hKP w).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
    have hall : ∀ x ∈ reduceRow q piv r, x = 0 := by
      have heq := Nat.le_antisymm List.findIdx_le_length (Nat.not_lt.mp hp)
      have := List.findIdx_eq_length.mp heq
      intro x hx; simpa using this x hx
    simp [gs_D, gs_v_zero_of_all _ hall]

theorem gs_gauss_inv {q : ℕ} [Fact q.Prime] (pad : List Unit) (hpad : q ≤ pad.length) (N : ℕ) :
    ∀ (M P : List (List ℕ)) (piv : List (ℕ × List ℕ)), gs_Inv q N P piv →
    (∀ r ∈ M, r.length = N ∧ ∀ a ∈ r, a < q) →
    gs_Inv q N (P ++ M) (M.foldl (gaussStep pad q) piv) := by
  intro M
  induction M with
  | nil => intro P piv h _; simpa using h
  | cons r M ih =>
    intro P piv h hM
    rw [List.foldl_cons]
    have := ih (P ++ [r]) _ (gs_step pad hpad N P piv r h (hM r (by simp)).1 (hM r (by simp)).2)
      (fun x hx => hM x (by simp [hx]))
    simpa using this

theorem gs_inv_nil (q N : ℕ) : gs_Inv q N [] [] := by
  refine ⟨⟨by simp, by simp, by simp⟩, fun w => by simp⟩

theorem gs_nm {q : ℕ} (hq : q ≠ 0) (x : ℕ) : ((nm q x : ℕ) : ZMod q) = -(x : ZMod q) := by
  unfold nm
  rw [gs_md hq]
  have hlt : x % q ≤ q := (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
  rw [ZMod.natCast_mod, Nat.cast_sub hlt, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem gs_cast_eq_zero {q a : ℕ} (ha : a < q) (h : (a : ZMod q) = 0) : a = 0 := by
  have := ZMod.val_natCast_of_lt ha
  rw [h, ZMod.val_zero] at this
  exact this.symm

theorem gauss_kernel {q : ℕ} [Fact q.Prime] (pad : List Unit) (hpad : q ≤ pad.length) (N : ℕ)
    (M : List (List ℕ)) (hM : ∀ r ∈ M, r.length = N ∧ ∀ a ∈ r, a < q)
    (hex : ∃ v : List ℕ, v.length = N ∧ (∀ a ∈ v, a < q) ∧ (∃ a ∈ v, a ≠ 0) ∧
      ∀ r ∈ M, dotZ q r v = 0) :
    (kernelVec q N (gauss pad q M)).length = N ∧ (∀ a ∈ kernelVec q N (gauss pad q M), a < q) ∧
    (∃ a ∈ kernelVec q N (gauss pad q M), a ≠ 0) ∧
    ∀ r ∈ M, dotZ q r (kernelVec q N (gauss pad q M)) = 0 := by
  have hqp : q.Prime := Fact.out
  have hq : q ≠ 0 := hqp.ne_zero
  have hq2 : 2 ≤ q := hqp.two_le
  have hI : gs_Inv q N M (gauss pad q M) := by
    have := gs_gauss_inv pad hpad N M [] [] (gs_inv_nil q N) hM
    simpa [gauss] using this
  set piv := gauss pad q M with hpiv
  obtain ⟨⟨hA, hB, hC⟩, hK⟩ := hI
  have hU : ∀ pr ∈ piv, ∀ pr' ∈ piv, pr.1 = pr'.1 → pr = pr' :=
    fun pr h pr' h' he => List.inj_on_of_nodup_map hB h h' he

  have hfree : ∃ j ∈ List.range N, (piv.filter (fun pr => decide (pr.1 = j))).isEmpty = true := by
    by_contra hcon
    push Not at hcon
    have hcov : ∀ j < N, ∃ pr ∈ piv, pr.1 = j := by
      intro j hj
      have := hcon j (List.mem_range.mpr hj)
      rw [ne_eq, Bool.not_eq_true, List.isEmpty_eq_false_iff_exists_mem] at this
      obtain ⟨pr, hpr⟩ := this
      simp only [List.mem_filter, decide_eq_true_eq] at hpr
      exact ⟨pr, hpr.1, hpr.2⟩
    obtain ⟨v, hvl, hvlt, ⟨a, ha, ha0⟩, hvM⟩ := hex
    have hw : ∀ r ∈ M, gs_D q N r (gs_v q v) = 0 := fun r hr => by
      rw [← gs_dotZ q N r v (hM r hr).1 hvl]; exact hvM r hr
    have hpw := (hK (gs_v q v)).mp hw
    have hcol : ∀ pr ∈ piv, gs_D q N pr.2 (gs_v q v) = gs_v q v pr.1 := by
      intro pr hpr
      unfold gs_D
      rw [Finset.sum_eq_single pr.1]
      · rw [(hA pr hpr).2.2.2, one_mul]
      · intro j hj hne
        obtain ⟨pr', hpr', rfl⟩ := hcov j (Finset.mem_range.mp hj)
        rw [hC pr hpr pr' hpr' (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (hA pr hpr).2.2.1) h
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem ha
    have hjN : j < N := hvl ▸ hj
    obtain ⟨pr, hpr, hprj⟩ := hcov j hjN
    have h0 : gs_v q v j = 0 := by rw [← hprj, ← hcol pr hpr]; exact hpw pr hpr
    unfold gs_v at h0
    rw [List.getElem?_eq_getElem hj, Option.getD_some, hvj] at h0
    exact ha0 (gs_cast_eq_zero (hvlt a ha) h0)
  set c := (List.range N).findIdx (fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty)
    with hcdef
  have hcN : c < N := by
    have := List.findIdx_lt_length_of_exists hfree
    simpa using this
  have hcfree : (piv.filter (fun pr => decide (pr.1 = c))).isEmpty = true := by
    have := List.findIdx_getElem
      (p := fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty) (xs := List.range N)
      (w := by simpa using hcN)
    simpa [List.getElem_range] using this
  have hcS : ∀ pr ∈ piv, pr.1 ≠ c := by
    intro pr hpr he
    rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hcfree
    exact hcfree pr hpr (by simp [he])
  have hkv : kernelVec q N piv = (List.range N).map (fun j =>
      if j = c then 1 % md q
      else nm q (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[c]?.getD 0)) := by
    rfl
  set kv := kernelVec q N piv with hkvdef
  have hkvlen : kv.length = N := by rw [hkv]; simp
  have hkvj : ∀ j < N, kv[j]? = some (if j = c then 1 % md q
      else nm q (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[c]?.getD 0)) := by
    intro j hj; rw [hkv, List.getElem?_map, List.getElem?_range hj]; rfl
  have hvc : gs_v q kv c = 1 := by
    unfold gs_v; rw [hkvj c hcN]; simp [gs_md hq]
  have hvpiv : ∀ pr ∈ piv, gs_v q kv pr.1 = -gs_v q pr.2 c := by
    intro pr hpr
    unfold gs_v
    rw [hkvj pr.1 (hA pr hpr).2.2.1, if_neg (hcS pr hpr)]
    have hh : (piv.filter (fun pr' => decide (pr'.1 = pr.1))).head? = some pr := by
      cases hf : piv.filter (fun pr' => decide (pr'.1 = pr.1)) with
      | nil =>
        rw [List.filter_eq_nil_iff] at hf
        exact absurd (by simp) (hf pr hpr)
      | cons x t =>
        have hx : x ∈ piv.filter (fun pr' => decide (pr'.1 = pr.1)) := by rw [hf]; simp
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        simp [hU x hx.1 pr hpr hx.2]
    rw [hh, Option.getD_some, Option.getD_some, gs_nm hq]
  have hvoth : ∀ j < N, j ≠ c → (∀ pr ∈ piv, pr.1 ≠ j) → gs_v q kv j = 0 := by
    intro j hj hjc hjp
    unfold gs_v
    rw [hkvj j hj, if_neg hjc]
    have hf : piv.filter (fun pr' => decide (pr'.1 = j)) = [] := by
      rw [List.filter_eq_nil_iff]; intro pr hpr; simpa using hjp pr hpr
    rw [hf]
    simp [gs_nm hq]
  have hpivker : ∀ pr ∈ piv, gs_D q N pr.2 (gs_v q kv) = 0 := by
    intro pr hpr
    unfold gs_D
    have hterm : ∀ j ∈ Finset.range N, gs_v q pr.2 j * gs_v q kv j =
        (if j = c then gs_v q pr.2 c else 0) + (if j = pr.1 then -gs_v q pr.2 c else 0) := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      by_cases hjc : j = c
      · subst hjc
        rw [if_pos rfl, if_neg (Ne.symm (hcS pr hpr)), hvc]; ring
      · rw [if_neg hjc]
        by_cases hjp : j = pr.1
        · subst hjp
          rw [if_pos rfl, hvpiv pr hpr, (hA pr hpr).2.2.2]; ring
        · rw [if_neg hjp]
          by_cases hex' : ∃ pr' ∈ piv, pr'.1 = j
          · obtain ⟨pr', hpr', rfl⟩ := hex'
            rw [hC pr hpr pr' hpr' (Ne.symm hjp)]; ring
          · push Not at hex'
            rw [hvoth j hjN hjc hex']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr hcN), if_pos (Finset.mem_range.mpr (hA pr hpr).2.2.1)]
    ring
  refine ⟨hkvlen, ?_, ?_, ?_⟩
  · intro a ha
    rw [hkv, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    split_ifs
    · rw [gs_md hq]; exact Nat.mod_lt _ (by omega)
    · unfold nm; rw [gs_md hq]; exact Nat.mod_lt _ (by omega)
  · refine ⟨1 % md q, ?_, ?_⟩
    · have := hkvj c hcN
      rw [if_pos rfl] at this
      exact List.mem_of_getElem? this
    · rw [gs_md hq, Nat.mod_eq_of_lt (by omega)]; omega
  · intro r hr
    rw [gs_dotZ q N r kv (hM r hr).1 hkvlen]
    exact (hK (gs_v q kv)).mpr hpivker r hr

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecoding

section General
variable {R : Type*} [CommSemiring R] {σ : Type*}

theorem rf_mem_support_pderiv {i : σ} {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : m ∈ (MvPolynomial.pderiv i p).support) : m + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff] at h ⊢
  rw [MvPolynomial.coeff_pderiv] at h
  intro h0; apply h; rw [h0, zero_mul]

theorem rf_pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [add_assoc m (Finsupp.single i 1), add_comm (Finsupp.single i 1) (Finsupp.single j 1),
      ← add_assoc]
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    ring

theorem rf_mem_support_iterate {i : σ} (k : ℕ) {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : m ∈ ((⇑(MvPolynomial.pderiv (R := R) i))^[k] p).support) :
    m + k • Finsupp.single i 1 ∈ p.support := by
  induction k generalizing m with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    have := ih (rf_mem_support_pderiv h)
    convert this using 1
    rw [succ_nsmul]; abel

end General

variable {q d : ℕ}

noncomputable def rf_step (f : Fin (d + 1) → ℕ) (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    (j : Fin (d + 1)) : MvPolynomial (Option (Fin (d + 1))) (ZMod q) :=
  (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[f j] G

theorem rf_pderivs_eq (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    pderivs q d e Q = (List.finRange (d + 1)).foldl (rf_step (fun j => e[j.val]?.getD 0)) Q := rfl

theorem rf_mem_support_foldl (f : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) {m : Option (Fin (d + 1)) →₀ ℕ}
    (h : m ∈ (L.foldl (rf_step f) G).support) :
    m + (L.map (fun j => f j • Finsupp.single (some j) 1)).sum ∈ G.support := by
  induction L generalizing G m with
  | nil => simpa using h
  | cons a L ih =>
    simp only [List.foldl_cons] at h
    have h1 := ih _ h
    have h2 := rf_mem_support_iterate (f a) h1
    simp only [List.map_cons, List.sum_cons]
    convert h2 using 1; abel

theorem rf_pderiv_foldl (i : Option (Fin (d + 1))) (f : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    MvPolynomial.pderiv i (L.foldl (rf_step f) G) = L.foldl (rf_step f) (MvPolynomial.pderiv i G) := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    unfold rf_step
    have hc : Function.Commute (⇑(MvPolynomial.pderiv (R := ZMod q) i))
        (⇑(MvPolynomial.pderiv (R := ZMod q) (some a))) := fun p => rf_pderiv_comm i (some a) p
    exact hc.iterate_right (f a) G

theorem rf_foldl_congr (f g : Fin (d + 1) → ℕ) (L : List (Fin (d + 1)))
    (h : ∀ x ∈ L, f x = g x) (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    L.foldl (rf_step f) G = L.foldl (rf_step g) G := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [show rf_step f G a = rf_step g G a by unfold rf_step; rw [h a (by simp)]]
    exact ih (fun x hx => h x (by simp [hx])) _

theorem rf_foldl_zero (L : List (Fin (d + 1))) (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    L.foldl (rf_step (fun _ => 0)) G = G := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih => simp only [List.foldl_cons]; rw [show rf_step (fun _ => 0) G a = G from rfl, ih]

theorem rf_foldl_bump (f : Fin (d + 1) → ℕ) (j : Fin (d + 1)) (L : List (Fin (d + 1)))
    (hL : L.Nodup) (hj : j ∈ L) (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    L.foldl (rf_step (Function.update f j (f j + 1))) G =
      L.foldl (rf_step f) (MvPolynomial.pderiv (some j) G) := by
  induction L generalizing G with
  | nil => simp at hj
  | cons a L ih =>
    simp only [List.foldl_cons]
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    by_cases ha : a = j
    · subst ha
      have e1 : rf_step (Function.update f a (f a + 1)) G a =
          rf_step f (MvPolynomial.pderiv (some a) G) a := by
        simp [rf_step, Function.iterate_succ_apply]
      rw [e1]
      apply rf_foldl_congr
      intro x hx
      have : x ≠ a := fun h => haL (h ▸ hx)
      simp [Function.update_of_ne this]
    · have hjL : j ∈ L := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm ha
        · exact h
      have e1 : rf_step (Function.update f j (f j + 1)) G a = rf_step f G a := by
        simp [rf_step, Function.update_of_ne ha]
      rw [e1, ih hL' hjL]
      congr 1
      unfold rf_step
      have hc : Function.Commute (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))
          (⇑(MvPolynomial.pderiv (R := ZMod q) (some a))) :=
        fun p => rf_pderiv_comm (some j) (some a) p
      exact hc.iterate_right (f a) G

theorem rf_getD_set (e : List ℕ) (he : e.length = d + 1) (j : Fin (d + 1)) :
    (fun l : Fin (d + 1) => (e.set j.val (e[j.val]?.getD 0 + 1))[l.val]?.getD 0) =
      Function.update (fun l : Fin (d + 1) => e[l.val]?.getD 0) j (e[j.val]?.getD 0 + 1) := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [he, Fin.is_le]
  · have : j.val ≠ l.val := fun h => hl (Fin.ext h).symm
    simp [this, Function.update_of_ne hl]

theorem rf_pderiv_pderivs (e : List ℕ) (he : e.length = d + 1) (j : Fin (d + 1))
    (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    MvPolynomial.pderiv (some j) (pderivs q d e Q) =
      pderivs q d (e.set j.val (e[j.val]?.getD 0 + 1)) Q := by
  rw [rf_pderivs_eq, rf_pderivs_eq, rf_pderiv_foldl, rf_getD_set e he j,
    rf_foldl_bump _ _ _ (List.nodup_finRange _) (List.mem_finRange _)]

theorem rf_pderivs_zero (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    pderivs q d (List.replicate (d + 1) 0) Q = Q := by
  rw [rf_pderivs_eq]
  rw [rf_foldl_congr _ (fun _ => 0) _ (fun x _ => by simp [Fin.is_le])]
  exact rf_foldl_zero _ _

noncomputable def rf_shift (e : List ℕ) : Option (Fin (d + 1)) →₀ ℕ :=
  ((List.finRange (d + 1)).map (fun j => (e[j.val]?.getD 0) • Finsupp.single (some j) 1)).sum

theorem rf_shift_apply (e : List ℕ) (l : Fin (d + 1)) :
    (rf_shift (d := d) e) (some l) = e[l.val]?.getD 0 := by
  classical
  unfold rf_shift
  rw [← Fin.sum_univ_def, Finsupp.finsetSum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem rf_mem_support_pderivs (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    {m : Option (Fin (d + 1)) →₀ ℕ} (h : m ∈ (pderivs q d e Q).support) :
    m + rf_shift e ∈ Q.support := by
  rw [rf_pderivs_eq] at h
  exact rf_mem_support_foldl _ _ _ h

theorem rf_nonzero_valid (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    (h : pderivs q d e Q ≠ 0) (l : Fin (d + 1)) : e[l.val]?.getD 0 ≤ Q.degreeOf (some l) := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have hm' := rf_mem_support_pderivs e Q (MvPolynomial.mem_support_iff.mpr hm)
  have := MvPolynomial.monomial_le_degreeOf (some l) hm'
  rw [Finsupp.add_apply, rf_shift_apply] at this
  omega

theorem rf_degreeOf_le (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    {m : Option (Fin (d + 1)) →₀ ℕ} (h : m ∈ (pderivs q d e Q).support) (v : Option (Fin (d + 1))) :
    m v ≤ Q.degreeOf v := by
  have := MvPolynomial.monomial_le_degreeOf v (rf_mem_support_pderivs e Q h)
  rw [Finsupp.add_apply] at this
  omega

theorem rf_wtd_le (w : Option (Fin (d + 1)) → ℕ) (e : List ℕ)
    (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    (pderivs q d e Q).weightedTotalDegree w ≤ Q.weightedTotalDegree w := by
  unfold MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  have h1 := MvPolynomial.le_weightedTotalDegree w (rf_mem_support_pderivs e Q hm)
  rw [map_add] at h1
  exact le_trans (Nat.le_add_right _ _) h1

theorem rf_X_only (G : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) (hG : G ≠ 0)
    (hv : ∀ l : Fin (d + 1), some l ∉ G.vars) (P : (ZMod q)[X]) :
    differentialSpecialization G P ≠ 0 := by
  have hsub : (↑G.vars : Set (Option (Fin (d + 1)))) ⊆ Set.range (fun _ : Unit => (none : Option (Fin (d + 1)))) := by
    intro v hv'
    cases v with
    | none => exact ⟨(), rfl⟩
    | some l => exact absurd hv' (hv l)
  obtain ⟨p, hp⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range G _
    (Function.injective_of_subsingleton _) hsub
  have hp0 : p ≠ 0 := by
    rintro rfl; apply hG; rw [← hp, map_zero]
  unfold differentialSpecialization
  rw [← hp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  intro h0
  apply hp0
  apply (MvPolynomial.uniqueAlgEquiv (ZMod q) Unit).injective
  rw [map_zero]
  exact h0

theorem rf_eval_spec (H : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) (P : (ZMod q)[X])
    (a : ZMod q) :
    (differentialSpecialization H P).eval a = MvPolynomial.eval (jetPoint P a) H := by
  unfold differentialSpecialization
  rw [MvPolynomial.coe_eval₂Hom, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id (ZMod q) := by
    ext x; simp
  rw [h1]
  show MvPolynomial.eval₂ _ _ H = MvPolynomial.eval₂ _ _ H
  congr 1
  funext v
  cases v with
  | none => simp [jetPoint]
  | some l => simp [jetPoint, hasseDerivative]

theorem rf_certificate {q d K D : ℕ} [Fact q.Prime] (Q : DifferentialPolynomial q d) (hQ : Q ≠ 0)
    (hdeg : ∀ j : Fin (d + 1), Q.degreeOf (some j) < q)
    (hw : Q.weightedTotalDegree (jetWeight (r := d) (K - 1)) < D) (hD : D ≤ q)
    (P : (ZMod q)[X]) (hP : P.natDegree ≤ K - 1) (hsol : differentialSpecialization Q P = 0) :
    ∃ e : List ℕ, e.length = d + 1 ∧ (∀ j : Fin (d + 1), e[j.val]?.getD 0 ≤ Q.degreeOf (some j)) ∧
      ∃ j : Fin (d + 1), ∃ a : ℕ, a < D ∧
        differentialSpecialization (pderivs q d e Q) P = 0 ∧
        (∀ l : Fin (d + 1), j < l → some l ∉ (pderivs q d e Q).vars) ∧
        MvPolynomial.eval (jetPoint P (a : ZMod q))
          (MvPolynomial.pderiv (some j) (pderivs q d e Q)) ≠ 0 := by
  classical
  have hS : ∃ n : ℕ, ∃ e : List ℕ, e.length = d + 1 ∧ pderivs q d e Q ≠ 0 ∧
      differentialSpecialization (pderivs q d e Q) P = 0 ∧ (pderivs q d e Q).totalDegree = n :=
    ⟨_, List.replicate (d + 1) 0, by simp, by rw [rf_pderivs_zero]; exact hQ,
      by rw [rf_pderivs_zero]; exact hsol, rfl⟩
  obtain ⟨e, hel, hG0, hGP, hGd⟩ := Nat.find_spec hS
  set G := pderivs q d e Q with hGdef
  have hex : ∃ l : Fin (d + 1), some l ∈ G.vars := by
    by_contra h
    push Not at h
    exact rf_X_only G hG0 h P hGP
  obtain ⟨l0, hl0⟩ := hex
  set T := Finset.univ.filter (fun l : Fin (d + 1) => some l ∈ G.vars) with hT
  have hTne : T.Nonempty := ⟨l0, by simp [T, hl0]⟩
  set j := T.max' hTne with hj
  have hjvar : some j ∈ G.vars := by
    have := T.max'_mem hTne
    simpa [T] using this
  have hjmax : ∀ l : Fin (d + 1), j < l → some l ∉ G.vars := by
    intro l hl hlv
    have : l ≤ j := T.le_max' l (by simp [T, hlv])
    exact absurd hl (not_lt.mpr this)
  set e' := e.set j.val (e[j.val]?.getD 0 + 1) with he'
  have hH : MvPolynomial.pderiv (some j) G = pderivs q d e' Q := rf_pderiv_pderivs e hel j Q

  obtain ⟨m, hmG, hmj⟩ := (MvPolynomial.mem_vars_iff_mem_support (some j)).mp hjvar
  have hmj' : m (some j) ≠ 0 := Finsupp.mem_support_iff.mp hmj
  have hmq : m (some j) < q := lt_of_le_of_lt (rf_degreeOf_le e Q hmG (some j)) (hdeg j)
  have hH0 : MvPolynomial.pderiv (some j) G ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (m - Finsupp.single (some j) 1)) h0
    rw [MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hmj', MvPolynomial.coeff_zero]
      at hc
    have h1 : MvPolynomial.coeff m G ≠ 0 := MvPolynomial.mem_support_iff.mp hmG
    have h2 : ((((m - Finsupp.single (some j) 1 : Option (Fin (d + 1)) →₀ ℕ)) (some j) : ℕ) : ZMod q) + 1 ≠ 0 := by
      have : ((((m - Finsupp.single (some j) 1 : Option (Fin (d + 1)) →₀ ℕ)) (some j) : ℕ) : ZMod q) + 1 =
          ((m (some j) : ℕ) : ZMod q) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        push_cast [Nat.one_le_iff_ne_zero.mpr hmj']
        ring
      rw [this, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hmj') hdvd) (not_le.mpr hmq)
    exact mul_ne_zero h1 h2 hc

  have htd : (MvPolynomial.pderiv (some j) G).totalDegree < G.totalDegree := by
    obtain ⟨b0, hb0⟩ := MvPolynomial.ne_zero_iff.mp hH0
    have key : ∀ b ∈ (MvPolynomial.pderiv (some j) G).support,
        (b.sum fun _ e => e) < G.totalDegree := by
      intro b hb
      have h1 := MvPolynomial.le_totalDegree (rf_mem_support_pderiv hb)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at h1
      omega
    have hpos : 0 < G.totalDegree :=
      lt_of_le_of_lt (Nat.zero_le _) (key b0 (MvPolynomial.mem_support_iff.mpr hb0))
    unfold MvPolynomial.totalDegree
    exact (Finset.sup_lt_iff (show (⊥ : ℕ) < G.totalDegree from hpos)).mpr key

  have hHP : differentialSpecialization (MvPolynomial.pderiv (some j) G) P ≠ 0 := by
    intro hz
    have hmin := Nat.find_min' hS ⟨e', by simp [e', hel], hH ▸ hH0, hH ▸ hz, rfl⟩
    rw [← hH] at hmin
    omega

  have hdegH : (differentialSpecialization (MvPolynomial.pderiv (some j) G) P).natDegree < D := by
    refine lt_of_le_of_lt (natDegree_differentialSpecialization_le_weightedTotalDegree _ P hP) ?_
    rw [hH]
    exact lt_of_le_of_lt (rf_wtd_le _ e' Q) hw

  have hexa : ∃ a : ℕ, a < D ∧
      (differentialSpecialization (MvPolynomial.pderiv (some j) G) P).eval (a : ZMod q) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hHP
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin D => ((i : ℕ) : ZMod q)) ?_ (fun i => hall i i.isLt) (by simpa using hdegH)
    intro i i' hii
    have := congrArg ZMod.val hii
    simp only [ZMod.val_natCast] at this
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hD), Nat.mod_eq_of_lt (lt_of_lt_of_le i'.isLt hD)]
      at this
    exact Fin.ext this
  obtain ⟨a, ha, hane⟩ := hexa
  refine ⟨e, hel, rf_nonzero_valid e Q hG0, j, a, ha, hGP, hjmax, ?_⟩
  rw [← rf_eval_spec]
  exact hane

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial

theorem lf_filter_range (s L : ℕ) :
    (List.range L).filter (fun i => decide (i < s)) = List.range (min L s) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : L < s
    · rw [min_eq_left (by omega : L + 1 ≤ s), min_eq_left h.le, List.range_succ]; simp [h]
    · rw [min_eq_right (by omega : s ≤ L + 1), min_eq_right (by omega : s ≤ L)]; simp [h]

theorem lf_rng {pad : List Unit} {s : ℕ} (h : s ≤ pad.length) : rng pad s = List.range s := by
  unfold rng; rw [lf_filter_range, min_eq_right h]

theorem lf_md {q : ℕ} (hq : q ≠ 0) : md q = q := by simp [md, hq]

theorem lf_list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem lf_list_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).prod = ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

section casts
variable {q : ℕ} [NeZero q]

theorem lf_mm (a b : ℕ) : ((mm q a b : ℕ) : ZMod q) = a * b := by
  unfold mm; rw [lf_md (NeZero.ne q), ZMod.natCast_mod]; push_cast; ring

theorem lf_am (a b : ℕ) : ((am q a b : ℕ) : ZMod q) = a + b := by
  unfold am; rw [lf_md (NeZero.ne q), ZMod.natCast_mod]; push_cast; ring

theorem lf_nm (a : ℕ) : ((nm q a : ℕ) : ZMod q) = -a := by
  unfold nm; rw [lf_md (NeZero.ne q), ZMod.natCast_mod]
  have : a % q ≤ q := (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))).le
  rw [Nat.cast_sub this, ZMod.natCast_self, ZMod.natCast_mod]; ring

theorem lf_mod_cast (a : ℕ) : ((a % md q : ℕ) : ZMod q) = a := by
  rw [lf_md (NeZero.ne q), ZMod.natCast_mod]

theorem lf_mod_lt (a : ℕ) : a % md q < q := by
  rw [lf_md (NeZero.ne q)]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))

theorem lf_sumM_foldl (xs : List ℕ) (s0 : ℕ) :
    ((xs.foldl (fun s x => (s + x) % md q) s0 : ℕ) : ZMod q) = s0 + (xs.map (fun x : ℕ => (x : ZMod q))).sum := by
  induction xs generalizing s0 with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, lf_mod_cast]; simp; ring

theorem lf_sumM (xs : List ℕ) : ((sumM q xs : ℕ) : ZMod q) = (xs.map (fun x : ℕ => (x : ZMod q))).sum := by
  unfold sumM; rw [lf_sumM_foldl]; simp

theorem lf_prodM_foldl (xs : List ℕ) (s0 : ℕ) :
    ((xs.foldl (fun s x => s * x % md q) s0 : ℕ) : ZMod q) = s0 * (xs.map (fun x : ℕ => (x : ZMod q))).prod := by
  induction xs generalizing s0 with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, lf_mod_cast]; simp; ring

theorem lf_prodM (xs : List ℕ) : ((prodM q xs : ℕ) : ZMod q) = (xs.map (fun x : ℕ => (x : ZMod q))).prod := by
  unfold prodM; rw [lf_prodM_foldl, lf_mod_cast]; simp

theorem lf_sumM_lt (xs : List ℕ) : sumM q xs < q := by
  unfold sumM
  have key : ∀ (ys : List ℕ) (s0 : ℕ), s0 < q → ys.foldl (fun s x => (s + x) % md q) s0 < q := by
    intro ys
    induction ys with
    | nil => intro s0 h; simpa using h
    | cons y ys ih => intro s0 _; rw [List.foldl_cons]; exact ih _ (lf_mod_lt _)
  exact key xs 0 (Nat.pos_of_ne_zero (NeZero.ne q))

theorem lf_pw {pad : List Unit} (a e : ℕ) (he : e ≤ pad.length) :
    ((pw pad q a e : ℕ) : ZMod q) = (a : ZMod q) ^ e := by
  unfold pw; rw [lf_rng he]
  induction e with
  | zero => simp [lf_mod_cast]
  | succ e ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lf_mod_cast]
    push_cast; rw [ih (by omega)]; ring

end casts

theorem lf_dfac {pad : List Unit} (u s : ℕ) (hs : s ≤ pad.length) : dfac pad u s = u.descFactorial s := by
  unfold dfac; rw [lf_rng hs]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      Nat.descFactorial_succ, mul_comm]

theorem lf_fac {pad : List Unit} (s : ℕ) (hs : s ≤ pad.length) : fac pad s = s.factorial := by
  unfold fac; rw [lf_rng hs]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      Nat.factorial_succ, mul_comm]

theorem lf_chs {q : ℕ} [NeZero q] {pad : List Unit} (u s : ℕ) (hs : s ≤ pad.length) :
    ((chs pad q u s : ℕ) : ZMod q) = (u.choose s : ZMod q) := by
  unfold chs; rw [lf_dfac u s hs, lf_fac s hs, ← Nat.choose_eq_descFactorial_div_factorial, lf_mod_cast]

theorem lf_inv {q : ℕ} [hq : Fact q.Prime] {pad : List Unit} (hpad : q ≤ pad.length) (x : ℕ)
    (hx : (x : ZMod q) ≠ 0) : ((inv pad q x : ℕ) : ZMod q) * x = 1 := by
  have hq0 : q ≠ 0 := hq.out.ne_zero
  have : NeZero q := ⟨hq0⟩
  unfold inv
  rw [lf_rng hpad]
  set L := (List.range q).filter (fun y => decide (y * x % md q = 1 % md q)) with hL
  have hmem : ((x : ZMod q)⁻¹).val ∈ L := by
    rw [hL, List.mem_filter, List.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [lf_md hq0, decide_eq_true_iff, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hx]
  obtain ⟨y, hy⟩ : ∃ y, L.head? = some y := by
    cases h : L with
    | nil => rw [h] at hmem; simp at hmem
    | cons y _ => exact ⟨y, rfl⟩
  have hymem : y ∈ L := List.mem_of_mem_head? hy
  rw [hy, Option.getD_some]
  rw [hL, List.mem_filter, lf_md hq0, decide_eq_true_iff] at hymem
  have := congrArg (fun n : ℕ => (n : ZMod q)) hymem.2
  simp only [ZMod.natCast_mod] at this
  push_cast at this
  exact this

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial

def lf_Rep (q L : ℕ) (v : List ℕ) (p : (ZMod q)[X]) : Prop :=
  v.length = L ∧ ∀ s < L, ((v[s]?.getD 0 : ℕ) : ZMod q) = p.coeff s

def lf_Ex (q : ℕ) (v : List ℕ) (p : (ZMod q)[X]) : Prop :=
  ∀ s, ((v[s]?.getD 0 : ℕ) : ZMod q) = p.coeff s

theorem lf_get_map_range {β : Type*} (L s : ℕ) (g : ℕ → β) (d0 : β) (hs : s < L) :
    ((List.range L).map g)[s]?.getD d0 = g s := by
  simp [List.getElem?_map, List.getElem?_range hs]

section
variable {q : ℕ} [NeZero q] {pad : List Unit} {L : ℕ}

theorem lf_tmul (hL : L ≤ pad.length) {a b : List ℕ} {p r : (ZMod q)[X]}
    (ha : lf_Rep q L a p) (hb : lf_Rep q L b r) : lf_Rep q L (tmul pad q L a b) (p * r) := by
  unfold tmul; rw [lf_rng hL]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [lf_get_map_range _ _ _ _ hs, lf_sumM, lf_rng (by omega : s + 1 ≤ pad.length), List.map_map,
    lf_list_sum_range, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * r.coeff y)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  simp only [Function.comp, lf_mod_cast]
  push_cast
  rw [ha.2 x (by omega), hb.2 (s - x) (by omega)]

theorem lf_tone (hL : L ≤ pad.length) : lf_Rep q L (tone pad q L) 1 := by
  unfold tone; rw [lf_rng hL]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [lf_get_map_range _ _ _ _ hs, coeff_one]
  by_cases h : s = 0
  · subst h; simp [lf_mod_cast]
  · simp [h]

theorem lf_tpow (hL : L ≤ pad.length) {a : List ℕ} {p : (ZMod q)[X]} (ha : lf_Rep q L a p)
    (e : ℕ) (he : e ≤ pad.length) : lf_Rep q L (tpow pad q L a e) (p ^ e) := by
  unfold tpow; rw [lf_rng he]
  induction e with
  | zero => simpa using lf_tone hL
  | succ e ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact lf_tmul hL (ih (by omega)) ha

theorem lf_thasse (hL : L ≤ pad.length) {f : List ℕ} {p : (ZMod q)[X]} (hf : lf_Ex q f p)
    (l : ℕ) (hl : l ≤ pad.length) : lf_Rep q L (thasse pad q L l f) (hasseDeriv l p) := by
  unfold thasse; rw [lf_rng hL]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [lf_get_map_range _ _ _ _ hs, lf_mod_cast, hasseDeriv_coeff]
  push_cast
  rw [lf_chs _ _ hl, hf]

theorem lf_tshift (hL : L ≤ pad.length) (α u : ℕ) (hu : u ≤ pad.length) :
    lf_Rep q L (tshift pad q L α u) ((X + C (α : ZMod q)) ^ u) := by
  unfold tshift; rw [lf_rng hL]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [lf_get_map_range _ _ _ _ hs, lf_mod_cast, coeff_X_add_C_pow]
  push_cast
  rw [lf_chs _ _ (by omega), lf_pw _ _ (by omega)]; ring

theorem lf_tadd {a b : List ℕ} {p r : (ZMod q)[X]} (ha : lf_Rep q L a p) (hb : lf_Rep q L b r) :
    lf_Rep q L (tadd q a b) (p + r) := by
  unfold tadd
  refine ⟨by simp [ha.1, hb.1], fun s hs => ?_⟩
  have h1 : s < a.length := by rw [ha.1]; exact hs
  have h2 : s < b.length := by rw [hb.1]; exact hs
  have h3 : s < (a.zip b).length := by simp [h1, h2]
  rw [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem_zip]
  simp only [Option.map_some, Option.getD_some, lf_mod_cast, coeff_add]
  push_cast
  rw [← ha.2 s hs, ← hb.2 s hs, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp

theorem lf_tscale {a : List ℕ} {p : (ZMod q)[X]} (ha : lf_Rep q L a p) (c : ℕ) :
    lf_Rep q L (a.map (fun x => c * x % md q)) (C (c : ZMod q) * p) := by
  refine ⟨by simp [ha.1], fun s hs => ?_⟩
  have h1 : s < a.length := by rw [ha.1]; exact hs
  rw [List.getElem?_map, List.getElem?_eq_getElem h1]
  simp only [Option.map_some, Option.getD_some, lf_mod_cast, coeff_C_mul]
  push_cast
  rw [← ha.2 s hs, List.getElem?_eq_getElem h1]
  simp

omit [NeZero q] in
theorem lf_tzero (hL : L ≤ pad.length) : lf_Rep q L ((rng pad L).map (fun _ => 0)) 0 := by
  rw [lf_rng hL]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [lf_get_map_range _ _ _ _ hs]; simp

end

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial

theorem lf_zip_range {γ : Type*} (n : ℕ) (w : List ℕ) (hw : w.length = n) (g : ℕ × ℕ → γ) :
    ((List.range n).zip w).map g = (List.range n).map (fun l => g (l, w[l]?.getD 0)) := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    congr 2
    have : i < w.length := by simp at h1; omega
    simp [List.getElem?_eq_getElem this]

theorem lf_zip_range' {γ : Type*} (n : ℕ) (w zs : List ℕ) (hw : w.length = n) (hz : zs.length = n)
    (g : ℕ × ℕ → γ) :
    (w.zip zs).map g = (List.range n).map (fun l => g (w[l]?.getD 0, zs[l]?.getD 0)) := by
  apply List.ext_getElem
  · simp [hw, hz]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    have a1 : i < w.length := by omega
    have a2 : i < zs.length := by omega
    simp [List.getElem?_eq_getElem a1, List.getElem?_eq_getElem a2]

theorem lf_eval₂_monomial {q : ℕ} {S : Type*} [CommSemiring S] (d : ℕ) (t : List ℕ)
    (ht : t.length = d + 2) (f : ZMod q →+* S) (h0 : S) (h : ℕ → S) (c : ZMod q) :
    MvPolynomial.eval₂ f (fun v : Option (Fin (d + 1)) => Option.elim v h0 (fun l => h l))
        (MvPolynomial.monomial (expF d t) c) =
      f c * (h0 ^ (t[0]?.getD 0) * ((List.range (d + 1)).map (fun l => h l ^ (t[l + 1]?.getD 0))).prod) := by
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option,
    lf_list_prod_range]
  simp [expF]
  rw [Fin.prod_univ_eq_prod_range (fun l => h l ^ (t[l + 1]?.getD 0)) (d + 1)]

section
variable {q : ℕ} [NeZero q] {pad : List Unit} {L : ℕ}

theorem lf_mem_le {t : List ℕ} (ht : ∀ i : ℕ, t[i]?.getD 0 ≤ pad.length) {x : ℕ} (hx : x ∈ t) :
    x ≤ pad.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := ht i
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at this

theorem lf_inner (hL : L ≤ pad.length) {f : List ℕ} {F : (ZMod q)[X]} (hf : lf_Ex q f F) :
    ∀ (ps : List (ℕ × ℕ)) (init : List ℕ) (p0 : (ZMod q)[X]),
      (∀ p ∈ ps, p.1 ≤ pad.length ∧ p.2 ≤ pad.length) → lf_Rep q L init p0 →
      lf_Rep q L (ps.foldl (fun pr p => tmul pad q L pr (tpow pad q L (thasse pad q L p.1 f) p.2)) init)
        (p0 * (ps.map (fun p => hasseDeriv p.1 F ^ p.2)).prod) := by
  intro ps
  induction ps with
  | nil => intro init p0 _ h; simpa using h
  | cons p ps ih =>
    intro init p0 hps h
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih _ _ (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp'))
    have hp := hps p List.mem_cons_self
    exact lf_tmul hL h (lf_tpow hL (lf_thasse hL hf p.1 hp.1) p.2 hp.2)

omit [NeZero q] in
theorem lf_evalTrunc_dummy : True := trivial

theorem lf_evalTrunc (hL : L ≤ pad.length) {d : ℕ} (hd : d + 1 ≤ pad.length) (α : ℕ)
    {f : List ℕ} {F : (ZMod q)[X]} (hf : lf_Ex q f F) (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length) :
    lf_Rep q L (evalTrunc pad q d L α f G)
      (MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C (α : ZMod q)) (fun l => hasseDeriv (l : ℕ) F)) (termsPoly q d G)) := by
  unfold evalTrunc termsPoly
  rw [← MvPolynomial.coe_eval₂Hom, map_list_sum, List.map_map]
  suffices key : ∀ (G' : List (List ℕ × ℕ)) (acc : List ℕ) (S0 : (ZMod q)[X]),
      (∀ t ∈ G', t.1.length = d + 2 ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length) → lf_Rep q L acc S0 →
      lf_Rep q L (G'.foldl (fun acc t => tadd q acc
        ((((List.range (d + 1)).zip t.1.tail).foldl
          (fun pr p => tmul pad q L pr (tpow pad q L (thasse pad q L p.1 f) p.2))
          (tshift pad q L α (t.1.head?.getD 0))).map (fun a => t.2 * a % md q))) acc)
        (S0 + (G'.map (⇑(MvPolynomial.eval₂Hom C (fun v : Option (Fin (d + 1)) =>
          Option.elim v (X + C (α : ZMod q)) (fun l => hasseDeriv (l : ℕ) F))) ∘
          fun t => MvPolynomial.monomial (expF d t.1) (t.2 : ZMod q))).sum) by
    simpa using key G _ 0 hG (lf_tzero hL)
  intro G'
  induction G' with
  | nil => intro acc S0 _ h; simpa using h
  | cons t G' ih =>
    intro acc S0 hG' h
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    apply ih _ _ (fun t' ht' => hG' t' (List.mem_cons_of_mem _ ht'))
    apply lf_tadd h
    have ht := hG' t List.mem_cons_self
    have hmono := lf_eval₂_monomial (q := q) d t.1 ht.1 C (X + C (α : ZMod q))
      (fun n => hasseDeriv n F) (t.2 : ZMod q)
    rw [Function.comp_apply, MvPolynomial.coe_eval₂Hom, hmono]
    have hc : (C ((t.2 : ℕ) : ZMod q) : (ZMod q)[X]) = C ((t.2 : ℕ) : ZMod q) := rfl
    apply lf_tscale
    have hz := lf_zip_range (d + 1) t.1.tail (by simp [ht.1]) (fun p => hasseDeriv p.1 F ^ p.2)
    have hin := lf_inner hL hf ((List.range (d + 1)).zip t.1.tail) (tshift pad q L α (t.1.head?.getD 0))
      ((X + C (α : ZMod q)) ^ (t.1.head?.getD 0)) ?_
      (lf_tshift hL α _ ?_)
    · rw [hz] at hin
      have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by
        cases t.1 <;> simp
      have e1 : List.map (fun l => (hasseDeriv (l, t.1.tail[l]?.getD 0).1) F ^
          (l, t.1.tail[l]?.getD 0).2) (List.range (d + 1)) =
          List.map (fun l => (hasseDeriv l) F ^ t.1[l + 1]?.getD 0) (List.range (d + 1)) := by
        apply List.map_congr_left; intro l _; simp [List.getElem?_tail]
      rw [e1] at hin
      rw [← e0]
      exact hin
    · intro p hp
      have h1 := List.of_mem_zip hp
      refine ⟨?_, lf_mem_le ht.2 (List.mem_of_mem_tail h1.2)⟩
      have := List.mem_range.mp h1.1
      omega
    · rw [List.head?_eq_getElem?]; exact ht.2 0

theorem lf_evalAt {d : ℕ} (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length)
    (x : ℕ) (zs : List ℕ) (hzs : zs.length = d + 1) :
    ((evalAt pad q G x zs : ℕ) : ZMod q) =
      MvPolynomial.eval (fun v : Option (Fin (d + 1)) =>
        Option.elim v (x : ZMod q) (fun l => ((zs[(l : ℕ)]?.getD 0 : ℕ) : ZMod q))) (termsPoly q d G) := by
  unfold evalAt termsPoly
  rw [lf_sumM, MvPolynomial.eval, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t htG
  have ht := hG t htG
  rw [MvPolynomial.coe_eval₂Hom]
  simp only [Function.comp_apply]
  rw [lf_eval₂_monomial (q := q) d t.1 ht.1 (RingHom.id _) (x : ZMod q)
    (fun n => ((zs[n]?.getD 0 : ℕ) : ZMod q)) (t.2 : ZMod q)]
  rw [lf_mm, lf_mm, lf_prodM, lf_pw _ _ (by rw [List.head?_eq_getElem?]; exact ht.2 0)]
  rw [lf_zip_range' (d + 1) t.1.tail zs (by simp [ht.1]) hzs, List.map_map]
  have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
  rw [e0]
  simp only [RingHom.id_apply]
  congr 2
  congr 1
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp]
  rw [lf_pw]
  · simp [List.getElem?_tail]
  · have := ht.2 (l + 1)
    simpa [List.getElem?_tail] using this

end

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial

theorem lf_iter_pderiv_monomial {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) (s : σ →₀ ℕ) (a : R) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single i k) (a * ((s i).descFactorial k : R)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial, tsub_tsub,
      ← Finsupp.single_add, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ]
    push_cast
    ring

theorem lf_iter_add {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) (x y : MvPolynomial σ R) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] (x + y) =
      (⇑(MvPolynomial.pderiv (R := R) i))^[k] x + (⇑(MvPolynomial.pderiv (R := R) i))^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

theorem lf_iter_zero {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) :
    (⇑(MvPolynomial.pderiv (R := R) i))^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

section
variable {q d : ℕ}

theorem lf_fold_add (e : List ℕ) : ∀ (l : List (Fin (d + 1))) (x y : MvPolynomial (Option (Fin (d + 1))) (ZMod q)),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G) (x + y) =
      l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G) x +
      l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G) y := by
  intro l
  induction l with
  | nil => intro x y; rfl
  | cons j l ih => intro x y; rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, lf_iter_add, ih]

theorem lf_fold_zero (e : List ℕ) : ∀ (l : List (Fin (d + 1))),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G) 0 = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, lf_iter_zero, ih]

theorem lf_pderivs_sum (e : List ℕ) (xs : List (MvPolynomial (Option (Fin (d + 1))) (ZMod q))) :
    pderivs q d e xs.sum = (xs.map (pderivs q d e)).sum := by
  induction xs with
  | nil => simp [pderivs, lf_fold_zero]
  | cons x xs ih => rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; unfold pderivs; rw [lf_fold_add]

theorem lf_fold_monomial (e : List ℕ) : ∀ (l : List (Fin (d + 1))), l.Nodup →
    ∀ (s : Option (Fin (d + 1)) →₀ ℕ) (a : ZMod q),
    l.foldl (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G)
        (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - (l.map (fun j => Finsupp.single (some j) (e[j.val]?.getD 0))).sum)
        (a * (l.map (fun j => ((s (some j)).descFactorial (e[j.val]?.getD 0) : ZMod q))).prod) := by
  intro l
  induction l with
  | nil => intro _ s a; simp
  | cons j l ih =>
    intro hnd s a
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, lf_iter_pderiv_monomial, ih hnd.2, List.map_cons, List.sum_cons, tsub_tsub,
      List.map_cons, List.prod_cons, mul_assoc]
    congr 3
    congr 1
    apply List.map_congr_left
    intro j' hj'
    have hne : (some j' : Option (Fin (d + 1))) ≠ some j := by
      intro h; apply hnd.1; rw [Option.some.inj h] at hj'; exact hj'
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, tsub_zero]

theorem lf_finsupp_list_sum_apply {α : Type*} (l : List α) (g : α → Option (Fin (d + 1)) →₀ ℕ)
    (v : Option (Fin (d + 1))) : (l.map g).sum v = (l.map (fun x => g x v)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

end

theorem lf_expF_some {d : ℕ} (u : List ℕ) (j : Fin (d + 1)) : expF d u (some j) = u[j.val + 1]?.getD 0 := by
  simp [expF]

theorem lf_expF_none {d : ℕ} (u : List ℕ) : expF d u none = u[0]?.getD 0 := by
  simp [expF]

theorem lf_derivE_term {q d : ℕ} [NeZero q] (pad : List Unit) (e : List ℕ) (he : e.length = d + 1)
    (t : List ℕ × ℕ) (ht : t.1.length = d + 2) (hpad : ∀ l ∈ e, l ≤ pad.length) :
    MvPolynomial.monomial (expF d (t.1.head?.getD 0 :: (t.1.tail.zip e).map (fun p => p.1 - p.2)))
        ((mm q t.2 (prodM q ((t.1.tail.zip e).map (fun p => dfac pad p.1 p.2 % md q))) : ℕ) : ZMod q) =
      pderivs q d e (MvPolynomial.monomial (expF d t.1) (t.2 : ZMod q)) := by
  have htl : t.1.tail.length = d + 1 := by simp [ht]
  have hexp : expF d (t.1.head?.getD 0 :: (t.1.tail.zip e).map (fun p => p.1 - p.2)) =
      expF d t.1 - ((List.finRange (d + 1)).map (fun j => Finsupp.single (some j) (e[j.val]?.getD 0))).sum := by
    ext v
    rw [Finsupp.tsub_apply, lf_finsupp_list_sum_apply]
    cases v with
    | none =>
      have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
      simp [expF, e0]
    | some j =>
      rw [← Fin.sum_univ_def]
      simp only [Finsupp.single_apply, Option.some.injEq]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, if_true]
      have hj1 : j.val < (t.1.tail.zip e).length := by simp [htl, he]; omega
      rw [lf_expF_some, lf_expF_some, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem_zip]
      simp only [Option.map_some, Option.getD_some]
      have a2 : j.val < e.length := by omega
      rw [List.getElem?_eq_getElem a2, List.getElem_tail]
      have a3 : j.val + 1 < t.1.length := by omega
      rw [List.getElem?_eq_getElem a3]
      simp
  have hb : ∀ l : ℕ, e[l]?.getD 0 ≤ pad.length := by
    intro l
    by_cases hl : l < e.length
    · rw [List.getElem?_eq_getElem hl]; exact hpad _ (List.getElem_mem hl)
    · rw [List.getElem?_eq_none (by omega)]; simp
  have hcoef : ((mm q t.2 (prodM q ((t.1.tail.zip e).map (fun p => dfac pad p.1 p.2 % md q))) : ℕ) : ZMod q) =
      (t.2 : ZMod q) * ((List.finRange (d + 1)).map
        (fun j => (((expF d t.1) (some j)).descFactorial (e[j.val]?.getD 0) : ZMod q))).prod := by
    rw [lf_mm, lf_prodM, List.map_map]
    congr 1
    rw [lf_zip_range' (d + 1) t.1.tail e htl he, ← Fin.prod_univ_def]
    rw [show (∏ j : Fin (d + 1), (((expF d t.1) (some j)).descFactorial (e[(j : ℕ)]?.getD 0) : ZMod q)) =
        ∏ j : Fin (d + 1), (((t.1[(j : ℕ) + 1]?.getD 0).descFactorial (e[(j : ℕ)]?.getD 0) : ZMod q)) from
      Finset.prod_congr rfl (fun j _ => by simp [expF])]
    rw [Fin.prod_univ_eq_prod_range (fun l => (((t.1[l + 1]?.getD 0).descFactorial (e[l]?.getD 0) : ZMod q)))
      (d + 1), lf_list_prod_range]
    apply Finset.prod_congr rfl
    intro l _
    simp only [Function.comp]
    rw [lf_mod_cast, lf_dfac _ _ (hb l)]
    simp [List.getElem?_tail]
  unfold pderivs
  rw [lf_fold_monomial e _ (List.nodup_finRange _), hexp, hcoef]

theorem lf_derivE_spec {q d : ℕ} [Fact q.Prime] (pad : List Unit) (e : List ℕ) (he : e.length = d + 1)
    (G : List (List ℕ × ℕ)) (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < q)
    (hpad : ∀ l ∈ e, l ≤ pad.length) :
    termsPoly q d (derivE pad q e G) = pderivs q d e (termsPoly q d G) ∧
    ∀ t ∈ derivE pad q e G, t.1.length = d + 2 ∧ t.2 < q ∧
      ∃ s ∈ G, ∀ i : ℕ, t.1[i]?.getD 0 ≤ s.1[i]?.getD 0 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  constructor
  · unfold termsPoly derivE
    rw [List.map_map, lf_pderivs_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact lf_derivE_term pad e he t (hG t ht).1 hpad
  · intro t' ht'
    unfold derivE at ht'
    rw [List.mem_map] at ht'
    obtain ⟨t, htG, rfl⟩ := ht'
    have ht := (hG t htG).1
    refine ⟨by simp [ht, he], ?_, t, htG, ?_⟩
    · simp only [mm]; exact lf_mod_lt _
    · intro i
      cases i with
      | zero =>
        have e0 : t.1.head?.getD 0 = t.1[0]?.getD 0 := by cases t.1 <;> simp
        simp [e0]
      | succ k =>
        simp only [List.getElem?_cons_succ, List.getElem?_map]
        cases h : (t.1.tail.zip e)[k]? with
        | none => simp
        | some p =>
          have h2 := List.getElem?_zip_eq_some.mp h
          have h3 : t.1[k + 1]? = some p.1 := by rw [← h2.1, List.getElem?_tail]
          simp [h3]

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial

theorem lf_first_order {R S σ : Type*} [CommSemiring R] [CommRing S] [DecidableEq σ]
    (g : R →+* S) (φ : σ → S) (j : σ) (δ : S) (hδ : δ * δ = 0) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ g (Function.update φ j (φ j + δ)) p =
      MvPolynomial.eval₂ g φ p + δ * MvPolynomial.eval₂ g φ (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.pderiv_C]
  | add p r hp hr =>
    rw [MvPolynomial.eval₂_add, hp, hr, map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]; ring
  | mul_X p n hp =>
    rw [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul]
    by_cases h : n = j
    · subst h
      simp only [Function.update_self, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      linear_combination (MvPolynomial.eval₂ g φ (MvPolynomial.pderiv n p)) * hδ
    · simp only [Function.update_of_ne h, MvPolynomial.pderiv_X_of_ne h, mul_zero, add_zero,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      ring

theorem lf_taylor_hasse {R : Type*} [CommRing R] (a : R) (l : ℕ) (P : R[X]) :
    taylor a (hasseDeriv l P) = hasseDeriv l (taylor a P) := by
  ext n
  rw [taylor_coeff, hasseDeriv_coeff, taylor_coeff]
  have h := congrArg (fun L => L P) (hasseDeriv_comp (R := R) n l)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, nsmul_eq_mul, eval_mul, eval_natCast, add_comm n l, Nat.choose_symm_add]

theorem lf_taylor_spec {q d : ℕ} (Gp : RSListDecoding.DifferentialPolynomial q d) (P : (ZMod q)[X])
    (a : ZMod q) :
    taylor a (RSListDecoding.differentialSpecialization Gp P) =
      MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a) (fun l => hasseDeriv (l : ℕ) (taylor a P))) Gp := by
  unfold RSListDecoding.differentialSpecialization
  change (taylorAlgHom a).toRingHom (MvPolynomial.eval₂Hom _ _ Gp) = _
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  congr 1
  · ext c; simp
  · funext v
    cases v with
    | none => simp
    | some l => simp [lf_taylor_hasse]

theorem lf_mk_eq_zero {q N : ℕ} (p : (ZMod q)[X]) (h : ∀ n < N, p.coeff n = 0) :
    Ideal.Quotient.mk (Ideal.span {(X : (ZMod q)[X]) ^ N}) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr h))

theorem lf_coeff_of_mk_eq_zero {q N : ℕ} (p : (ZMod q)[X])
    (h : Ideal.Quotient.mk (Ideal.span {(X : (ZMod q)[X]) ^ N}) p = 0) : ∀ n < N, p.coeff n = 0 :=
  X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))

theorem lf_coeff_step {q d : ℕ} (Gp : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    (j : Fin (d + 1)) (a' : ZMod q) (F F' : (ZMod q)[X]) (i : ℕ) (hji : (j : ℕ) < i)
    (hF' : ∀ s, F'.coeff s = if s < i then F.coeff s else 0)
    (hvars : ∀ l : Fin (d + 1), j < l → some l ∉ Gp.vars)
    (hzero : MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F)) Gp = 0) :
    (MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
        Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F')) Gp).coeff (i - j) +
      ((i.choose j : ZMod q) * F.coeff i) *
        MvPolynomial.eval (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l))
          (MvPolynomial.pderiv (some j) Gp) = 0 := by
  classical
  set N := i - (j : ℕ) + 1 with hN
  set mk := Ideal.Quotient.mk (Ideal.span {(X : (ZMod q)[X]) ^ N}) with hmk
  set c := (i.choose j : ZMod q) * F.coeff i with hc
  set φF : Option (Fin (d + 1)) → (ZMod q)[X] :=
    fun v => Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F) with hφF
  set φF' : Option (Fin (d + 1)) → (ZMod q)[X] :=
    fun v => Option.elim v (X + C a') (fun l => hasseDeriv (l : ℕ) F') with hφF'
  set φ2 : Option (Fin (d + 1)) → (ZMod q)[X] :=
    fun v => Option.elim v (X + C a') (fun l => if l ≤ j then hasseDeriv (l : ℕ) F' else C (F.coeff l))
    with hφ2
  set δ := mk (C c * X ^ (i - (j : ℕ))) with hδdef
  have hδ : δ * δ = 0 := by
    rw [hδdef, ← map_mul]
    apply lf_mk_eq_zero
    intro n hn
    have : C c * X ^ (i - (j : ℕ)) * (C c * X ^ (i - (j : ℕ))) =
        C (c * c) * X ^ (i - (j : ℕ) + (i - (j : ℕ))) := by
      rw [show C (c * c) = C c * C c from C_mul, pow_add]; ring
    rw [this, coeff_C_mul_X_pow]
    rw [if_neg (by omega)]
  have hA : ∀ v ∈ Gp.vars, mk (φF v) = Function.update (fun v => mk (φ2 v)) (some j)
      (mk (φ2 (some j)) + δ) v := by
    intro v hv
    cases v with
    | none =>
      rw [Function.update_of_ne (by simp)]
      rfl
    | some l =>
      rcases lt_trichotomy l j with hl | hl | hl
      · rw [Function.update_of_ne (by simp [hl.ne])]
        simp only [hφF, hφ2, Option.elim, if_pos hl.le]
        rw [hmk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro n hn
        rw [coeff_sub, hasseDeriv_coeff, hasseDeriv_coeff, hF', if_pos]
        · ring
        · have : (l : ℕ) < j := hl
          omega
      · subst hl
        rw [Function.update_self, hδdef, ← map_add]
        simp only [hφF, hφ2, Option.elim, if_pos le_rfl]
        rw [hmk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
        intro n hn
        rw [coeff_sub, coeff_add, hasseDeriv_coeff, hasseDeriv_coeff, hF', coeff_C_mul_X_pow]
        by_cases hn2 : n + (l : ℕ) < i
        · rw [if_pos hn2, if_neg (by omega)]; ring
        · have hni : n = i - l := by omega
          rw [if_neg hn2, if_pos hni, hc, hni, Nat.sub_add_cancel hji.le]
          ring
      · exact absurd hv (hvars l hl)
  have h1 : mk (MvPolynomial.eval₂ C φF Gp) = 0 := by
    rw [show MvPolynomial.eval₂ C φF Gp = 0 from hzero, map_zero]
  have hmap : ∀ (φ : Option (Fin (d + 1)) → (ZMod q)[X]) (p : MvPolynomial (Option (Fin (d + 1))) (ZMod q)),
      mk (MvPolynomial.eval₂ C φ p) = MvPolynomial.eval₂ (mk.comp C) (fun v => mk (φ v)) p := by
    intro φ p
    rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rw [hmap] at h1
  have h3 : MvPolynomial.eval₂ (mk.comp C) (fun v => mk (φF v)) Gp =
      MvPolynomial.eval₂ (mk.comp C) (Function.update (fun v => mk (φ2 v)) (some j)
        (mk (φ2 (some j)) + δ)) Gp := by
    rw [← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => hA v hv) rfl
  rw [h3, lf_first_order (mk.comp C) (fun v => mk (φ2 v)) (some j) δ hδ Gp, ← hmap, ← hmap,
    hδdef, ← map_mul, ← map_add] at h1
  have h4 := lf_coeff_of_mk_eq_zero _ h1 (i - (j : ℕ)) (by omega)
  have hA2 : MvPolynomial.eval₂ C φ2 Gp = MvPolynomial.eval₂ C φF' Gp := by
    rw [← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    cases v with
    | none => rfl
    | some l =>
      by_cases hl : l ≤ j
      · simp only [hφ2, hφF', Option.elim, if_pos hl]
      · exact absurd hv (hvars l (lt_of_not_ge hl))
  have hB : (MvPolynomial.eval₂ C φ2 (MvPolynomial.pderiv (some j) Gp)).coeff 0 =
      MvPolynomial.eval (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l))
        (MvPolynomial.pderiv (some j) Gp) := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, ← MvPolynomial.coe_eval₂Hom,
      MvPolynomial.map_eval₂Hom, MvPolynomial.eval]
    have e1 : (evalRingHom (0 : ZMod q)).comp C = RingHom.id (ZMod q) := by ext x; simp
    have e2 : (fun v => (evalRingHom (0 : ZMod q)) (φ2 v)) =
        (fun v : Option (Fin (d + 1)) => Option.elim v a' (fun l => F.coeff l)) := by
      funext v
      cases v with
      | none => simp [hφ2]
      | some l =>
        by_cases hl : l ≤ j
        · simp only [hφ2, Option.elim, if_pos hl, coe_evalRingHom]
          rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, hF', if_pos]
          · simp
          · have : (l : ℕ) ≤ j := hl
            omega
        · simp [hφ2, hl]
    rw [e1, e2]
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hB, hA2] at h4
  exact h4

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecoding

theorem lf_filter_gt (j K : ℕ) :
    (List.range K).filter (fun i => decide (j < i)) = List.range' (j + 1) (K - (j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : j < K
    · rw [show K + 1 - (j + 1) = K - (j + 1) + 1 by omega, List.range'_concat]
      simp [h]
    · rw [show K + 1 - (j + 1) = K - (j + 1) by omega]; simp [h]

theorem lf_polyOf_coeff {q : ℕ} (cv : List ℕ) (n : ℕ) :
    (polyOf q cv).coeff n = ((cv[n]?.getD 0 : ℕ) : ZMod q) := by
  unfold polyOf
  rw [finset_sum_coeff]
  by_cases h : n < cv.length
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [coeff_monomial, List.getElem?_eq_getElem h]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h'; apply hb; ext; exact h'
    · simp
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_monomial, if_neg]
    intro h'; have := b.isLt; omega

theorem lf_taylor_inv {q : ℕ} (P : (ZMod q)[X]) (a : ZMod q) (K : ℕ) (hP : P.natDegree < K) (s : ℕ) :
    ∑ i ∈ Finset.range K, (taylor a P).coeff i * (i.choose s : ZMod q) * (-a) ^ (i - s) = P.coeff s := by
  set F := taylor a P with hF
  have hFd : F.natDegree < K := by rw [hF, natDegree_taylor]; exact hP
  have hPF : P = taylor (-a) F := by rw [hF, taylor_taylor, neg_add_cancel, taylor_zero]
  set h : ℕ → ZMod q := fun i => F.coeff i * (i.choose s : ZMod q) * (-a) ^ (i - s) with hh
  have e1 : ∑ i ∈ Finset.range (s + K), h i = ∑ i ∈ Finset.range K, h i := by
    rw [add_comm, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range s, h (K + x) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      simp only [hh]; rw [coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    rw [this, add_zero]
  have e2 : ∑ i ∈ Finset.range (s + K), h i = ∑ m ∈ Finset.range K, h (s + m) := by
    rw [Finset.sum_range_add]
    have : ∑ x ∈ Finset.range s, h x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_range] at hx
      simp only [hh]; rw [Nat.choose_eq_zero_of_lt hx]; simp
    rw [this, zero_add]
  show ∑ i ∈ Finset.range K, h i = P.coeff s
  rw [← e1, e2, hPF, taylor_coeff,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_hasseDeriv_le F s) (lt_of_le_of_lt (Nat.sub_le _ _) hFd))]
  apply Finset.sum_congr rfl
  intro m _
  simp only [hh, hasseDeriv_coeff]
  rw [add_comm m s, Nat.add_sub_cancel_left]
  ring

theorem lf_choose_ne_zero {q : ℕ} [hq : Fact q.Prime] (i j : ℕ) (hji : j ≤ i) (hi : i < q) :
    (i.choose j : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 : q ∣ i.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hji]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  rw [hq.out.dvd_factorial] at h1
  omega

theorem lf_pderivs_unitV_fold {q d : ℕ} (j : Fin (d + 1)) :
    ∀ (l : List (Fin (d + 1))), l.Nodup → ∀ Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q),
      l.foldl (fun G k => (⇑(MvPolynomial.pderiv (R := ZMod q) (some k)))^[(unitV d j)[k.val]?.getD 0] G) Q =
        if j ∈ l then MvPolynomial.pderiv (some j) Q else Q := by
  have hu : ∀ k : Fin (d + 1), (unitV d j)[k.val]?.getD 0 = if k = j then 1 else 0 := by
    intro k
    unfold unitV
    rw [lf_get_map_range _ _ _ _ k.isLt]
    simp [Fin.ext_iff]
  intro l
  induction l with
  | nil => intro _ Q; simp
  | cons k l ih =>
    intro hnd Q
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2, hu]
    by_cases hk : k = j
    · subst hk
      simp [hnd.1]
    · have : j ∈ k :: l ↔ j ∈ l := by simp [Ne.symm hk]
      simp [hk, this]

theorem lf_pderivs_unitV {q d : ℕ} (j : Fin (d + 1)) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    pderivs q d (unitV d j) Q = MvPolynomial.pderiv (some j) Q := by
  unfold pderivs
  rw [lf_pderivs_unitV_fold j _ (List.nodup_finRange _)]
  simp

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecoding

theorem lf_take_range (n m : ℕ) (h : m ≤ n) : (List.range n).take m = List.range m := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

theorem lf_final {q : ℕ} [NeZero q] (pad : List Unit) (K : ℕ) (hKpad : K ≤ pad.length) (a : ℕ)
    (P : (ZMod q)[X]) (hP : P.natDegree < K) (fL : List ℕ)
    (hfL : ∀ i < K, fL[i]?.getD 0 = ((taylor (a : ZMod q) P).coeff i).val) :
    (∀ x ∈ (rng pad K).map (fun s => sumM q ((rng pad K).map (fun i =>
        mm q (mm q (fL[i]?.getD 0) (chs pad q i s)) (pw pad q (nm q a) (i - s))))), x < q) ∧
    polyOf q ((rng pad K).map (fun s => sumM q ((rng pad K).map (fun i =>
        mm q (mm q (fL[i]?.getD 0) (chs pad q i s)) (pw pad q (nm q a) (i - s)))))) = P := by
  rw [lf_rng hKpad]
  constructor
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact lf_sumM_lt _
  · ext n
    rw [lf_polyOf_coeff]
    by_cases hn : n < K
    · rw [lf_get_map_range _ _ _ _ hn, lf_sumM, List.map_map, lf_list_sum_range,
        ← lf_taylor_inv P (a : ZMod q) K hP n]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [Function.comp]
      rw [lf_mm, lf_mm, lf_chs _ _ (by omega), lf_pw _ _ (by omega), lf_nm, hfL i hi,
        ZMod.natCast_zmod_val]
    · rw [List.getElem?_eq_none (by simp; omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

theorem derivE_spec {q d : ℕ} [Fact q.Prime] (pad : List Unit) (e : List ℕ) (he : e.length = d + 1)
    (G : List (List ℕ × ℕ)) (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < q)
    (hpad : ∀ l ∈ e, l ≤ pad.length) :
    termsPoly q d (derivE pad q e G) = pderivs q d e (termsPoly q d G) ∧
    ∀ t ∈ derivE pad q e G, t.1.length = d + 2 ∧ t.2 < q ∧
      ∃ s ∈ G, ∀ i : ℕ, t.1[i]?.getD 0 ≤ s.1[i]?.getD 0 :=
  lf_derivE_spec pad e he G hG hpad

theorem lift_correct {q d K : ℕ} [Fact q.Prime] (pad : List Unit) (hK : 1 ≤ K) (hKq : K ≤ q)
    (hpad : q ≤ pad.length) (hdpad : d + 1 ≤ pad.length)
    (G : List (List ℕ × ℕ))
    (hG : ∀ t ∈ G, t.1.length = d + 2 ∧ t.2 < q ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length)
    (j : Fin (d + 1)) (a : ℕ) (ha : a < q)
    (P : (ZMod q)[X]) (hP : P.natDegree < K)
    (hvars : ∀ l : Fin (d + 1), j < l → some l ∉ (termsPoly q d G).vars)
    (hb : MvPolynomial.eval (jetPoint P (a : ZMod q))
      (MvPolynomial.pderiv (some j) (termsPoly q d G)) ≠ 0)
    (hsol : differentialSpecialization (termsPoly q d G) P = 0) :
    (∀ x ∈ liftC pad q d K G j a (jetList d P (a : ZMod q)), x < q) ∧
    polyOf q (liftC pad q d K G j a (jetList d P (a : ZMod q))) = P := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  set Gp := termsPoly q d G with hGp
  set F := taylor (a : ZMod q) P with hF
  set fv : ℕ → ℕ := fun s => (F.coeff s).val with hfv
  have hKpad : K ≤ pad.length := hKq.trans hpad
  have hβ : jetList d P (a : ZMod q) = (List.range (d + 1)).map fv := by
    unfold jetList; apply List.map_congr_left; intro l _; simp only [hfv, hF, taylor_coeff]
  have hGbound : ∀ t ∈ G, t.1.length = d + 2 ∧ ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length :=
    fun t ht => ⟨(hG t ht).1, (hG t ht).2.2⟩
  have hU := lf_derivE_spec (q := q) (d := d) pad (unitV d j) (by simp [unitV]) G
    (fun t ht => ⟨(hG t ht).1, (hG t ht).2.1⟩) (by
      intro l hl
      unfold unitV at hl
      rw [List.mem_map] at hl
      obtain ⟨x, _, rfl⟩ := hl
      split_ifs <;> omega)
  have hUbound : ∀ t ∈ derivE pad q (unitV d j) G, t.1.length = d + 2 ∧
      ∀ i : ℕ, t.1[i]?.getD 0 ≤ pad.length := by
    intro t ht
    obtain ⟨h1, _, s, hs, hle⟩ := hU.2 t ht
    exact ⟨h1, fun i => (hle i).trans ((hG s hs).2.2 i)⟩
  set pt : Option (Fin (d + 1)) → ZMod q := fun v => Option.elim v (a : ZMod q) (fun l => F.coeff l)
    with hpt
  have hbcast : ((evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)) : ℕ) : ZMod q)
      = MvPolynomial.eval pt (MvPolynomial.pderiv (some j) Gp) := by
    rw [lf_evalAt _ hUbound _ _ (by simp [jetList]), hU.1, lf_pderivs_unitV]
    have hfun : (fun v : Option (Fin (d + 1)) => Option.elim v (a : ZMod q)
        (fun l => (((jetList d P (a : ZMod q))[(l : ℕ)]?.getD 0 : ℕ) : ZMod q))) = pt := by
      funext v
      cases v with
      | none => rfl
      | some l =>
        simp only [Option.elim, hpt]
        rw [hβ, lf_get_map_range _ _ _ _ l.isLt, hfv, ZMod.natCast_zmod_val]
    rw [hfun]
  have hb' : MvPolynomial.eval pt (MvPolynomial.pderiv (some j) Gp) ≠ 0 := by
    have : jetPoint P (a : ZMod q) = pt := by
      funext v
      cases v with
      | none => rfl
      | some l => simp [jetPoint, hpt, hF, taylor_coeff]
    rw [← this]; exact hb
  have hzero : MvPolynomial.eval₂ C (fun v : Option (Fin (d + 1)) =>
      Option.elim v (X + C (a : ZMod q)) (fun l => hasseDeriv (l : ℕ) F)) Gp = 0 := by
    rw [hF, ← lf_taylor_spec, hsol, map_zero]

  have hstep : ∀ i : ℕ, (j : ℕ) < i → i < K →
      ((List.range i).map fv) ++ [mm q (nm q ((evalTrunc pad q d (i - j + 1) a ((List.range i).map fv) G)[i - j]?.getD 0))
        (inv pad q (mm q (evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)))
          (chs pad q i j)))] = (List.range (i + 1)).map fv := by
    intro i hji hiK
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 2
    set F' : (ZMod q)[X] := ∑ s ∈ Finset.range i, monomial s (F.coeff s) with hF'
    have hF'c : ∀ s, F'.coeff s = if s < i then F.coeff s else 0 := by
      intro s
      rw [hF', finset_sum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq' (Finset.range i) s (fun x => F.coeff x)]
      simp
    have hEx : lf_Ex q ((List.range i).map fv) F' := by
      intro s
      rw [hF'c]
      by_cases hs : s < i
      · rw [if_pos hs, lf_get_map_range _ _ _ _ hs, hfv, ZMod.natCast_zmod_val]
      · rw [if_neg hs, List.getElem?_eq_none (by simp; omega)]; simp
    have hrep := lf_evalTrunc (L := i - j + 1) (by omega) hdpad a hEx G hGbound
    have hc := hrep.2 (i - j) (by omega)
    have hstepc := lf_coeff_step Gp j (a : ZMod q) F F' i hji hF'c hvars hzero
    have hC := lf_choose_ne_zero (q := q) i j hji.le (by omega)
    have hjpad : (j : ℕ) ≤ pad.length := by have := j.isLt; omega
    have hden : ((mm q (evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)))
        (chs pad q i j) : ℕ) : ZMod q) ≠ 0 := by
      rw [lf_mm, hbcast, lf_chs _ _ hjpad]; exact mul_ne_zero hb' hC
    have hinv := lf_inv hpad _ hden
    rw [lf_mm, hbcast, lf_chs _ _ hjpad] at hinv
    set cc := (evalTrunc pad q d (i - j + 1) a ((List.range i).map fv) G)[i - j]?.getD 0 with hcc
    set iv := inv pad q (mm q (evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)))
      (chs pad q i j)) with hiv
    have hx : ((mm q (nm q cc) iv : ℕ) : ZMod q) = F.coeff i := by
      rw [lf_mm, lf_nm, hc]
      linear_combination (-(iv : ZMod q)) * hstepc + F.coeff i * hinv
    have hxlt : mm q (nm q cc) iv < q := lf_mod_lt _
    show mm q (nm q cc) iv = (F.coeff i).val
    rw [← hx, ZMod.val_cast_of_lt hxlt]

  have hloop : ∀ m : ℕ, (∀ i, (j : ℕ) + 1 ≤ i → i < (j : ℕ) + 1 + m → i < K) →
      (List.range' ((j : ℕ) + 1) m).foldl (fun f i => f ++ [mm q (nm q ((evalTrunc pad q d (i - j + 1) a f G)[i - j]?.getD 0))
        (inv pad q (mm q (evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)))
          (chs pad q i j)))]) ((List.range ((j : ℕ) + 1)).map fv) = (List.range ((j : ℕ) + 1 + m)).map fv := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range'_concat, List.foldl_append, ih (fun i h1 h2 => hm i h1 (by omega)),
        List.foldl_cons, List.foldl_nil, one_mul]
      rw [hstep _ (by omega) (hm _ (by omega) (by omega))]
      congr 2
  have key : ∀ i < K, ((((rng pad K).filter (fun i => decide ((j : ℕ) < i))).foldl
      (fun f i => f ++ [mm q (nm q ((evalTrunc pad q d (i - j + 1) a f G)[i - j]?.getD 0))
        (inv pad q (mm q (evalAt pad q (derivE pad q (unitV d j) G) a (jetList d P (a : ZMod q)))
          (chs pad q i j)))]) ((jetList d P (a : ZMod q)).take ((j : ℕ) + 1)))[i]?.getD 0 = fv i) := by
    intro i hi
    have hjd : (j : ℕ) + 1 ≤ d + 1 := by have := j.isLt; omega
    rw [lf_rng hKpad, lf_filter_gt,
      show (jetList d P (a : ZMod q)).take ((j : ℕ) + 1) = (List.range ((j : ℕ) + 1)).map fv by
        rw [hβ, ← List.map_take, lf_take_range _ _ hjd],
      hloop _ (fun i h1 h2 => by omega)]
    exact lf_get_map_range _ _ _ _ (by omega)
  dsimp only [liftC]
  exact lf_final pad K hKpad a P hP _ key

end RSLDAlg
end


