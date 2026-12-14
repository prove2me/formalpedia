-- Prove2me | solution 1 for TCS7167BinaryISIS.planted_gap
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:42:58.66245+00:00
-- url     : https://prove2.me/submissions/9de98856-81a6-499e-8f41-9a7d270e75c1

import Mathlib
import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS

/-! ===== Solutions.ISIS_lhl ===== -/

/-! A leftover-hash-type bound by the collision-probability method. -/

set_option linter.unusedSectionVars false

namespace LHL
open scoped BigOperators

variable {X M G : Type} [Fintype X] [Fintype M] [Fintype G] [DecidableEq G]
  (s : M → X → G)

/-- Number of inputs hashing to `t` under key `A`, as a real number. -/
noncomputable def c (A : M) (t : G) : ℝ := ∑ x, if s A x = t then 1 else 0

theorem sum_hash (A : M) (f : G → ℝ) : ∑ x, f (s A x) = ∑ t, f t * c s A t := by
  simp only [c, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_c (A : M) : ∑ t, c s A t = Fintype.card X := by
  have := sum_hash s A (fun _ => 1)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  exact this.symm

theorem sum_c_sq (A : M) :
    ∑ t, c s A t ^ 2 = ∑ x, ∑ x', if s A x = s A x' then (1:ℝ) else 0 := by
  have h (t : G) : c s A t ^ 2 = ∑ x, ∑ x', (if s A x = t then (1:ℝ) else 0) *
      (if s A x' = t then 1 else 0) := by
    rw [sq, c, Finset.sum_mul_sum]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases he : s A x = s A x'
  · simp [he]
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : s A x = t
    · have : ¬ s A x' = t := fun h2 => he (h1.trans h2.symm)
      simp [this]
    · simp [h1]

/-- If distinct inputs collide on at most a `1/|G|` fraction of keys, then for
every test with values in `[0,1]` hashing a uniform input is at most
`√(|G|/|X|)` better than a uniform target. -/
theorem gap [Nonempty X] [Nonempty M] [Nonempty G] (h : M → G → ℝ)
    (h0 : ∀ A t, 0 ≤ h A t) (h1 : ∀ A t, h A t ≤ 1)
    (coll : ∀ x x' : X, x ≠ x' →
      (∑ A, if s A x = s A x' then (1:ℝ) else 0) * Fintype.card G ≤ Fintype.card M) :
    (∑ A, (∑ x, h A (s A x)) / Fintype.card X) / Fintype.card M ≤
      (∑ A, (∑ t, h A t) / Fintype.card G) / Fintype.card M +
        Real.sqrt (Fintype.card G / Fintype.card X) := by
  classical
  set nX : ℝ := (Fintype.card X : ℝ) with hnX
  set nM : ℝ := (Fintype.card M : ℝ) with hnM
  set nG : ℝ := (Fintype.card G : ℝ) with hnG
  have pX : 0 < nX := by simp [nX, Fintype.card_pos]
  have pM : 0 < nM := by simp [nM, Fintype.card_pos]
  have pG : 0 < nG := by simp [nG, Fintype.card_pos]
  let D : M → G → ℝ := fun A t => c s A t / nX - 1 / nG
  -- pointwise gap
  have key (A : M) : (∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG ≤ ∑ t, |D A t| := by
    have e : (∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG = ∑ t, h A t * D A t := by
      rw [sum_hash s A (h A), Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [D]; ring
    rw [e]
    refine Finset.sum_le_sum fun t _ => ?_
    calc h A t * D A t ≤ |h A t * D A t| := le_abs_self _
      _ = h A t * |D A t| := by rw [abs_mul, abs_of_nonneg (h0 A t)]
      _ ≤ 1 * |D A t| := mul_le_mul_of_nonneg_right (h1 A t) (abs_nonneg _)
      _ = |D A t| := one_mul _
  -- second moment
  have sq_sum (A : M) : ∑ t, D A t ^ 2 = (∑ t, c s A t ^ 2) / nX^2 - 1 / nG := by
    have expand : ∀ t, D A t ^ 2 = c s A t ^ 2 / nX^2 - 2 * (c s A t / (nX * nG)) + 1 / nG^2 := by
      intro t; simp only [D]; field_simp; ring
    rw [Finset.sum_congr rfl fun t _ => expand t, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, sum_c,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hnX, ← hnG]
    field_simp
    ring
  have collisions : ∑ A, ∑ t, c s A t ^ 2 ≤ nX * nM + nX^2 * nM / nG := by
    simp only [sum_c_sq]
    rw [Finset.sum_comm]
    calc ∑ x, ∑ A, ∑ x', (if s A x = s A x' then (1:ℝ) else 0)
        = ∑ x, ∑ x', ∑ A, (if s A x = s A x' then (1:ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x, (nM + ∑ x' ∈ Finset.univ.erase x, nM / nG) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          apply add_le_add
          · simp [nM]
          · refine Finset.sum_le_sum fun x' hx' => ?_
            rw [le_div_iff₀ pG]
            exact coll x x' (Finset.ne_of_mem_erase hx').symm
      _ ≤ ∑ _x : X, (nM + nX * (nM / nG)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), nsmul_eq_mul]
          have : (((Finset.univ : Finset X).card - 1 : ℕ) : ℝ) ≤ nX := by
            rw [hnX, Finset.card_univ]; exact_mod_cast Nat.sub_le _ _
          have hq : 0 ≤ nM / nG := by positivity
          nlinarith
      _ = nX * nM + nX^2 * nM / nG := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have second : ∑ A, ∑ t, D A t ^ 2 ≤ nM / nX := by
    simp only [sq_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    rw [← hnM]
    calc _ ≤ nX * nM + nX^2 * nM / nG := collisions
      _ = (nM / nX + nM * 1 / nG) * nX^2 := by field_simp
  -- Cauchy–Schwarz over keys and targets
  have cs : (∑ A, ∑ t, |D A t|)^2 ≤ (nM * nG) * (nM / nX) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (M × G)))
      (f := fun p => |D p.1 p.2|)
    simp only [Finset.card_univ, Fintype.card_prod, sq_abs] at h
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at h
    calc _ ≤ ((Fintype.card M * Fintype.card G : ℕ) : ℝ) * ∑ A, ∑ t, D A t ^ 2 := h
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left second (by positivity)
  have bound : (∑ A, ∑ t, |D A t|) / nM ≤ Real.sqrt (nG / nX) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ (nM * nG) * (nM / nX) := cs
      _ = nG / nX * nM^2 := by ring
  calc (∑ A, (∑ x, h A (s A x)) / nX) / nM
      = (∑ A, (∑ t, h A t) / nG) / nM +
          (∑ A, ((∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG)) / nM := by
        rw [Finset.sum_sub_distrib]; ring
    _ ≤ (∑ A, (∑ t, h A t) / nG) / nM + (∑ A, ∑ t, |D A t|) / nM := by
        gcongr with A
        exact key A
    _ ≤ _ := by gcongr

end LHL

/-! ===== Solutions.ISIS_transfer ===== -/

namespace TCS7167BinaryISIS
open Atlas500.B
open scoped BigOperators

/-! ### Collisions of distinct binary inputs -/

def rowValue {m : ℕ} {R : Type} [AddCommMonoid R] (a : Fin m → R) (x : Cube m) : R :=
  ∑ l, if x l then a l else 0

theorem pivot_unique {m : ℕ} {R : Type} [AddCommGroup R] {x z : Cube m} {i : Fin m}
    (hi : x i ≠ z i) {a b : Fin m → R} (ha : rowValue a x = rowValue a z)
    (hb : rowValue b x = rowValue b z) (h : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  let rest := fun (c : Fin m → R) (s : Cube m) =>
    ∑ j ∈ Finset.univ.erase i, if s j then c j else 0
  have expand (c : Fin m → R) (s : Cube m) :
      rowValue c s = rest c s + (if s i then c i else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have same (s : Cube m) : rest a s = rest b s :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  simp only [expand, same] at ha hb
  cases hx : x i <;> cases hz : z i <;> simp_all
  exact add_left_cancel (ha.trans hb.symm)

theorem collision_card (j : ℕ) {x z : Plant j} (hne : x ≠ z) :
    (Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A z).card *
      Fintype.card (Syndrome j) ≤ Fintype.card (Matrix j) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ z l := by
    by_contra! h
    exact hne (funext h)
  let C := Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A z
  let encode (p : C × Syndrome j) : Matrix j := fun i => Function.update (p.1.val i) l (p.2 i)
  have inj : Function.Injective encode := by
    rintro ⟨A, u⟩ ⟨B, v⟩ he
    have huv : u = v := funext fun i => by simpa [encode] using congrFun (congrFun he i) l
    have hrest (i : Fin (rows j)) (k : Fin (cols j)) (hk : k ≠ l) : A.val i k = B.val i k := by
      simpa [encode, Function.update_of_ne hk] using congrFun (congrFun he i) k
    have hA := (Finset.mem_filter.mp A.property).2
    have hB := (Finset.mem_filter.mp B.property).2
    have hp (i : Fin (rows j)) : A.val i l = B.val i l :=
      pivot_unique hl (congrFun hA i) (congrFun hB i) (hrest i)
    have hAB : A = B := Subtype.ext (funext fun i => funext fun k => by
      by_cases hk : k = l
      · subst hk; exact hp i
      · exact hrest i k hk)
    cases hAB
    cases huv
    rfl
  have := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod, Fintype.card_coe] at this
  exact this

/-! ### Averages -/

theorem avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (v : ℝ) :
    avg (fun _ : α => v) = v := by simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp [avg, Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_assoc]

theorem dollars_eq_avg {m : ℕ} (f : Cube m → ℝ) : dollars m f = avg f := by
  simp [avg, dollars, Cube]

theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by rw [avg, e.sum_comp, Fintype.card_congr e]; rfl

theorem layout_average (N : ℕ) (f : Matrix (level N) → Plant (level N) → ℝ) :
    dollars N (fun w => f (layout N w).1.2 (layout N w).1.1) =
    avg (fun A => avg (fun x => f A x)) := by
  rw [dollars_eq_avg]
  rw [avg_equiv (layout N) (fun p => f p.1.2 p.1.1), avg_prod]
  simp only [avg_const]
  have hc := avg_equiv (Equiv.prodComm (Plant (level N)) (Matrix (level N))) (fun p => f p.1 p.2)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hc
  rw [hc, avg_prod]

theorem mean_bounds (S : Sampler Word Word) (c : Word) (P : Word → Prop) :
    0 ≤ mean S id c (fun z => indicator (P z)) ∧ mean S id c (fun z => indicator (P z)) ≤ 1 := by
  unfold mean
  rw [dollars_eq_avg]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun r _ => by
      dsimp only; unfold indicator; split_ifs <;> norm_num) (by positivity)
  · calc _ ≤ avg (fun _ : Cube (randLen S id c) => (1:ℝ)) :=
          avg_mono fun r => by dsimp only; unfold indicator; split_ifs <;> norm_num
      _ = 1 := avg_const 1

/-! ### Preimages are binary ISIS solutions -/

theorem tag_injective {N M : ℕ} {u v : Word} (h : tag N u = tag M v) : N = M ∧ u = v := by
  induction N generalizing M with
  | zero => cases M <;> simp_all [tag, List.replicate_succ]
  | succ N ih =>
    cases M with
    | zero => simp [tag, List.replicate_succ] at h
    | succ M =>
      have he : tag N u = tag M v := by simpa [tag, List.replicate_succ] using h
      simpa using ih he

theorem output_injective {N : ℕ} {A B : Matrix (level N)} {t u : Syndrome (level N)}
    (h : output N A t = output N B u) : (A,t) = (B,u) := by
  have e := (publicBits _).symm.injective (List.ofFn_injective (tag_injective h).2)
  have hA : A = B := funext fun i => congrArg Prod.fst (congrFun e i)
  have ht : t = u := funext fun i => congrArg Prod.snd (congrFun e i)
  rw [hA, ht]

theorem candidate_on_cube (N : ℕ) (x : Cube N) :
    candidate (List.ofFn x) = output N ((layout N x).1.2)
      (syndrome (layout N x).1.2 (layout N x).1.1) := by
  generalize hw : List.ofFn x = w
  have hl : N = w.length := by simp [← hw]
  subst N
  have hx : x = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  subst x
  rfl

theorem layout_plant (N : ℕ) (w : Cube N) :
    guess N (List.ofFn w) = (layout N w).1.1 := by
  funext i
  have hi : i.val < N := by
    have hf : budget (level N) ≤ N :=
      Nat.findGreatest_spec (P := fun j => budget j ≤ N) (Nat.zero_le N) (by simp [budget, cols])
    simp only [budget] at hf
    omega
  simp only [guess, List.getElem?_ofFn, dif_pos hi, Option.getD_some]
  rfl

/-- Any preimage at any length, under the same public matrix, gives a binary
solution of the same syndrome. -/
theorem preimage_solves {N : ℕ} {A : Matrix (level N)} {t : Syndrome (level N)}
    {z : Word} (h : candidate z = output N A t) : syndrome A (guess N z) = t := by
  have hl : z.length = N := (tag_injective h).1
  subst N
  have he := output_injective h
  have hg : guess z.length z = ((layout z.length) z.get).1.1 := by
    simpa only [List.ofFn_get] using layout_plant z.length z.get
  have ha := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  dsimp only [Prod.fst, Prod.snd] at ha ht
  rw [hg, ← ha]
  exact ht

/-! ### The transfer bound -/

/-- Statistical loss from replacing `A x` by a uniform syndrome. -/
noncomputable def loss (N : ℕ) : ℝ := 1 / (2:ℝ)^(2 * level N * 2^level N)

theorem sqrt_ratio (j : ℕ) :
    Real.sqrt ((Fintype.card (Syndrome j) : ℝ) / Fintype.card (Plant j)) =
      1 / (2:ℝ)^(2 * j * 2^j) := by
  have hG : (Fintype.card (Syndrome j) : ℝ) = (2:ℝ)^(4*j*2^j) := by
    rw [show Fintype.card (Syndrome j) = 2^(4*j*2^j) by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]; rfl]
    push_cast; rfl
  have hX : (Fintype.card (Plant j) : ℝ) = (2:ℝ)^(4*j*2^j) * ((2:ℝ)^(2*j*2^j))^2 := by
    rw [show Fintype.card (Plant j) = 2^(8*j*2^j) by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl]
    push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hG, hX, div_mul_eq_div_div, div_self (by positivity), ← one_div_pow,
    Real.sqrt_sq (by positivity)]

theorem word_inversion_bound (I : Sampler Word Word) (N : ℕ) :
    dollars N (fun w =>
      let y := candidate (List.ofFn w)
      mean I id (tuple [unary N, y, []]) (fun z => indicator (candidate z = y))) ≤
      solve I N + loss N := by
  set j := level N
  let h : Matrix j → Syndrome j → ℝ := fun A t =>
    mean I id (tuple [unary N, output N A t, []]) fun z => indicator (syndrome A (guess N z) = t)
  simp only [candidate_on_cube]
  rw [layout_average N (fun A x =>
    let y := output N A (syndrome A x)
    mean I id (tuple [unary N,y,[]]) (fun z => indicator (candidate z = y)))]
  calc _ ≤ avg (fun A : Matrix j => avg (fun x : Plant j => h A (syndrome A x))) := by
        apply avg_mono; intro A; apply avg_mono; intro x
        simp only [h, mean, dollars_eq_avg]
        apply avg_mono; intro r
        unfold indicator
        split_ifs with h1 h2 <;> first | exact absurd (preimage_solves h1) h2 | norm_num
    _ ≤ avg (fun A : Matrix j => avg (fun t : Syndrome j => h A t)) +
        Real.sqrt ((Fintype.card (Syndrome j) : ℝ) / Fintype.card (Plant j)) := by
        unfold avg
        apply LHL.gap (fun A x => syndrome A x) h
          (fun A t => (mean_bounds I _ _).1) (fun A t => (mean_bounds I _ _).2)
        intro x x' hne
        have hc := collision_card j hne
        have hs : (∑ A : Matrix j, if syndrome A x = syndrome A x' then (1:ℝ) else 0) =
            ((Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A x').card : ℝ) := by
          rw [Finset.card_filter]; push_cast; rfl
        rw [hs]
        exact_mod_cast hc
    _ = solve I N + loss N := by rw [sqrt_ratio]; rfl

/-! ### The loss is negligible -/

theorem next_budget (N : ℕ) : N < budget (level N + 1) := by
  by_contra! h
  have hh : level N + 1 ≤ budget (level N + 1) := by
    have h2 : 1 ≤ 2^(level N+1) := Nat.one_le_two_pow
    have : level N + 1 ≤ 8*(level N+1)*2^(level N+1) := by nlinarith
    unfold budget cols; omega
  exact Nat.findGreatest_is_greatest (P := fun j => budget j ≤ N)
    (Nat.lt_succ_self (level N)) (hh.trans h) h

theorem budget_le (j : ℕ) (hj : 2 ≤ j) : budget j ≤ 2^(8*j) := by
  have hu : j ≤ 2^j := (Nat.lt_two_pow_self).le
  have h4 : 4 ≤ 2^j := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have e : 2^(8*j) = (2^j)^8 := by rw [← pow_mul, mul_comm]
  rw [e]
  unfold budget rows cols ebits
  set u := 2^j
  have h1 : 8*j*u ≤ 8*u*u := by nlinarith
  have h2 : u * (8*j*u) * (4*j) ≤ 32*u^4 := by
    have : u * (8*j*u) * (4*j) = 32*(j*j)*(u*u) := by ring
    rw [this]
    have : j*j ≤ u*u := Nat.mul_le_mul hu hu
    nlinarith
  have h3 : 8*u*u + 32*u^4 ≤ u^8 := by
    have a : u^2 ≤ u^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have b : 4^4 ≤ u^4 := Nat.pow_le_pow_left h4 4
    have e1 : 8*u*u = 8*u^2 := by ring
    have e2 : u^8 = u^4 * u^4 := by ring
    rw [e1, e2]
    nlinarith
  omega

theorem loss_negligible : negligible loss := by
  intro d hd
  let J := max 2 (4*d)
  refine ⟨max 1 (budget J), fun N hN => ?_⟩
  have hJ : J ≤ level N := Nat.le_findGreatest (P := fun j => budget j ≤ N)
    (by have : J ≤ budget J := by
          have h2 : 1 ≤ 2^J := Nat.one_le_two_pow
          have : J ≤ 8*J*2^J := by nlinarith
          unfold budget cols; omega
        omega)
    ((le_max_right ..).trans hN)
  set j := level N
  have hN1 : 1 ≤ N := (le_max_left ..).trans hN
  have hNb : N ≤ 2^(8*(j+1)) := (next_budget N).le.trans (budget_le (j+1) (by omega))
  have hexp : 8*(j+1)*d ≤ 2*j*2^j := by
    have h1 : j + 1 ≤ 2^j := Nat.lt_two_pow_self
    have h2 : 4*d ≤ j := (le_max_right ..).trans hJ
    calc 8*(j+1)*d = 2*(j+1)*(4*d) := by ring
      _ ≤ 2*(2^j)*j := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 2*j*2^j := by ring
  have hpos : (0:ℝ) < N := by exact_mod_cast hN1
  unfold loss
  apply one_div_le_one_div_of_le (pow_pos hpos d)
  calc (N:ℝ)^d ≤ ((2:ℝ)^(8*(j+1)))^d := pow_le_pow_left₀ hpos.le (by exact_mod_cast hNb) d
    _ = (2:ℝ)^(8*(j+1)*d) := (pow_mul ..).symm
    _ ≤ (2:ℝ)^(2*j*2^j) := pow_le_pow_right₀ (by norm_num) hexp

end TCS7167BinaryISIS

/-! ===== Solutions.ISIS_planted_gap ===== -/

/-! The uniform-target and planted-target binary ISIS games differ by at most
the leftover-hash loss, for every sampler whatsoever. -/

namespace TCS7167BinaryISIS
open Atlas500.B
open scoped BigOperators

/-- Success probability when the target is the syndrome of a uniform binary plant,
so that a solution is guaranteed to exist. -/
noncomputable def plantedSolve (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun A : Matrix (level N) => avg fun x : Plant (level N) =>
    mean S id (tuple [unary N, output N A (syndrome A x), []])
      fun z => indicator (syndrome A (guess N z) = syndrome A x)

theorem avg_one_sub {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avg (fun a => 1 - f a) = 1 - avg f := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sub_div]
  rw [div_self hc]

/-- The generic leftover-hash step, for an arbitrary `[0,1]`-valued test of the
public matrix and the target. -/
theorem lhl_bound (N : ℕ) (h : Matrix (level N) → Syndrome (level N) → ℝ)
    (h0 : ∀ A t, 0 ≤ h A t) (h1 : ∀ A t, h A t ≤ 1) :
    avg (fun A : Matrix (level N) => avg fun x : Plant (level N) => h A (syndrome A x)) ≤
      avg (fun A : Matrix (level N) => avg fun t : Syndrome (level N) => h A t) + loss N := by
  have key := LHL.gap (fun (A : Matrix (level N)) (x : Plant (level N)) => syndrome A x) h h0 h1 ?_
  · rw [show loss N = Real.sqrt ((Fintype.card (Syndrome (level N)) : ℝ) /
      Fintype.card (Plant (level N))) from (sqrt_ratio (level N)).symm]
    simpa only [avg] using key
  · intro x x' hne
    have hc := collision_card (level N) hne
    have hs : (∑ A : Matrix (level N), if syndrome A x = syndrome A x' then (1:ℝ) else 0) =
        ((Finset.univ.filter fun A : Matrix (level N) => syndrome A x = syndrome A x').card : ℝ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hs]
    exact_mod_cast hc

noncomputable def test (S : Sampler Word Word) (N : ℕ) :
    Matrix (level N) → Syndrome (level N) → ℝ := fun A t =>
  mean S id (tuple [unary N, output N A t, []]) fun z => indicator (syndrome A (guess N z) = t)

theorem test_bounds (S : Sampler Word Word) (N : ℕ) (A : Matrix (level N))
    (t : Syndrome (level N)) : 0 ≤ test S N A t ∧ test S N A t ≤ 1 :=
  ⟨(mean_bounds S _ _).1, (mean_bounds S _ _).2⟩

private theorem planted_eq (S : Sampler Word Word) (N : ℕ) :
    plantedSolve S N =
      avg (fun A : Matrix (level N) => avg fun x : Plant (level N) => test S N A (syndrome A x)) :=
  rfl

private theorem solve_eq (S : Sampler Word Word) (N : ℕ) :
    solve S N = avg (fun A : Matrix (level N) => avg fun t : Syndrome (level N) => test S N A t) :=
  rfl

theorem planted_le (S : Sampler Word Word) (N : ℕ) : plantedSolve S N ≤ solve S N + loss N := by
  rw [planted_eq, solve_eq]
  exact lhl_bound N (test S N) (fun A t => (test_bounds S N A t).1) (fun A t => (test_bounds S N A t).2)

theorem solve_le (S : Sampler Word Word) (N : ℕ) : solve S N ≤ plantedSolve S N + loss N := by
  have := lhl_bound N (fun A t => 1 - test S N A t)
    (fun A t => by linarith [(test_bounds S N A t).2]) (fun A t => by linarith [(test_bounds S N A t).1])
  simp only [avg_one_sub] at this
  rw [planted_eq, solve_eq]
  linarith

theorem planted_gap_bound (S : Sampler Word Word) (N : ℕ) :
    |plantedSolve S N - solve S N| ≤ loss N :=
  abs_sub_le_iff.mpr ⟨by linarith [planted_le S N], by linarith [solve_le S N]⟩

/-! ### Negligibility transfers both ways -/

theorem negligible_of_close {p q b : ℕ → ℝ} (hp : negligible p) (hb : negligible b)
    (hq : ∀ n, q n ≤ p n + b n) : negligible q := by
  intro d hd
  obtain ⟨N1, h1⟩ := hp (d+1) (by omega)
  obtain ⟨N2, h2⟩ := hb (d+1) (by omega)
  refine ⟨max (max N1 N2) 2, fun n hn => ?_⟩
  have hn1 : n ≥ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ N2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : (2:ℕ) ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn3
  have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
  have key : (2:ℝ) / (n:ℝ)^(d+1) ≤ 1 / (n:ℝ)^d := by
    have step : (2:ℝ) / (n:ℝ)^(d+1) ≤ (n:ℝ) / (n:ℝ)^(d+1) := by gcongr
    have e : (n:ℝ) / (n:ℝ)^(d+1) = 1 / (n:ℝ)^d := by
      rw [pow_succ]; field_simp
    linarith [step, e.le, e.ge]
  calc q n ≤ p n + b n := hq n
    _ ≤ 1 / (n:ℝ)^(d+1) + 1 / (n:ℝ)^(d+1) := add_le_add (h1 n hn1) (h2 n hn2)
    _ = 2 / (n:ℝ)^(d+1) := by ring
    _ ≤ 1 / (n:ℝ)^d := key

/-- For every sampler, hardness with uniform targets and hardness with planted
targets are the same statement. -/
theorem planted_negligible_iff (S : Sampler Word Word) :
    negligible (plantedSolve S) ↔ negligible (solve S) := by
  constructor
  · intro h
    exact negligible_of_close h loss_negligible fun N => by linarith [solve_le S N]
  · intro h
    exact negligible_of_close h loss_negligible fun N => by linarith [planted_le S N]

/-- The planted-target assumption and `ISISHard` are equivalent. -/
theorem planted_hard_equiv :
    (∀ S : Sampler Word Word, fastSampler id id S → negligible (plantedSolve S)) ↔ ISISHard :=
  forall_congr' fun S => forall_congr' fun _ => planted_negligible_iff S

end TCS7167BinaryISIS


open Atlas500.B TCS7167BinaryISIS in
theorem solution :
    ∀ (S : Sampler Word Word) (N : ℕ),
      |(avg fun A : Matrix (level N) => avg fun x : Plant (level N) =>
            mean S id (tuple [unary N, output N A (syndrome A x), []])
              fun z => indicator (syndrome A (guess N z) = syndrome A x)) - solve S N| ≤
        1 / (2:ℝ) ^ (2 * level N * 2 ^ level N) :=
  TCS7167BinaryISIS.planted_gap_bound
