-- Prove2me | solution 1 for TCS7167BinaryISIS.reply_formatter_exists
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:53:40.11505+00:00
-- url     : https://prove2.me/submissions/d617b954-e9cc-4cdd-b6c8-d3b31da06a05

import Mathlib
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
import Definitions.hex_49.hex_fc.Def_TCS7167_RowFormat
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

theorem planted_gap (S : Sampler Word Word) (N : ℕ) :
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
theorem planted_hard_iff :
    (∀ S : Sampler Word Word, fastSampler id id S → negligible (plantedSolve S)) ↔ ISISHard :=
  forall_congr' fun S => forall_congr' fun _ => planted_negligible_iff S

end TCS7167BinaryISIS

#print axioms TCS7167BinaryISIS.planted_gap
#print axioms TCS7167BinaryISIS.planted_hard_iff

/-! ===== Solutions.Atlas_tm_sequencing ===== -/

/-! # Deterministic step calculus and sequencing for Atlas machines

The Atlas output stream is write-only, so a machine cannot read what an earlier
machine printed. Sequencing is still possible when the second stage does not need
the first stage's printed bits: the composite emits the concatenation of the two
output streams. This file provides the calculus and that composition. -/

namespace AtlasTMSeq
open Atlas500.B

def zeros : ℕ → Bool := fun _ => false

/-- The symbols under the heads. -/
def rd {M : TM} (c : Config M) : Fin (M.tapes+1) → Fin (M.symbols+3) :=
  fun i => c.cells i (c.head i)

/-- One deterministic step, or `none` when the machine halts. -/
def stepCfg {M : TM} (c : Config M) : Option (Config M) :=
  match M.table c.q (rd c) false with
  | .halt => none
  | .step next wr mv out => some
      { q := next
        head := fun i => match mv i with
          | .left => c.head i - 1 | .stay => c.head i | .right => c.head i + 1
        cells := fun i j => if j = c.head i then wr i else c.cells i j
        revOutput := out.toList ++ c.revOutput }

theorem cfg_ext {M : TM} {c d : Config M} (hq : c.q = d.q) (hh : c.head = d.head)
    (hc : c.cells = d.cells) (ho : c.revOutput = d.revOutput) : c = d := by
  cases c; cases d; simp_all

def halted {M : TM} (c : Config M) : Prop := stepCfg c = none

def iterCfg {M : TM} : ℕ → Config M → Option (Config M)
  | 0, c => some c
  | k+1, c => (stepCfg c).bind (iterCfg k)

theorem sim_succ (M : TM) (t : ℕ) (c : Config M) :
    sim M (t+1) zeros c = (match stepCfg c with
      | none => some c.revOutput.reverse
      | some c' => sim M t zeros c') := by
  show (match M.table c.q (rd c) (zeros 0) with
      | .halt => some c.revOutput.reverse
      | .step next wr mv out => sim M t (fun j => zeros (j+1)) _) = _
  cases h : M.table c.q (rd c) false with
  | halt => simp only [stepCfg, h, zeros]
  | step next wr mv out => simp only [stepCfg, h, zeros]; rfl

theorem sim_zero (M : TM) (c : Config M) : sim M 0 zeros c = none := rfl

theorem sim_halt {M : TM} {c : Config M} (h : halted c) (t : ℕ) :
    sim M (t+1) zeros c = some c.revOutput.reverse := by
  rw [sim_succ, h]

/-- A finished run reaches a halting configuration. -/
theorem reach_halt (M : TM) : ∀ (t : ℕ) (c : Config M) (o : Word),
    sim M t zeros c = some o → ∃ k c', iterCfg k c = some c' ∧ halted c' ∧
      c'.revOutput.reverse = o ∧ k < t := by
  intro t
  induction t with
  | zero => intro c o h; simp [sim_zero] at h
  | succ t ih =>
    intro c o h
    rw [sim_succ] at h
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h
      exact ⟨0, c, rfl, hs, Option.some_injective _ h, Nat.succ_pos t⟩
    | some c' =>
      rw [hs] at h
      obtain ⟨k, c'', hk, hh, ho, hlt⟩ := ih c' o h
      exact ⟨k+1, c'', by simp [iterCfg, hs, hk], hh, ho, by omega⟩

theorem sim_of_iter (M : TM) : ∀ (k : ℕ) (c c' : Config M), iterCfg k c = some c' →
    ∀ (t : ℕ) (o : Word), sim M t zeros c' = some o → sim M (k+t) zeros c = some o := by
  intro k
  induction k with
  | zero => intro c c' h t o ho; simpa using (Option.some_injective _ h) ▸ ho
  | succ k ih =>
    intro c c' h t o ho
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some d =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      rw [show k+1+t = (k+t)+1 by omega, sim_succ, hs]
      exact ih d c' h t o ho

theorem stepCfg_prefix {M : TM} (c : Config M) (p : Word) :
    stepCfg { c with revOutput := c.revOutput ++ p } =
      (stepCfg c).map (fun d => { d with revOutput := d.revOutput ++ p }) := by
  have hrd : rd { c with revOutput := c.revOutput ++ p } = rd c := rfl
  simp only [stepCfg, hrd]
  cases M.table c.q (rd c) false with
  | halt => rfl
  | step next wr mv out => simp [List.append_assoc]

theorem sim_mono (M : TM) : ∀ (n : ℕ) (c : Config M) (o : Word), sim M n zeros c = some o →
    ∀ e, sim M (n+e) zeros c = some o := by
  intro n
  induction n with
  | zero => intro c o h; simp [sim_zero] at h
  | succ n ih =>
    intro c o h e
    rw [sim_succ] at h
    rw [Nat.add_right_comm, sim_succ]
    cases hs : stepCfg c with
    | none => rw [hs] at h; exact h
    | some d => rw [hs] at h; exact ih d o h e

/-- Output already printed is carried through a run unchanged. -/
theorem sim_prefix (M : TM) : ∀ (t : ℕ) (c : Config M) (o p : Word),
    sim M t zeros c = some o →
    sim M t zeros { c with revOutput := c.revOutput ++ p } = some (p.reverse ++ o) := by
  intro t
  induction t with
  | zero => intro c o p h; simp [sim_zero] at h
  | succ t ih =>
    intro c o p h
    rw [sim_succ] at h
    rw [sim_succ, stepCfg_prefix]
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h ⊢
      rw [← Option.some_injective _ h]
      simp
    | some d =>
      rw [hs] at h
      simp only [Option.map_some] at *
      exact ih d o p h

theorem iterCfg_add {M : TM} : ∀ (k n : ℕ) (c d e : Config M), iterCfg k c = some d →
    iterCfg n d = some e → iterCfg (k+n) c = some e := by
  intro k
  induction k with
  | zero => intro n c d e h1 h2; simp only [iterCfg] at h1; rw [← Option.some_injective _ h1] at h2
            simpa using h2
  | succ k ih =>
    intro n c d e h1 h2
    simp only [iterCfg] at h1 ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h1; simp at h1
    | some f =>
      rw [hs] at h1; simp only [Option.bind_some] at h1 ⊢
      rw [show k+1+n = (k+n)+1 by omega]
      simp only [iterCfg, hs, Option.bind_some]
      exact ih n f d e h1 h2

/-! ## Sequencing two machines with the same tapes and alphabet -/

/-- A transition table with a fixed alphabet and tape count. -/
abbrev Tbl (q s t : ℕ) := Fin (q+1) → (Fin (t+1) → Fin (s+3)) → Bool →
  Action (Fin (q+1)) (Fin (s+3)) (Fin (t+1))

abbrev mk (q s t : ℕ) (T : Tbl q s t) : TM := ⟨q, s, t, T⟩

variable {q₁ q₂ s t : ℕ}

/-- Run `T₁`; where it would halt, continue with `T₂` on the tapes it left. -/
def seqT (T₁ : Tbl q₁ s t) (T₂ : Tbl q₂ s t) : Tbl (q₁+1+q₂) s t :=
  fun i reads coin =>
    Fin.addCases (motive := fun _ => Action (Fin (q₁+1+q₂+1)) (Fin (s+3)) (Fin (t+1)))
      (fun a : Fin (q₁+1) => match T₁ a reads coin with
        | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) reads (fun _ => .stay) none
        | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o)
      (fun b : Fin (q₂+1) => match T₂ b reads coin with
        | .halt => .halt
        | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) i

def lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.castAdd (q₂+1) c.q, c.head, c.cells, c.revOutput⟩

def lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.natAdd (q₁+1) c.q, c.head, c.cells, c.revOutput⟩

/-- The handover configuration: `T₂` starts in its initial state on the tapes
`T₁` left, with the output printed so far kept. -/
def handover {T₂ : Tbl q₂ s t} {M : TM} (c : Config M) (h : M.tapes = t) (hs : M.symbols = s) :
    Config (mk q₂ s t T₂) :=
  ⟨0, fun i => c.head (h ▸ i), fun i j => hs ▸ c.cells (h ▸ i) j, c.revOutput⟩

@[simp] theorem lift₁_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    (lift₁ (T₂ := T₂) c).q = Fin.castAdd (q₂+1) c.q := rfl
@[simp] theorem lift₂_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    (lift₂ (T₁ := T₁) c).q = Fin.natAdd (q₁+1) c.q := rfl
@[simp] theorem lift₁_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    rd (lift₁ (T₂ := T₂) c) = rd c := rfl
@[simp] theorem lift₂_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    rd (lift₂ (T₁ := T₁) c) = rd c := rfl

theorem step_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    stepCfg (lift₁ (T₂ := T₂) c) = match stepCfg c with
      | some d => some (lift₁ d)
      | none => some (lift₂ (T₁ := T₁) ⟨0, c.head, c.cells, c.revOutput⟩) := by
  simp only [stepCfg, lift₁_q, lift₁_rd]
  rw [show (seqT T₁ T₂) (Fin.castAdd (q₂+1) c.q) (rd c) false =
    (match T₁ c.q (rd c) false with
      | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) (rd c) (fun _ => .stay) none
      | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o) from by
    simp only [seqT, Fin.addCases_left]]
  cases h : T₁ c.q (rd c) false with
  | halt =>
    simp only [h, lift₁, lift₂]
    refine congrArg some ?_
    simp only [Config.mk.injEq, true_and, and_true]
    refine ⟨?_, rfl⟩
    funext i j
    by_cases hj : j = c.head i
    · simp [hj, rd]
    · simp [hj]
  | step n w m o => simp only [h]; rfl

theorem step_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    stepCfg (lift₂ (T₁ := T₁) c) = (stepCfg c).map lift₂ := by
  simp only [stepCfg, lift₂_q, lift₂_rd]
  rw [show (seqT T₁ T₂) (Fin.natAdd (q₁+1) c.q) (rd c) false =
    (match T₂ c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) from by
    simp only [seqT, Fin.addCases_right]]
  cases h : T₂ c.q (rd c) false with
  | halt => simp only [h]; rfl
  | step n w m o => simp only [h]; rfl

/-- The second stage runs exactly as it would alone. -/
theorem sim_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (n : ℕ) (c : Config (mk q₂ s t T₂)),
      sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) n zeros (lift₂ (T₁ := T₁) c)
        = sim (mk q₂ s t T₂) n zeros c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [sim_succ, sim_succ, step_lift₂]
    cases hs : stepCfg c with
    | none => simp only [hs, Option.map_none]; rfl
    | some d => simp only [hs, Option.map_some]; exact ih d

/-- The first stage runs exactly as it would alone, then hands over. -/
theorem iter_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T₁)), iterCfg k c = some d →
      iterCfg k (lift₁ (T₂ := T₂) c) = some (lift₁ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₁) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₁, hs]
      simpa using ih e d h

/-- **Sequencing.** If the first machine reaches a halt after `k` steps, the
composite hands over to the second machine, whose output is appended. -/
theorem seq_run {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁))
    (k : ℕ) (d : Config (mk q₁ s t T₁)) (hk : iterCfg k c = some d) (hh : halted d)
    (n : ℕ) (o : Word)
    (h₂ : sim (mk q₂ s t T₂) n zeros ⟨0, d.head, d.cells, []⟩ = some o) :
    sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) (k + 1 + n) zeros (lift₁ (T₂ := T₂) c)
      = some (d.revOutput.reverse ++ o) := by
  have hstep : iterCfg (k+1) (lift₁ (T₂ := T₂) c) =
      some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
    have h1 := iter_lift₁ (T₂ := T₂) k c d hk
    have h2 : iterCfg 1 (lift₁ (T₂ := T₂) d) =
        some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
      have hh' : stepCfg d = none := hh
      simp only [iterCfg, step_lift₁, hh']
      rfl
    exact iterCfg_add k 1 _ _ _ h1 h2
  refine sim_of_iter _ (k+1) _ _ hstep n _ ?_
  rw [sim_lift₂]
  have := sim_prefix (mk q₂ s t T₂) n ⟨0, d.head, d.cells, []⟩ o d.revOutput h₂
  simpa using this

/-! ## Running a machine on a chosen subset of the tapes

`remapT σ τ T` runs `T` with its tape `i` stored at tape `σ i`, leaving every
other tape untouched. `τ` is the partial inverse of `σ`. -/

def remapT {t₂ : ℕ} (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) : Tbl q₁ s t :=
  fun i reads coin => match T i (fun k => reads (σ k)) coin with
    | .halt => .halt
    | .step n w m o =>
        .step n (fun k => match τ k with | some a => w a | none => reads k)
                (fun k => match τ k with | some a => m a | none => .stay) o

variable {t₂ : ℕ} {σ : Fin (t₂+1) → Fin (t+1)} {τ : Fin (t+1) → Option (Fin (t₂+1))}
  {T : Tbl q₁ s t₂}

/-- The remapped configuration stores `c`'s tapes at the `σ`-images. -/
structure Mirrors (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))) :
    Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  out : C.revOutput = c.revOutput

/-- Tapes outside the image of `σ` are not disturbed. -/
def Frozen (σ : Fin (t₂+1) → Fin (t+1)) {M M' : TM} (hM : M.tapes = t) (hM' : M'.tapes = t)
    (C : Config M) (D : Config M') : Prop :=
  ∀ k : Fin (t+1), (∀ i, σ i ≠ k) → D.head (hM' ▸ k) = C.head (hM ▸ k) ∧
    ∀ j, (D.cells (hM' ▸ k) j).val = (C.cells (hM ▸ k) j).val

theorem rd_mirror (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k; simp only [rd]; rw [h.head k, h.cells k]

theorem table_remap {c : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (hτ : ∀ i, τ (σ i) = some i) (h : Mirrors σ τ T c C) :
    remapT σ τ T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => m a | none => .stay) o := by
  simp only [remapT, h.state, rd_mirror hτ h]

theorem step_remap_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_remap hτ h]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_remap_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    {c d : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (h : Mirrors σ τ T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match (match τ k with | some a => m a | none => Move.stay) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then
                (match τ k with | some a => w a | none => rd C k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [stepCfg]; rw [table_remap hτ h, hT]
    · intro i
      simp only [hτ i, h.head i]
      try cases m i <;> simp [h.head i]
    · intro i j
      simp only [hτ i, h.head i, h.cells i]
      try by_cases hj : j = c.head i <;> simp [hj]
    · simp only [h.out]
    · intro k hk
      have hτk : τ k = none := by
        cases hk' : τ k with
        | none => rfl
        | some a => exact absurd (hτ' k a hk') (hk a)
      refine ⟨by simp [hτk], fun j => ?_⟩
      by_cases hj : j = C.head k <;> simp [hj, hτk, rd]

theorem Frozen.trans {M M' M'' : TM} {h : M.tapes = t} {h' : M'.tapes = t} {h'' : M''.tapes = t}
    {C : Config M} {D : Config M'} {E : Config M''}
    (h1 : Frozen σ h h' C D) (h2 : Frozen σ h' h'' D E) : Frozen σ h h'' C E := by
  intro k hk
  exact ⟨(h2 k hk).1.trans (h1 k hk).1, fun j => ((h2 k hk).2 j).trans ((h1 k hk).2 j)⟩

theorem Frozen.refl {M : TM} {h : M.tapes = t} (C : Config M) : Frozen σ h h C C :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- A whole run of the remapped machine mirrors the original and freezes the
tapes outside the image. -/
theorem iter_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm, Frozen.refl C⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE, hfE⟩ := step_remap_some hτ hτ' hm hs
      obtain ⟨D, hD, hmD, hfD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD, hfE.trans hfD⟩

/-- The remapped machine prints exactly what the original prints. -/
theorem sim_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (n : ℕ) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C →
      sim (mk q₁ s t (remapT σ τ T)) n zeros C = sim (mk q₁ s t₂ T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none =>
      rw [step_remap_none hτ hm hs]
      simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD, _⟩ := step_remap_some hτ hτ' hm hs
      rw [hD]
      exact ih d D hmD

/-! ## Enlarging the tape alphabet

A machine with `s` symbols runs unchanged inside an alphabet with `s' ≥ s`
symbols: every cell holds the image of the symbol the original machine has
there, so reading back is exact. -/

def symEmb {s s' : ℕ} (h : s ≤ s') : Fin (s+3) → Fin (s'+3) := fun x => ⟨x.val, by omega⟩

def symClamp (s : ℕ) {s' : ℕ} : Fin (s'+3) → Fin (s+3) := fun x =>
  if h : x.val < s+3 then ⟨x.val, h⟩ else 0

theorem symClamp_symEmb {s s' : ℕ} (h : s ≤ s') (x : Fin (s+3)) :
    symClamp s (symEmb h x) = x := by
  have hx : ((symEmb h x).val) < s + 3 := x.isLt
  simp only [symClamp]
  rw [dif_pos hx]
  rfl

def liftSymT {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) : Tbl q₁ s' t :=
  fun i reads coin => match T i (fun k => symClamp s (reads k)) coin with
    | .halt => .halt
    | .step n w m o => .step n (fun k => symEmb h (w k)) m o

structure SymMirrors {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t)
    (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head i = c.head i
  cells : ∀ i j, C.cells i j = symEmb h (c.cells i j)
  out : C.revOutput = c.revOutput

variable {s' : ℕ}

theorem table_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) :
    liftSymT h T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step n (fun k => symEmb h (w k)) m o := by
  have hrd : (fun k => symClamp s (rd C k)) = rd c := by
    funext k
    simp only [rd]
    rw [hm.head k, hm.cells k (c.head k), symClamp_symEmb]
  simp only [liftSymT, hm.state, hrd]
  cases T c.q (rd c) false <;> rfl

theorem step_liftSym_none {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_liftSym hm]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_liftSym_some {h : s ≤ s'} {T : Tbl q₁ s t} {c d : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ SymMirrors h T d D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match m k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then symEmb h (w k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩⟩
    · simp only [stepCfg]; rw [table_liftSym hm, hT]
    · intro i; cases m i <;> simp [hm.head i]
    · intro i j
      simp only [hm.head i, hm.cells i j]
      by_cases hj : j = c.head i <;> simp [hj]
    · simp only [hm.out]

theorem sim_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (n : ℕ) (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C →
      sim (mk q₁ s' t (liftSymT h T)) n zeros C = sim (mk q₁ s t T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none => rw [step_liftSym_none hm hs]; simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD⟩ := step_liftSym_some hm hs
      rw [hD]; exact ih d D hmD

theorem iter_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ SymMirrors h T d D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE⟩ := step_liftSym_some hm hs
      obtain ⟨D, hD, hmD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD⟩

/-! ## The input encoding -/

/-- Blank, `false` and `true` as tape symbols, in the encoding used by `initial`. -/
def sym (s : ℕ) : Bool → Fin (s+3) := fun b => if b then 2 else 1

/-- Copy tape `0` onto tape `dst`, then put both heads back at position `0`.
State `0` copies rightwards, state `1` returns, state `2` halts. -/
def copyT (s t : ℕ) (dst : Fin (t+1)) : Tbl 2 s t :=
  fun i reads _ =>
    match i with
    | 0 =>
      if reads 0 = 0 then
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
      else
        .step 0 (fun k => if k = dst then reads 0 else reads k)
          (fun k => if k = 0 ∨ k = dst then .right else .stay) none
    | 1 =>
      if reads 0 = 0 then
        .step 2 reads (fun k => if k = 0 ∨ k = dst then .right else .stay) none
      else
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
    | 2 => .halt

/-- The cells of tape `0` of a fresh configuration: the input, blanks elsewhere. -/
def inputCells (s : ℕ) (w : Word) : ℤ → Fin (s+3) := fun pos =>
  if pos ≥ 0 then (match w[pos.toNat]? with | none => 0 | some b => sym s b) else 0

theorem inputCells_eq (M : TM) (w : Word) (pos : ℤ) :
    (initial M w).cells 0 pos = inputCells M.symbols w pos := by
  simp only [initial, inputCells, sym]
  by_cases h : (0 : Fin (M.tapes+1)) = 0 ∧ pos ≥ 0
  · simp only [h, if_true, if_pos h.2]
    cases hw : w[pos.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · have h2 : ¬ (pos ≥ 0) := by tauto
    simp [h2, h]

theorem inputCells_blank (s : ℕ) (w : Word) (pos : ℤ) (h : pos < 0 ∨ w.length ≤ pos) :
    inputCells s w pos = 0 := by
  simp only [inputCells]
  rcases h with h | h
  · simp [not_le.mpr h, Int.not_le.mpr h]
  · have hp : 0 ≤ pos := le_trans (Int.ofNat_zero_le _) h
    have : w.length ≤ pos.toNat := by omega
    simp [hp, List.getElem?_eq_none this]

theorem inputCells_ne (s : ℕ) (w : Word) (pos : ℤ) (h0 : 0 ≤ pos) (h : pos < w.length) :
    inputCells s w pos ≠ 0 := by
  have hp : pos.toNat < w.length := by omega
  simp only [inputCells, if_pos h0, List.getElem?_eq_getElem hp, sym]
  cases w[pos.toNat] <;>
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
      Nat.mod_eq_of_lt (show 2 < s+3 by omega)]


/-! ## Starting a machine inside a composite -/

theorem initial_cells_zero (M : TM) (w : Word) {k : Fin (M.tapes+1)} (hk : k ≠ 0) (j : ℤ) :
    (initial M w).cells k j = 0 := by
  simp only [initial]
  rw [if_neg (by tauto)]

@[simp] theorem initial_q (M : TM) (w : Word) : (initial M w).q = 0 := rfl
@[simp] theorem initial_head (M : TM) (w : Word) (i : Fin (M.tapes+1)) : (initial M w).head i = 0 :=
  rfl
@[simp] theorem initial_out (M : TM) (w : Word) : (initial M w).revOutput = [] := rfl

/-- A machine may be started inside a composite as soon as its input tape holds
the input, its other tapes are blank and all its heads are at `0`. -/
theorem mirrors_of_fresh {T : Tbl q₁ s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (t₂+1))} (C : Config (mk q₁ s t (remapT σ τ T))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = (initial (mk q₁ s t₂ T) w).cells 0 j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    Mirrors σ τ T (initial (mk q₁ s t₂ T) w) C := by
  refine ⟨by simpa using hq, by simpa using hhead, fun i j => ?_, by simpa using hout⟩
  by_cases hi : i = 0
  · subst hi; exact hin j
  · rw [hblank i hi j, initial_cells_zero _ w hi j]

theorem iter_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₂ s t T₂)), iterCfg k c = some d →
      iterCfg k (lift₂ (T₁ := T₁) c) = some (lift₂ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₂) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₂, hs]
      simpa using ih e d h

theorem halted_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} {c : Config (mk q₂ s t T₂)}
    (h : halted c) : halted (lift₂ (T₁ := T₁) c) := by
  show stepCfg _ = none
  rw [step_lift₂]
  simp [show stepCfg c = none from h]

/-- The same input looks the same in a larger alphabet. -/
theorem symMirrors_initial {s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) (w : Word) :
    SymMirrors h T (initial (mk q₁ s t T) w) (initial (mk q₁ s' t (liftSymT h T)) w) := by
  refine ⟨rfl, fun i => rfl, fun i j => ?_, rfl⟩
  refine Fin.val_injective ?_
  simp only [initial, symEmb]
  split_ifs with hc
  · cases hw : w[j.toNat]? with
    | none => rfl
    | some b =>
      cases b <;>
        simp [Nat.mod_eq_of_lt (show 1 < s+3 by omega), Nat.mod_eq_of_lt (show 2 < s+3 by omega),
          Nat.mod_eq_of_lt (show 1 < s'+3 by omega), Nat.mod_eq_of_lt (show 2 < s'+3 by omega)]
  · rfl

/-! ## Running a foreign machine inside a composite

Everything a reduction needs about an `FP` machine placed inside a larger
machine: it prints its own output, finishes within its own time bound, and
leaves every tape outside its own block untouched. -/

theorem foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (C : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = fM w ∧ Frozen σ rfl rfl C D := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  have hmC : Mirrors σ τ (liftSymT hs M.table)
      (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) C := by
    refine mirrors_of_fresh C w hq hout hhead (fun j => ?_) hblank
    rw [hin j, inputCells_eq (mk M.states s M.tapes (liftSymT hs M.table)) w j]
  obtain ⟨D, hD, hmD, hfr⟩ := iter_remap hτ hτ' n _ DL C hmC hDL
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr⟩
  · exact step_remap_none hτ hmD (step_liftSym_none hmL hhalt)
  · rw [hmD.out, hmL.out, hoM]

end AtlasTMSeq

/-! ===== Solutions.Atlas_tm_copy ===== -/

namespace AtlasTMCopy
open Atlas500.B AtlasTMSeq

variable {s t : ℕ}

variable {dst : Fin (t+1)}

/-- A configuration of the copier: tapes `0` and `dst` have contents `c0`, `cd`
and share the head position `p`; every other tape is as in `base`. -/
def mkCfg (dst : Fin (t+1)) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : Config (mk 2 s t (copyT s t dst)) :=
  { q := q
    head := fun k => if k = 0 ∨ k = dst then p else base.head k
    cells := fun k => if k = 0 then c0 else if k = dst then cd else base.cells k
    revOutput := base.revOutput }

@[simp] theorem rd_mkCfg_zero (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) 0 = c0 p := by
  simp [rd, mkCfg]

@[simp] theorem rd_mkCfg_dst (hd : dst ≠ 0) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) dst = cd p := by
  simp [rd, mkCfg, Ne.symm hd, hd]

theorem rd_mkCfg_other {k : Fin (t+1)} (h0 : k ≠ 0) (hk : k ≠ dst) (q : Fin 3) (p : ℤ)
    (c0 cd : ℤ → Fin (s+3)) (base : Config (mk 2 s t (copyT s t dst))) :
    rd (mkCfg dst q p c0 cd base) k = base.cells k (base.head k) := by
  simp [rd, mkCfg, h0, hk]

@[simp] theorem mkCfg_q (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : (mkCfg dst q p c0 cd base).q = q := rfl

/-- One step of the copying loop. -/
theorem step_copy (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) =
      some (mkCfg dst 0 (p+1) c0 (fun j => if j = p then c0 p else cd j) base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 0 (fun k => if k = dst then c0 p else rd (mkCfg dst 0 p c0 cd base) k)
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ ?_ rfl)
  · funext k
    simp only [mkCfg]
    by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg, rd]
    by_cases h0 : k = 0
    · subst h0
      by_cases hj : j = p <;> simp [hj, Ne.symm hd]
    · by_cases hk : k = dst
      · rw [hk]
        by_cases hj : j = p <;> simp [hj, hd, Ne.symm hd]
      · have hor : (k = 0 ∨ k = dst) = False := by simp [h0, hk]
        simp only [hor, if_false, if_neg h0, if_neg hk]
        by_cases hj : j = base.head k
        · rw [if_pos hj, hj]
        · rw [if_neg hj]

theorem keep_cells (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3)) (hd : dst ≠ 0)
    (base : Config (mk 2 s t (copyT s t dst))) :
    (fun k j => if j = (mkCfg dst q p c0 cd base).head k then
        rd (mkCfg dst q p c0 cd base) k else (mkCfg dst q p c0 cd base).cells k j)
      = (mkCfg dst q p c0 cd base).cells := by
  funext k j
  by_cases hj : j = (mkCfg dst q p c0 cd base).head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

/-- Turning round at the right end. -/
theorem step_turn (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 0 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 0 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- One step of the return sweep. -/
theorem step_back (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- Stepping back onto position `0` and stopping. -/
theorem step_done (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 2 (p+1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 2 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

theorem halted_two (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : halted (mkCfg dst 2 p c0 cd base) := by
  show stepCfg _ = none
  simp only [stepCfg]
  rfl

/-- The prefix of `c0` copied so far. -/
def copied (c0 : ℤ → Fin (s+3)) (j : ℤ) : ℤ → Fin (s+3) :=
  fun pos => if 0 ≤ pos ∧ pos < j then c0 pos else 0

theorem copy_loop (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ j : ℕ, j ≤ w.length →
      iterCfg j (mkCfg dst 0 0 (inputCells s w) (copied (inputCells s w) 0) base) =
        some (mkCfg dst 0 j (inputCells s w) (copied (inputCells s w) j) base) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hstep := step_copy hd (j : ℤ) (inputCells s w) (copied (inputCells s w) j) base
      (inputCells_ne s w j (by positivity) (by exact_mod_cast Nat.lt_of_succ_le hj))
    have hc : (fun x : ℤ => if x = (j : ℤ) then inputCells s w (j : ℤ)
        else copied (inputCells s w) (j : ℤ) x) = copied (inputCells s w) ((j : ℕ) + 1 : ℕ) := by
      funext x
      simp only [copied]
      by_cases hx : x = (j : ℤ)
      · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
          constructor <;> (rw [hx]; push_cast; omega)
        rw [if_pos hx, if_pos h2, hx]
      · rw [if_neg hx]
        by_cases h1 : (0:ℤ) ≤ x ∧ x < (j : ℤ)
        · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
            obtain ⟨a, b⟩ := h1; push_cast at b ⊢; omega
          rw [if_pos h1, if_pos h2]
        · have h2 : ¬ ((0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ)) := by
            push_cast at h1 ⊢
            rcases Int.lt_or_le x 0 with h | h
            · omega
            · have : ¬ x < (j:ℤ) := by tauto
              omega
          rw [if_neg h1, if_neg h2]
    refine iterCfg_add j 1 _ _ _ (ih (by omega)) ?_
    simp only [iterCfg, hstep, Option.bind_some, hc]
    norm_num

theorem back_loop (hd : dst ≠ 0) (w : Word) (cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ i : ℕ, i ≤ w.length →
      iterCfg i (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) cd base) =
        some (mkCfg dst 1 ((w.length : ℤ) - 1 - i) (inputCells s w) cd base) := by
  intro i
  induction i with
  | zero => intro _; simp [iterCfg]
  | succ i ih =>
    intro hi
    refine iterCfg_add i 1 _ _ _ (ih (by omega)) ?_
    have hpos : (0:ℤ) ≤ (w.length : ℤ) - 1 - i := by
      have : (i : ℤ) + 1 ≤ (w.length : ℤ) := by exact_mod_cast hi
      omega
    have hlt : (w.length : ℤ) - 1 - i < w.length := by omega
    have hstep := step_back hd ((w.length : ℤ) - 1 - i) (inputCells s w) cd base
      (inputCells_ne s w _ hpos hlt)
    simp only [iterCfg, hstep, Option.bind_some]
    congr 2
    push_cast
    ring

theorem copied_full (w : Word) : copied (inputCells s w) (w.length : ℤ) = inputCells s w := by
  funext pos
  simp only [copied]
  by_cases h : (0:ℤ) ≤ pos ∧ pos < (w.length : ℤ)
  · rw [if_pos h]
  · rw [if_neg h]
    refine (inputCells_blank s w pos ?_).symm
    rcases Int.lt_or_le pos 0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem copied_zero (c0 : ℤ → Fin (s+3)) : copied c0 0 = fun _ => 0 := by
  funext pos; simp only [copied]; rw [if_neg (by omega)]

/-- The copier finishes in `2|w|+2` steps with tape `dst` holding the input and
both heads back at `0`. -/
theorem copy_run (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    iterCfg (2*w.length + 2) (mkCfg dst 0 0 (inputCells s w) (fun _ => 0) base)
      = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
  have h1 := copy_loop hd w base w.length le_rfl
  rw [copied_zero] at h1
  have h2 : iterCfg 1 (mkCfg dst 0 (w.length : ℤ) (inputCells s w)
      (copied (inputCells s w) (w.length : ℤ)) base)
      = some (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) (inputCells s w) base) := by
    rw [copied_full]
    have hz : inputCells s w (w.length : ℤ) = 0 := inputCells_blank s w _ (Or.inr le_rfl)
    simp only [iterCfg, step_turn hd (w.length : ℤ) (inputCells s w) (inputCells s w) base hz,
      Option.bind_some]
  have h3 := back_loop hd w (inputCells s w) base w.length le_rfl
  have h4 : iterCfg 1 (mkCfg dst 1 ((w.length : ℤ) - 1 - w.length) (inputCells s w)
      (inputCells s w) base) = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
    have hz : inputCells s w ((w.length : ℤ) - 1 - w.length) = 0 :=
      inputCells_blank s w _ (Or.inl (by omega))
    simp only [iterCfg, step_done hd _ _ _ base hz, Option.bind_some]
    congr 2
    omega
  have hA := iterCfg_add w.length 1 _ _ _ h1 h2
  have hB := iterCfg_add w.length 1 _ _ _ h3 h4
  have := iterCfg_add (w.length + 1) (w.length + 1) _ _ _ hA hB
  rw [show 2*w.length + 2 = (w.length+1) + (w.length+1) by ring]
  exact this

theorem initial_eq (hd : dst ≠ 0) (w : Word) :
    initial (mk 2 s t (copyT s t dst)) w
      = mkCfg dst 0 0 (inputCells s w) (fun _ => 0) (initial (mk 2 s t (copyT s t dst)) w) := by
  refine cfg_ext rfl ?_ ?_ rfl
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg]
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true, if_pos rfl, eq_self_iff_true]
      exact inputCells_eq (mk 2 s t (copyT s t dst)) w j
    · by_cases hk : k = dst
      · rw [hk]
        simp only [if_neg (Ne.symm hd), if_true, initial]
        rw [if_neg hd, if_neg (show ¬ (dst = 0 ∧ (0:ℤ) ≤ j) from fun h => hd h.1)]
      · simp [h0, hk]

/-- From a fresh start the copier reaches its halting configuration. -/
theorem copy_from_initial (hd : dst ≠ 0) (w : Word) :
    ∃ c, iterCfg (2*w.length + 2) (initial (mk 2 s t (copyT s t dst)) w) = some c ∧ halted c ∧
      c.revOutput = [] ∧ c.head = (fun _ => 0) ∧
      (∀ j, c.cells 0 j = inputCells s w j) ∧ (∀ j, c.cells dst j = inputCells s w j) ∧
      (∀ k, k ≠ 0 → k ≠ dst → ∀ j, c.cells k j = (initial (mk 2 s t (copyT s t dst)) w).cells k j) := by
  refine ⟨_, by rw [initial_eq hd w]; exact copy_run hd w _, halted_two _ _ _ _, rfl, ?_, ?_, ?_, ?_⟩
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · intro j; simp [mkCfg]
  · intro j; simp [mkCfg, Ne.symm hd]
  · intro k h0 hk j; simp [mkCfg, h0, hk]

end AtlasTMCopy

/-! ===== Solutions.Atlas_tm_gate ===== -/

/-! # Truncating a machine's output

`gateT T g` runs `T` but prints only while tape `g` holds a nonblank cell under
its head, advancing that head once per printed bit. Starting with `m` nonblank
cells, the gated machine prints exactly the first `m` bits of `T`'s output. -/

namespace AtlasTMGate
open Atlas500.B AtlasTMSeq

variable {q s t : ℕ}

def gateT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w m o =>
        match o with
        | none => .step n w m none
        | some b =>
            if reads g = 0 then .step n w m none
            else .step n w (fun k => if k = g then .right else m k) (some b)

/-- `m` nonblank cells at positions `0, …, m-1`. -/
def counter (s : ℕ) (m : ℕ) : ℤ → Fin (s+3) := fun j => if 0 ≤ j ∧ j < m then 1 else 0

theorem counter_lt {m : ℕ} {j : ℕ} (h : j < m) : counter s m (j : ℤ) ≠ 0 := by
  have hc : (0:ℤ) ≤ (j:ℤ) ∧ (j:ℤ) < (m:ℤ) := ⟨by positivity, by exact_mod_cast h⟩
  simp only [counter, if_pos hc]
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]

theorem counter_ge {m : ℕ} {j : ℕ} (h : m ≤ j) : counter s m (j : ℤ) = 0 := by
  simp only [counter]
  rw [if_neg (by push_cast; omega)]

/-- The first `m` bits printed so far, kept in reverse like `revOutput`. -/
def gated (L : Word) (m : ℕ) : Word := ((L.reverse).take m).reverse

theorem gated_length (L : Word) (m : ℕ) : (gated L m).length = min L.length m := by
  simp [gated, Nat.min_comm]

theorem gated_cons_lt {L : Word} {m : ℕ} (h : L.length < m) (b : Bool) :
    gated (b :: L) m = b :: gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  have h2 : (L.reverse ++ [b]).length ≤ m := by simp; omega
  simp only [gated, h1, List.take_of_length_le h2, List.reverse_append, List.reverse_reverse,
    List.take_of_length_le (show L.reverse.length ≤ m by simp; omega)]
  simp

theorem gated_cons_ge {L : Word} {m : ℕ} (h : m ≤ L.length) (b : Bool) :
    gated (b :: L) m = gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  simp only [gated, h1]
  rw [List.take_append_of_le_length (by simpa using h)]

/-- A literal counter is a gauge for `m`. -/
theorem counter_gauge {m : ℕ} (j : ℤ) : (counter s m j = 0 ↔ ¬ (0 ≤ j ∧ j < m)) := by
  simp only [counter]
  by_cases hj : 0 ≤ j ∧ j < (m : ℤ)
  · rw [if_pos hj]
    simp only [hj, not_true, iff_false]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  · rw [if_neg hj]; simp [hj]

/-- A copy of the input is a gauge for `|w|`. -/
theorem inputCells_gauge (w : Word) (j : ℤ) :
    (inputCells s w j = 0 ↔ ¬ (0 ≤ j ∧ j < w.length)) := by
  constructor
  · intro hz hj
    exact inputCells_ne s w j hj.1 hj.2 hz
  · intro hj
    exact inputCells_blank s w j (by by_contra hc; exact hj ⟨by omega, by omega⟩)

/-! ## The gated machine, over a machine placed on a block of tapes

`gateT (remapT σ τ T₀) g` is the machine `T₀`, placed by `σ`, printing only its
first `m` bits. Because `remapT` writes back what it reads on every tape outside
the image of `σ`, the counter tape is never disturbed. -/

variable {t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

structure GateRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (m : ℕ) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (min c.revOutput.length m : ℕ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))
  out : C.revOutput = gated c.revOutput m

theorem rd_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

/-- The gated machine's action, in terms of `T₀`'s. -/
theorem table_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    gateT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              if rd C g = 0 then
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => match τ k with | some a => mv a | none => .stay) none
              else
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => if k = g then .right
                                  else match τ k with | some a => mv a | none => .stay) (some b) := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_gate hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [gateT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)


theorem step_gate_none (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_gate hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

/-- The counter cell under the head is nonblank exactly while bits remain. -/
theorem rd_counter {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (rd C g = 0 ↔ m ≤ c.revOutput.length) := by
  rw [show rd C g = C.cells g (C.head g) from rfl, h.headg, h.cellsg]
  constructor
  · intro hz
    by_contra hlt
    exact hz ⟨by positivity, by push_cast; omega⟩
  · intro hge h1
    have := h1.2
    push_cast at this
    omega

theorem step_gate_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ}
    {c d : Config (mk q s t₂ T₀)} {C : Config (mk q s t (gateT (remapT σ τ T₀) g))}
    (h : GateRel σ τ g m T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ GateRel σ τ g m T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  -- the cells of a step that writes back what it reads are unchanged
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_gate hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    by_cases hlt : c.revOutput.length < m
    · have hne : ¬ (rd C g = 0) := fun hz => absurd ((rd_counter h).mp hz) (by omega)
      refine ⟨{ q := n
                head := fun k => match (if k = g then Move.right else mv' k) with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := b :: C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_neg hne]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, h.head i]
        all_goals (cases mv i <;> rfl)
      · intro i j
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only
        simp only [h.headg, if_true, hdo]
        have hm : min (b :: c.revOutput).length m = min c.revOutput.length m + 1 := by
          simp only [List.length_cons]; omega
        rw [hm]
        push_cast
        ring
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_lt hlt b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
          fun j => keep k j (hw'keep k hk)⟩
    · have hz : rd C g = 0 := (rd_counter h).mpr (by omega)
      refine ⟨{ q := n
                head := fun k => match mv' k with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_pos hz]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
      · intro i j
        dsimp only
        simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only; simp only [hmv'g, h.headg, hdo]
        congr 1
        simp only [List.length_cons]
        omega
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_ge (by omega) b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩

/-- Tapes outside the machine's block and outside the counter are untouched. -/
def GateFrozen (σ : Fin (t₂+1) → Fin (t+1)) (g : Fin (t+1)) {T : Tbl q s t}
    (C D : Config (mk q s t T)) : Prop :=
  ∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j

theorem iter_gate (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ} :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (gateT (remapT σ τ T₀) g))),
      GateRel σ τ g m T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ GateRel σ τ g m T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_gate_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem gate_of_fresh {m : ℕ} (w : Word)
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    GateRel σ τ g m T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, hcellsg, ?_⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; rfl
  · rw [hout]; simp [gated, initial]

/-- An `FP` machine placed on a block of tapes, printing only its first `m` bits. -/
theorem gated_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (m : ℕ) (C : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = (fM w).take m ∧ GateFrozen σ g C D ∧
        D.head g = ((min (fM w).length m : ℕ) : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_gate hτ hτ' hg n _ DL C
    (gate_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput = (fM w).reverse := by
    rw [hmL.out, ← hoM, List.reverse_reverse]
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr, ?_, hrel.cellsg⟩
  · exact step_gate_none hτ hrel (step_liftSym_none hmL hhalt)
  · rw [hrel.out, gated, List.reverse_reverse, hlen, List.reverse_reverse]
  · rw [hrel.headg, hlen, List.length_reverse]

end AtlasTMGate

/-! ===== Solutions.Atlas_tm_pad ===== -/

/-! # Padding an output to a fixed width

`padT` prints `false` once per remaining nonblank cell of the gauge tape `g`, so
a gated run followed by a pad stage prints exactly `m` bits. -/

namespace AtlasTMPad
open Atlas500.B AtlasTMSeq AtlasTMGate

variable {s t : ℕ}

def padT (s t : ℕ) (g : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = g then .right else .stay) (some false)

theorem pad_loop (g : Fin (t+1)) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (padT s t g))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (padT s t g)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.head g = (m : ℤ) ∧ D.revOutput = List.replicate n false ++ C.revOutput ∧
        (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k, k ≠ g → ∀ j, D.cells k j = C.cells k j) ∧
        (∀ j, D.cells g j = C.cells g j) := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by rw [hhead, show p = m by omega], by simp, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      push_cast; omega
    simp only [stepCfg, padT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      have := (hgauge (p : ℤ)).mp hz
      exact this ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := false :: C.revOutput } := by
      simp only [stepCfg, padT, if_neg hne]
      congr 1
      refine cfg_ext rfl ?_ rfl rfl
      funext k
      by_cases hk : k = g <;> simp [hk]
    set C' : Config (mk 0 s t (padT s t g)) :=
      { q := 0
        head := fun k => if k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := false :: C.revOutput } with hC'
    have hkeep : ∀ k j, C'.cells k j = C.cells k j := by
      intro k j
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hm, hout, hh, hc, hcg⟩ := ih (p+1) (by omega) C'
      (by show (if g = g then C.head g + 1 else C.head g) = _; rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by rw [hkeep g j]; exact hgauge j)
    refine ⟨D, ?_, hhalt, hm, ?_, ?_, ?_, ?_⟩
    · simp only [iterCfg, hstep, Option.bind_some]; exact hD
    · rw [hout]
      show List.replicate n false ++ (false :: C.revOutput) = List.replicate (n+1) false ++ _
      rw [show (false :: C.revOutput) = [false] ++ C.revOutput from rfl, ← List.append_assoc,
        ← List.replicate_succ']
    · intro k hk
      rw [hh k hk]
      show (if k = g then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k hk j; rw [hc k hk j, hkeep k j]
    · intro j; rw [hcg j, hkeep g j]

end AtlasTMPad

/-! ===== Solutions.Atlas_tm_tally ===== -/

/-! # Measuring an output with a tape

`tallyT T g` runs `T` but prints nothing: each bit `T` would print instead writes
a nonblank cell on tape `g` and advances that head. After the run, tape `g` is a
gauge for the length of `T`'s output — so the *length* of any `FP` function's
output becomes available to a later stage, which `FP` itself cannot read.

`rewindT` then returns the gauge head to `0`. -/

namespace AtlasTMTally
open Atlas500.B AtlasTMSeq AtlasTMGate

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

/-! ## Output grows by at most one bit per step -/

theorem step_output_le {M : TM} {c d : Config M} (h : stepCfg c = some d) :
    d.revOutput.length ≤ c.revOutput.length + 1 := by
  simp only [stepCfg] at h
  cases hT : M.table c.q (rd c) false with
  | halt => rw [hT] at h; simp at h
  | step n w mv o =>
    rw [hT] at h
    simp only [Option.some.injEq] at h
    subst h
    show (o.toList ++ c.revOutput).length ≤ _
    cases o <;> simp

theorem iter_output_le {M : TM} : ∀ (n : ℕ) (c d : Config M), iterCfg n c = some d →
    d.revOutput.length ≤ c.revOutput.length + n := by
  intro n
  induction n with
  | zero =>
    intro c d h
    simp only [iterCfg, Option.some.injEq] at h
    subst h
    omega
  | succ n ih =>
    intro c d h
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some c' =>
      rw [hs, Option.bind_some] at h
      have h1 := ih c' d h
      have h2 := step_output_le hs
      omega

def tallyT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some _ => .step n (fun k => if k = g then 1 else w k)
                            (fun k => if k = g then .right else mv k) none

structure TallyRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (c.revOutput.length : ℤ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < c.revOutput.length))
  out : C.revOutput = []

theorem rd_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    tallyT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some _ =>
              .step n (fun k => if k = g then 1
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = g then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_tally hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [tallyT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_tally_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_tally hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_tally_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))}
    (h : TallyRel σ τ g T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ TallyRel σ τ g T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσg : ∀ i, σ i ≠ g := by
    intro i hc
    have h1 : τ g = some i := by rw [← hc]; exact hτ i
    rw [hg] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  have hone : (1 : Fin (s+3)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = g then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = g then 1 else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headg, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show ((if j = C.head g then (if g = g then 1 else w' g) else C.cells g j) = 0 ↔ _)
      rw [if_pos rfl, hdo, h.headg]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, hj]
        simp only [hone, false_iff, not_not, List.length_cons]
        exact ⟨by positivity, by push_cast; omega⟩
      · rw [if_neg hj, h.cellsg j]
        simp only [List.length_cons]
        constructor
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          rcases lt_or_eq_of_le (show j ≤ (c.revOutput.length : ℤ) by omega) with h3 | h3
          · exact h3
          · exact absurd h3 hj
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          omega
    · intro k hk hkg
      exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = g then 1 else w' k) else C.cells k j) = C.cells k j
          rw [if_neg hkg]
          exact keep k j (hw'keep k hk)⟩

theorem iter_tally (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))),
      TallyRel σ τ g T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ TallyRel σ τ g T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_tally_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem tally_of_fresh (w : Word) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    TallyRel σ τ g T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; simp [initial]
  · rw [hcellsg j]
    simp only [true_iff]
    intro hc
    have h2 := hc.2
    simp only [initial, List.length_nil, Nat.cast_zero] at h2
    omega

/-- An `FP` machine placed on a block of tapes, measuring its output on tape `g`
instead of printing it. -/
theorem tally_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (C : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head g = ((fM w).length : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < (fM w).length))) ∧ GateFrozen σ g C D ∧
        (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_tally hτ hτ' hg n _ DL C
    (tally_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput.length = (fM w).length := by
    rw [hmL.out, ← hoM, List.length_reverse]
  have hbound : (fM w).length ≤ n := by
    have := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using this
  exact ⟨n, D, le_of_lt hlt, hD, step_tally_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, by rw [hrel.headg, hlen], by rw [← hlen]; exact hrel.cellsg, hfr, hbound⟩

/-! ## Rewinding the gauge head

After a tally the gauge head sits at the right end of the gauge. `rewindT` walks
it back: one step left, then left while the cell is nonblank, then one step right
onto position `0`. -/

def rewindT (s t : ℕ) (g : Fin (t+1)) : Tbl 2 s t := fun i reads _ =>
  match i with
  | 0 => .step 1 reads (fun k => if k = g then .left else .stay) none
  | 1 => if reads g = 0 then .step 2 reads (fun k => if k = g then .right else .stay) none
         else .step 1 reads (fun k => if k = g then .left else .stay) none
  | 2 => .halt

variable {s t : ℕ}

/-- Walking left: from position `q-1`, with the gauge nonblank on `[0, m)` and
`q ≤ m`, state `1` reaches state `2` with the head at `0` in `q+1` steps. -/
theorem rewind_back (g : Fin (t+1)) (m : ℕ) :
    ∀ (p : ℕ), p ≤ m → ∀ (C : Config (mk 2 s t (rewindT s t g))),
      C.q = 1 → C.head g = (p : ℤ) - 1 →
      (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+1) C = some D ∧ stepCfg D = none ∧
        D.head g = 0 ∧ D.revOutput = C.revOutput ∧
        (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  intro p
  induction p with
  | zero =>
    intro _ C hq hhead hgauge
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.1; push_cast at h1; try omega)
    refine ⟨{ q := 2
              head := fun k => if k = g then C.head k + 1 else C.head k
              cells := fun k j => if j = C.head k then rd C k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [iterCfg, stepCfg, hq, rewindT, if_pos hz, Option.bind_some]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    · simp only [stepCfg, rewindT]
      rfl
    · show (if g = g then C.head g + 1 else C.head g) = 0
      rw [if_pos rfl, hhead]
      push_cast
      try ring
    · intro k hk
      show (if k = g then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
  | succ p ih =>
    intro hpm C hq hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      have h1 := (hgauge _).mp hz
      exact h1 ⟨by push_cast; omega, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = g then C.head k - 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, hq]
      simp only [rewindT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := ih (by omega)
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } rfl
      (by show (if g = g then C.head g - 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
    · simp only [iterCfg, hstep, Option.bind_some]; exact hD
    · intro k hk
      rw [hh k hk]
      show (if k = g then C.head k - 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hc k j]
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      rw [hkeep k j]

/-- The whole rewind: from state `0` with the head at the right end of the gauge,
`p+2` steps put it back on position `0`. -/
theorem rewind_run (g : Fin (t+1)) (m p : ℕ) (hp : p ≤ m) (C : Config (mk 2 s t (rewindT s t g)))
    (hq : C.q = 0) (hhead : C.head g = (p : ℤ))
    (hgauge : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+2) C = some D ∧ stepCfg D = none ∧
      D.head g = 0 ∧ D.revOutput = C.revOutput ∧
      (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
      (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
    intro k j
    by_cases hj : j = C.head k
    · rw [if_pos hj, hj]; rfl
    · rw [if_neg hj]
  have hstep : stepCfg C = some
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } := by
    simp only [stepCfg, hq, rewindT]
    refine congrArg some (cfg_ext rfl ?_ rfl rfl)
    funext k
    by_cases hk : k = g <;> simp [hk]
  obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := rewind_back g m p hp
    { q := 1
      head := fun k => if k = g then C.head k - 1 else C.head k
      cells := fun k j => if j = C.head k then rd C k else C.cells k j
      revOutput := C.revOutput } rfl
    (by show (if g = g then C.head g - 1 else C.head g) = _
        rw [if_pos rfl, hhead])
    (fun j => by
      show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
      rw [hkeep g j]; exact hgauge j)
  refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
  · have : p + 2 = 1 + (p+1) := by omega
    rw [this]
    refine iterCfg_add 1 (p+1) C _ D ?_ hD
    simp only [iterCfg, hstep, Option.bind_some]
  · intro k hk
    rw [hh k hk]
    show (if k = g then C.head k - 1 else C.head k) = C.head k
    rw [if_neg hk]
  · intro k j
    rw [hc k j]
    show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
    rw [hkeep k j]

end AtlasTMTally

/-! ===== Solutions.Atlas_tm_record ===== -/

/-! # Recording an output on a tape

`recordT T r` runs `T` but prints nothing: each bit `T` would print is written on
tape `r` as the symbol `sym s b`, and that head advances. After the run, tape `r`
holds `T`'s whole output in exactly the format `initial` gives an input — so
another machine can be started on it.

This is what makes `FP` closed under composition. -/

namespace AtlasTMRecord
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {r : Fin (t+1)}

def recordT (T : Tbl q s t) (r : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some b => .step n (fun k => if k = r then sym s b else w k)
                            (fun k => if k = r then .right else mv k) none

/-- One more bit at the end of a word changes one cell of its tape image. -/
theorem inputCells_snoc (L : Word) (b : Bool) (j : ℤ) :
    inputCells s (L ++ [b]) j = if j = (L.length : ℤ) then sym s b else inputCells s L j := by
  by_cases h0 : j ≥ 0
  · simp only [inputCells, if_pos h0]
    by_cases hj : j = (L.length : ℤ)
    · rw [if_pos hj, hj]
      simp only [Int.toNat_natCast]
      rw [List.getElem?_append_right (by omega)]
      simp
    · rw [if_neg hj]
      by_cases hlt : j.toNat < L.length
      · rw [List.getElem?_append_left hlt]
      · have h1 : (L ++ [b])[j.toNat]? = none := by
          refine List.getElem?_eq_none ?_
          simp only [List.length_append, List.length_singleton]
          omega
        have h2 : L[j.toNat]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]
  · have hj : j ≠ (L.length : ℤ) := by omega
    simp only [inputCells, if_neg h0, if_neg hj]

structure RecordRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (r : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (recordT (remapT σ τ T₀) r))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headr : C.head r = (c.revOutput.length : ℤ)
  cellsr : ∀ j, C.cells r j = inputCells s c.revOutput.reverse j
  out : C.revOutput = []

theorem rd_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    recordT (remapT σ τ T₀) r C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              .step n (fun k => if k = r then sym s b
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = r then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_record hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [recordT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_record_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_record hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_record_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))}
    (h : RecordRel σ τ r T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ RecordRel σ τ r T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ r → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'r : w' r = rd C r := by simp only [hw', hr]
  have hmv'r : mv' r = Move.stay := by simp only [hmv', hr]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσr : ∀ i, σ i ≠ r := by
    intro i hc
    have h1 : τ r = some i := by rw [← hc]; exact hτ i
    rw [hr] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'r]; exact h.headr
    · intro j
      show (if j = C.head r then w' r else C.cells r j) = _
      rw [keep r j hw'r]; exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = r then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = r then sym s b else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headr, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show (if j = C.head r then (if r = r then sym s b else w' r) else C.cells r j) = _
      rw [if_pos rfl, h.headr, hdo]
      have hrev : (b :: c.revOutput).reverse = c.revOutput.reverse ++ [b] := by simp
      rw [hrev, inputCells_snoc, List.length_reverse]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]
        exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [if_neg hkr, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = r then sym s b else w' k) else C.cells k j)
            = C.cells k j
          rw [if_neg hkr]
          exact keep k j (hw'keep k hk)⟩

theorem iter_record (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (recordT (remapT σ τ T₀) r))),
      RecordRel σ τ r T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ RecordRel σ τ r T₀ d D ∧ GateFrozen σ r C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_record_some hτ hτ' hr h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkr => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkr
        obtain ⟨h3, h4⟩ := hfr' k hk hkr
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem record_of_fresh (w : Word) (C : Config (mk q s t (recordT (remapT σ τ T₀) r)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    RecordRel σ τ r T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadr]; simp [initial]
  · rw [hcellsr j]
    simp only [initial, List.reverse_nil, inputCells]
    by_cases h0 : j ≥ 0
    · rw [if_pos h0]
      simp
    · rw [if_neg h0]

/-- An `FP` machine placed on a block of tapes, writing its output on tape `r` in
the format a machine's input tape has. -/
theorem record_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {r : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hr : τ r = none)
    (C : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head r = ((fM w).length : ℤ) ∧ (∀ j, D.cells r j = inputCells s (fM w) j) ∧
        GateFrozen σ r C D ∧ (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_record hτ hτ' hr n _ DL C
    (record_of_fresh w C hq hout hhead hin hblank hheadr hcellsr) hDL
  have hrev : DL.revOutput.reverse = fM w := by rw [hmL.out, hoM]
  have hbound : (fM w).length ≤ n := by
    have h1 := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using h1
  refine ⟨n, D, le_of_lt hlt, hD, step_record_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, ?_, fun j => ?_, hfr, hbound⟩
  · rw [hrel.headr, ← hrev, List.length_reverse]
  · rw [hrel.cellsr j, hrev]

end AtlasTMRecord

/-! ===== Solutions.Atlas_tm_emit ===== -/

/-! # Printing without reading: constants, and one bit per gauge cell -/

namespace AtlasTMEmit
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {s t : ℕ}

/-! ## A constant word -/

def constT (v : Word) (s t : ℕ) : Tbl v.length s t := fun i reads _ =>
  if h : i.val < v.length then .step ⟨i.val+1, by omega⟩ reads (fun _ => .stay) (some v[i.val])
  else .halt

theorem const_loop (v : Word) :
    ∀ (d p : ℕ), p + d = v.length → ∀ (C : Config (mk v.length s t (constT v s t))),
      C.q.val = p → C.revOutput = (v.take p).reverse →
      ∃ D : Config (mk v.length s t (constT v s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = v.reverse := by
  intro d
  induction d with
  | zero =>
    intro p hp C hq hout
    refine ⟨C, rfl, ?_, ?_⟩
    · simp only [stepCfg, constT]
      rw [dif_neg (show ¬ C.q.val < v.length by omega)]
    · rw [hout, show p = v.length by omega, List.take_length]
  | succ d ih =>
    intro p hp C hq hout
    have hlt : C.q.val < v.length := by omega
    have hstep : stepCfg C = some
        { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
          head := C.head
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := v[C.q.val] :: C.revOutput } := by
      simp only [stepCfg, constT]
      rw [dif_pos hlt]
      refine congrArg some (cfg_ext rfl rfl rfl rfl)
    obtain ⟨D, hD, hhalt, hvout⟩ := ih (p+1) (by omega)
      { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
        head := C.head
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := v[C.q.val] :: C.revOutput } (by show C.q.val + 1 = p + 1; rw [hq])
      (by
        show v[C.q.val] :: C.revOutput = (v.take (p+1)).reverse
        rw [hout, List.take_add_one, List.reverse_append]
        simp only [List.getElem?_eq_getElem (show p < v.length by omega)]
        simp [hq])
    exact ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, hvout⟩

theorem fp_const (v : Word) : FP (fun _ => v) := by
  refine ⟨mk v.length 0 0 (constT v 0 0), v.length + 1, 0, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := const_loop (s := 0) (t := 0) v v.length 0 (by omega)
    (initial (mk v.length 0 0 (constT v 0 0)) w) (by simp [initial]) (by simp [initial])
  have hsim := sim_of_iter (mk v.length 0 0 (constT v 0 0)) v.length _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout, List.reverse_reverse] at hsim
  have hfuel : v.length + 1 ≤ polyBound (v.length+1) 0 w.length := by
    simp [polyBound]
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

/-! ## One bit per remaining gauge cell -/

def emitT (s t : ℕ) (g : Fin (t+1)) (b : Bool) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = g then .right else .stay) (some b)

theorem emit_loop (g : Fin (t+1)) (b : Bool) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (emitT s t g b))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (emitT s t g b)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate n b ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by simp⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.2; push_cast at h1; omega)
    simp only [stepCfg, emitT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := b :: C.revOutput } := by
      simp only [stepCfg, emitT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := b :: C.revOutput }
      (by show (if g = g then C.head g + 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    show List.replicate n b ++ ((Option.some b).toList ++ C.revOutput)
      = List.replicate (n+1) b ++ _
    rw [show (Option.some b).toList = [b] from rfl, ← List.append_assoc,
      ← List.replicate_succ']

end AtlasTMEmit

/-! ===== Solutions.Atlas_tm_mul ===== -/

/-! # A loop: one pass over a gauge for each cell of another gauge

`mulT g1 g2` prints `|g2|` marks for each cell of `g1`, rewinding `g2` between
passes, so it prints `|g1| * |g2|` marks in all. This is the first gadget whose
control flow returns to an earlier state. -/

namespace AtlasTMMul
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMEmit

variable {s t : ℕ}

/-- State 0 tests the outer gauge, state 1 prints one mark per inner-gauge cell,
state 2 walks the inner gauge back; then the outer gauge advances and state 0 is
entered again. -/
def mulT (s t : ℕ) (g1 g2 : Fin (t+1)) : Tbl 2 s t := fun i reads _ =>
  if i.val = 0 then
    (if reads g1 = 0 then .halt
     else .step 1 reads (fun _ => .stay) none)
  else if i.val = 1 then
    (if reads g2 = 0 then .step 2 reads (fun k => if k = g2 then .left else .stay) none
     else .step 1 reads (fun k => if k = g2 then .right else .stay) (some true))
  else
    (if reads g2 = 0 then
        .step 0 reads (fun k => if k = g1 then .right else if k = g2 then .right else .stay) none
     else .step 2 reads (fun k => if k = g2 then .left else .stay) none)

variable {g1 g2 : Fin (t+1)}

theorem keep (C : Config (mk 2 s t (mulT s t g1 g2))) (k : Fin (t+1)) (j : ℤ) :
    (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
  by_cases hj : j = C.head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

/-! ## The printing pass -/

theorem mul_emit (m2 : ℕ) :
    ∀ (n p : ℕ), p + n = m2 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 1 → C.head g2 = (p : ℤ) →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg n C = some D ∧ D.q.val = 1 ∧ D.head g2 = (m2 : ℤ) ∧
        (∀ k, k ≠ g2 → D.head k = C.head k) ∧
        (∀ k j, D.cells k j = C.cells k j) ∧
        D.revOutput = List.replicate n true ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hq hhead hgauge
    exact ⟨C, rfl, hq, by rw [hhead, show p = m2 by omega], fun k _ => rfl, fun k j => rfl, by simp⟩
  | succ n ih =>
    intro p hp C hq hhead hgauge
    have hne : rd C g2 ≠ 0 := by
      rw [show rd C g2 = C.cells g2 (C.head g2) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = g2 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := true :: C.revOutput } := by
      simp only [stepCfg, mulT]
      rw [if_neg (show ¬ C.q.val = 0 by omega), if_pos hq, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g2 <;> simp [hk]
    obtain ⟨D, hD, hq', hhead', hheadk, hcells, hout⟩ := ih (p+1) (by omega)
      { q := 1
        head := fun k => if k = g2 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := true :: C.revOutput } rfl
      (by show (if g2 = g2 then C.head g2 + 1 else C.head g2) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g2 then rd C g2 else C.cells g2 j) = 0 ↔ _)
        rw [keep C g2 j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hq', hhead', ?_, ?_, ?_⟩
    · intro k hk
      rw [hheadk k hk]
      show (if k = g2 then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hcells k j]
      exact keep C k j
    · rw [hout]
      show List.replicate n true ++ ((Option.some true).toList ++ C.revOutput)
        = List.replicate (n+1) true ++ _
      rw [show (Option.some true).toList = [true] from rfl, ← List.append_assoc,
        ← List.replicate_succ']

/-! ## Walking the inner gauge back -/

theorem mul_rewind (m2 : ℕ) :
    ∀ (n : ℕ), n ≤ m2 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 2 → C.head g2 = (n : ℤ) - 1 →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg n C = some D ∧ D.q.val = 2 ∧ D.head g2 = -1 ∧
        (∀ k, k ≠ g2 → D.head k = C.head k) ∧
        (∀ k j, D.cells k j = C.cells k j) ∧ D.revOutput = C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro _ C hq hhead _
    exact ⟨C, rfl, hq, by rw [hhead]; simp, fun k _ => rfl, fun k j => rfl, rfl⟩
  | succ n ih =>
    intro hn C hq hhead hgauge
    have hne : rd C g2 ≠ 0 := by
      rw [show rd C g2 = C.cells g2 (C.head g2) from rfl, hhead]
      intro hz
      refine (hgauge _).mp hz ⟨by push_cast; omega, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 2
          head := fun k => if k = g2 then C.head k - 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, mulT]
      rw [if_neg (show ¬ C.q.val = 0 by omega), if_neg (show ¬ C.q.val = 1 by omega), if_neg hne]
      refine congrArg some (cfg_ext ?_ ?_ rfl rfl)
      · exact Fin.val_injective (by simpa using hq.symm)
      · funext k
        by_cases hk : k = g2 <;> simp [hk]
    obtain ⟨D, hD, hq', hhead', hheadk, hcells, hout⟩ := ih (by omega)
      { q := 2
        head := fun k => if k = g2 then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } rfl
      (by show (if g2 = g2 then C.head g2 - 1 else C.head g2) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g2 then rd C g2 else C.cells g2 j) = 0 ↔ _)
        rw [keep C g2 j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hq', hhead', ?_, ?_, hout⟩
    · intro k hk
      rw [hheadk k hk]
      show (if k = g2 then C.head k - 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hcells k j]
      exact keep C k j

/-! ## The outer loop -/

theorem mul_loop (hne12 : g1 ≠ g2) (m1 m2 : ℕ) :
    ∀ (n p : ℕ), p + n = m1 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 0 → C.head g1 = (p : ℤ) → C.head g2 = 0 →
      (∀ j, (C.cells g1 j = 0 ↔ ¬ (0 ≤ j ∧ j < m1))) →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg (n * (2*m2+3)) C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate (n*m2) true ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hq hh1 hh2 hg1 hg2
    refine ⟨C, by simp [iterCfg], ?_, by simp⟩
    have hz : rd C g1 = 0 := by
      rw [show rd C g1 = C.cells g1 (C.head g1) from rfl, hh1]
      exact (hg1 (p : ℤ)).mpr (by push_cast; omega)
    simp only [stepCfg, mulT, if_pos hq, if_pos hz]
  | succ n ih =>
    intro p hp C hq hh1 hh2 hg1 hg2
    -- enter the body
    have hz : rd C g1 ≠ 0 := by
      rw [show rd C g1 = C.cells g1 (C.head g1) from rfl, hh1]
      intro hc
      exact (hg1 (p : ℤ)).mp hc ⟨by positivity, by push_cast; omega⟩
    set C1 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 1
        head := C.head
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } with hC1
    have hstep0 : stepCfg C = some C1 := by
      simp only [stepCfg, mulT, if_pos hq, if_neg hz, hC1]
      exact congrArg some (cfg_ext rfl rfl rfl rfl)
    have hcellsC1 : ∀ k j, C1.cells k j = C.cells k j := fun k j => keep C k j
    -- the printing pass
    obtain ⟨C2, hC2, hq2, hh2', hheadk2, hcells2, hout2⟩ :=
      mul_emit (g1 := g1) (g2 := g2) m2 m2 0 (by omega) C1 rfl
        (by show C1.head g2 = _; rw [hC1]; exact hh2)
        (fun j => by rw [hcellsC1 g2 j]; exact hg2 j)
    -- leave the printing pass
    have hz2 : rd C2 g2 = 0 := by
      rw [show rd C2 g2 = C2.cells g2 (C2.head g2) from rfl, hh2', hcells2 g2 _, hcellsC1 g2 _]
      exact (hg2 (m2 : ℤ)).mpr (by push_cast; omega)
    set C3 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 2
        head := fun k => if k = g2 then C2.head k - 1 else C2.head k
        cells := fun k j => if j = C2.head k then rd C2 k else C2.cells k j
        revOutput := C2.revOutput } with hC3
    have hstep2 : stepCfg C2 = some C3 := by
      simp only [stepCfg, mulT, hC3]
      rw [if_neg (show ¬ C2.q.val = 0 by omega), if_pos hq2, if_pos hz2]
      refine congrArg some (cfg_ext ?_ ?_ rfl rfl)
      · exact Fin.val_injective (by simp)
      · funext k
        by_cases hk : k = g2 <;> simp [hk]
    have hcellsC3 : ∀ k j, C3.cells k j = C.cells k j := by
      intro k j
      show (if j = C2.head k then rd C2 k else C2.cells k j) = _
      rw [keep C2 k j, hcells2 k j, hcellsC1 k j]
    -- walk back
    obtain ⟨C4, hC4, hq4, hh4, hheadk4, hcells4, hout4⟩ :=
      mul_rewind (g1 := g1) (g2 := g2) m2 m2 (le_refl _) C3 rfl
        (by
          show (if g2 = g2 then C2.head g2 - 1 else C2.head g2) = _
          rw [if_pos rfl, hh2'])
        (fun j => by rw [hcellsC3 g2 j]; exact hg2 j)
    -- leave the walk, advancing the outer gauge
    have hz4 : rd C4 g2 = 0 := by
      rw [show rd C4 g2 = C4.cells g2 (C4.head g2) from rfl, hh4, hcells4 g2 _, hcellsC3 g2 _]
      exact (hg2 (-1 : ℤ)).mpr (by omega)
    set C5 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 0
        head := fun k => if k = g1 then C4.head k + 1 else if k = g2 then C4.head k + 1 else C4.head k
        cells := fun k j => if j = C4.head k then rd C4 k else C4.cells k j
        revOutput := C4.revOutput } with hC5
    have hstep4 : stepCfg C4 = some C5 := by
      simp only [stepCfg, mulT, hC5]
      rw [if_neg (show ¬ C4.q.val = 0 by omega), if_neg (show ¬ C4.q.val = 1 by omega), if_pos hz4]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g1
      · simp [hk]
      · by_cases hk2 : k = g2 <;> simp [hk, hk2]
    have hcellsC5 : ∀ k j, C5.cells k j = C.cells k j := by
      intro k j
      show (if j = C4.head k then rd C4 k else C4.cells k j) = _
      rw [keep C4 k j, hcells4 k j, hcellsC3 k j]
    -- the body took 2*m2+3 steps
    have hbody : iterCfg (2*m2+3) C = some C5 := by
      have e1 : iterCfg 1 C = some C1 := by simp only [iterCfg, hstep0]; rfl
      have e2 : iterCfg 1 C2 = some C3 := by simp only [iterCfg, hstep2]; rfl
      have e3 : iterCfg 1 C4 = some C5 := by simp only [iterCfg, hstep4]; rfl
      have h12 := iterCfg_add 1 m2 C C1 C2 e1 hC2
      have h123 := iterCfg_add (1+m2) 1 C C2 C3 h12 e2
      have h1234 := iterCfg_add (1+m2+1) m2 C C3 C4 h123 hC4
      have h5 := iterCfg_add (1+m2+1+m2) 1 C C4 C5 h1234 e3
      rwa [show 1+m2+1+m2+1 = 2*m2+3 by ring] at h5
    -- recurse
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega) C5 rfl
      (by
        show (if g1 = g1 then C4.head g1 + 1 else _) = _
        rw [if_pos rfl, hheadk4 g1 hne12]
        show (if g1 = g2 then C2.head g1 - 1 else C2.head g1) + 1 = _
        rw [if_neg hne12, hheadk2 g1 hne12]
        show C.head g1 + 1 = _
        rw [hh1]; push_cast; ring)
      (by
        show (if g2 = g1 then C4.head g2 + 1 else if g2 = g2 then C4.head g2 + 1 else _) = _
        rw [if_neg (fun hc => hne12 hc.symm), if_pos rfl, hh4]; norm_num)
      (fun j => by rw [hcellsC5 g1 j]; exact hg1 j)
      (fun j => by rw [hcellsC5 g2 j]; exact hg2 j)
    refine ⟨D, ?_, hhalt, ?_⟩
    · have := iterCfg_add (2*m2+3) (n * (2*m2+3)) C C5 D hbody hD
      rwa [show 2*m2+3 + n*(2*m2+3) = (n+1)*(2*m2+3) by ring] at this
    · rw [hout]
      show List.replicate (n*m2) true ++ C5.revOutput = _
      rw [show C5.revOutput = C4.revOutput from rfl, hout4]
      show List.replicate (n*m2) true ++ C2.revOutput = _
      rw [hout2]
      show List.replicate (n*m2) true ++ (List.replicate m2 true ++ C1.revOutput) = _
      rw [show C1.revOutput = C.revOutput from rfl, ← List.append_assoc,
        ← List.replicate_add]
      congr 2
      ring

end AtlasTMMul

/-! ===== Solutions.Atlas_fp_mul ===== -/

/-! # Multiplying two measured lengths

`FP f → FP g → FP (fun w => unary ((f w).length * (g w).length))`: the two
lengths are tallied on two gauges and the loop gadget prints one mark for each
pair of cells. With it, every polynomial length bound becomes constructible. -/

namespace AtlasFPMul
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMTally AtlasTMRecord AtlasTMMul

theorem fp_unary_mul (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length * (h w).length)) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 3 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+2+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+2 ≤ k.val ∧ k.val - (tf+2) < th+1 then some ⟨k.val - (tf+2), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+3, by omega⟩ with hgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+2 ≤ (σh i).val ∧ (σh i).val - (tf+2) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]; rw [dif_neg (by simp)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]; rw [dif_neg (by simp; omega)]
  have hvals : ∀ i : Fin (tf+1), (σf i).val ≤ tf := fun i => by
    simp only [hσf]; have := i.isLt; omega
  have hvalsh : ∀ i : Fin (th+1), tf+2 ≤ (σh i).val ∧ (σh i).val ≤ tf+th+2 := fun i => by
    simp only [hσh]; have := i.isLt; omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by simp only [hrdef, Ne, Fin.ext_iff]; simp
  have hg0 : g ≠ 0 := by simp only [hgdef, Ne, Fin.ext_iff]; simp
  have hσh0ne : σh 0 ≠ 0 := by simp only [hσh, Ne, Fin.ext_iff]; simp
  have hrg : r ≠ g := by
    simp only [hrdef, hgdef, Ne, Fin.ext_iff]; simp; omega
  have hrσh0 : r ≠ σh 0 := by
    simp only [hrdef, hσh, Ne, Fin.ext_iff]; simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]; simp; omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), σh i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp at hv
  have hσhnesh0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt; omega
  have hσfσh : ∀ (i : Fin (tf+1)) (j : Fin (th+1)), σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt; omega
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt; omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt; omega
  have hσhr : ∀ i, σh i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hrdef] at hv
    omega
  -- the stages
  set Ttf : Tbl Mf.states s t :=
    tallyT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) r with hTtf
  set Tth : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTth
  set I1 : Tbl (2+1+Mf.states) s t := seqT (copyT s t (σh 0)) Ttf with hI1
  set I2 : Tbl (2+1+Mf.states+1+2) s t := seqT I1 (rewindT s t r) with hI2
  set I3 : Tbl (2+1+Mf.states+1+2+1+Mh.states) s t := seqT I2 Tth with hI3
  set I4 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2) s t := seqT I3 (rewindT s t g) with hI4
  refine ⟨mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+2) s t (seqT I4 (mulT s t r g)),
    5*Bf + 2*Bh + 2*Bf*Bh + 14, kf + kh + 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: tally the first machine's output on the first gauge
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hgaugef, hfrf, hlenf⟩ :=
    tally_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hrf
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σf 0) j = inputCells s w j; rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) (hσfne0 i hi) (hσfσh i 0) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show c₀.head r = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells r j = 0
        rw [hother r hr0 hrσh0 j]
        exact initial_cells_zero _ w hr0 j)
  -- stage 3: rewind the first gauge
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf]) hgaugef
  -- what stages 2 and 3 leave outside the first machine's block
  have hfroz23 : ∀ (k : Fin (t+1)), (∀ i, σf i ≠ k) → k ≠ r →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkr
    obtain ⟨h1, h2⟩ := hfrf k hk hkr
    exact ⟨by rw [hheadr' k hkr]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: tally the second machine's output on the second gauge
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σh i) = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σh 0) j = inputCells s w j
        rw [(hfroz23 (σh 0) (fun j => hσfσh j 0) (hσhr 0)).2 j]
        exact hcellsp j)
      (fun i hi j => by
        show Dr.cells (σh i) j = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).2 j,
          hother (σh i) (hσhne0 i) (hσhnesh0 i hi) j]
        exact initial_cells_zero _ w (hσhne0 i) j)
      (by
        show Dr.head g = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).1, hhead₀])
      (fun j => by
        show Dr.cells g j = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).2 j, hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- stage 5: rewind the second gauge
  obtain ⟨Dg, hDg, hhaltg, hheadg, houtg, hheadg', hcellsg⟩ :=
    rewind_run (s := s) g (h w).length (h w).length (le_refl _)
      ⟨0, Dh.head, Dh.cells, []⟩ rfl (by show Dh.head g = _; rw [hheadh]) hgaugeh
  -- the first gauge, after stages 4 and 5
  have hfirst : Dg.head r = 0 ∧ ∀ j, (Dg.cells r j = 0 ↔ ¬ (0 ≤ j ∧ j < (f w).length)) := by
    obtain ⟨h1, h2⟩ := hfrh r (fun i => hσhr i) hrg
    constructor
    · rw [hheadg' r (fun hc => hrg hc), h1]
      show Dr.head r = 0
      exact hheadr
    · intro j
      rw [hcellsg r j, h2 j]
      show (Dr.cells r j = 0 ↔ _)
      rw [hcellsr r j]
      exact hgaugef j
  -- stage 6: the loop
  obtain ⟨Dm, hDm, hhaltm, houtm⟩ :=
    mul_loop (s := s) (g1 := r) (g2 := g) hrg (f w).length (h w).length (f w).length 0 (by omega)
      ⟨0, Dg.head, Dg.cells, []⟩ rfl (by show Dg.head r = _; exact hfirst.1)
      (by show Dg.head g = _; rw [hheadg]) (fun j => hfirst.2 j)
      (fun j => by
        show (Dg.cells g j = 0 ↔ _)
        rw [hcellsg g j]
        exact hgaugeh j)
  have hsimm : sim (mk 2 s t (mulT s t r g)) ((f w).length * (2*(h w).length+3) + 1) zeros
      (⟨0, Dg.head, Dg.cells, []⟩ : Config (mk 2 s t (mulT s t r g)))
      = some (unary ((f w).length * (h w).length)) := by
    have hfin := sim_of_iter (mk 2 s t (mulT s t r g)) _ _ Dm hDm 1 _ (sim_halt hhaltm 0)
    rw [houtm] at hfin
    simpa [unary, List.reverse_replicate] using hfin
  -- chaining the handovers
  have hinit1 : (initial (mk (2+1+Mf.states) s t I1) w)
      = lift₁ (T₂ := Ttf) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Df) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Ttf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Ttf) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Ttf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mf.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk (2+1+Mf.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2))
      (initial (mk (2+1+Mf.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) (lift₂ (T₁ := copyT s t (σh 0)) Df))
        = some (lift₂ (T₁ := I1) (⟨0, Df.head, Df.cells, []⟩ :
            Config (mk 2 s t (rewindT s t r)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Df) = none from halted_lift₂ hhaltf,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Df).revOutput = [] from houtf]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w)
      = lift₁ (T₂ := Tth) (initial (mk (2+1+Mf.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) = some (lift₂ (T₁ := I2) Dh) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Tth) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Tth) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ :
            Config (mk Mh.states s t Tth))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun4 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = some (lift₂ (T₁ := I3) Dg) := by
    rw [hinit4]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun3
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := I2) Dh))
        = some (lift₂ (T₁ := I3) (⟨0, Dh.head, Dh.cells, []⟩ :
            Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I2) Dh) = none from halted_lift₂ hhalth, Option.bind_some]
      rw [show (lift₂ (T₁ := I2) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I3) ((h w).length+2) _ Dg hDg
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit5 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+2) s t
      (seqT I4 (mulT s t r g))) w)
      = lift₁ (T₂ := mulT s t r g)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I4) (T₂ := mulT s t r g)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (lift₂ Dg) hrun4 (halted_lift₂ hhaltg) ((f w).length * (2*(h w).length+3) + 1)
      (unary ((f w).length * (h w).length)) hsimm
  rw [← hinit5] at hfinal
  rw [show (lift₂ (T₁ := I3) Dg).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := I3) Dg).revOutput = [] by
      show Dg.revOutput = []
      rw [houtg]]
    rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
      +((f w).length * (2*(h w).length+3) + 1)
      ≤ polyBound (5*Bf + 2*Bh + 2*Bf*Bh + 14) (kf + kh + 1) w.length := by
    set n := w.length with hn
    set K := kf + kh + 1 with hK
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n+1)^kh ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have h4 : (n+1)^kf * (n+1)^kh ≤ (n+1)^K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hfl : (f w).length ≤ Bf * (n+1)^kf := le_trans hlenf hnf
    have hhl : (h w).length ≤ Bh * (n+1)^kh := le_trans hlenh hnh
    have hprod : (f w).length * (2*(h w).length+3)
        ≤ 2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf) := by
      calc (f w).length * (2*(h w).length+3)
          ≤ (Bf * (n+1)^kf) * (2*(Bh * (n+1)^kh)+3) := Nat.mul_le_mul hfl (by omega)
        _ = 2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf) := by ring
    simp only [polyBound]
    have e1 := Nat.mul_le_mul_left Bf h1
    have e2 := Nat.mul_le_mul_left Bh h2
    have e3 := Nat.mul_le_mul_left 14 h3
    have e4 := Nat.mul_le_mul_left (2*(Bf*Bh)) h4
    have e5 := Nat.mul_le_mul_left 3 e1
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hnh' : nh ≤ Bh * (n+1)^kh := hnh
    have hgoal : 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
        +((f w).length * (2*(h w).length+3) + 1)
        ≤ 14*(n+1) + 2*(Bf*(n+1)^kf) + 2*(Bh*(n+1)^kh)
          + (2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf)) := by omega
    calc 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
          +((f w).length * (2*(h w).length+3) + 1)
        ≤ 14*(n+1) + 2*(Bf*(n+1)^kf) + 2*(Bh*(n+1)^kh)
          + (2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf)) := hgoal
      _ ≤ 14*(n+1)^K + 2*(Bf*(n+1)^K) + 2*(Bh*(n+1)^K)
          + (2*(Bf*Bh)*(n+1)^K + 3*(Bf*(n+1)^K)) := by omega
      _ = (5*Bf + 2*Bh + 2*Bf*Bh + 14) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPMul

/-! ===== Solutions.Atlas_fp_concat ===== -/

/-! # `FP` is closed under concatenation of outputs

Given machines for `f` and `g`, one machine prints `f w` and then `g w`: it first
copies its input to a spare tape, runs the first machine on tape `0`, and then
runs the second machine on the spare copy. -/

namespace AtlasFPConcat
open Atlas500.B AtlasTMSeq AtlasTMCopy

theorem fp_concat (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => f w ++ g w) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mg, Bg, kg, hgr⟩ := hg
  set s := max Mf.symbols Mg.symbols with hs
  set tf := Mf.tapes with htf
  set tg := Mg.tapes with htg
  set t := tf + tg + 2 with ht
  set spare : Fin (t+1) := ⟨tf+1, by omega⟩ with hspare
  have hspare0 : spare ≠ 0 := by
    simp only [hspare, Ne, Fin.ext_iff]
    simp
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if h : k.val < tf+1 then some ⟨k.val, h⟩ else none with hτfdef
  set σg : Fin (tg+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσg
  set τg : Fin (t+1) → Option (Fin (tg+1)) :=
    fun k => if h : tf+1 ≤ k.val ∧ k.val - (tf+1) < tg+1 then some ⟨k.val - (tf+1), h.2⟩ else none
    with hτgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτg : ∀ i, τg (σg i) = some i := by
    intro i
    have h : tf+1 ≤ (σg i).val ∧ (σg i).val - (tf+1) < tg+1 := by
      simp only [hσg]; exact ⟨by omega, by simp; omega⟩
    simp only [hτgdef, dif_pos h]
    simp [hσg, Fin.ext_iff]
  have hτg' : ∀ k a, τg k = some a → σg a = k := by
    intro k a hk
    simp only [hτgdef] at hk
    split at hk
    · rename_i h
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσg, Fin.ext_iff]
      omega
    · simp at hk
  -- the three stages
  set Tf : Tbl Mf.states s t := remapT σf τf (liftSymT (le_max_left Mf.symbols Mg.symbols) Mf.table)
    with hTf
  set Tg : Tbl Mg.states s t := remapT σg τg (liftSymT (le_max_right Mf.symbols Mg.symbols) Mg.table)
    with hTg
  set I : Tbl (2+1+Mf.states) s t := seqT (copyT s t spare) Tf with hI
  refine ⟨mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg), Bf + Bg + 7, max kf kg + 1, fun w => ?_⟩
  -- stage 0: copy the input
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hspare0 w
  -- the composite starts where the copier starts
  have hinit₁ : (initial (mk (2+1+Mf.states) s t I) w)
      = lift₁ (T₂ := Tf) (initial (mk 2 s t (copyT s t spare)) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hinit₂ : (initial (mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg)) w)
      = lift₁ (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  -- stage 1: run the machine for `f` on tape 0
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσgspare : σg 0 = spare := by apply Fin.val_injective; simp [hσg, hspare]
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hfrf⟩ :=
    foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mg.symbols) hτf hτf'
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by
        show c₀.head (σf i) = 0
        rw [hhead₀])
      (fun j => by
        show c₀.cells (σf 0) j = inputCells s w j
        rw [hσf0]
        exact hcell0 j)
      (fun i hi j => by
        have h1 : σf i ≠ 0 := by
          intro hc
          refine hi (Fin.val_injective ?_)
          have hv := congrArg Fin.val hc
          simpa [hσf] using hv
        have h2 : σf i ≠ spare := by
          simp only [hσf, hspare, Ne, Fin.ext_iff]
          have := i.isLt
          omega
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) h1 h2 j, initial_cells_zero _ w h1 j])
  -- tapes beyond the first machine's block are untouched
  have hfrozen : ∀ (kk : Fin (t+1)), tf+1 ≤ kk.val →
      Df.head kk = c₀.head kk ∧ ∀ j, (Df.cells kk j).val = (c₀.cells kk j).val := by
    intro kk hk
    refine hfrf kk (fun i hc => ?_)
    have hv := congrArg Fin.val hc
    simp only [hσf] at hv
    have := i.isLt
    omega
  have hσgval : ∀ i : Fin (tg+1), tf+1 ≤ (σg i).val := by
    intro i; simp only [hσg]; omega
  have hσg0 : ∀ i : Fin (tg+1), σg i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσg] at hv
    simp at hv
  have hσgsp : ∀ i : Fin (tg+1), i ≠ 0 → σg i ≠ spare := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσg, hspare] at hv
    simp only [Fin.val_zero]
    omega
  -- stage 2: run the machine for `g` on the spare copy
  obtain ⟨ng, Dg, hng, hDg, hhaltg, houtg, -⟩ :=
    foreign_run (M := Mg) (fM := g) hgr (le_max_right Mf.symbols Mg.symbols) hτg hτg'
      ⟨0, Df.head, Df.cells, []⟩ w rfl rfl
      (fun i => by
        show Df.head (σg i) = 0
        rw [(hfrozen (σg i) (hσgval i)).1, hhead₀])
      (fun j => by
        show Df.cells (σg 0) j = inputCells s w j
        refine Fin.val_injective ?_
        rw [(hfrozen (σg 0) (hσgval 0)).2 j, hσgspare, hcellsp j])
      (fun i hi j => by
        show Df.cells (σg i) j = 0
        refine Fin.val_injective ?_
        rw [(hfrozen (σg i) (hσgval i)).2 j, hother (σg i) (hσg0 i) (hσgsp i hi) j,
          initial_cells_zero _ w (hσg0 i) j])
  have hsimg : sim (mk Mg.states s t Tg) (ng+1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk Mg.states s t Tg)) = some (g w) := by
    rw [← houtg]
    exact sim_of_iter _ ng _ _ hDg 1 _ (sim_halt hhaltg 0)
  -- the first two stages, as a run of the inner composite
  have hI_run : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I) w)
      = some (lift₂ (T₁ := copyT s t spare) Df) := by
    rw [hinit₁]
    have h1 := iter_lift₁ (T₂ := Tf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) c₀)
        = some (lift₂ (T₁ := copyT s t spare)
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t spare) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  -- all three stages
  have hfinal := seq_run (T₁ := I) (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w)
      (2*w.length+2+1+nf) (lift₂ Df) hI_run (halted_lift₂ hhaltf) (ng+1) (g w) hsimg
  rw [← hinit₂] at hfinal
  have hout : (lift₂ (T₁ := copyT s t spare) Df).revOutput.reverse = f w := houtf
  rw [hout] at hfinal
  -- pad the clock
  have hfuel : 2*w.length+2+1+nf+1+(ng+1)
      ≤ polyBound (Bf + Bg + 7) (max kf kg + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (w.length+1)^kg ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hng' : ng ≤ Bg * (w.length+1)^kg := hng
    simp only [polyBound]
    calc 2*w.length+2+1+nf+1+(ng+1) ≤ 7*(w.length+1) + nf + ng := by omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^kf + Bg*(w.length+1)^kg := by
          have := Nat.mul_le_mul_left 7 h3
          omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^(max kf kg + 1)
            + Bg*(w.length+1)^(max kf kg + 1) := by
          have := Nat.mul_le_mul_left Bf h1
          have := Nat.mul_le_mul_left Bg h2
          omega
      _ = (Bf + Bg + 7) * (w.length+1)^(max kf kg + 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPConcat

/-! ===== Solutions.Atlas_fp_pack ===== -/

/-! # Building structured inputs

A reduction has to hand the next machine a *tuple*, and `tuple` needs each
field's length in unary — a quantity the model cannot read off an output stream.
`fp_unary_len` supplies it by tallying the output on a gauge tape and then
printing one `true` per gauge cell; `fp_frame` and `fp_tuple2` follow. -/

namespace AtlasFPPack
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMEmit AtlasFPConcat

theorem fp_unary_len (f : Word → Word) (hf : FP f) : FP (fun w => unary (f w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  set s := Mf.symbols with hs
  set tf := Mf.tapes with htf
  set t := tf + 1 with ht
  set g : Fin (t+1) := ⟨tf+1, by omega⟩ with hgdef
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hgf : τf g = none := by
    simp only [hτfdef, hgdef]
    rw [dif_neg (by simp)]
  have hg0 : g ≠ 0 := by
    simp only [hgdef, Ne, Fin.ext_iff]
    simp
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  set Th : Tbl Mf.states s t :=
    tallyT (remapT σf τf (liftSymT (le_refl Mf.symbols) Mf.table)) g with hTh
  set I1 : Tbl (Mf.states+1+2) s t := seqT Th (rewindT s t g) with hI1
  refine ⟨mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true)), 3*Bf + 5, max kf 1,
    fun w => ?_⟩
  -- stage 1: measure the output of `f` on the gauge tape
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hgaugef, -, hlenf⟩ :=
    tally_foreign_run (M := Mf) (fM := f) hfr (le_refl Mf.symbols) hτf hτf' hgf
      (initial (mk Mf.states s t Th) w) w rfl rfl
      (fun i => by simp [initial])
      (fun j => by rw [hσf0]; exact inputCells_eq (mk Mf.states s t Th) w j)
      (fun i hi j => initial_cells_zero _ w (hσfne0 i hi) j)
      (by simp [initial])
      (fun j => initial_cells_zero _ w hg0 j)
  -- stage 2: rewind the gauge head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, -, hcellsr⟩ :=
    rewind_run (s := s) g (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head g = _; rw [hheadf]) hgaugef
  -- stage 3: one `true` per gauge cell
  obtain ⟨De, hDe, hhalte, houte⟩ :=
    emit_loop (s := s) g true (f w).length (f w).length 0 (by omega)
      ⟨0, Dr.head, Dr.cells, []⟩ (by show Dr.head g = _; rw [hheadr]; rfl)
      (fun j => by
        show (Dr.cells g j = 0 ↔ _)
        rw [hcellsr g j]
        exact hgaugef j)
  have hsime : sim (mk 0 s t (emitT s t g true)) ((f w).length+1) zeros
      (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk 0 s t (emitT s t g true)))
      = some (unary (f w).length) := by
    have hh := sim_of_iter (mk 0 s t (emitT s t g true)) (f w).length _ De hDe 1 _
      (sim_halt hhalte 0)
    rw [houte] at hh
    simpa [unary] using hh
  -- chaining
  have hinit1 : (initial (mk (Mf.states+1+2) s t I1) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk Mf.states s t Th) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (nf+1+((f w).length+2)) (initial (mk (Mf.states+1+2) s t I1) w)
      = some (lift₂ (T₁ := Th) Dr) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) nf _ Df hDf
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) Df)
        = some (lift₂ (T₁ := Th) (⟨0, Df.head, Df.cells, []⟩ : Config (mk 2 s t (rewindT s t g))))
        := by
      simp only [iterCfg, step_lift₁, show stepCfg Df = none from hhaltf, Option.bind_some]
      rw [houtf]
    have h3 := iter_lift₂ (T₁ := Th) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true))) w)
      = lift₁ (T₂ := emitT s t g true) (initial (mk (Mf.states+1+2) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I1) (T₂ := emitT s t g true)
      (initial (mk (Mf.states+1+2) s t I1) w) (nf+1+((f w).length+2)) (lift₂ Dr) hrun1
      (halted_lift₂ hhaltr) ((f w).length+1) (unary (f w).length) hsime
  rw [← hinit2] at hfinal
  rw [show (lift₂ (T₁ := Th) Dr).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := Th) Dr).revOutput = [] from houtr]; rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : nf+1+((f w).length+2)+1+((f w).length+1)
      ≤ polyBound (3*Bf + 5) (max kf 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf 1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    simp only [polyBound]
    calc nf+1+((f w).length+2)+1+((f w).length+1) ≤ 3*nf + 5*(w.length+1) := by omega
      _ ≤ 3*(Bf*(w.length+1)^(max kf 1)) + 5*(w.length+1)^(max kf 1) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left 5 h3
          omega
      _ = (3*Bf + 5) * (w.length+1)^(max kf 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

theorem fp_frame (f : Word → Word) (hf : FP f) : FP (fun w => frame (f w)) := by
  have h := fp_concat (fun w => unary (f w).length ++ [false]) f
    (fp_concat (fun w => unary (f w).length) (fun _ => [false]) (fp_unary_len f hf)
      (fp_const [false])) hf
  simpa only [frame, unary] using h

theorem fp_tuple2 (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => tuple [f w, g w]) := by
  have h := fp_concat (fun w => frame (f w)) (fun w => frame (g w)) (fp_frame f hf)
    (fp_frame g hg)
  simpa only [tuple, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

end AtlasFPPack

/-! ===== Solutions.Atlas_tm_scan ===== -/

/-! # Reading the input tape

Two small machines that parse the header of a `frame`: one prints the leading
run of `true`s, the other skips it (and the separator) and prints the rest. -/

namespace AtlasTMScan
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMEmit

variable {s t : ℕ}

/-- The length of the leading run of `true`s: a `frame`'s header. -/
def runLen (w : Word) : ℕ := (w.takeWhile id).length

theorem runLen_spec (w : Word) :
    (∀ p, p < runLen w → w[p]? = some true) ∧ w[runLen w]? ≠ some true := by
  induction w with
  | nil => exact ⟨fun p hp => absurd hp (by simp [runLen]), by simp⟩
  | cons b u ih =>
    cases b with
    | false => exact ⟨fun p hp => absurd hp (by simp [runLen, List.takeWhile]), by simp [runLen,
        List.takeWhile]⟩
    | true =>
      have hr : runLen (true :: u) = runLen u + 1 := by
        simp [runLen, List.takeWhile]
      refine ⟨fun p hp => ?_, ?_⟩
      · cases p with
        | zero => simp
        | succ p =>
          have : p < runLen u := by omega
          simpa using ih.1 p this
      · rw [hr]
        simpa using ih.2

theorem runLen_le (w : Word) : runLen w ≤ w.length := by
  simp only [runLen]
  exact (List.takeWhile_sublist _).length_le

/-- The cell at a position inside the header is the symbol for `true`. -/
theorem cell_true {w : Word} {p : ℕ} (hp : p < runLen w) :
    inputCells s w (p : ℤ) = sym s true := by
  simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast,
    (runLen_spec w).1 p hp]

/-- The cell just past the header is not the symbol for `true`. -/
theorem cell_not_true (w : Word) : inputCells s w ((runLen w : ℕ) : ℤ) ≠ sym s true := by
  simp only [inputCells, if_pos (show (((runLen w : ℕ) : ℤ)) ≥ 0 by positivity),
    Int.toNat_natCast]
  cases hw : w[runLen w]? with
  | none =>
    simp only [sym, if_pos rfl]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
  | some b =>
    cases b with
    | true => exact absurd hw (runLen_spec w).2
    | false =>
      simp only [sym]
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < s+3 by omega),
        Nat.mod_eq_of_lt (show 1 < s+3 by omega)]

/-! ## The header, in unary -/

def headerT (s t : ℕ) : Tbl 0 s t := fun _ reads _ =>
  if reads 0 = sym s true then .step 0 reads (fun k => if k = 0 then .right else .stay) (some true)
  else .halt

theorem header_loop (w : Word) :
    ∀ (d p : ℕ), p + d = runLen w → ∀ (C : Config (mk 0 s t (headerT s t))),
      C.head 0 = (p : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 0 s t (headerT s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate d true ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro p hp C hhead hcells
    refine ⟨C, rfl, ?_, by simp⟩
    have hz : rd C 0 ≠ sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells,
        show ((p : ℤ)) = ((runLen w : ℕ) : ℤ) by exact_mod_cast (by omega : p = runLen w)]
      exact cell_not_true w
    simp only [stepCfg, headerT, if_neg hz]
  | succ d ih =>
    intro p hp C hhead hcells
    have heq : rd C 0 = sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_true (show p < runLen w by omega)
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := true :: C.revOutput } := by
      simp only [stepCfg, headerT, if_pos heq]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := true :: C.revOutput }
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [hkeep 0 j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    show List.replicate d true ++ ((Option.some true).toList ++ C.revOutput)
      = List.replicate (d+1) true ++ _
    rw [show (Option.some true).toList = [true] from rfl, ← List.append_assoc,
      ← List.replicate_succ']

theorem fp_header : FP (fun w => unary (runLen w)) := by
  refine ⟨mk 0 0 0 (headerT 0 0), 1, 1, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := header_loop (s := 0) (t := 0) w (runLen w) 0 (by omega)
    (initial (mk 0 0 0 (headerT 0 0)) w) (by simp [initial])
    (fun j => inputCells_eq (mk 0 0 0 (headerT 0 0)) w j)
  have hsim := sim_of_iter (mk 0 0 0 (headerT 0 0)) (runLen w) _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout] at hsim
  simp only [initial, List.append_nil, List.reverse_replicate] at hsim
  have hfuel : runLen w + 1 ≤ polyBound 1 1 w.length := by
    have := runLen_le w
    simp only [polyBound, pow_one, one_mul]
    omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  have : unary (runLen w) = List.replicate (runLen w) true := rfl
  rw [this]
  exact sim_mono _ _ _ _ hsim extra

/-! ## Skipping the header and printing the rest -/

def skipT (s t : ℕ) : Tbl 1 s t := fun i reads _ =>
  if i.val = 0 then
    (if reads 0 = sym s true
     then .step 0 reads (fun k => if k = 0 then .right else .stay) none
     else .step 1 reads (fun k => if k = 0 then .right else .stay) none)
  else
    (if reads 0 = 0 then .halt
     else .step 1 reads (fun k => if k = 0 then .right else .stay)
            (some (decide (reads 0 = sym s true))))

/-- The cell at a position past the end of the input is blank. -/
theorem cell_blank {w : Word} {p : ℕ} (hp : w.length ≤ p) : inputCells s w (p : ℤ) = 0 := by
  refine inputCells_blank s w (p : ℤ) (Or.inr ?_)
  exact_mod_cast hp

theorem cell_bit {w : Word} {p : ℕ} (hp : p < w.length) :
    inputCells s w (p : ℤ) = sym s (w[p]'hp) ∧ inputCells s w (p : ℤ) ≠ 0 := by
  have hg : w[p]? = some (w[p]'hp) := List.getElem?_eq_getElem hp
  constructor
  · simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast, hg]
  · simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast, hg]
    cases w[p]'hp <;>
      simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
        Nat.mod_eq_of_lt (show 2 < s+3 by omega)]

/-- One step of the printing phase, and of the skipping phase: both keep every
cell as it is and move only tape `0`. -/
theorem keep_step {M : TM} (C : Config M) (k : Fin (M.tapes+1)) (j : ℤ) :
    (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
  by_cases hj : j = C.head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

theorem print_loop (w : Word) :
    ∀ (d q : ℕ), q + d = w.length → ∀ (C : Config (mk 1 s t (skipT s t))),
      C.q.val = 1 → C.head 0 = (q : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 1 s t (skipT s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = (w.drop q).reverse ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro q hq C hst hhead hcells
    refine ⟨C, rfl, ?_, by rw [show q = w.length by omega]; simp⟩
    have hz : rd C 0 = 0 := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_blank (by omega)
    simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_pos hz]
  | succ d ih =>
    intro q hq C hst hhead hcells
    have hlt : q < w.length := by omega
    have hcell : rd C 0 = sym s (w[q]'hlt) := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact (cell_bit hlt).1
    have hne : rd C 0 ≠ 0 := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact (cell_bit hlt).2
    have hbit : decide (rd C 0 = sym s true) = (w[q]'hlt) := by
      rw [hcell]
      cases hb : w[q]'hlt <;>
        simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
          Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := (w[q]'hlt) :: C.revOutput } := by
      simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_neg hne, hbit]
      refine congrArg some (cfg_ext (by simp [Fin.ext_iff]) ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (q+1) (by omega)
      { q := 1
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := (w[q]'hlt) :: C.revOutput } (by simp)
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [keep_step C 0 j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    have hdq : w.drop q = (w[q]'hlt) :: w.drop (q+1) := List.drop_eq_getElem_cons hlt
    rw [hdq, List.reverse_cons, List.append_assoc]
    rfl

theorem print_past (w : Word) {q : ℕ} (hq : w.length ≤ q) (C : Config (mk 1 s t (skipT s t)))
    (hst : C.q.val = 1) (hhead : C.head 0 = (q : ℤ))
    (hcells : ∀ j, C.cells 0 j = inputCells s w j) : stepCfg C = none := by
  have hz : rd C 0 = 0 := by
    rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
    exact cell_blank hq
  simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_pos hz]

/-- The skipping phase: `runLen w + 1` steps put the head just past the header. -/
theorem skip_loop (w : Word) :
    ∀ (d p : ℕ), p + d = runLen w → ∀ (C : Config (mk 1 s t (skipT s t))),
      C.q.val = 0 → C.head 0 = (p : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 1 s t (skipT s t)), iterCfg (d+1) C = some D ∧ D.q.val = 1 ∧
        D.head 0 = ((runLen w + 1 : ℕ) : ℤ) ∧ (∀ j, D.cells 0 j = inputCells s w j) ∧
        D.revOutput = C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro p hp C hst hhead hcells
    have hz : rd C 0 ≠ sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells,
        show ((p : ℤ)) = ((runLen w : ℕ) : ℤ) by exact_mod_cast (by omega : p = runLen w)]
      exact cell_not_true w
    refine ⟨{ q := 1
              head := fun k => if k = 0 then C.head k + 1 else C.head k
              cells := fun k j => if j = C.head k then rd C k else C.cells k j
              revOutput := C.revOutput }, ?_, by simp, ?_, ?_, rfl⟩
    · simp only [iterCfg, stepCfg, skipT, if_pos hst, if_neg hz, Option.bind_some]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    · show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
      rw [if_pos rfl, hhead, show p = runLen w by omega]
      push_cast
      ring
    · intro j
      show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
      rw [keep_step C 0 j]; exact hcells j
  | succ d ih =>
    intro p hp C hst hhead hcells
    have heq : rd C 0 = sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_true (show p < runLen w by omega)
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, skipT, if_pos hst, if_pos heq]
      refine congrArg some (cfg_ext (by simp [Fin.ext_iff]) ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    obtain ⟨D, hD, h1, h2, h3, h4⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } (by simp)
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [keep_step C 0 j]; exact hcells j)
    exact ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, h1, h2, h3, h4⟩

theorem fp_skip_header : FP (fun w => w.drop (runLen w + 1)) := by
  refine ⟨mk 1 0 0 (skipT 0 0), 2, 1, fun w => ?_⟩
  obtain ⟨A, hA, hAq, hAhead, hAcells, hAout⟩ := skip_loop (s := 0) (t := 0) w (runLen w) 0
    (by omega) (initial (mk 1 0 0 (skipT 0 0)) w) (by simp [initial]) (by simp [initial])
    (fun j => inputCells_eq (mk 1 0 0 (skipT 0 0)) w j)
  have hsim : sim (mk 1 0 0 (skipT 0 0)) (w.length + 2) zeros
      (initial (mk 1 0 0 (skipT 0 0)) w) = some (w.drop (runLen w + 1)) := by
    by_cases hc : runLen w + 1 ≤ w.length
    · obtain ⟨D, hD, hhalt, hout⟩ := print_loop (s := 0) (t := 0) w (w.length - (runLen w + 1))
        (runLen w + 1) (by omega) A hAq (by rw [hAhead]) hAcells
      have hstep : iterCfg ((runLen w + 1) + (w.length - (runLen w + 1)))
          (initial (mk 1 0 0 (skipT 0 0)) w) = some D := iterCfg_add _ _ _ _ _ hA hD
      have hfin := sim_of_iter (mk 1 0 0 (skipT 0 0)) _ _ D hstep 1 _ (sim_halt hhalt 0)
      rw [hout, hAout] at hfin
      simp only [initial, List.append_nil, List.reverse_reverse] at hfin
      have : (runLen w + 1) + (w.length - (runLen w + 1)) + 1 ≤ w.length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le this
      rw [he]
      exact sim_mono _ _ _ _ hfin e
    · have hrl : runLen w = w.length := by
        have := runLen_le w
        omega
      have hhalt := print_past (s := 0) (t := 0) w (q := runLen w + 1) (by omega) A hAq
        (by rw [hAhead]) hAcells
      have hfin := sim_of_iter (mk 1 0 0 (skipT 0 0)) _ _ A hA 1 _ (sim_halt hhalt 0)
      rw [hAout] at hfin
      simp only [initial, List.reverse_nil] at hfin
      rw [show w.drop (runLen w + 1) = [] by rw [hrl]; simp]
      have : runLen w + 1 + 1 ≤ w.length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le this
      rw [he]
      exact sim_mono _ _ _ _ hfin e
  have hfuel : w.length + 2 ≤ polyBound 2 1 w.length := by
    simp only [polyBound, pow_one]
    omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

end AtlasTMScan

/-! ===== Solutions.Atlas_tm_walk ===== -/

/-! # Walking and printing a work tape

`walkT a g` advances tape `a`'s head once per nonblank cell of the gauge `g`;
`printT a` prints the word written on tape `a` from its head onwards. Together
they let a later stage start reading a recorded output at a measured offset. -/

namespace AtlasTMWalk
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMScan

variable {s t : ℕ}

/-! ## Advancing a head along a gauge -/

def walkT (s t : ℕ) (a g : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = a ∨ k = g then .right else .stay) none

theorem walk_loop (a g : Fin (t+1)) (hag : a ≠ g) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (walkT s t a g))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (walkT s t a g)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.head a = C.head a + (n : ℤ) ∧ D.revOutput = C.revOutput ∧
        (∀ k j, D.cells k j = C.cells k j) := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by push_cast; ring, rfl, fun _ _ => rfl⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.2; push_cast at h1; omega)
    simp only [stepCfg, walkT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = a ∨ k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, walkT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = a ∨ k = g <;> simp [hk]
    obtain ⟨D, hD, hhalt, hha, hout, hcells⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = a ∨ k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput }
      (by show (if g = a ∨ g = g then C.head g + 1 else C.head g) = _
          rw [if_pos (Or.inr rfl), hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [keep_step C g j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_, hout, ?_⟩
    · rw [hha]
      show (if a = a ∨ a = g then C.head a + 1 else C.head a) + (n : ℤ) = _
      rw [if_pos (Or.inl rfl)]
      push_cast
      ring
    · intro k j
      rw [hcells k j]
      exact keep_step C k j

/-! ## Printing a work tape from its head -/

def printT (s t : ℕ) (a : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads a = 0 then .halt
  else .step 0 reads (fun k => if k = a then .right else .stay)
         (some (decide (reads a = sym s true)))

theorem printTape_loop (a : Fin (t+1)) (v : Word) :
    ∀ (d q : ℕ), q + d = v.length → ∀ (C : Config (mk 0 s t (printT s t a))),
      C.head a = (q : ℤ) → (∀ j, C.cells a j = inputCells s v j) →
      ∃ D : Config (mk 0 s t (printT s t a)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = (v.drop q).reverse ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro q hq C hhead hcells
    refine ⟨C, rfl, ?_, by rw [show q = v.length by omega]; simp⟩
    have hz : rd C a = 0 := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact cell_blank (by omega)
    simp only [stepCfg, printT, if_pos hz]
  | succ d ih =>
    intro q hq C hhead hcells
    have hlt : q < v.length := by omega
    have hcell : rd C a = sym s (v[q]'hlt) := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact (cell_bit hlt).1
    have hne : rd C a ≠ 0 := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact (cell_bit hlt).2
    have hbit : decide (rd C a = sym s true) = (v[q]'hlt) := by
      rw [hcell]
      cases hb : v[q]'hlt <;>
        simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
          Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = a then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := (v[q]'hlt) :: C.revOutput } := by
      simp only [stepCfg, printT, if_neg hne, hbit]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = a <;> simp [hk]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (q+1) (by omega)
      { q := 0
        head := fun k => if k = a then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := (v[q]'hlt) :: C.revOutput }
      (by show (if a = a then C.head a + 1 else C.head a) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head a then rd C a else C.cells a j) = inputCells s v j
        rw [keep_step C a j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    have hdq : v.drop q = (v[q]'hlt) :: v.drop (q+1) := List.drop_eq_getElem_cons hlt
    rw [hdq, List.reverse_cons, List.append_assoc]
    rfl

theorem printTape_past (a : Fin (t+1)) (v : Word) {q : ℕ} (hq : v.length ≤ q)
    (C : Config (mk 0 s t (printT s t a))) (hhead : C.head a = (q : ℤ))
    (hcells : ∀ j, C.cells a j = inputCells s v j) : stepCfg C = none := by
  have hz : rd C a = 0 := by
    rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
    exact cell_blank hq
  simp only [stepCfg, printT, if_pos hz]

end AtlasTMWalk

/-! ===== Solutions.Atlas_fp_gauge ===== -/

/-! # Polynomial length bounds are constructible

With length-multiplication available, every polynomial `B*(n+1)^k` can be laid
down in unary by an FP function: `fp_polyBound`. This is what lets a machine
allocate a clock or a scratch region whose length is its own time bound. -/

namespace AtlasFPGauge
open Atlas500.B AtlasTMSeq AtlasTMWalk AtlasTMEmit AtlasFPMul AtlasFPPack AtlasFPConcat

/-- The identity is FP: print tape 0 from the left. -/
theorem fp_id : FP (fun w : Word => w) := by
  refine ⟨mk 0 0 0 (printT 0 0 0), 1, 1, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := printTape_loop (s := 0) (t := 0) 0 w w.length 0 (by omega)
    (initial (mk 0 0 0 (printT 0 0 0)) w) (by simp [initial])
    (fun j => inputCells_eq (mk 0 0 0 (printT 0 0 0)) w j)
  have hsim := sim_of_iter (mk 0 0 0 (printT 0 0 0)) w.length _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout] at hsim
  simp only [List.drop_zero, List.append_nil, List.reverse_reverse, initial] at hsim
  have hfuel : w.length + 1 ≤ polyBound 1 1 w.length := by
    simp only [polyBound, pow_one, one_mul]; omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

/-- `unary (|w| + 1)`. -/
theorem fp_len_succ : FP (fun w : Word => unary (w.length + 1)) := by
  have h := fp_concat (fun w => unary w.length) (fun _ => [true])
    (fp_unary_len _ fp_id) (fp_const [true])
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show unary w.length ++ [true] = unary (w.length + 1)
  simp [unary, List.replicate_succ']

/-- Every power of `|w| + 1` is constructible in unary. -/
theorem fp_pow_gauge (k : ℕ) : FP (fun w : Word => unary ((w.length + 1) ^ k)) := by
  induction k with
  | zero =>
    have h := fp_const [true]
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    show [true] = unary ((w.length + 1) ^ 0)
    simp [unary]
  | succ k ih =>
    have h := fp_unary_mul (fun w => unary ((w.length + 1) ^ k)) (fun w => unary (w.length + 1))
      ih fp_len_succ
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    show unary ((unary ((w.length + 1) ^ k)).length * (unary (w.length + 1)).length) = _
    simp only [unary, List.length_replicate]
    rw [pow_succ]

/-- **Every polynomial time bound can be written down in unary.** -/
theorem fp_polyBound (B k : ℕ) : FP (fun w : Word => unary (polyBound B k w.length)) := by
  have h := fp_unary_mul (fun _ => unary B) (fun w => unary ((w.length + 1) ^ k))
    (fp_const _) (fp_pow_gauge k)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show unary ((unary B).length * (unary ((w.length + 1) ^ k)).length) = _
  simp only [unary, List.length_replicate, polyBound]

/-- Unary addition, for completeness. -/
theorem fp_unary_add (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length + (h w).length)) := by
  have hc := fp_concat (fun w => unary (f w).length) (fun w => unary (h w).length)
    (fp_unary_len _ hf) (fp_unary_len _ hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hc
  show unary (f w).length ++ unary (h w).length = _
  rw [unary, unary, unary, ← List.replicate_add]

end AtlasFPGauge

/-! ===== Solutions.Atlas_fp_drop_len ===== -/

/-! # Dropping a measured prefix of an output

The dual of clipping: `FP f → FP h → FP (fun w => (f w).drop (h w).length)`.
The first machine's output is *recorded* on a tape, the second's is *tallied* on
a gauge, the record head is walked forward once per gauge cell, and the rest of
the record tape is printed. -/

namespace AtlasFPDropLen
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMTally AtlasTMRecord AtlasTMScan
open AtlasTMWalk

theorem fp_drop_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => (f w).drop (h w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 3 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+2+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+2 ≤ k.val ∧ k.val - (tf+2) < th+1 then some ⟨k.val - (tf+2), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+3, by omega⟩ with hgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+2 ≤ (σh i).val ∧ (σh i).val - (tf+2) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]; rw [dif_neg (by simp)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]; rw [dif_neg (by simp; omega)]
  have hvals : ∀ i : Fin (tf+1), (σf i).val ≤ tf := fun i => by
    simp only [hσf]; have := i.isLt; omega
  have hvalsh : ∀ i : Fin (th+1), tf+2 ≤ (σh i).val ∧ (σh i).val ≤ tf+th+2 := fun i => by
    simp only [hσh]; have := i.isLt; omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by simp only [hrdef, Ne, Fin.ext_iff]; simp
  have hg0 : g ≠ 0 := by simp only [hgdef, Ne, Fin.ext_iff]; simp
  have hσh0ne : σh 0 ≠ 0 := by simp only [hσh, Ne, Fin.ext_iff]; simp
  have hrg : r ≠ g := by
    simp only [hrdef, hgdef, Ne, Fin.ext_iff]; simp; omega
  have hrσh0 : r ≠ σh 0 := by
    simp only [hrdef, hσh, Ne, Fin.ext_iff]; simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]; simp; omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), σh i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp at hv
  have hσhnesh0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt; omega
  have hσfσh : ∀ (i : Fin (tf+1)) (j : Fin (th+1)), σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt; omega
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt; omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt; omega
  have hσhr : ∀ i, σh i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hrdef] at hv
    omega
  -- the stages
  set Trec : Tbl Mf.states s t :=
    recordT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) r with hTrec
  set Ttal : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTtal
  set I1 : Tbl (2+1+Mf.states) s t := seqT (copyT s t (σh 0)) Trec with hI1
  set I2 : Tbl (2+1+Mf.states+1+2) s t := seqT I1 (rewindT s t r) with hI2
  set I3 : Tbl (2+1+Mf.states+1+2+1+Mh.states) s t := seqT I2 Ttal with hI3
  set I4 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2) s t := seqT I3 (rewindT s t g) with hI4
  set I5 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t := seqT I4 (walkT s t r g) with hI5
  refine ⟨mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0+1+0) s t (seqT I5 (printT s t r)),
    3*Bf + 3*Bh + 16, max (max kf kh) 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: record the first machine's output
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hcellsf, hfrf, hlenf⟩ :=
    record_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hrf
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σf 0) j = inputCells s w j; rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) (hσfne0 i hi) (hσfσh i 0) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show c₀.head r = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells r j = 0
        rw [hother r hr0 hrσh0 j]
        exact initial_cells_zero _ w hr0 j)
  -- stage 3: rewind the record head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf])
      (fun j => by
        show (Df.cells r j = 0 ↔ _)
        rw [hcellsf j]
        exact inputCells_gauge (f w) j)
  -- what stages 2 and 3 leave outside the first machine's block
  have hfroz23 : ∀ (k : Fin (t+1)), (∀ i, σf i ≠ k) → k ≠ r →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkr
    obtain ⟨h1, h2⟩ := hfrf k hk hkr
    exact ⟨by rw [hheadr' k hkr]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: tally the second machine's output on the gauge
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σh i) = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σh 0) j = inputCells s w j
        rw [(hfroz23 (σh 0) (fun j => hσfσh j 0) (hσhr 0)).2 j]
        exact hcellsp j)
      (fun i hi j => by
        show Dr.cells (σh i) j = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).2 j,
          hother (σh i) (hσhne0 i) (hσhnesh0 i hi) j]
        exact initial_cells_zero _ w (hσhne0 i) j)
      (by
        show Dr.head g = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).1, hhead₀])
      (fun j => by
        show Dr.cells g j = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).2 j, hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- stage 5: rewind the gauge head
  obtain ⟨Dg, hDg, hhaltg, hheadg, houtg, hheadg', hcellsg⟩ :=
    rewind_run (s := s) g (h w).length (h w).length (le_refl _)
      ⟨0, Dh.head, Dh.cells, []⟩ rfl (by show Dh.head g = _; rw [hheadh]) hgaugeh
  -- the record tape, after stages 4 and 5
  have hrecord : Dg.head r = 0 ∧ ∀ j, Dg.cells r j = inputCells s (f w) j := by
    obtain ⟨h1, h2⟩ := hfrh r (fun i => hσhr i) hrg
    constructor
    · rw [hheadg' r (fun hc => hrg hc), h1]
      show Dr.head r = 0
      exact hheadr
    · intro j
      rw [hcellsg r j, h2 j]
      show Dr.cells r j = inputCells s (f w) j
      rw [hcellsr r j]
      exact hcellsf j
  -- stage 6: walk the record head forward, once per gauge cell
  obtain ⟨Dw, hDw, hhaltw, hheadw, houtw, hcellsw⟩ :=
    walk_loop (s := s) r g hrg (h w).length (h w).length 0 (by omega)
      ⟨0, Dg.head, Dg.cells, []⟩ (by show Dg.head g = _; rw [hheadg]; rfl)
      (fun j => by
        show (Dg.cells g j = 0 ↔ _)
        rw [hcellsg g j]
        exact hgaugeh j)
  -- stage 7: print the rest of the record tape
  have hwrecord : Dw.head r = ((h w).length : ℤ) ∧ ∀ j, Dw.cells r j = inputCells s (f w) j := by
    constructor
    · rw [hheadw]
      show Dg.head r + ((h w).length : ℤ) = _
      rw [hrecord.1]
      ring
    · intro j
      rw [hcellsw r j]
      exact hrecord.2 j
  have hsimp : sim (mk 0 s t (printT s t r)) ((f w).length + 2) zeros
      (⟨0, Dw.head, Dw.cells, []⟩ : Config (mk 0 s t (printT s t r)))
      = some ((f w).drop (h w).length) := by
    by_cases hc : (h w).length ≤ (f w).length
    · obtain ⟨D, hD, hhalt, hout⟩ := printTape_loop (s := s) r (f w)
        ((f w).length - (h w).length) (h w).length (by omega) ⟨0, Dw.head, Dw.cells, []⟩
        (by show Dw.head r = _; exact hwrecord.1) (fun j => hwrecord.2 j)
      have hfin := sim_of_iter (mk 0 s t (printT s t r)) _ _ D hD 1 _ (sim_halt hhalt 0)
      rw [hout] at hfin
      simp only [List.append_nil, List.reverse_reverse] at hfin
      have hle : (f w).length - (h w).length + 1 ≤ (f w).length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
      rw [he]
      exact sim_mono _ _ _ _ hfin e
    · have hhalt := printTape_past (s := s) r (f w) (q := (h w).length) (by omega)
        ⟨0, Dw.head, Dw.cells, []⟩ (by show Dw.head r = _; exact hwrecord.1) (fun j => hwrecord.2 j)
      have hfin := sim_halt (M := mk 0 s t (printT s t r)) hhalt ((f w).length + 1)
      rw [show ((f w).drop (h w).length) = [] by
        refine List.drop_eq_nil_of_le (by omega)]
      simpa using hfin
  -- chaining the six handovers
  have hinit1 : (initial (mk (2+1+Mf.states) s t I1) w)
      = lift₁ (T₂ := Trec) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Df) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Trec) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Trec) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Trec))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mf.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk (2+1+Mf.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2))
      (initial (mk (2+1+Mf.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) (lift₂ (T₁ := copyT s t (σh 0)) Df))
        = some (lift₂ (T₁ := I1) (⟨0, Df.head, Df.cells, []⟩ :
            Config (mk 2 s t (rewindT s t r)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Df) = none from halted_lift₂ hhaltf,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Df).revOutput = [] from houtf]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w)
      = lift₁ (T₂ := Ttal) (initial (mk (2+1+Mf.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) = some (lift₂ (T₁ := I2) Dh) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Ttal) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Ttal) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ :
            Config (mk Mh.states s t Ttal))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun4 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = some (lift₂ (T₁ := I3) Dg) := by
    rw [hinit4]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun3
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := I2) Dh))
        = some (lift₂ (T₁ := I3) (⟨0, Dh.head, Dh.cells, []⟩ :
            Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I2) Dh) = none from halted_lift₂ hhalth, Option.bind_some]
      rw [show (lift₂ (T₁ := I2) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I3) ((h w).length+2) _ Dg hDg
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit5 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      = lift₁ (T₂ := walkT s t r g)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun5 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
      +(h w).length) (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      = some (lift₂ (T₁ := I4) Dw) := by
    rw [hinit5]
    have h1 := iter_lift₁ (T₂ := walkT s t r g) _ _ _ hrun4
    have h2 : iterCfg 1 (lift₁ (T₂ := walkT s t r g) (lift₂ (T₁ := I3) Dg))
        = some (lift₂ (T₁ := I4) (⟨0, Dg.head, Dg.cells, []⟩ :
            Config (mk 0 s t (walkT s t r g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I3) Dg) = none from halted_lift₂ hhaltg, Option.bind_some]
      rw [show (lift₂ (T₁ := I3) Dg).revOutput = [] from houtg]
      rfl
    have h3 := iter_lift₂ (T₁ := I4) ((h w).length) _ Dw hDw
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit6 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0+1+0) s t
      (seqT I5 (printT s t r))) w)
      = lift₁ (T₂ := printT s t r)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I5) (T₂ := printT s t r)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length)
      (lift₂ Dw) hrun5 (halted_lift₂ hhaltw) ((f w).length + 2)
      ((f w).drop (h w).length) hsimp
  rw [← hinit6] at hfinal
  rw [show (lift₂ (T₁ := I4) Dw).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := I4) Dw).revOutput = [] by
      show Dw.revOutput = []
      rw [houtw]]
    rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length+1
      +((f w).length + 2) ≤ polyBound (3*Bf + 3*Bh + 16) (max (max kf kh) 1) w.length := by
    set n := w.length with hn
    set K := max (max kf kh) 1 with hK
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n+1)^kh ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hnh' : nh ≤ Bh * (n+1)^kh := hnh
    have hfl : (f w).length ≤ nf := hlenf
    have hhl : (h w).length ≤ nh := hlenh
    simp only [polyBound]
    calc 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length+1
          +((f w).length + 2)
        ≤ 16*(n+1) + 3*nf + 3*nh := by omega
      _ ≤ 16*(n+1)^K + 3*(Bf*(n+1)^K) + 3*(Bh*(n+1)^K) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left Bh h2
          have e3 := Nat.mul_le_mul_left 16 h3
          omega
      _ = (3*Bf + 3*Bh + 16) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPDropLen

/-! ===== Solutions.Atlas_fp_clip ===== -/

/-! # `FP` is closed under clipping an output to the input's width

`clip v m` is `v` cut or padded with `false` to exactly `m` bits. One machine
copies its input to a spare tape, runs the machine for `f` with its printing
gated by that copy, and then pads with `false` for every cell of the copy that
is left. The copy is the gauge: it is nonblank in exactly the positions
`0, …, |w|-1`. -/

namespace AtlasFPClip
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMPad

def clip (v : Word) (m : ℕ) : Word := v.take m ++ List.replicate (m - v.length) false

theorem fp_clip (f : Word → Word) (hf : FP f) : FP (fun w => clip (f w) w.length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  set s := Mf.symbols with hs
  set tf := Mf.tapes with htf
  set t := tf + 1 with ht
  set spare : Fin (t+1) := ⟨tf+1, by omega⟩ with hspare
  have hspare0 : spare ≠ 0 := by
    simp only [hspare, Ne, Fin.ext_iff]
    simp
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if h : k.val < tf+1 then some ⟨k.val, h⟩ else none with hτfdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hgnone : τf spare = none := by
    simp only [hτfdef, hspare]
    rw [dif_neg (by simp)]
  have hσfne : ∀ i, σf i ≠ spare := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hspare] at hv
    have := i.isLt
    omega
  set Tf : Tbl Mf.states s t := gateT (remapT σf τf (liftSymT (le_refl Mf.symbols) Mf.table)) spare
    with hTf
  set I : Tbl (2+1+Mf.states) s t := seqT (copyT s t spare) Tf with hI
  refine ⟨mk (2+1+Mf.states+1+0) s t (seqT I (padT s t spare)), Bf + 6, kf + 1, fun w => ?_⟩
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hspare0 w
  have hinit₁ : (initial (mk (2+1+Mf.states) s t I) w)
      = lift₁ (T₂ := Tf) (initial (mk 2 s t (copyT s t spare)) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hinit₂ : (initial (mk (2+1+Mf.states+1+0) s t (seqT I (padT s t spare))) w)
      = lift₁ (T₂ := padT s t spare) (initial (mk (2+1+Mf.states) s t I) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  -- stage 1: the gated machine for `f`
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, -, hheadf, hgaugef⟩ :=
    gated_foreign_run (M := Mf) (fM := f) hfr (le_refl Mf.symbols) hτf hτf' hgnone
      w.length ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells (σf 0) j = inputCells s w j
        rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        have h1 : σf i ≠ 0 := by
          intro hc
          refine hi (Fin.val_injective ?_)
          have hv := congrArg Fin.val hc
          simpa [hσf] using hv
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) h1 (hσfne i) j, initial_cells_zero _ w h1 j])
      (by show c₀.head spare = 0; rw [hhead₀])
      (fun j => by
        show (c₀.cells spare j = 0 ↔ _)
        rw [hcellsp j]
        exact inputCells_gauge w j)
  -- stage 2: pad with `false` for every cell of the gauge that is left
  set p := min (f w).length w.length with hp
  obtain ⟨Dp, hDp, hhaltp, -, houtp, -, -, -⟩ :=
    pad_loop (s := s) spare w.length (w.length - p) p (by omega)
      ⟨0, Df.head, Df.cells, []⟩ (by show Df.head spare = _; rw [hheadf]) hgaugef
  have hsimp : sim (mk 0 s t (padT s t spare)) (w.length - p + 1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk 0 s t (padT s t spare)))
      = some (List.replicate (w.length - p) false) := by
    refine sim_of_iter _ (w.length - p) _ _ hDp 1 _ ?_
    have := sim_halt (M := mk 0 s t (padT s t spare)) hhaltp 0
    rw [this, houtp]
    simp
  -- the first two stages, as a run of the inner composite
  have hI_run : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I) w)
      = some (lift₂ (T₁ := copyT s t spare) Df) := by
    rw [hinit₁]
    have h1 := iter_lift₁ (T₂ := Tf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) c₀)
        = some (lift₂ (T₁ := copyT s t spare)
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t spare) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hfinal := seq_run (T₁ := I) (T₂ := padT s t spare)
      (initial (mk (2+1+Mf.states) s t I) w)
      (2*w.length+2+1+nf) (lift₂ Df) hI_run (halted_lift₂ hhaltf)
      (w.length - p + 1) (List.replicate (w.length - p) false) hsimp
  rw [← hinit₂] at hfinal
  have hout : (lift₂ (T₁ := copyT s t spare) Df).revOutput.reverse = (f w).take w.length := houtf
  rw [hout] at hfinal
  have hclip : (f w).take w.length ++ List.replicate (w.length - p) false
      = clip (f w) w.length := by
    simp only [clip, hp]
    congr 2
    omega
  rw [hclip] at hfinal
  have hfuel : 2*w.length+2+1+nf+1+(w.length - p + 1) ≤ polyBound (Bf + 6) (kf + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(kf+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(kf+1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hps : w.length - p ≤ w.length := by omega
    simp only [polyBound]
    calc 2*w.length+2+1+nf+1+(w.length - p + 1) ≤ 6*(w.length+1) + nf := by omega
      _ ≤ 6*(w.length+1)^(kf+1) + Bf*(w.length+1)^kf := by
          have := Nat.mul_le_mul_left 6 h3
          omega
      _ ≤ 6*(w.length+1)^(kf+1) + Bf*(w.length+1)^(kf+1) := by
          have := Nat.mul_le_mul_left Bf h1
          omega
      _ = (Bf + 6) * (w.length+1)^(kf+1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPClip

/-! ===== Solutions.Atlas_fp_clip_len ===== -/

/-! # Clipping an output to another output's length

Five stages: copy the input onto the second machine's input tape, run that
machine with its printing *tallied* on a gauge tape instead of printed, rewind
the gauge head, run the first machine with its printing *gated* by the gauge,
and pad. The second machine's output length, which `FP` itself can never read,
is thereby available as a width. -/

namespace AtlasFPClipLen
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMPad AtlasTMTally AtlasFPClip

theorem fp_clip_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => clip (f w) (h w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 2 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+1 ≤ k.val ∧ k.val - (tf+1) < th+1 then some ⟨k.val - (tf+1), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+2, by omega⟩ with hgdef
  -- the two placements are partial inverses and miss the gauge tape
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+1 ≤ (σh i).val ∧ (σh i).val - (tf+1) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hgf : τf g = none := by
    simp only [hτfdef, hgdef]
    rw [dif_neg (by simp; omega)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]
    rw [dif_neg (by simp; omega)]
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt
    omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt
    omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσh0ne : σh 0 ≠ 0 := by
    simp only [hσh, Ne, Fin.ext_iff]
    simp
  have hg0 : g ≠ 0 := by
    simp only [hgdef, Ne, Fin.ext_iff]
    simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]
    simp
    omega
  have hσfh : ∀ i j, σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt
    omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  -- the five stages
  set Th : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTh
  set Tf : Tbl Mf.states s t :=
    gateT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) g with hTf
  set I1 : Tbl (2+1+Mh.states) s t := seqT (copyT s t (σh 0)) Th with hI1
  set I2 : Tbl (2+1+Mh.states+1+2) s t := seqT I1 (rewindT s t g) with hI2
  set I3 : Tbl (2+1+Mh.states+1+2+1+Mf.states) s t := seqT I2 Tf with hI3
  refine ⟨mk (2+1+Mh.states+1+2+1+Mf.states+1+0) s t (seqT I3 (padT s t g)),
    Bf + 3*Bh + 9, max kf kh + 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: tally the second machine's output onto the gauge tape
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σh i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σh 0) j = inputCells s w j; exact hcellsp j)
      (fun i hi j => by
        show c₀.cells (σh i) j = 0
        have hne0 : σh i ≠ 0 := by
          intro hc
          have hv := congrArg Fin.val hc
          simp only [hσh] at hv
          simp at hv
        rw [hother (σh i) hne0 (hσhne0 i hi) j]
        exact initial_cells_zero _ w hne0 j)
      (by show c₀.head g = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells g j = 0
        rw [hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- the gauge width
  set m := (h w).length with hm
  -- stage 3: rewind the gauge head to position 0
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) g m m (le_refl m) ⟨0, Dh.head, Dh.cells, []⟩ rfl
      (by show Dh.head g = _; rw [hheadh]) hgaugeh
  have hfrozen : ∀ (k : Fin (t+1)), (∀ i, σh i ≠ k) → k ≠ g →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkg
    obtain ⟨h1, h2⟩ := hfrh k hk hkg
    exact ⟨by rw [hheadr' k hkg]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: the first machine, printing only while the gauge lasts
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, -, hheadf, hgaugef⟩ :=
    gated_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hgf
      m ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σf i) = 0
        rw [(hfrozen (σf i) (fun j hc => hσfh i j hc.symm) (hσfg i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σf 0) j = inputCells s w j
        rw [(hfrozen (σf 0) (fun j hc => hσfh 0 j hc.symm) (hσfg 0)).2 j, hσf0]
        exact hcell0 j)
      (fun i hi j => by
        show Dr.cells (σf i) j = 0
        rw [(hfrozen (σf i) (fun j hc => hσfh i j hc.symm) (hσfg i)).2 j,
          hother (σf i) (hσfne0 i hi) (fun hc => hσfh i 0 hc) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show Dr.head g = 0; exact hheadr)
      (fun j => by
        show (Dr.cells g j = 0 ↔ _)
        rw [hcellsr g j]
        exact hgaugeh j)
  -- stage 5: pad to the full width
  set p := min (f w).length m with hp
  obtain ⟨Dp, hDp, hhaltp, -, houtp, -, -, -⟩ :=
    pad_loop (s := s) g m (m - p) p (by omega) ⟨0, Df.head, Df.cells, []⟩
      (by show Df.head g = _; rw [hheadf]) hgaugef
  have hsimp : sim (mk 0 s t (padT s t g)) (m - p + 1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk 0 s t (padT s t g)))
      = some (List.replicate (m - p) false) := by
    refine sim_of_iter _ (m - p) _ _ hDp 1 _ ?_
    have hh := sim_halt (M := mk 0 s t (padT s t g)) hhaltp 0
    rw [hh, houtp]
    simp
  -- chaining the stages
  have hinit1 : (initial (mk (2+1+Mh.states) s t I1) w)
      = lift₁ (T₂ := Th) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nh) (initial (mk (2+1+Mh.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Dh) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Th) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Th) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mh.states s t Th))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mh.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mh.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nh+1+(m+2))
      (initial (mk (2+1+Mh.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := copyT s t (σh 0)) Dh))
        = some (lift₂ (T₁ := I1)
            (⟨0, Dh.head, Dh.cells, []⟩ : Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Dh) = none from halted_lift₂ hhalth,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) (m+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      = lift₁ (T₂ := Tf) (initial (mk (2+1+Mh.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nh+1+(m+2)+1+nf)
      (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      = some (lift₂ (T₁ := I2) Df) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Tf) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mh.states+1+2+1+Mf.states+1+0) s t (seqT I3 (padT s t g))) w)
      = lift₁ (T₂ := padT s t g) (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I3) (T₂ := padT s t g)
      (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      (2*w.length+2+1+nh+1+(m+2)+1+nf) (lift₂ Df) hrun3 (halted_lift₂ hhaltf)
      (m - p + 1) (List.replicate (m - p) false) hsimp
  rw [← hinit4] at hfinal
  rw [show (lift₂ (T₁ := I2) Df).revOutput.reverse = (f w).take m from houtf] at hfinal
  have hclip : (f w).take m ++ List.replicate (m - p) false = clip (f w) m := by
    simp only [clip, hp]
    congr 2
    omega
  rw [hclip] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nh+1+(m+2)+1+nf+1+(m - p + 1)
      ≤ polyBound (Bf + 3*Bh + 9) (max kf kh + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf kh + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (w.length+1)^kh ≤ (w.length+1)^(max kf kh + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf kh + 1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hnh' : nh ≤ Bh * (w.length+1)^kh := hnh
    have hmn : m ≤ nh := hlenh
    simp only [polyBound]
    calc 2*w.length+2+1+nh+1+(m+2)+1+nf+1+(m - p + 1)
        ≤ 9*(w.length+1) + 3*nh + nf := by omega
      _ ≤ 9*(w.length+1)^(max kf kh + 1) + 3*(Bh*(w.length+1)^kh) + Bf*(w.length+1)^kf := by
          have := Nat.mul_le_mul_left 9 h3
          omega
      _ ≤ 9*(w.length+1)^(max kf kh + 1) + 3*(Bh*(w.length+1)^(max kf kh + 1))
            + Bf*(w.length+1)^(max kf kh + 1) := by
          have := Nat.mul_le_mul_left Bf h1
          have := Nat.mul_le_mul_left Bh h2
          omega
      _ = (Bf + 3*Bh + 9) * (w.length+1)^(max kf kh + 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPClipLen

/-! ===== Solutions.Atlas_fp_comp ===== -/

/-! # Polynomial time is closed under composition

The Atlas output stream is write-only, so the usual proof — run the first
machine, feed its output to the second — is unavailable. Instead the first
machine's output is *recorded* on a spare tape, in exactly the format an input
tape has, that tape's head is rewound, and the second machine is started with
its own tape `0` placed on it. -/

namespace AtlasFPComp
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMRecord

theorem fp_comp (f g : Word → Word) (hf : FP f) (hg : FP g) : FP (fun w => g (f w)) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mg, Bg, kg, hgr⟩ := hg
  set s := max Mf.symbols Mg.symbols with hs
  set tf := Mf.tapes with htf
  set tg := Mg.tapes with htg
  set t := tf + tg + 1 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σg : Fin (tg+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσg
  set τg : Fin (t+1) → Option (Fin (tg+1)) :=
    fun k => if hk : tf+1 ≤ k.val ∧ k.val - (tf+1) < tg+1 then some ⟨k.val - (tf+1), hk.2⟩ else none
    with hτgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτg : ∀ i, τg (σg i) = some i := by
    intro i
    have hc : tf+1 ≤ (σg i).val ∧ (σg i).val - (tf+1) < tg+1 := by
      simp only [hσg]; exact ⟨by omega, by simp; omega⟩
    simp only [hτgdef, dif_pos hc]
    simp [hσg, Fin.ext_iff]
  have hτg' : ∀ k a, τg k = some a → σg a = k := by
    intro k a hk
    simp only [hτgdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσg, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]
    rw [dif_neg (by simp)]
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt
    omega
  have hσg0r : σg 0 = r := by apply Fin.val_injective; simp [hσg, hrdef]
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by
    simp only [hrdef, Ne, Fin.ext_iff]
    simp
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσgne0 : ∀ i : Fin (tg+1), σg i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσg] at hv
    simp at hv
  have hσgout : ∀ (i : Fin (tg+1)), i ≠ 0 → (∀ j, σf j ≠ σg i) ∧ σg i ≠ r := by
    intro i hi
    constructor
    · intro j hc
      have hv := congrArg Fin.val hc
      simp only [hσf, hσg] at hv
      have := j.isLt
      omega
    · intro hc
      refine hi (Fin.val_injective ?_)
      have hv := congrArg Fin.val hc
      simp only [hσg, hrdef] at hv
      simp only [Fin.val_zero]
      omega
  -- the three stages
  set Tr : Tbl Mf.states s t :=
    recordT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mg.symbols) Mf.table)) r with hTr
  set Tg : Tbl Mg.states s t :=
    remapT σg τg (liftSymT (le_max_right Mf.symbols Mg.symbols) Mg.table) with hTg
  set I1 : Tbl (Mf.states+1+2) s t := seqT Tr (rewindT s t r) with hI1
  refine ⟨mk (Mf.states+1+2+1+Mg.states) s t (seqT I1 Tg),
    2*Bf + 5 + Bg*(Bf+1)^kg, max (max kf 1) (kf*kg), fun w => ?_⟩
  -- stage 1: record the first machine's output on tape r
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hcellsf, hfrf, hlenf⟩ :=
    record_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mg.symbols) hτf hτf' hrf
      (initial (mk Mf.states s t Tr) w) w rfl rfl
      (fun i => by simp [initial])
      (fun j => by rw [hσf0]; exact inputCells_eq (mk Mf.states s t Tr) w j)
      (fun i hi j => initial_cells_zero _ w (hσfne0 i hi) j)
      (by simp [initial])
      (fun j => initial_cells_zero _ w hr0 j)
  -- stage 2: rewind the record head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf])
      (fun j => by
        show (Df.cells r j = 0 ↔ _)
        rw [hcellsf j]
        exact inputCells_gauge (f w) j)
  -- stage 3: the second machine, started on the recorded word
  obtain ⟨ng, Dg, hng, hDg, hhaltg, houtg, -⟩ :=
    foreign_run (M := Mg) (fM := g) hgr (le_max_right Mf.symbols Mg.symbols) hτg hτg'
      ⟨0, Dr.head, Dr.cells, []⟩ (f w) rfl rfl
      (fun i => by
        show Dr.head (σg i) = 0
        by_cases hi : i = 0
        · subst hi; rw [hσg0r]; exact hheadr
        · rw [hheadr' (σg i) (hσgout i hi).2, (hfrf (σg i) (hσgout i hi).1 (hσgout i hi).2).1]
          simp [initial])
      (fun j => by
        show Dr.cells (σg 0) j = inputCells s (f w) j
        rw [hσg0r, hcellsr r j]
        exact hcellsf j)
      (fun i hi j => by
        show Dr.cells (σg i) j = 0
        rw [hcellsr (σg i) j, (hfrf (σg i) (hσgout i hi).1 (hσgout i hi).2).2 j]
        exact initial_cells_zero _ w (hσgne0 i) j)
  have hsimg : sim (mk Mg.states s t Tg) (ng+1) zeros
      (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk Mg.states s t Tg)) = some (g (f w)) := by
    rw [← houtg]
    exact sim_of_iter _ ng _ _ hDg 1 _ (sim_halt hhaltg 0)
  -- chaining
  have hinit1 : (initial (mk (Mf.states+1+2) s t I1) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk Mf.states s t Tr) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (nf+1+((f w).length+2)) (initial (mk (Mf.states+1+2) s t I1) w)
      = some (lift₂ (T₁ := Tr) Dr) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) nf _ Df hDf
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) Df)
        = some (lift₂ (T₁ := Tr) (⟨0, Df.head, Df.cells, []⟩ : Config (mk 2 s t (rewindT s t r))))
        := by
      simp only [iterCfg, step_lift₁, show stepCfg Df = none from hhaltf, Option.bind_some]
      rw [houtf]
    have h3 := iter_lift₂ (T₁ := Tr) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (Mf.states+1+2+1+Mg.states) s t (seqT I1 Tg)) w)
      = lift₁ (T₂ := Tg) (initial (mk (Mf.states+1+2) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I1) (T₂ := Tg) (initial (mk (Mf.states+1+2) s t I1) w)
      (nf+1+((f w).length+2)) (lift₂ Dr) hrun1 (halted_lift₂ hhaltr) (ng+1) (g (f w)) hsimg
  rw [← hinit2] at hfinal
  rw [show (lift₂ (T₁ := Tr) Dr).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := Tr) Dr).revOutput = [] from houtr]; rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : nf+1+((f w).length+2)+1+(ng+1)
      ≤ polyBound (2*Bf + 5 + Bg*(Bf+1)^kg) (max (max kf 1) (kf*kg)) w.length := by
    set n := w.length with hn
    set K := max (max kf 1) (kf*kg) with hK
    have hx : 1 ≤ n+1 := by omega
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right hx (by omega)
    have h2 : (n+1)^(kf*kg) ≤ (n+1)^K := Nat.pow_le_pow_right hx (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hA : (f w).length ≤ Bf * (n+1)^kf := le_trans hlenf hnf'
    -- the second machine's clock, in terms of the input length
    have hstep : Bf * (n+1)^kf + 1 ≤ (Bf+1) * (n+1)^kf := by
      have : 1 ≤ (n+1)^kf := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hng' : ng ≤ Bg * ((f w).length+1)^kg := hng
    have hng2 : ng ≤ Bg * ((Bf+1)^kg * (n+1)^(kf*kg)) := by
      refine le_trans hng' (Nat.mul_le_mul_left Bg ?_)
      calc ((f w).length+1)^kg ≤ ((Bf+1) * (n+1)^kf)^kg :=
            Nat.pow_le_pow_left (le_trans (by omega) hstep) kg
        _ = (Bf+1)^kg * ((n+1)^kf)^kg := by rw [Nat.mul_pow]
        _ = (Bf+1)^kg * (n+1)^(kf*kg) := by rw [← Nat.pow_mul]
    simp only [polyBound]
    calc nf+1+((f w).length+2)+1+(ng+1)
        ≤ 2*(Bf * (n+1)^kf) + 5*(n+1) + ng := by omega
      _ ≤ 2*(Bf * (n+1)^K) + 5*(n+1)^K + Bg * ((Bf+1)^kg * (n+1)^K) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left 5 h3
          have e3 : Bg * ((Bf+1)^kg * (n+1)^(kf*kg)) ≤ Bg * ((Bf+1)^kg * (n+1)^K) :=
            Nat.mul_le_mul_left Bg (Nat.mul_le_mul_left _ h2)
          omega
      _ = (2*Bf + 5 + Bg*(Bf+1)^kg) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPComp

/-! ===== Solutions.Atlas_fp_field ===== -/

/-! # Projections: reading a field out of a tuple

`tuple` is the model's input encoding, so a reduction must be able to take it
apart. Both halves come from the two measured-width laws applied to the same
pair of machines: the header printer and the header skipper. -/

namespace AtlasFPField
open Atlas500.B AtlasTMScan AtlasFPClip AtlasFPClipLen AtlasFPDropLen AtlasFPComp

/-! ## What a tuple looks like to the parser -/

theorem takeWhile_run (k : ℕ) (rest : Word) :
    (List.replicate k true ++ (false :: rest)).takeWhile id = List.replicate k true := by
  induction k with
  | zero => simp [List.takeWhile]
  | succ k ih => simpa [List.replicate_succ, List.takeWhile] using ih

theorem drop_run (k : ℕ) (rest : Word) :
    (List.replicate k true ++ (false :: rest)).drop (k+1) = rest := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

theorem tuple_cons_eq (x : Word) (xs : List Word) :
    tuple (x :: xs) = List.replicate x.length true ++ (false :: (x ++ tuple xs)) := by
  simp [tuple, frame, List.append_assoc]

theorem runLen_tuple (x : Word) (xs : List Word) : runLen (tuple (x :: xs)) = x.length := by
  rw [runLen, tuple_cons_eq, takeWhile_run, List.length_replicate]

theorem drop_header_tuple (x : Word) (xs : List Word) :
    (tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1) = x ++ tuple xs := by
  rw [runLen_tuple, tuple_cons_eq, drop_run]

/-! ## The head field -/

theorem fp_field_head : ∃ p : Word → Word, FP p ∧ ∀ (x : Word) (xs : List Word),
    p (tuple (x :: xs)) = x := by
  refine ⟨fun w => clip (w.drop (runLen w + 1)) (unary (runLen w)).length,
    fp_clip_len _ _ fp_skip_header fp_header, fun x xs => ?_⟩
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show clip ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1))
      (unary (runLen (tuple (x :: xs)))).length = x
  rw [drop_header_tuple x xs, h2, clip, List.take_left' rfl]
  rw [show x.length - (x ++ tuple xs).length = 0 by simp]
  simp

/-! ## The tail fields -/

theorem fp_field_tail : ∃ p : Word → Word, FP p ∧ ∀ (x : Word) (xs : List Word),
    p (tuple (x :: xs)) = tuple xs := by
  refine ⟨fun w => (w.drop (runLen w + 1)).drop (unary (runLen w)).length,
    fp_drop_len _ _ fp_skip_header fp_header, fun x xs => ?_⟩
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1)).drop
      (unary (runLen (tuple (x :: xs)))).length = tuple xs
  rw [drop_header_tuple x xs, h2, List.drop_left' rfl]

/-! ## Every field, by composition -/

theorem fp_field (i : ℕ) : ∃ p : Word → Word, FP p ∧
    ∀ (xs : List Word) (hi : i < xs.length), p (tuple xs) = xs[i] := by
  induction i with
  | zero =>
    obtain ⟨p, hp, hspec⟩ := fp_field_head
    refine ⟨p, hp, fun xs hi => ?_⟩
    cases xs with
    | nil => simp at hi
    | cons x rest => simpa using hspec x rest
  | succ i ih =>
    obtain ⟨p, hp, hspec⟩ := ih
    obtain ⟨q, hq, hqspec⟩ := fp_field_tail
    refine ⟨fun w => p (q w), fp_comp q p hq hp, fun xs hi => ?_⟩
    cases xs with
    | nil => simp at hi
    | cons x rest =>
      have hlt : i < rest.length := by simpa using hi
      show p (q (tuple (x :: rest))) = _
      rw [hqspec x rest, hspec rest hlt]
      simp

end AtlasFPField

/-! ===== Solutions.Atlas_fp_arith ===== -/

/-! # Branch-free arithmetic on measured lengths

`drop` truncates, so truncated subtraction of lengths is available; with it,
minimum, maximum and the comparison indicator need no conditional branch. -/

namespace AtlasFPArith
open Atlas500.B AtlasTMEmit AtlasFPConcat AtlasFPPack AtlasFPMul AtlasFPGauge
open AtlasFPDropLen AtlasFPClipLen AtlasFPClip

/-- Truncated subtraction. -/
theorem fp_unary_sub (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length - (h w).length)) := by
  have hd := fp_unary_len _ (fp_drop_len f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  simp

/-- Minimum, as `a - (a - b)`. -/
theorem fp_unary_min (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (min (f w).length (h w).length)) := by
  have hd := fp_unary_sub f (fun w => unary ((f w).length - (h w).length)) hf
    (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate]
  omega

/-- Maximum, as `b + (a - b)`. -/
theorem fp_unary_max (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (max (f w).length (h w).length)) := by
  have hd := fp_unary_add h (fun w => unary ((f w).length - (h w).length)) hh
    (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate]
  omega

/-- The comparison indicator: one mark when `|f w| ≤ |h w|`, none otherwise.
A conditional with no branch in the machine. -/
theorem fp_le_indicator (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (if (f w).length ≤ (h w).length then 1 else 0)) := by
  have hd := fp_unary_sub (fun _ => [true]) (fun w => unary ((f w).length - (h w).length))
    (fp_const [true]) (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate, List.length_cons, List.length_nil]
  by_cases hc : (f w).length ≤ (h w).length
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/-- A constant, in unary. -/
theorem fp_unary_const (c : ℕ) : FP (fun _ : Word => unary c) := fp_const (unary c)

/-- Scaling a measured length by a constant. -/
theorem fp_unary_smul (c : ℕ) (f : Word → Word) (hf : FP f) :
    FP (fun w => unary (c * (f w).length)) := by
  have hd := fp_unary_mul (fun _ => unary c) f (fp_unary_const c) hf
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 2
  simp [unary]

/-- Prefix of a measured length. `clip` pads, so cap the length at what is there. -/
theorem take_eq_clip (v : Word) (k : ℕ) : v.take k = clip v (min k v.length) := by
  simp only [clip]
  rcases le_or_gt k v.length with hk | hk
  · rw [min_eq_left hk]
    simp [Nat.sub_eq_zero_of_le hk]
  · rw [min_eq_right (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (le_refl _)]
    simp

theorem fp_take_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => (f w).take (h w).length) := by
  have hm : FP (fun w => unary (min (h w).length (f w).length)) := fp_unary_min h f hh hf
  have h1 := fp_clip_len f (fun w => unary (min (h w).length (f w).length)) hf hm
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h1
  rw [take_eq_clip]
  congr 1
  simp [unary]

end AtlasFPArith

/-! ===== Solutions.Atlas_fp_fields ===== -/

/-! # Field extractors with a length bound on every input

`fp_field` gives the fields of a tuple existentially, which is not enough when a
construction has to bound the length of its own state on *arbitrary* words — a
bounded iteration asks exactly that. These extractors are concrete functions with
a proved bound `|hdF w| ≤ |w|` that holds whatever `w` is, well formed or not. -/

namespace AtlasFPFields
open Atlas500.B AtlasTMScan AtlasTMEmit AtlasFPClip AtlasFPClipLen AtlasFPDropLen
open AtlasFPComp AtlasFPField AtlasFPConcat AtlasFPPack AtlasFPGauge AtlasFPArith

/-! ## Named field extractors, with length bounds for every input -/

def hdF (w : Word) : Word := clip (w.drop (runLen w + 1)) (unary (runLen w)).length
def tlF (w : Word) : Word := (w.drop (runLen w + 1)).drop (unary (runLen w)).length

theorem fp_hdF : FP hdF := fp_clip_len _ _ fp_skip_header fp_header
theorem fp_tlF : FP tlF := fp_drop_len _ _ fp_skip_header fp_header

theorem clip_len (v : Word) (m : ℕ) : (clip v m).length = m := by
  simp only [clip, List.length_append, List.length_take, List.length_replicate]
  omega

@[simp] theorem hdF_len (w : Word) : (hdF w).length = runLen w := by
  rw [hdF, clip_len]
  simp [unary]

theorem hdF_le (w : Word) : (hdF w).length ≤ w.length := by
  rw [hdF_len]; exact runLen_le w

theorem tlF_le (w : Word) : (tlF w).length ≤ w.length := by
  simp only [tlF, List.length_drop]
  omega

theorem hdF_tuple (x : Word) (xs : List Word) : hdF (tuple (x :: xs)) = x := by
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show clip ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1))
      (unary (runLen (tuple (x :: xs)))).length = x
  rw [drop_header_tuple x xs, h2, clip, List.take_left' rfl]
  rw [show x.length - (x ++ tuple xs).length = 0 by simp]
  simp

theorem tlF_tuple (x : Word) (xs : List Word) : tlF (tuple (x :: xs)) = tuple xs := by
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1)).drop
      (unary (runLen (tuple (x :: xs)))).length = tuple xs
  rw [drop_header_tuple x xs, h2, List.drop_left' rfl]

theorem fp_state4 (a b c d : Word → Word) (ha : FP a) (hb : FP b) (hc : FP c) (hd : FP d) :
    FP (fun w => tuple [a w, b w, c w, d w]) := by
  have h : FP (fun w => frame (a w) ++ (frame (b w) ++ (frame (c w) ++ (frame (d w) ++ [])))) :=
    fp_concat _ _ (fp_frame _ ha) (fp_concat _ _ (fp_frame _ hb)
      (fp_concat _ _ (fp_frame _ hc) (fp_concat _ _ (fp_frame _ hd) (fp_const []))))
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  simp [tuple, List.flatMap]


end AtlasFPFields

/-! ===== Solutions.Atlas_sampler_comp ===== -/

/-! # Fast samplers are closed under polynomial-time post-processing

Every reduction that uses an adversary as a subroutine has the same shape: run
the adversary on the challenge it already expects, then reshape its reply. The
security definition quantifies only over *fast* samplers, so such a reduction is
admissible only if reshaping keeps a sampler fast. It does: the randomness budget
is unchanged, so the two samplers agree on which random tapes are in scope, and
the witness for the reshaped one is the old witness followed by the reshaping
function, with the challenge recovered from the first field of the pair. -/

namespace AtlasSamplerComp
open Atlas500.B AtlasFPComp AtlasFPPack AtlasFPFields

/-- Run `S`, then apply `g` to the challenge paired with the reply. -/
def post (S : Sampler Word Word) (g : Word → Word) : Sampler Word Word :=
  ⟨S.B, S.k, fun x r => g (tuple [x, S.sample x r])⟩

theorem randLen_post (S : Sampler Word Word) (g : Word → Word) (x : Word) :
    randLen (post S g) id x = randLen S id x := rfl

theorem fastSampler_post (S : Sampler Word Word) (hS : fastSampler id id S)
    (g : Word → Word) (hg : FP g) : fastSampler id id (post S g) := by
  obtain ⟨F, hF, hFs⟩ := hS
  refine ⟨fun u => g (tuple [hdF u, F u]), fp_comp _ _ (fp_tuple2 _ _ fp_hdF hF) hg, ?_⟩
  intro x r hr
  show g (tuple [hdF (tuple [x, r]), F (tuple [x, r])]) = g (tuple [x, S.sample x r])
  rw [hdF_tuple x [r]]
  have h := hFs x r hr
  simp only [id] at h
  rw [h]

end AtlasSamplerComp

/-! ===== Solutions.ISIS_converse ===== -/

/-! # From one-wayness of the candidate back to binary ISIS

The forward direction (`inversion_transfer`) bounds the inversion probability of
`candidate` by the ISIS success probability. This is the converse: a solver for
binary ISIS becomes an inverter for `candidate`, so if `candidate` is one way
then binary ISIS is hard.

The reduction is almost trivial on the challenge side, because the two games
hand out the same word: the inverter's challenge `tuple [unary N, candidate w, []]`
*is* the ISIS challenge `tuple [unary N, output N A t, []]`. What the reduction
must do is on the reply side — turn a claimed binary solution into a full
preimage of the challenge, which means re-emitting the matrix that the challenge
already contains. That reshaping is isolated here as a hypothesis `rebuild`; this
file proves that any such reshaping suffices, and that the resulting inverter is
a legal (fast) sampler. -/

namespace TCS7167BinaryISIS
open Atlas500.B AtlasFPFields AtlasSamplerComp
open scoped BigOperators

theorem negligible_mono {p q : ℕ → ℝ} (hp : negligible p) (h : ∀ n, q n ≤ p n) :
    negligible q := by
  intro d hd
  obtain ⟨N, hN⟩ := hp d hd
  exact ⟨N, fun n hn => le_trans (h n) (hN n hn)⟩

/-- The reduction's post-processor, as a function of `tuple [challenge, reply]`. -/
def reshape (rebuild : Word → Word → Word) (u : Word) : Word := rebuild (hdF u) (hdF (tlF u))

theorem reshape_pair (rebuild : Word → Word → Word) (c z : Word) :
    reshape rebuild (tuple [c, z]) = rebuild c z := by
  rw [reshape, hdF_tuple c [z], tlF_tuple c [z], hdF_tuple z []]

/-- The inverter's game at a fixed matrix and plant. -/
noncomputable def invGame (I : Sampler Word Word) (N : ℕ)
    (A : Matrix (level N)) (x : Plant (level N)) : ℝ :=
  mean I id (tuple [unary N, output N A (syndrome A x), []])
    (fun z => indicator (candidate z = output N A (syndrome A x)))

/-- Any polynomial-time reshaping that turns a correct ISIS answer into a
preimage of the challenge carries one-wayness of `candidate` back to `ISISHard`. -/
theorem isis_hard_of_oneWay (rebuild : Word → Word → Word)
    (hfp : ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z)
    (hcorrect : ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
      syndrome A (guess N z) = t →
      candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t) :
    oneWay false false candidate → ISISHard := by
  obtain ⟨g, hg, hgz⟩ := hfp
  rintro ⟨-, how⟩
  rw [← planted_hard_iff]
  intro S hS
  have hI : fastSampler id id (post S g) := fastSampler_post S hS _ hg
  have hneg := how (post S g) hI (fun _ => [])
    ⟨0, 0, by simp [polyBound]⟩ (fun _ _ => rfl)
  refine negligible_mono hneg (fun N => ?_)
  have hind : ∀ (y z : Word), ((false = true → z.length = N) ∧ candidate z = y)
      = (candidate z = y) := by
    intro y z
    simp
  simp only [hind]
  have hrw : (fun w : Cube N => mean (post S g) id
        (tuple [unary N, candidate (List.ofFn w), []])
        fun z => indicator (candidate z = candidate (List.ofFn w)))
      = (fun w : Cube N =>
          invGame (post S g) N ((layout N) w).1.2 ((layout N) w).1.1) :=
    funext fun w => by rw [invGame, candidate_on_cube]
  rw [hrw, layout_average N (invGame (post S g) N)]
  have hp : plantedSolve S N
      = avg (fun A : Matrix (level N) => avg fun x : Plant (level N) =>
          test S N A (syndrome A x)) := rfl
  rw [hp]
  refine avg_mono fun A => avg_mono fun x => ?_
  unfold test invGame mean
  rw [dollars_eq_avg, dollars_eq_avg]
  refine avg_mono fun r => ?_
  have hsample : ∀ c r' : Word, (post S g).sample c r' = rebuild c (S.sample c r') :=
    fun c r' => by
      show g (tuple [c, S.sample c r']) = _
      rw [hgz]
  show indicator (syndrome A (guess N (S.sample _ _)) = syndrome A x)
    ≤ indicator (candidate ((post S g).sample _ _) = _)
  rw [hsample]
  unfold indicator
  split_ifs with h1 h2
  · norm_num
  · exact absurd (hcorrect N A (syndrome A x) _ h1) h2
  · norm_num
  · norm_num

/-- `reshape` is a witness for the hypothesis of `isis_hard_of_oneWay`, so an
`FP` two-argument formatter is enough. -/
theorem fp_pair_of_reshape (rebuild : Word → Word → Word) (h : FP (reshape rebuild)) :
    ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z :=
  ⟨reshape rebuild, h, reshape_pair rebuild⟩

end TCS7167BinaryISIS

/-! ===== Solutions.AtlasFP_bit_stacks ===== -/

namespace AtlasBitStacks
open Atlas500.B

private abbrev Phase (Q : Type) (t : ℕ) := Q ⊕ (Q × (Fin (t+1) → Option Bool))

private noncomputable def code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := by
  classical
  haveI : Nonempty (Phase Q t) := ⟨Sum.inl q⟩
  let e : Phase Q t ≃ Fin (Fintype.card (Phase Q t) - 1 + 1) := (Fintype.equivFin (Phase Q t)).trans (finCongr (by have := Fintype.card_pos (α := Phase Q t); omega))
  exact e.trans (Equiv.swap (e (Sum.inl q)) 0)

private theorem start_code {Q : Type} [Fintype Q] {t : ℕ} (q : Q) :
    code (t := t) q (Sum.inl q) = 0 := by simp [code]

private def letter : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private def decode (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

private theorem decode_letter (b : Option Bool) : decode (letter b) = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def dir : Edit → Move
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

private def pending : Edit → Option Bool
  | .push b => some b
  | _ => none

private def resultCell (b : Option Bool) (old : Fin 3) : Fin 3 :=
  match b with
  | none => old
  | some x => letter (some x)

noncomputable def compile {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) : TM where
  states := Fintype.card (Phase Q t) - 1
  tapes := t
  symbols := 0
  table := fun state read _ =>
    match (code P.start).symm state with
    | .inl q =>
      match P.table q (fun i => decode (read i)) with
      | none => .halt
      | some (next,cmd,out) =>
        .step (code P.start (.inr (next, fun i => pending (cmd i))))
          read (fun i => dir (cmd i)) out
    | .inr (q,writes) =>
      .step (code P.start (.inl q)) (fun i => resultCell (writes i) (read i))
        (fun _ => .stay) none

private def offset (p : ℤ) : Edit → ℤ
  | .keep => p
  | .pop => p+1
  | .push _ => p-1

/-- A stack is read starting at its head and continuing to the right. Cells
strictly to its left are unrestricted, so a push can reuse any such cell. -/
private def Represents (w : Word) (p : ℤ) (cells : ℤ → Fin 3) : Prop :=
  ∀ j : ℕ, cells (p+j) = letter (w[j]?)

private theorem edit_correct (w : Word) (p : ℤ) (c : ℤ → Fin 3)
    (h : Represents w p c) (e : Edit) :
    let p' := offset p e
    Represents (e.apply w) p' (fun x =>
      if x = p' then resultCell (pending e) (c p') else c x) := by
  intro p' j
  cases e with
  | keep =>
    simp only [p', offset, Edit.apply, pending, resultCell]
    split
    · rename_i he
      simpa [he] using h j
    · exact h j
  | pop =>
    simp only [p', offset, Edit.apply, pending, resultCell, List.getElem?_tail]
    have ha : p + 1 + ↑j = p + ↑(j+1) := by omega
    rw [ha]
    split
    · rename_i he
      rw [← he]; exact h (j+1)
    · exact h _
  | push b =>
    cases j with
    | zero => simp [p', offset, Edit.apply, pending, resultCell]
    | succ j =>
      have he : p - 1 + ↑(j+1) ≠ p-1 := by omega
      simpa only [p', offset, Edit.apply, List.getElem?_cons_succ, if_neg (by omega : p + (j:ℤ) ≠ p-1),
        show p-1+↑(j+1) = p+↑j by omega] using h j

private def changeCfg {M : TM} (s : Config M) (q : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M :=
  ⟨q, fun i => match mv i with
    | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1,
   fun i j => if j = s.head i then wr i else s.cells i j, out.toList ++ s.revOutput⟩

private theorem step_sim {M : TM} (s : Config M) (fuel : ℕ) {q wr mv out}
    (h : M.table s.q (fun i => s.cells i (s.head i)) false = .step q wr mv out) :
    sim M (fuel+1) (fun _ => false) s =
    sim M fuel (fun _ => false) (changeCfg s q wr mv out) := by
  rw [sim, h]
  rfl

private theorem simulate {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ)
    (q : Q) (bank : Bank t) (s : Config (compile P)) (hq : s.q = code P.start (.inl q))
    (hbank : ∀ i, Represents (bank i) (s.head i) (s.cells i)) :
    sim (compile P) (2*fuel) (fun _ => false) s = run P fuel q bank s.revOutput := by
  induction fuel generalizing q bank s with
  | zero => rfl
  | succ fuel ih =>
    have hread : (fun i : Fin (t+1) => decode (s.cells i (s.head i))) = fun i => (bank i)[0]? := by
      funext i
      rw [show s.cells i (s.head i) = letter ((bank i)[0]?) by change @Eq (Fin 3) _ _; simpa using hbank i 0, decode_letter]
    rw [show 2*(fuel+1) = (2*fuel+1)+1 by omega]
    cases ht : P.table q (fun i => (bank i)[0]?) with
    | none =>
      have hh : (compile P).table s.q (fun i => s.cells i (s.head i)) false = .halt := by
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      simp only [sim, hh, run, ht]
    | some inst =>
      obtain ⟨next,cmd,out⟩ := inst
      let mid := changeCfg s (code P.start (.inr (next, fun i => pending (cmd i))))
        (fun i => s.cells i (s.head i)) (fun i => dir (cmd i)) out
      have first : sim (compile P) (2*fuel+1+1) (fun _ => false) s =
          sim (compile P) (2*fuel+1) (fun _ => false) mid := by
        apply step_sim
        simp only [compile, hq, Equiv.symm_apply_apply, hread, ht]
      let finalCfg := changeCfg mid (code P.start (.inl next))
        (fun i => resultCell (pending (cmd i)) (mid.cells i (mid.head i))) (fun _ => .stay) none
      have second : sim (compile P) (2*fuel+1) (fun _ => false) mid =
          sim (compile P) (2*fuel) (fun _ => false) finalCfg := by
        apply step_sim
        simp only [compile, mid, changeCfg, Equiv.symm_apply_apply]
      rw [first, second, run, ht]
      apply ih (s := finalCfg) (hq := rfl)
      intro i
      have hhead : mid.head i = offset (s.head i) (cmd i) := by simp only [mid, changeCfg]; cases cmd i <;> rfl
      have hc (j : ℤ) : mid.cells i j = s.cells i j := by simp [mid, changeCfg]; rintro rfl; rfl
      change Represents _ (mid.head i) (fun j => if j = mid.head i then
        resultCell (pending (cmd i)) (mid.cells i (mid.head i)) else mid.cells i j)
      simp only [hc, hhead]
      exact edit_correct _ _ _ (hbank i) _

theorem compile_det {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (fuel : ℕ) (w : Word) :
    det (compile P) w (2*fuel) = run P fuel P.start (input t w) [] := by
  apply simulate (s := initial (compile P) w)
  · exact (start_code _).symm
  · intro i j
    change (if i = 0 ∧ (0:ℤ)+↑j ≥ 0 then
        match w[((0:ℤ)+↑j).toNat]? with | none => 0 | some false => 1 | some true => 2
      else 0) = letter ((input t w i)[j]?)
    by_cases hi : i = 0
    · simp [hi, input]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hi, input, letter]

theorem fp_of_program {Q : Type} [Fintype Q] {t : ℕ} (P : Program Q t) (B k : ℕ)
    (f : Word → Word) (h : ∀ w, run P (polyBound B k w.length) P.start (input t w) [] = some (f w)) :
    FP f := by
  refine ⟨compile P, 2*B, k, fun w => ?_⟩
  simpa only [polyBound, Nat.mul_assoc] using (compile_det P (polyBound B k w.length) w).trans (h w)

end AtlasBitStacks

/-! ===== Solutions.TCS7167_bit_evaluator ===== -/

namespace TCS7167BitEvaluator
open Atlas500.B TCS7167PackedSubsetSum

/-- Add two little-endian rows. Discard the outgoing carry at the fixed
width. The published encoding always supplies rows of equal length. -/
def addRow : Word → Word → Bool → Word
  | a :: as, b :: bs, c =>
    (a ^^ b ^^ c) :: addRow as bs ((a && b) || ((a ^^ b) && c))
  | _, _, _ => []

def number : Word → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * number bs

theorem length_add (a b : Word) (c : Bool) (h : a.length = b.length) :
    (addRow a b c).length = a.length := by
  induction a generalizing b c with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [addRow, List.length_cons]; rw [ih _ _ (by simpa using h)]

private theorem carry_identity (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The truncated carry is the only discrepancy from ordinary addition. -/
theorem add_exact (a b : Word) (c : Bool) (h : a.length = b.length) :
    ∃ overflow : Bool, number (addRow a b c) + 2^a.length * overflow.toNat =
      number a + number b + c.toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [number, addRow]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨e, he⟩ := ih ys ((x && y) || ((x ^^ y) && c)) (by simpa using h)
      refine ⟨e, ?_⟩
      simp only [number, addRow, List.length_cons, pow_succ]
      nlinarith [carry_identity x y c]

/-- Consume the selector and weights streams. The accumulator keeps the
same width and each selected row triggers one carry pass. -/
def process (m : ℕ) : Word → Word → Word → Word
  | [], _, acc => acc
  | selected :: xs, rows, acc =>
    process m xs (rows.drop m)
      (if selected then addRow (rows.take m) acc false else acc)

def payload (w : Word) : Word :=
  let k := level w.length
  let n := items k
  let m := width k
  let rows := (w.drop n).take (n*m)
  rows ++ process m (w.take n) rows (List.replicate m false)

private theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

private theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

private theorem residueBits_number (k : ℕ) (x : Cube (width k)) :
    residueBits k x = ((number (List.ofFn x) : ℕ) : Residue k) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun j => finTwoEquiv.symm (x j))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases hx : x j <;> rfl

private theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

private theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

private theorem process_spec {m n : ℕ} (xs : Cube n) (rows : Fin n → Cube m)
    (acc : Word) (ha : acc.length = m) :
    let result := process m (List.ofFn xs) (List.ofFn (fun i => List.ofFn (rows i))).flatten acc
    result.length = m ∧ (number result : ZMod (2^m)) = number acc +
      ∑ i, (if xs i then (number (List.ofFn (rows i)) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [process] using ha
  | succ n ih =>
    simp only [List.ofFn_succ (f := xs), List.ofFn_succ (f := fun i => List.ofFn (rows i)),
      List.flatten_cons, process, Fin.sum_univ_succ]
    have takeRow (v : Word) : (List.ofFn (rows 0) ++ v).take m = List.ofFn (rows 0) :=
      List.take_left' List.length_ofFn
    have dropRow (v : Word) : (List.ofFn (rows 0) ++ v).drop m = v :=
      List.drop_left' List.length_ofFn
    simp only [takeRow, dropRow]
    split
    · rename_i h
      obtain ⟨hlen,hval⟩ := ih (fun i => xs i.succ) (fun i => rows i.succ)
        (addRow (List.ofFn (rows 0)) acc false) (by rw [length_add]; all_goals simp [ha])
      refine ⟨hlen, ?_⟩
      rw [hval, add_mod List.length_ofFn ha]
      ac_rfl
    · rename_i h
      simpa [h] using ih (fun i => xs i.succ) (fun i => rows i.succ) acc ha

private theorem encode_sum (k : ℕ) (r : Residue k) (bs : Word)
    (hl : bs.length = width k) (hv : (number bs : Residue k) = r) :
    List.ofFn ((residueBits k).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (width k), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

private theorem public_output (k : ℕ) (a : Weights k) (r : Residue k) :
    List.ofFn ((publicBits k).symm (a,r)) =
    List.ofFn ((weightBits k).symm a) ++ List.ofFn ((residueBits k).symm r) := by
  let u := (publicBits k).symm (a,r)
  have h := (publicBits k).apply_symm_apply (a,r)
  have ha := congrArg (fun v => (weightBits k).symm v.1) h
  have hr := congrArg (fun v => (residueBits k).symm v.2) h
  change (weightBits k).symm (weightBits k _) = _ at ha
  change (residueBits k).symm (residueBits k _) = _ at hr
  rw [Equiv.symm_apply_apply] at ha hr
  rw [← ha, ← hr, List.ofFn_add]
  rfl

private theorem row_values (k : ℕ) (raw : Cube (items k * width k)) :
    let rows := fun (i : Fin (items k)) (j : Fin (width k)) =>
      raw (finProdFinEquiv (i,j))
    List.ofFn raw = (List.ofFn fun i => List.ofFn (rows i)).flatten ∧
      ∀ i, weightBits k raw i = (number (List.ofFn (rows i)) : Residue k) := by
  intro rows
  constructor
  · rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    apply congrArg raw
    apply Fin.ext
    change i.val * width k + j.val = j.val + width k * i.val
    ring
  · intro i
    exact residueBits_number k (rows i)

private theorem fields (w : Word) :
    let k := level w.length
    let ax := (layout w.length w.get).1
    w.take (items k) = List.ofFn ax.2 ∧
    (w.drop (items k)).take (items k * width k) = List.ofFn ((weightBits k).symm ax.1) := by
  intro k ax
  have fit : budget k ≤ w.length :=
    Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, items,width])
  change items k + items k * width k ≤ w.length at fit
  constructor
  · apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  · apply List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; dsimp [k] at *; omega)
    intro i h _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    change _ = ((weightBits k).symm (weightBits k _) _) 
    rw [Equiv.symm_apply_apply]
    rfl

/-- The exact published word function, including all padding and zero-width
cases, is computed by the selector-controlled bit-serial evaluator. -/
theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payload w := by
  let k := level w.length
  let ax := (layout w.length w.get).1
  let raw := (weightBits k).symm ax.1
  let rows := fun (i : Fin (items k)) (j : Fin (width k)) => raw (finProdFinEquiv (i,j))
  obtain ⟨hsel, hraw⟩ := fields w
  change w.take (items k) = List.ofFn ax.2 at hsel
  change (w.drop (items k)).take (items k * width k) = List.ofFn raw at hraw
  let result := process (width k) (List.ofFn ax.2) (List.ofFn raw) (List.replicate (width k) false)
  obtain ⟨flatten, vals⟩ := row_values k raw
  have spec := process_spec ax.2 rows (List.replicate (width k) false) (by simp)
  change _ = (List.ofFn fun i => List.ofFn (rows i)).flatten at flatten
  rw [← flatten] at spec
  obtain ⟨hlen, hval⟩ := spec
  have vs (i : Fin (items k)) : ax.1 i = (number (List.ofFn (rows i)) : Residue k) := by
    simpa only [raw, Equiv.apply_symm_apply] using vals i
  have hv : (number result : Residue k) = value ax.1 ax.2 := by
    simpa only [value, vs, zero_number, Nat.cast_zero, zero_add] using hval
  change List.replicate w.length true ++ false :: List.ofFn ((publicBits k).symm (ax.1, value ax.1 ax.2)) = _
  rw [public_output, encode_sum k _ result hlen hv]
  unfold payload
  change _ = List.replicate w.length true ++ false ::
    ((w.drop (items k)).take (items k * width k) ++ process (width k) (w.take (items k))
      ((w.drop (items k)).take (items k * width k)) (List.replicate (width k) false))
  rw [hsel, hraw]

end TCS7167BitEvaluator

/-! ===== Solutions.TCS7167_row_machine ===== -/

namespace TCS7167RowMachine
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator

/-- Header is one true bit per accumulator cell, then false. Each row
starts with its selector, followed by (true, digit) pairs and a false stop. -/
inductive PC where
  | header | start | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

private def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

private def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => some (.flush, ops .keep .keep .keep, none)
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => none
      | some b => some (.flush, ops .keep .pop .keep, some b)

/-- A polynomial clock on all words, including malformed packets. -/
private def rank : PC → ℕ
  | .rewind => 2
  | .start => 1
  | _ => 0

private def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

private theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

private theorem run_mono {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

private def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

private theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono program _ f (by omega) _ _ _ _ ha

private theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

private theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) : run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem transduce_fp : FP transduce := fp_of_program program 6 1 transduce transduce_clock

private theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

private theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

private theorem flush_ok (acc rev : Word) :
    eval .flush (bank [] acc []) rev = rev.reverse ++ acc := by
  induction acc generalizing rev with
  | nil => simpa using eval_halt (q := .flush) (st := bank [] [] []) rev rfl
  | cons b tail ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

private theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

def foldRows : List (Bool × Word) → Word → Word
  | [], acc => acc
  | (s,row)::xs, acc => foldRows xs (if s then addRow row acc false else acc)

private theorem rows_ok (m : ℕ) (rows : List (Bool × Word)) (acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rows, p.2.length = m) :
    eval .start (bank (packets rows) acc []) rev =
    rev.reverse ++ (rows.map Prod.snd).flatten ++ foldRows rows acc := by
  induction rows generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .keep .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packets, foldRows] using flush_ok acc rev
  | cons pair rows ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start (.flag s false) _ _ _ _ .pop .keep .keep none rfl).trans ?_
    rw [show Edit.pop.apply (packets ((s,row)::rows)) = digits row ++ packets rows by rfl]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem transduce_encode (m : ℕ) (rows : List (Bool × Word))
    (hw : ∀ p ∈ rows, p.2.length = m) :
    transduce (encode m rows) = (rows.map Prod.snd).flatten ++ foldRows rows (List.replicate m false) := by
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce encode
  rw [hb, header_ok]
  simpa using rows_ok m rows (List.replicate m false) [] (by simp) hw

end TCS7167RowMachine

/-! ===== Solutions.ISIS_format_spec ===== -/

/-! Interface for `TCS7167BinaryISIS.candidate_fp`.
The formatter produces one subset-sum instance per matrix row. The
multi-instance transducer evaluates them in order. -/

namespace TCS7167ISISFormat
open Atlas500.B TCS7167BinaryISIS TCS7167RowMachine

/-- Packets with an explicit continuation marker: `true, selector, digits row`,
then a final `false` that closes the instance. -/
def packetsM : List (Bool × Word) → Word
  | [] => [false]
  | (s,r)::xs => true :: s :: (digits r ++ packetsM xs)

/-- One instance: accumulator width in unary, delimiter, then the packets. -/
def instanceWord (e : ℕ) (rs : List (Bool × Word)) : Word :=
  List.replicate e true ++ false :: packetsM rs

/-- The `m` consecutive `e`-bit entries at the start of `data`. -/
def entries (e m : ℕ) (data : Word) : List Word :=
  (List.range m).map fun l => (data.drop (l*e)).take e

/-- Row `i`: selectors are the plant bits, rows are the entries `A i l`. -/
def rowPairs (w : Word) (i : ℕ) : List (Bool × Word) :=
  let j := level w.length
  (w.take (cols j)).zip (entries (ebits j) (cols j) (w.drop (cols j + i * (cols j * ebits j))))

def formatISIS (w : Word) : Word :=
  ((List.range (rows (level w.length))).map fun i =>
    instanceWord (ebits (level w.length)) (rowPairs w i)).flatten

/-- Expected output of one instance: copied entries, then the little-endian
truncated sum of the selected entries. -/
def rowOut (e : ℕ) (rs : List (Bool × Word)) : Word :=
  (rs.map Prod.snd).flatten ++ foldRows rs (List.replicate e false)

def payloadISIS (w : Word) : Word :=
  ((List.range (rows (level w.length))).map fun i =>
    rowOut (ebits (level w.length)) (rowPairs w i)).flatten

end TCS7167ISISFormat

/-! ===== Solutions.ISIS_payload_eq ===== -/

namespace TCS7167ISISPayload
open Atlas500.B TCS7167BinaryISIS TCS7167ISISFormat TCS7167RowMachine TCS7167BitEvaluator
open scoped BigOperators

theorem ofFn_blocks {r L : ℕ} {β : Type} (E : Cube L ≃ β) (a : Fin r → β) :
    List.ofFn ((((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => E)).symm a) =
    (List.ofFn fun i => List.ofFn (E.symm (a i))).flatten := by
  rw [List.ofFn_mul]
  congr 1; congr 1; funext i; congr 1; funext l
  have hk : (⟨i * L + l, by
      calc ↑i * L + ↑l < (↑i + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left l.prop _
        _ ≤ r * L := Nat.mul_le_mul_right _ i.prop⟩ : Fin (r*L)) = finProdFinEquiv (i,l) :=
    Fin.ext (by simp [finProdFinEquiv]; ring)
  rw [hk]
  simp [Equiv.arrowCongr, Equiv.curry, Equiv.piCongrRight]

theorem ofFn_split {p q : ℕ} (u : Cube p) (v : Cube q) :
    List.ofFn ((split p q).symm (u,v)) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  congr 1
  · congr 1; funext i
    show (split p q).symm (u,v) (Fin.castAdd q i) = u i
    simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.refl_symm, Equiv.refl_apply]
  · congr 1; funext i
    simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr, Equiv.refl_symm, Equiv.refl_apply]

theorem sum_digits {m : ℕ} (x : Cube m) :
    number (List.ofFn x) = ∑ j : Fin m, (x j).toNat * 2^j.val := by
  induction m with
  | zero => simp [number]
  | succ m ih =>
    rw [List.ofFn_succ, number, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]; ring

theorem fin_to_residue {q : ℕ} [NeZero q] (t : Fin q) :
    (ZMod.finEquiv q t) = ((t.val : ℕ) : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    apply Fin.ext
    change t.val = t.val % (q+1)
    exact (Nat.mod_eq_of_lt t.isLt).symm

theorem residueBits_number (j : ℕ) (x : Cube (ebits j)) :
    residueBits j x = ((number (List.ofFn x) : ℕ) : Residue j) := by
  rw [sum_digits]
  change ZMod.finEquiv _ (finFunctionFinEquiv (fun i => finTwoEquiv.symm (x i))) = _
  rw [fin_to_residue, finFunctionFinEquiv_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> rfl

theorem zero_number (m : ℕ) : number (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, number, ih]

theorem add_mod {m : ℕ} {u v : Word} (hu : u.length = m) (hv : v.length = m) :
    (number (addRow u v false) : ZMod (2^m)) = (number u : ZMod (2^m)) + number v := by
  obtain ⟨carry, hc⟩ := add_exact u v false (hu.trans hv.symm)
  simp only [hu, Bool.toNat_false, Nat.add_zero] at hc
  have h := congrArg (fun a : ℕ => (a : ZMod (2^m))) hc
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h

theorem encode_sum (j : ℕ) (r : Residue j) (bs : Word)
    (hl : bs.length = ebits j) (hv : (number bs : Residue j) = r) :
    List.ofFn ((residueBits j).symm r) = bs := by
  obtain ⟨x,hx⟩ : ∃ x : Cube (ebits j), List.ofFn x = bs :=
    ⟨fun i => bs.get (Fin.cast hl.symm i), by
      apply List.ext_getElem (by simpa using hl.symm)
      intro i h _
      simp⟩
  rw [← hx] at hv ⊢
  rw [← residueBits_number] at hv
  rw [← hv, Equiv.symm_apply_apply]

theorem foldRows_spec {m n : ℕ} (s : Fin n → Bool) (r : Fin n → Word)
    (hr : ∀ l, (r l).length = m) (acc : Word) (ha : acc.length = m) :
    (foldRows (List.ofFn fun l => (s l, r l)) acc).length = m ∧
    (number (foldRows (List.ofFn fun l => (s l, r l)) acc) : ZMod (2^m)) =
      number acc + ∑ l, (if s l then (number (r l) : ZMod (2^m)) else 0) := by
  induction n generalizing acc with
  | zero => simpa [foldRows] using ha
  | succ n ih =>
    rw [List.ofFn_succ, foldRows, Fin.sum_univ_succ]
    have hacc : (if s 0 then addRow (r 0) acc false else acc).length = m := by
      split
      · rw [length_add _ _ _ ((hr 0).trans ha.symm), hr 0]
      · exact ha
    obtain ⟨hl, hv⟩ := ih (fun l => s l.succ) (fun l => r l.succ) (fun l => hr l.succ) _ hacc
    refine ⟨hl, ?_⟩
    rw [hv]
    by_cases h : s 0
    · simp only [h, if_true]; rw [add_mod (hr 0) ha]; ring
    · simp [h]

theorem ofFn_eq_range {α : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α) (h : ∀ i : Fin n, f i = g i) :
    List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨k, by simpa using h1⟩

theorem fits_len (w : Word) :
    cols (level w.length) + rows (level w.length) * cols (level w.length) * ebits (level w.length)
      ≤ w.length :=
  Nat.findGreatest_spec (P := fun j => budget j ≤ w.length) (Nat.zero_le _) (by simp [budget, cols])

theorem plant_bit (w : Word) (l : Fin (cols (level w.length))) :
    (layout w.length w.get).1.1 l = w.getD l.val false := by
  have hl : l.val < w.length := by have := fits_len w; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

theorem entry_bound {m e n i l b : ℕ} (hi : i < n) (hl : l < m) (hb : b < e) :
    b + e * (l + m * i) < e * m * n := by
  have h1 : b + e * l + 1 ≤ e * m := by
    calc b + e * l + 1 ≤ e * (l+1) := by rw [Nat.mul_succ]; omega
      _ ≤ e * m := Nat.mul_le_mul_left _ hl
  have h2 : e * m * (i+1) ≤ e * m * n := Nat.mul_le_mul_left _ hi
  have e3 : b + e * (l + m * i) = (b + e * l) + e * m * i := by ring
  rw [e3]
  nlinarith

theorem row_bound {m e n i k : ℕ} (hi : i < n) (hk : k < m) :
    i * (m * e) + k * e + e ≤ n * m * e := by
  have h1 : e * (k+1) ≤ e * m := Nat.mul_le_mul_left _ hk
  have h2 : (i+1) * (m * e) ≤ n * (m * e) := Nat.mul_le_mul_right _ hi
  have e1 : i * (m * e) + k * e + e = e * (k+1) + i * (m * e) := by ring
  have e2 : n * m * e = n * (m * e) := by ring
  rw [e1, e2]
  have e3 : (i+1) * (m * e) = e * m + i * (m * e) := by ring
  omega

theorem matrix_entry (w : Word) (i : Fin (rows (level w.length))) (l : Fin (cols (level w.length))) :
    (layout w.length w.get).1.2 i l = residueBits (level w.length) (fun b =>
      w.getD (cols (level w.length) + (b.val + ebits (level w.length) *
        (l.val + cols (level w.length) * i.val))) false) := by
  show residueBits _ _ = residueBits _ _
  congr 1; funext b
  have hb : cols (level w.length) + (b.val + ebits (level w.length) *
      (l.val + cols (level w.length) * i.val)) < w.length := by
    have := entry_bound i.isLt l.isLt b.isLt
    have := fits_len w
    nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rfl

theorem candidate_eq (w : Word) :
    candidate w = List.replicate w.length true ++ false :: payloadISIS w := by
  have hfit := fits_len w
  set j := level w.length with hj
  set m := cols j
  set e := ebits j
  set n := rows j
  have hmc : cols (level w.length) = m := rfl
  have hmc' : cols j = m := rfl
  let x := (layout w.length w.get).1.1
  let A := (layout w.length w.get).1.2
  let E : ℕ → Fin m → Word := fun i l =>
    List.ofFn fun b : Fin e => w.getD (m + (b.val + e * (l.val + m * i))) false
  have hrow : ∀ i : Fin n, rowPairs w i = List.ofFn fun l => (x l, E i l) := by
    intro i
    show (w.take m).zip (entries e m (w.drop (m + i.val * (m * e)))) = _
    have hmN : m ≤ w.length := by omega
    apply List.ext_getElem
    · simp only [List.length_zip, List.length_take, entries, List.length_map, List.length_range,
        List.length_ofFn]
      omega
    intro k h1 h2
    have hk : k < m := by simpa using h2
    simp only [List.getElem_zip, List.getElem_ofFn, List.getElem_take]
    refine Prod.ext ?_ ?_
    · show w[k] = (layout w.length w.get).1.1 ⟨k, hk⟩
      rw [plant_bit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · show (entries e m (w.drop (m + i.val * (m * e))))[k]'_ = E i ⟨k, hk⟩
      simp only [entries, List.getElem_map, List.getElem_range, E]
      apply List.ext_getElem
      · have hb := row_bound (e := e) i.isLt hk
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      intro b hb1 hb2
      have hbe : b < e := by simpa using hb2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      have hidx : m + (b + e * (k + m * i.val)) < w.length := by
        have := entry_bound i.isLt hk hbe; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      congr 1
      ring
  show tag w.length (List.ofFn ((publicBits j).symm fun i => (A i, syndrome A x i))) = _
  unfold tag
  congr 2
  have h1 : List.ofFn ((publicBits j).symm fun i => (A i, syndrome A x i)) =
      (List.ofFn fun i => List.ofFn ((rowBits j).symm (A i, syndrome A x i))).flatten :=
    ofFn_blocks (rowBits j) _
  rw [h1]
  show _ = ((List.range n).map fun i => rowOut e (rowPairs w i)).flatten
  congr 1
  apply ofFn_eq_range
  intro i
  have h2 : List.ofFn ((rowBits j).symm (A i, syndrome A x i)) =
      List.ofFn ((blocks j m).symm (A i)) ++ List.ofFn ((residueBits j).symm (syndrome A x i)) :=
    ofFn_split _ _
  have h3 : List.ofFn ((blocks j m).symm (A i)) =
      (List.ofFn fun l => List.ofFn ((residueBits j).symm (A i l))).flatten :=
    ofFn_blocks (residueBits j) _
  have hAE : ∀ l, List.ofFn ((residueBits j).symm (A i l)) = E i l := by
    intro l
    show List.ofFn ((residueBits j).symm ((layout w.length w.get).1.2 i l)) = _
    rw [matrix_entry, Equiv.symm_apply_apply]
  rw [h2, h3, rowOut, hrow i, List.map_ofFn]
  congr 1
  · exact congrArg (fun L => (List.ofFn L).flatten) (funext fun l => hAE l)
  · have hE : ∀ l, (E i l).length = e := fun l => by simp [E]
    obtain ⟨hl, hv⟩ := foldRows_spec (fun l => x l) (fun l => E i l) hE
      (List.replicate e false) (by simp)
    refine encode_sum j _ _ hl ?_
    rw [hv, zero_number, Nat.cast_zero, zero_add]
    show _ = ∑ l, if x l then A i l else 0
    refine Finset.sum_congr rfl fun l _ => ?_
    have : A i l = (number (E i l) : Residue j) := by
      rw [← hAE l, ← residueBits_number, Equiv.apply_symm_apply]
    rw [this]

end TCS7167ISISPayload

/-! ===== Solutions.ISIS_rebuild_core ===== -/

/-! # The inverse formatter, at the level of bit positions

The challenge payload lays out, for each row, that row's `cols` entries followed
by the row's syndrome entry, every entry `ebits` bits wide. A preimage of the
challenge lays out the plant, then the matrix alone, row-major. So rebuilding a
preimage means deleting one trailing block from each row of the payload, and this
file does the index arithmetic for that deletion. -/

namespace TCS7167Rebuild
open Atlas500.B TCS7167BinaryISIS TCS7167ISISPayload

/-! ## Positions inside concatenations -/

theorem getD_append_left (u v : Word) (k : ℕ) (h : k < u.length) :
    (u ++ v).getD k false = u.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (u v : Word) (k : ℕ) :
    (u ++ v).getD (u.length + k) false = v.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _),
    show u.length + k - u.length = k by omega]

theorem getD_drop (P : Word) (d k : ℕ) : (P.drop d).getD k false = P.getD (d + k) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A position inside a flattened list of equal-length chunks. -/
theorem getD_flatten_ofFn {L : ℕ} : ∀ {n : ℕ} (f : Fin n → Word), (∀ i, (f i).length = L) →
    ∀ (i : Fin n) (s : ℕ), s < L →
    (List.ofFn f).flatten.getD (i.val * L + s) false = (f i).getD s false := by
  intro n
  induction n with
  | zero => intro f _ i; exact absurd i.isLt (by omega)
  | succ n ih =>
    intro f hf i s hs
    rw [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨i', hi'⟩
    · subst h
      rw [show ((0 : Fin (n+1)).val * L + s) = s by simp]
      exact getD_append_left _ _ s (by rw [hf 0]; exact hs)
    · subst hi'
      have hidx : (i'.succ.val * L + s) = (f 0).length + (i'.val * L + s) := by
        rw [hf 0]
        simp [Fin.val_succ]
        ring
      rw [hidx, getD_append_right]
      exact ih (fun i => f i.succ) (fun i => hf i.succ) i' s hs

/-! ## Strided deletion -/

/-- The first `K` bits of each of the first `n` blocks of width `K+E`. -/
def chunks (K E n : ℕ) (P : Word) : Word :=
  (List.range n).flatMap (fun i => (P.drop (i*(K+E))).take K)

theorem chunks_zero (K E : ℕ) (P : Word) : chunks K E 0 P = [] := by simp [chunks]

theorem chunks_succ (K E n : ℕ) (P : Word) :
    chunks K E (n+1) P = P.take K ++ chunks K E n (P.drop (K+E)) := by
  have h : ∀ i : ℕ, (P.drop ((i+1)*(K+E))).take K
      = ((P.drop (K+E)).drop (i*(K+E))).take K := fun i => by
    rw [List.drop_drop, show (K+E) + i*(K+E) = (i+1)*(K+E) by ring]
  rw [chunks, chunks, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.succ_eq_add_one, h, Nat.zero_mul, List.drop_zero]

theorem chunks_len (K E : ℕ) : ∀ (n : ℕ) (P : Word), n*(K+E) ≤ P.length →
    (chunks K E n P).length = n*K := by
  intro n
  induction n with
  | zero => intro P _; simp [chunks_zero]
  | succ n ih =>
    intro P hP
    have hK : K ≤ P.length := by nlinarith [Nat.zero_le (n*(K+E))]
    rw [chunks_succ, List.length_append, List.length_take, ih (P.drop (K+E)) (by
      simp only [List.length_drop]
      have : (n+1)*(K+E) = (K+E) + n*(K+E) := by ring
      omega)]
    have : min K P.length = K := by omega
    rw [this]
    ring

theorem chunks_get (K E : ℕ) : ∀ (n : ℕ) (P : Word), n*(K+E) ≤ P.length →
    ∀ i < n, ∀ s < K, (chunks K E n P).getD (i*K + s) false = P.getD (i*(K+E) + s) false := by
  intro n
  induction n with
  | zero => intro _ _ i hi; exact absurd hi (by omega)
  | succ n ih =>
    intro P hP i hi s hs
    have hsplit : (n+1)*(K+E) = (K+E) + n*(K+E) := by ring
    have hdrop : n*(K+E) ≤ (P.drop (K+E)).length := by
      simp only [List.length_drop]; omega
    rw [chunks_succ]
    cases i with
    | zero =>
      rw [show (0*K + s) = s by ring, show (0*(K+E) + s) = s by ring]
      rw [getD_append_left _ _ s (by
        simp only [List.length_take]
        have : K ≤ P.length := by nlinarith [Nat.zero_le (n*(K+E))]
        omega)]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hs]
    | succ i =>
      have hlen : (P.take K).length = K := by
        simp only [List.length_take]
        have : K ≤ P.length := by nlinarith [Nat.zero_le (n*(K+E))]
        omega
      rw [show ((i+1)*K + s) = (P.take K).length + (i*K + s) by rw [hlen]; ring,
        getD_append_right, ih (P.drop (K+E)) hdrop i (by omega) s hs, getD_drop,
        show (K+E) + (i*(K+E) + s) = (i+1)*(K+E) + s by ring]

/-! ## Lengths and positions of flattened blocks -/

theorem flatten_ofFn_len {n L : ℕ} (f : Fin n → Word) (hf : ∀ i, (f i).length = L) :
    (List.ofFn f).flatten.length = n * L := by
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, hf]
  rw [List.sum_ofFn]
  simp [mul_comm]

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (List.ofFn f).getD k false = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn]
  rfl

/-! ## Where the matrix sits in the challenge payload -/

/-- The payload, written out as rows of entry blocks followed by a syndrome block. -/
theorem payload_flat (j : ℕ) (A : Matrix j) (t : Syndrome j) :
    List.ofFn ((publicBits j).symm fun i => (A i, t i))
      = (List.ofFn fun i : Fin (rows j) =>
          (List.ofFn fun l : Fin (cols j) => List.ofFn ((residueBits j).symm (A i l))).flatten
            ++ List.ofFn ((residueBits j).symm (t i))).flatten := by
  have h1 : List.ofFn ((publicBits j).symm fun i => (A i, t i))
      = (List.ofFn fun i => List.ofFn ((rowBits j).symm (A i, t i))).flatten :=
    ofFn_blocks (rowBits j) _
  rw [h1]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  have h2 : List.ofFn ((rowBits j).symm (A i, t i))
      = List.ofFn ((blocks j (cols j)).symm (A i))
        ++ List.ofFn ((residueBits j).symm (t i)) := ofFn_split _ _
  have h3 : List.ofFn ((blocks j (cols j)).symm (A i))
      = (List.ofFn fun l => List.ofFn ((residueBits j).symm (A i l))).flatten :=
    ofFn_blocks (residueBits j) _
  rw [h2, h3]

theorem entry_block_len (j : ℕ) (A : Matrix j) (i : Fin (rows j)) :
    ∀ l : Fin (cols j), (List.ofFn ((residueBits j).symm (A i l))).length = ebits j :=
  fun l => List.length_ofFn

theorem row_block_len (j : ℕ) (A : Matrix j) (t : Syndrome j) :
    ∀ i : Fin (rows j),
    ((List.ofFn fun l : Fin (cols j) => List.ofFn ((residueBits j).symm (A i l))).flatten
      ++ List.ofFn ((residueBits j).symm (t i))).length
      = cols j * ebits j + ebits j := by
  intro i
  rw [List.length_append, flatten_ofFn_len _ (entry_block_len j A i), List.length_ofFn]

/-- Bit `b` of entry `(i,l)` of the matrix, inside the challenge payload. -/
theorem payload_bit (j : ℕ) (A : Matrix j) (t : Syndrome j)
    (i : Fin (rows j)) (l : Fin (cols j)) (b : Fin (ebits j)) :
    (List.ofFn ((publicBits j).symm fun i => (A i, t i))).getD
        (i.val*(cols j*ebits j + ebits j) + (l.val*ebits j + b.val)) false
      = (residueBits j).symm (A i l) b := by
  have hlt : l.val*ebits j + b.val < cols j * ebits j := by
    have hb : b.val < ebits j := b.isLt
    calc l.val*ebits j + b.val < l.val*ebits j + ebits j := by omega
      _ = (l.val+1)*ebits j := by ring
      _ ≤ cols j * ebits j := Nat.mul_le_mul_right _ l.isLt
  have hrow : l.val*ebits j + b.val
      < ((List.ofFn fun l : Fin (cols j) =>
          List.ofFn ((residueBits j).symm (A i l))).flatten).length := by
    rw [flatten_ofFn_len _ (entry_block_len j A i)]
    exact hlt
  rw [payload_flat, getD_flatten_ofFn _ (row_block_len j A t) i _ (by omega),
    getD_append_left _ _ _ hrow,
    getD_flatten_ofFn _ (entry_block_len j A i) l _ b.isLt, getD_ofFn _ b.val b.isLt]

end TCS7167Rebuild

/-! ===== Solutions.Atlas_stack_iter ===== -/

/-! # Bounded iteration in the bit-stack model

A bit-stack program is run repeatedly on its own output, as many times as a
unary counter supplied with the input says. Stacks make this possible where
tapes do not: a sub-program's stacks are restored to empty by popping them,
with no need to know where their heads are. -/

namespace AtlasStackIter
open Atlas500.B AtlasBitStacks AtlasTMEmit AtlasFPConcat AtlasFPComp AtlasFPMul AtlasFPGauge

variable {n p : ℕ}

/-- The four phases that are not a step of the iterated program and not a
clearing pass. -/
inductive Ctl where
  | parse | test | move | emit
  deriving DecidableEq

instance : Fintype Ctl where
  elems := {.parse, .test, .move, .emit}
  complete f := by cases f <;> decide

/-- States of the iterator: a state of the iterated program, a stack being
cleared, or a control phase. -/
abbrev IPhase (A : Type) (p : ℕ) := A ⊕ (Fin (p+1) ⊕ Ctl)

/-- The iterated program's stacks sit at `0 … p`, the output buffer at `p+1`,
the counter at `p+2`. -/
def emb (p : ℕ) (i : Fin (p+1)) : Fin (p+2+1) := ⟨i.val, by omega⟩
def bufI (p : ℕ) : Fin (p+2+1) := ⟨p+1, by omega⟩
def cntI (p : ℕ) : Fin (p+2+1) := ⟨p+2, by omega⟩

/-- Assemble a bank from the sub-program's stacks, the buffer and the counter. -/
def mk3 (st : Bank p) (bf ct : Word) : Bank (p+2) :=
  fun i => if h : i.val < p+1 then st ⟨i.val, h⟩ else if i.val = p+1 then bf else ct

/-- The same, for edits. -/
def mk3E (u : Fin (p+1) → Edit) (e1 e2 : Edit) : Fin (p+2+1) → Edit :=
  fun i => if h : i.val < p+1 then u ⟨i.val, h⟩ else if i.val = p+1 then e1 else e2

@[simp] theorem mk3_emb (st : Bank p) (bf ct : Word) (i : Fin (p+1)) :
    mk3 st bf ct (emb p i) = st i := by
  show (if h : (i : ℕ) < p+1 then st ⟨i, h⟩ else _) = st i
  rw [dif_pos i.isLt]

@[simp] theorem mk3_buf (st : Bank p) (bf ct : Word) : mk3 st bf ct (bufI p) = bf := by
  show (if h : p+1 < p+1 then _ else if p+1 = p+1 then bf else ct) = bf
  rw [dif_neg (by omega), if_pos rfl]

@[simp] theorem mk3_cnt (st : Bank p) (bf ct : Word) : mk3 st bf ct (cntI p) = ct := by
  show (if h : p+2 < p+1 then _ else if p+2 = p+1 then bf else ct) = ct
  rw [dif_neg (by omega), if_neg (by omega)]

theorem mk3_effect (st : Bank p) (bf ct : Word) (u : Fin (p+1) → Edit) (e1 e2 : Edit) :
    (fun i => (mk3E u e1 e2 i).apply (mk3 st bf ct i))
      = mk3 (fun i => (u i).apply (st i)) (e1.apply bf) (e2.apply ct) := by
  funext i
  by_cases h : (i : ℕ) < p+1
  · simp only [mk3E, mk3, dif_pos h]
  · simp only [mk3E, mk3, dif_neg h]
    by_cases h2 : (i : ℕ) = p+1 <;> simp [h2]

theorem mk3_tops (st : Bank p) (bf ct : Word) :
    (fun i : Fin (p+1) => (mk3 st bf ct (emb p i))[0]?) = (fun i => (st i)[0]?) := by
  funext i; rw [mk3_emb]

/-- Keep every stack. -/
def keepAll (p : ℕ) : Fin (p+2+1) → Edit := mk3E (fun _ => .keep) .keep .keep

def popAt (p : ℕ) (i : Fin (p+1)) : Fin (p+2+1) → Edit :=
  mk3E (fun j => if j = i then .pop else .keep) .keep .keep

def outEdit : Option Bool → Edit
  | none => .keep
  | some v => .push v

/-- The iterator: parse the unary counter off the front of the input, then run
`P` on the rest that many times, feeding each output back as the next input. -/
def iterProg (P : Program (Fin (n+1)) p) : Program (IPhase (Fin (n+1)) p) (p+2) where
  start := .inr (.inr .parse)
  table pc top :=
    match pc with
    | .inl a =>
      match P.table a (fun i => top (emb p i)) with
      | none => some (.inr (.inl 0), keepAll p, none)
      | some (a', ed, o) => some (.inl a', mk3E ed (outEdit o) .keep, none)
    | .inr (.inl i) =>
      match top (emb p i) with
      | none =>
        if h : (i : ℕ) < p then some (.inr (.inl ⟨i+1, by omega⟩), keepAll p, none)
        else some (.inr (.inr .move), keepAll p, none)
      | some _ => some (.inr (.inl i), popAt p i, none)
    | .inr (.inr .parse) =>
      match top (emb p 0) with
      | some true => some (.inr (.inr .parse),
          mk3E (fun j => if j = 0 then .pop else .keep) .keep (.push true), none)
      | some false => some (.inr (.inr .test), popAt p 0, none)
      | none => some (.inr (.inr .test), keepAll p, none)
    | .inr (.inr .test) =>
      match top (cntI p) with
      | none => some (.inr (.inr .emit), keepAll p, none)
      | some _ => some (.inl P.start, mk3E (fun _ => .keep) .keep .pop, none)
    | .inr (.inr .move) =>
      match top (bufI p) with
      | none => some (.inr (.inr .test), keepAll p, none)
      | some v => some (.inr (.inr .move),
          mk3E (fun j => if j = 0 then .push v else .keep) .pop .keep, none)
    | .inr (.inr .emit) =>
      match top (emb p 0) with
      | none => none
      | some b => some (.inr (.inr .emit), popAt p 0, some b)

variable {P : Program (Fin (n+1)) p}

theorem keepAll_effect (st : Bank p) (bf ct : Word) :
    (fun i => (keepAll p i).apply (mk3 st bf ct i)) = mk3 st bf ct := by
  rw [keepAll, mk3_effect]
  rfl

/-- More fuel never hurts. -/
theorem run_more' {Q : Type} {t : ℕ} (R : Program Q t) (f g : ℕ) (hfg : f ≤ g)
    (q : Q) (st : Bank t) (rev ans : Word) (h : run R f q st rev = some ans) :
    run R g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

/-! ## The table, read off at each phase -/

@[simp] theorem keep_apply (w : Word) : Edit.keep.apply w = w := rfl
@[simp] theorem pop_apply (b : Bool) (w : Word) : Edit.pop.apply (b :: w) = w := rfl
@[simp] theorem push_apply (b : Bool) (w : Word) : (Edit.push b).apply w = b :: w := rfl
@[simp] theorem input_zero (w : Word) : input p w 0 = w := by simp [input]

theorem tbl_parse_true (st : Bank p) (bf ct v : Word) (h : st 0 = true :: v) :
    (iterProg P).table (.inr (.inr .parse)) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inr (.inr .parse),
          mk3E (fun j => if j = 0 then .pop else .keep) .keep (.push true), none) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_cons_zero]

theorem tbl_parse_false (st : Bank p) (bf ct v : Word) (h : st 0 = false :: v) :
    (iterProg P).table (.inr (.inr .parse)) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inr (.inr .test), popAt p 0, none) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_cons_zero]

theorem tbl_parse_nil (st : Bank p) (bf ct : Word) (h : st 0 = []) :
    (iterProg P).table (.inr (.inr .parse)) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inr (.inr .test), keepAll p, none) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_nil]

theorem tbl_test_nil (st : Bank p) (bf : Word) :
    (iterProg P).table (.inr (.inr .test)) (fun i => (mk3 st bf [] i)[0]?)
      = some (.inr (.inr .emit), keepAll p, none) := by
  simp only [iterProg, mk3_cnt, List.getElem?_nil]

theorem tbl_test_cons (st : Bank p) (bf : Word) (b : Bool) (ct : Word) :
    (iterProg P).table (.inr (.inr .test)) (fun i => (mk3 st bf (b :: ct) i)[0]?)
      = some (.inl P.start, mk3E (fun _ => .keep) .keep .pop, none) := by
  simp only [iterProg, mk3_cnt, List.getElem?_cons_zero]

theorem tbl_move_nil (st : Bank p) (ct : Word) :
    (iterProg P).table (.inr (.inr .move)) (fun i => (mk3 st [] ct i)[0]?)
      = some (.inr (.inr .test), keepAll p, none) := by
  simp only [iterProg, mk3_buf, List.getElem?_nil]

theorem tbl_move_cons (st : Bank p) (b : Bool) (bs ct : Word) :
    (iterProg P).table (.inr (.inr .move)) (fun i => (mk3 st (b :: bs) ct i)[0]?)
      = some (.inr (.inr .move),
          mk3E (fun j => if j = 0 then .push b else .keep) .pop .keep, none) := by
  simp only [iterProg, mk3_buf, List.getElem?_cons_zero]

theorem tbl_emit_nil (st : Bank p) (bf ct : Word) (h : st 0 = []) :
    (iterProg P).table (.inr (.inr .emit)) (fun i => (mk3 st bf ct i)[0]?) = none := by
  simp only [iterProg, mk3_emb, h, List.getElem?_nil]

theorem tbl_emit_cons (st : Bank p) (bf ct : Word) (b : Bool) (y : Word) (h : st 0 = b :: y) :
    (iterProg P).table (.inr (.inr .emit)) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inr (.inr .emit), popAt p 0, some b) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_cons_zero]

theorem tbl_clear_cons (i : Fin (p+1)) (st : Bank p) (bf ct : Word) (b : Bool) (ws : Word)
    (h : st i = b :: ws) :
    (iterProg P).table (.inr (.inl i)) (fun j => (mk3 st bf ct j)[0]?)
      = some (.inr (.inl i), popAt p i, none) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_cons_zero]

theorem tbl_clear_nil (i : Fin (p+1)) (st : Bank p) (bf ct : Word) (h : st i = []) :
    (iterProg P).table (.inr (.inl i)) (fun j => (mk3 st bf ct j)[0]?)
      = some (if hi : (i : ℕ) < p then (.inr (.inl ⟨i+1, by omega⟩), keepAll p, none)
              else (.inr (.inr .move), keepAll p, none)) := by
  simp only [iterProg, mk3_emb, h, List.getElem?_nil]
  by_cases hi : (i : ℕ) < p <;> simp [hi]

theorem tbl_exec_halt (a : Fin (n+1)) (st : Bank p) (bf ct : Word)
    (h : P.table a (fun i => (st i)[0]?) = none) :
    (iterProg P).table (.inl a) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inr (.inl 0), keepAll p, none) := by
  simp only [iterProg, mk3_tops, h]

theorem tbl_exec_step (a a' : Fin (n+1)) (st : Bank p) (bf ct : Word)
    (ed : Fin (p+1) → Edit) (o : Option Bool)
    (h : P.table a (fun i => (st i)[0]?) = some (a', ed, o)) :
    (iterProg P).table (.inl a) (fun i => (mk3 st bf ct i)[0]?)
      = some (.inl a', mk3E ed (outEdit o) .keep, none) := by
  simp only [iterProg, mk3_tops, h]

/-! ## One step of each control phase -/

theorem step_test_nil (st : Bank p) (bf rev : Word) (f : ℕ) :
    run (iterProg P) (f+1) (.inr (.inr .test)) (mk3 st bf []) rev
      = run (iterProg P) f (.inr (.inr .emit)) (mk3 st bf []) rev := by
  rw [run, tbl_test_nil]
  dsimp only
  rw [keepAll_effect]
  simp

theorem step_test_cons (st : Bank p) (bf : Word) (b : Bool) (ct rev : Word) (f : ℕ) :
    run (iterProg P) (f+1) (.inr (.inr .test)) (mk3 st bf (b :: ct)) rev
      = run (iterProg P) f (.inl P.start) (mk3 st bf ct) rev := by
  rw [run, tbl_test_cons]
  dsimp only
  rw [mk3_effect]
  simp

/-! ## Emptying the sub-program's stacks -/

theorem popEdit_update (st : Bank p) (i : Fin (p+1)) (b : Bool) (ws : Word) (h : st i = b :: ws) :
    (fun j => (if j = i then Edit.pop else Edit.keep).apply (st j)) = Function.update st i ws := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj, Function.update_apply]

theorem update_self_nil (st : Bank p) (i : Fin (p+1)) (h : st i = []) :
    Function.update st i [] = st := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj, Function.update_apply]

theorem clear_stack (i : Fin (p+1)) : ∀ (ws : Word) (st : Bank p), st i = ws →
    ∀ (bf ct rev : Word) (f : ℕ),
    run (iterProg P) (f + ws.length) (.inr (.inl i)) (mk3 st bf ct) rev
      = run (iterProg P) f (.inr (.inl i)) (mk3 (Function.update st i []) bf ct) rev := by
  intro ws
  induction ws with
  | nil =>
    intro st h bf ct rev f
    rw [update_self_nil st i h]
    simp
  | cons b ws ih =>
    intro st h bf ct rev f
    rw [show f + (b :: ws).length = (f + ws.length) + 1 by simp; ring, run,
      tbl_clear_cons i st bf ct b ws h]
    dsimp only
    rw [popAt, mk3_effect, popEdit_update st i b ws h]
    simp only [keep_apply, Option.toList_none, List.nil_append]
    rw [ih (Function.update st i ws) (by simp) bf ct rev f]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Function.update_apply]

theorem step_clear_next (i : Fin (p+1)) (hi : (i : ℕ) < p) (st : Bank p) (bf ct rev : Word)
    (f : ℕ) (h : st i = []) :
    run (iterProg P) (f+1) (.inr (.inl i)) (mk3 st bf ct) rev
      = run (iterProg P) f (.inr (.inl ⟨i+1, by omega⟩)) (mk3 st bf ct) rev := by
  rw [run, tbl_clear_nil i st bf ct h, dif_pos hi]
  dsimp only
  rw [keepAll_effect]
  simp

theorem step_clear_last (i : Fin (p+1)) (hi : ¬ (i : ℕ) < p) (st : Bank p) (bf ct rev : Word)
    (f : ℕ) (h : st i = []) :
    run (iterProg P) (f+1) (.inr (.inl i)) (mk3 st bf ct) rev
      = run (iterProg P) f (.inr (.inr .move)) (mk3 st bf ct) rev := by
  rw [run, tbl_clear_nil i st bf ct h, dif_neg hi]
  dsimp only
  rw [keepAll_effect]
  simp

theorem clear_all (S : ℕ) : ∀ (d : ℕ) (i : Fin (p+1)), (i : ℕ) + d = p →
    ∀ (st : Bank p), (∀ j, (st j).length ≤ S) → (∀ j : Fin (p+1), (j : ℕ) < (i : ℕ) → st j = []) →
    ∀ (bf ct rev ans : Word) (f : ℕ),
    run (iterProg P) f (.inr (.inr .move)) (mk3 (fun _ => []) bf ct) rev = some ans →
    run (iterProg P) (f + (d+1)*(S+1)) (.inr (.inl i)) (mk3 st bf ct) rev = some ans := by
  intro d
  induction d with
  | zero =>
    intro i hi st hS hprev bf ct rev ans f hans
    have hall : Function.update st i ([] : Word) = (fun _ => []) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hlt : (j : ℕ) < (i : ℕ) := by
          have h1 := j.isLt
          have h2 : (j : ℕ) ≠ (i : ℕ) := fun hc => hj (Fin.ext hc)
          omega
        simp [hj, Function.update_apply, hprev j hlt]
    have hsi := hS i
    have hsplit : f + (0+1)*(S+1) = ((f + (S - (st i).length) + 1) + (st i).length) := by
      have : 1*(S+1) = S+1 := by ring
      omega
    rw [hsplit, clear_stack i (st i) st rfl bf ct rev _,
      step_clear_last i (by omega) _ bf ct rev _ (by simp), hall]
    exact run_more' _ f _ (by omega) _ _ _ _ hans
  | succ d ih =>
    intro i hi st hS hprev bf ct rev ans f hans
    have hlt : (i : ℕ) < p := by omega
    have hsi := hS i
    have hbig : (d+1)*(S+1) + (st i).length + 1 ≤ (d+1+1)*(S+1) := by nlinarith
    set g := f + ((d+1+1)*(S+1) - ((st i).length + 1)) with hgdef
    have hsplit : f + (d+1+1)*(S+1) = (g + 1) + (st i).length := by omega
    have hge : (d+1)*(S+1) ≤ g := by omega
    obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le hge
    have hff : f ≤ f' := by omega
    rw [hsplit, clear_stack i (st i) st rfl bf ct rev _,
      step_clear_next i hlt _ bf ct rev _ (by simp), hf', Nat.add_comm ((d+1)*(S+1)) f']
    refine ih ⟨i+1, by omega⟩ (by simp; omega) (Function.update st i [])
      (fun j => by by_cases hj : j = i <;> simp [hj, Function.update_apply, hS j])
      (fun j hj => by
        by_cases hji : j = i
        · subst hji; simp
        · have hlt2 : (j : ℕ) < (i : ℕ) := by
            have h2 : (j : ℕ) ≠ (i : ℕ) := fun hc => hji (Fin.ext hc)
            simp at hj
            omega
          simp [hji, Function.update_apply, hprev j hlt2])
      bf ct rev ans f' ?_
    exact run_more' _ f _ hff _ _ _ _ hans

/-! ## Parsing the counter, moving the buffer, emitting the answer -/

/-- Length of the leading block of `true`s. -/
def runLen (u : Word) : ℕ := (u.takeWhile id).length

@[simp] theorem runLen_nil : runLen ([] : Word) = 0 := rfl
@[simp] theorem runLen_true (v : Word) : runLen (true :: v) = runLen v + 1 := by
  simp [runLen, List.takeWhile]
@[simp] theorem runLen_false (v : Word) : runLen (false :: v) = 0 := by
  simp [runLen, List.takeWhile]

theorem runLen_le (u : Word) : runLen u ≤ u.length :=
  (List.takeWhile_sublist _).length_le

theorem input_nil : input p ([] : Word) = fun _ => [] := by
  funext i; by_cases h : i = 0 <;> simp [input, h]

theorem inputE_pop (b : Bool) (w : Word) :
    (fun j : Fin (p+1) => (if j = 0 then Edit.pop else Edit.keep).apply (input p (b :: w) j))
      = input p w := by
  funext j
  by_cases h : j = 0
  · subst h; simp [input]
  · simp [input, h]

theorem inputE_push (v : Bool) (w : Word) :
    (fun j : Fin (p+1) => (if j = 0 then Edit.push v else Edit.keep).apply (input p w j))
      = input p (v :: w) := by
  funext j
  by_cases h : j = 0
  · subst h; simp [input]
  · simp [input, h]

theorem input_mk3 (w : Word) : input (p+2) w = mk3 (input p w) [] [] := by
  funext i
  by_cases h : (i : ℕ) < p+1
  · show (if i = 0 then w else []) = _
    rw [show mk3 (input p w) [] [] i = (input p w) ⟨i, h⟩ from dif_pos h]
    show _ = if (⟨i, h⟩ : Fin (p+1)) = 0 then w else []
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos (Fin.ext h0), if_pos (Fin.ext h0)]
    · rw [if_neg (fun hc => h0 (congrArg Fin.val hc)), if_neg (fun hc => h0 (congrArg Fin.val hc))]
  · show (if i = 0 then w else []) = _
    rw [if_neg (fun hc => by rw [hc] at h; exact h (by simp))]
    simp only [mk3, dif_neg h]
    by_cases h2 : (i : ℕ) = p+1 <;> simp [h2]

theorem parse_run : ∀ (u : Word) (ct rev : Word) (f : ℕ),
    run (iterProg P) (f + (runLen u + 1)) (.inr (.inr .parse)) (mk3 (input p u) [] ct) rev
      = run (iterProg P) f (.inr (.inr .test))
        (mk3 (input p (u.drop (runLen u + 1))) [] (List.replicate (runLen u) true ++ ct)) rev := by
  intro u
  induction u with
  | nil =>
    intro ct rev f
    rw [show runLen ([] : Word) + 1 = 1 from rfl, run,
      tbl_parse_nil (P := P) (input p ([] : Word)) [] ct (by simp [input])]
    dsimp only
    rw [keepAll_effect]
    simp
  | cons b u ih =>
    intro ct rev f
    cases b with
    | false =>
      rw [show runLen (false :: u) + 1 = 1 by simp, run,
        tbl_parse_false (P := P) (input p (false :: u)) [] ct u (by simp [input])]
      dsimp only
      rw [popAt, mk3_effect, inputE_pop]
      simp
    | true =>
      rw [show f + (runLen (true :: u) + 1) = (f + (runLen u + 1)) + 1 by simp; ring, run,
        tbl_parse_true (P := P) (input p (true :: u)) [] ct u (by simp [input])]
      dsimp only
      rw [mk3_effect, inputE_pop]
      simp only [keep_apply, push_apply, Option.toList_none, List.nil_append]
      rw [ih (true :: ct) rev f]
      congr 2
      rw [runLen_true, List.replicate_succ', List.append_assoc]
      rfl

theorem move_run : ∀ (bs : Word) (w ct rev : Word) (f : ℕ),
    run (iterProg P) (f + (bs.length+1)) (.inr (.inr .move)) (mk3 (input p w) bs ct) rev
      = run (iterProg P) f (.inr (.inr .test)) (mk3 (input p (bs.reverse ++ w)) [] ct) rev := by
  intro bs
  induction bs with
  | nil =>
    intro w ct rev f
    rw [show (List.length ([] : Word))+1 = 1 from rfl, run, tbl_move_nil]
    dsimp only
    rw [keepAll_effect]
    simp
  | cons b bs ih =>
    intro w ct rev f
    rw [show f + ((b::bs).length+1) = (f + (bs.length+1)) + 1 by simp; ring, run, tbl_move_cons]
    dsimp only
    rw [mk3_effect, inputE_push]
    simp only [keep_apply, pop_apply, Option.toList_none, List.nil_append]
    rw [ih (b :: w) ct rev f]
    simp

theorem emit_run : ∀ (y : Word) (bf ct rev : Word) (f : ℕ),
    run (iterProg P) (f + (y.length+1)) (.inr (.inr .emit)) (mk3 (input p y) bf ct) rev
      = some (rev.reverse ++ y) := by
  intro y
  induction y with
  | nil =>
    intro bf ct rev f
    rw [show (List.length ([] : Word))+1 = 1 from rfl, run,
      tbl_emit_nil (P := P) (input p ([] : Word)) bf ct (by simp [input])]
    simp
  | cons b y ih =>
    intro bf ct rev f
    rw [show f + ((b::y).length+1) = (f + (y.length+1)) + 1 by simp; ring, run,
      tbl_emit_cons (P := P) (input p (b :: y)) bf ct b y (by simp [input])]
    dsimp only
    rw [popAt, mk3_effect, inputE_pop]
    simp only [keep_apply, Option.toList_some, List.singleton_append]
    rw [ih bf ct (b :: rev) f]
    simp

/-! ## Running the sub-program inside the iterator -/

theorem edit_len (e : Edit) (w : Word) : (e.apply w).length ≤ w.length + 1 := by
  cases e with
  | keep => simp [Edit.apply]
  | pop => simp [Edit.apply]; omega
  | push b => simp [Edit.apply]

theorem run_len : ∀ (fuel : ℕ) (a : Fin (n+1)) (st : Bank p) (acc y : Word),
    run P fuel a st acc = some y → y.length ≤ acc.length + fuel := by
  intro fuel
  induction fuel with
  | zero => intro a st acc y h; simp [run] at h
  | succ fuel ih =>
    intro a st acc y h
    rw [run] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
    · rename_i next cmd out ht
      have h' := ih _ _ _ _ h
      cases out <;> simp_all <;> omega

theorem exec_run : ∀ (fuel : ℕ) (a : Fin (n+1)) (st : Bank p) (acc ct y : Word),
    run P fuel a st acc = some y →
    ∃ st' : Bank p, (∀ j, (st' j).length ≤ (st j).length + fuel) ∧
      ∀ (rev ans : Word) (f : ℕ),
        run (iterProg P) f (.inr (.inl 0)) (mk3 st' y.reverse ct) rev = some ans →
        run (iterProg P) (f + fuel) (.inl a) (mk3 st acc ct) rev = some ans := by
  intro fuel
  induction fuel with
  | zero => intro a st acc ct y h; simp [run] at h
  | succ fuel ih =>
    intro a st acc ct y h
    rw [run] at h
    cases ht : P.table a (fun i => (st i)[0]?) with
    | none =>
      rw [ht] at h
      simp only [Option.some.injEq] at h
      have hy : y.reverse = acc := by rw [← h]; simp
      refine ⟨st, fun j => by omega, fun rev ans f hb => ?_⟩
      rw [hy] at hb
      rw [show f + (fuel+1) = (f + fuel) + 1 by ring, run, tbl_exec_halt a st acc ct ht]
      dsimp only
      rw [keepAll_effect]
      simp only [Option.toList_none, List.nil_append]
      exact run_more' _ f _ (by omega) _ _ _ _ hb
    | some instr =>
      obtain ⟨a', ed, o⟩ := instr
      rw [ht] at h
      obtain ⟨st', hlen', hrun'⟩ := ih a' (fun i => (ed i).apply (st i)) (o.toList ++ acc) ct y h
      refine ⟨st', fun j => le_trans (hlen' j) (by have := edit_len (ed j) (st j); omega),
        fun rev ans f hb => ?_⟩
      rw [show f + (fuel+1) = (f + fuel) + 1 by ring, run, tbl_exec_step a a' st acc ct ed o ht]
      dsimp only
      rw [mk3_effect]
      simp only [keep_apply, Option.toList_none, List.nil_append,
        show (outEdit o).apply acc = o.toList ++ acc by cases o <;> rfl]
      exact hrun' rev ans f hb

/-! ## The loop -/

theorem polyBound_mono (B k : ℕ) {x y : ℕ} (h : x ≤ y) : polyBound B k x ≤ polyBound B k y :=
  Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) k)

theorem loop_run (F : Word → Word) (B k : ℕ)
    (hP : ∀ w, run P (polyBound B k w.length) P.start (input p w) [] = some (F w))
    (M T : ℕ) (hTM : M ≤ T) (hT : polyBound B k M ≤ T) :
    ∀ (m : ℕ) (v : Word), (∀ i, i ≤ m → (F^[i] v).length ≤ M) →
    ∀ (rev : Word) (f : ℕ), m * (T + (p+1)*(M+T+1) + M + 2) + (M + 2) ≤ f →
      run (iterProg P) f (.inr (.inr .test)) (mk3 (input p v) [] (List.replicate m true)) rev
        = some (rev.reverse ++ F^[m] v) := by
  intro m
  induction m with
  | zero =>
    intro v hM rev f hf
    have hv : v.length ≤ M := by simpa using hM 0 (le_refl _)
    have hsplit : f = ((f - (v.length + 2)) + (v.length + 1)) + 1 := by omega
    rw [List.replicate_zero, hsplit, step_test_nil, emit_run]
    simp
  | succ m ih =>
    intro v hM rev f hf
    set step := T + (p+1)*(M+T+1) + M + 2 with hstep
    have hv : v.length ≤ M := by simpa using hM 0 (by omega)
    have hFv : (F v).length ≤ M := by simpa using hM 1 (by omega)
    have hpv : polyBound B k v.length ≤ T := le_trans (polyBound_mono B k hv) hT
    obtain ⟨st', hst', hexec⟩ := exec_run (polyBound B k v.length) P.start (input p v) []
      (List.replicate m true) (F v) (hP v)
    have hS : ∀ j, (st' j).length ≤ M + T := by
      intro j
      have h1 := hst' j
      have h2 : (input p v j).length ≤ M := by
        by_cases hj : j = 0 <;> simp [input, hj] <;> omega
      omega
    -- the fuel left after the four stages of one pass
    set c := 1 + polyBound B k v.length + (p+1)*(M+T+1) + ((F v).length + 1) with hc
    have hcle : c ≤ step := by
      rw [hc, hstep]; omega
    set f4 := f - c with hf4
    have hf4ge : m * step + (M + 2) ≤ f4 := by
      have : (m+1) * step + (M+2) ≤ f := hf
      have hexp : (m+1) * step = m * step + step := by ring
      omega
    have hsplit : f = ((((f4 + ((F v).length + 1)) + (p+1)*(M+T+1))
        + polyBound B k v.length) + 1) := by
      have : c ≤ f := by omega
      rw [hf4, hc] at *
      omega
    rw [List.replicate_succ, hsplit, step_test_cons]
    refine hexec rev _ _ ?_
    refine clear_all (M+T) p 0 (by simp) st' hS (fun j hj => by simp at hj) _ _ rev _ _ ?_
    rw [show (fun _ => ([] : Word)) = input p ([] : Word) from (input_nil (p := p)).symm,
      show f4 + ((F v).length + 1) = f4 + (((F v).reverse).length + 1) by simp,
      move_run]
    simp only [List.reverse_reverse, List.append_nil]
    rw [ih (F v) (fun i hi => by
      have := hM (i+1) (by omega)
      rwa [Function.iterate_succ_apply] at this) rev f4 hf4ge]
    rw [Function.iterate_succ_apply]

/-! ## The clock -/

theorem pb_le (B k L D : ℕ) (h : k ≤ D) : polyBound B k L ≤ B * (L+1)^D :=
  Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) h)

theorem iter_clock (G e B k q : ℕ) : ∃ Bn kn, ∀ L : ℕ,
    (L+1) + L*((polyBound B k (polyBound G e L) + polyBound G e L)
        + (q+1)*(polyBound G e L + (polyBound B k (polyBound G e L) + polyBound G e L) + 1)
        + polyBound G e L + 2) + (polyBound G e L + 2)
      ≤ polyBound Bn kn L := by
  set A := B*(G+1)^k + G with hA
  set D := e*k + e with hD
  set K := A + (q+1)*(G + A + 1) + G + 2 with hK
  refine ⟨K + G + 3, D + 1, fun L => ?_⟩
  set x := L + 1 with hx
  set y := x^(D+1) with hy
  have hx1 : 1 ≤ x := by omega
  have hxD : x^D ≤ y := Nat.pow_le_pow_right hx1 (by omega)
  have hy1 : 1 ≤ y := Nat.one_le_pow _ _ (by omega)
  have hxD1 : 1 ≤ x^D := Nat.one_le_pow _ _ (by omega)
  set M := polyBound G e L with hM
  set T := polyBound B k M + polyBound G e L with hT
  -- bound M and T by multiples of x ^ D
  have hMe : M ≤ G * x^e := le_of_eq rfl
  have hMx : M ≤ G * x^D := le_trans hMe (Nat.mul_le_mul_left G
    (Nat.pow_le_pow_right hx1 (by omega)))
  have hTx : T ≤ A * x^D := by
    have h1 : M + 1 ≤ (G+1) * x^e := by
      have : 1 ≤ x^e := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : polyBound B k M ≤ B * ((G+1) * x^e)^k :=
      Nat.mul_le_mul_left B (Nat.pow_le_pow_left h1 k)
    have h3 : ((G+1) * x^e)^k = (G+1)^k * x^(e*k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h5 : x^(e*k) ≤ x^D := Nat.pow_le_pow_right hx1 (by omega)
    have h6 : B * ((G+1)^k * x^(e*k)) ≤ B * ((G+1)^k * x^D) :=
      Nat.mul_le_mul_left B (Nat.mul_le_mul_left _ h5)
    rw [h3] at h2
    have : T ≤ B * ((G+1)^k * x^D) + G * x^D := by omega
    calc T ≤ B * ((G+1)^k * x^D) + G * x^D := this
      _ = A * x^D := by rw [hA]; ring
  -- the per-pass cost
  have hS : T + (q+1)*(M + T + 1) + M + 2 ≤ K * x^D := by
    have h1 : M + T + 1 ≤ (G + A + 1) * x^D := by
      have : 1 ≤ x^D := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : (q+1)*(M + T + 1) ≤ (q+1)*((G + A + 1) * x^D) := Nat.mul_le_mul_left _ h1
    have h3 : 1 ≤ x^D := Nat.one_le_pow _ _ (by omega)
    rw [hK]
    nlinarith
  have hLS : L * (T + (q+1)*(M + T + 1) + M + 2) ≤ K * y := by
    calc L * (T + (q+1)*(M + T + 1) + M + 2) ≤ x * (K * x^D) :=
          Nat.mul_le_mul (by omega) hS
      _ = K * (x^D * x) := by ring
      _ = K * x^(D+1) := by rw [← Nat.pow_succ]
  have hLx : L + 1 ≤ y := by
    calc L + 1 = x := rfl
      _ ≤ x^(D+1) := Nat.le_self_pow (by omega) x
  have hM2 : M + 2 ≤ G * y + 2 * y := by
    have : M ≤ G * y := le_trans hMx (Nat.mul_le_mul_left G hxD)
    omega
  have hsum := Nat.add_le_add (Nat.add_le_add hLx hLS) hM2
  refine le_trans hsum (le_of_eq ?_)
  simp only [polyBound, ← hx, ← hy]
  ring

theorem iter_clock2 (G e B k q : ℕ) : ∃ Bn kn, ∀ (L m : ℕ), m ≤ L →
    m * ((polyBound B k (polyBound G e L) + polyBound G e L)
        + (q+1)*(polyBound G e L + (polyBound B k (polyBound G e L) + polyBound G e L) + 1)
        + polyBound G e L + 2) + (polyBound G e L + 2) + (m + 1) ≤ polyBound Bn kn L := by
  obtain ⟨Bn, kn, h⟩ := iter_clock G e B k q
  refine ⟨Bn, kn, fun L m hmL => ?_⟩
  have h1 := h L
  have h2 := Nat.mul_le_mul_right ((polyBound B k (polyBound G e L) + polyBound G e L)
        + (q+1)*(polyBound G e L + (polyBound B k (polyBound G e L) + polyBound G e L) + 1)
        + polyBound G e L + 2) hmL
  omega

/-! ## Bounded iteration is polynomial time -/

/-- **Bounded iteration.** If `F` is computed by a bit-stack program in polynomial time,
then so is the map that reads a unary repetition count from the front of its input and
applies `F` that many times to the rest -- provided the whole orbit stays polynomially
bounded in the length of the input. -/
theorem fp_iterate (F : Word → Word) (hF : StackFP F) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ runLen u →
        (F^[i] (u.drop (runLen u + 1))).length ≤ polyBound G e u.length) :
    FP (fun u => F^[runLen u] (u.drop (runLen u + 1))) := by
  obtain ⟨n, t, B, k, P, hP⟩ := hF
  obtain ⟨Bn, kn, hclock⟩ := iter_clock2 G e B k t
  refine AtlasBitStacks.fp_of_program (iterProg P) Bn kn _ ?_
  intro u
  have hm : runLen u ≤ u.length := runLen_le u
  have key := hclock u.length (runLen u) hm
  rw [show (iterProg P).start = .inr (.inr .parse) from rfl, input_mk3,
    show polyBound Bn kn u.length
      = (polyBound Bn kn u.length - (runLen u + 1)) + (runLen u + 1) by omega,
    parse_run, List.append_nil]
  rw [loop_run F B k hP (polyBound G e u.length)
    (polyBound B k (polyBound G e u.length) + polyBound G e u.length) (by omega) (by omega)
    (runLen u) _ (fun i hi => hlen u i hi) [] _ (by omega)]
  simp

/-! ## Convenient special cases -/

theorem runLen_marked (m : ℕ) (w : Word) :
    runLen (List.replicate m true ++ false :: w) = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, runLen_true, ih]

theorem drop_marked (m : ℕ) (w : Word) :
    (List.replicate m true ++ false :: w).drop (m + 1) = w := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.drop_succ_cons, ih]

/-- Iterating `F` as many times as the length of an FP-computable `c` says. -/
theorem fp_iterate_count (F c : Word → Word) (hF : StackFP F) (hc : FP c) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ runLen u →
        (F^[i] (u.drop (runLen u + 1))).length ≤ polyBound G e u.length) :
    FP (fun w => F^[(c w).length] w) := by
  have hcount : FP (fun w => unary ((c w).length) ++ (([false] : Word) ++ w)) := by
    refine fp_concat _ _ ?_ (fp_concat _ _ (fp_const [false]) fp_id)
    have := fp_unary_mul c (fun _ => [true]) hc (fp_const [true])
    simpa using this
  have hcomp := fp_comp _ _ hcount (fp_iterate F hF G e hlen)
  have hrw : (fun w => F^[runLen (unary ((c w).length) ++ (([false] : Word) ++ w))]
      ((unary ((c w).length) ++ (([false] : Word) ++ w)).drop
        (runLen (unary ((c w).length) ++ (([false] : Word) ++ w)) + 1)))
      = fun w => F^[(c w).length] w := by
    funext w
    rw [show unary ((c w).length) ++ (([false] : Word) ++ w)
        = List.replicate ((c w).length) true ++ false :: w from rfl,
      runLen_marked, drop_marked]
  rwa [hrw] at hcomp

theorem iterate_len_le (F : Word → Word) (hmono : ∀ v, (F v).length ≤ v.length) :
    ∀ (i : ℕ) (v : Word), (F^[i] v).length ≤ v.length := by
  intro i
  induction i with
  | zero => intro v; simp
  | succ i ih =>
    intro v
    rw [Function.iterate_succ_apply]
    exact le_trans (ih (F v)) (hmono v)

/-- For a function that never lengthens its argument, no growth hypothesis is needed. -/
theorem fp_iterate_nonexpanding (F : Word → Word) (hF : StackFP F)
    (hmono : ∀ v, (F v).length ≤ v.length) :
    FP (fun u => F^[runLen u] (u.drop (runLen u + 1))) := by
  refine fp_iterate F hF 1 1 (fun u i _ => ?_)
  have h1 := iterate_len_le F hmono i (u.drop (runLen u + 1))
  have h2 : (u.drop (runLen u + 1)).length ≤ u.length := by
    simp [List.length_drop]
  have h3 : u.length ≤ polyBound 1 1 u.length := by simp [polyBound]
  omega

end AtlasStackIter

/-! ===== Solutions.Atlas_stack_sim ===== -/

/-! # A bit-stack program simulates an Atlas tape machine

Each tape is held by two stacks per nonblank symbol: `R` for the cells from the
head rightwards, `L` for the cells to its left, with a one-hot encoding of the
cell alphabet, so that a blank cell is "all stacks silent" and an exhausted
stack is a blank region. A tape machine step becomes three stack steps. -/

namespace AtlasStackSim
open Atlas500.B AtlasBitStacks

variable {M : TM}

/-! ## Stacks, indexed by slots rather than by numbers -/

/-- `inl` is the input stack, `inr (inl ())` the reversal buffer, and
`inr (inr (k, i, side))` carries bit `i` of tape `k`, on the right (`false`)
or the left (`true`) of its head. -/
abbrev Slot (M : TM) :=
  Unit ⊕ (Unit ⊕ (Fin (M.tapes+1) × Fin (M.symbols+2) × Bool))

abbrev inpS (M : TM) : Slot M := .inl ()
abbrev bufS (M : TM) : Slot M := .inr (.inl ())
abbrev tapeS (k : Fin (M.tapes+1)) (i : Fin (M.symbols+2)) (side : Bool) : Slot M :=
  .inr (.inr (k, i, side))

def nst (M : TM) : ℕ := Fintype.card (Slot M) - 1

theorem card_slot (M : TM) : Fintype.card (Slot M) = nst M + 1 := by
  have h : 0 < Fintype.card (Slot M) := Fintype.card_pos
  simp only [nst]
  omega

/-- The slot numbering, arranged so that the input stack is stack `0`. -/
noncomputable def ix (M : TM) : Slot M ≃ Fin (nst M + 1) :=
  let e := (Fintype.equivFin (Slot M)).trans (finCongr (card_slot M))
  e.trans (Equiv.swap (e (inpS M)) 0)

@[simp] theorem ix_inp (M : TM) : ix M (inpS M) = 0 := by
  simp [ix, Equiv.swap_apply_left]

theorem ix_eq_zero_iff (s : Slot M) : ix M s = 0 ↔ s = inpS M := by
  constructor
  · intro h
    have := (ix M).injective (h.trans (ix_inp M).symm)
    exact this
  · intro h; rw [h]; exact ix_inp M

/-- A bank, described slot by slot. -/
noncomputable def mkB (M : TM) (st : Slot M → Word) : Bank (nst M) := fun z => st ((ix M).symm z)

@[simp] theorem mkB_app (st : Slot M → Word) (s : Slot M) : mkB M st (ix M s) = st s := by
  simp [mkB]

/-- The edits, described slot by slot. -/
noncomputable def mkE (M : TM) (ed : Slot M → Edit) : Fin (nst M + 1) → Edit := fun z => ed ((ix M).symm z)

theorem mkB_effect (st : Slot M → Word) (ed : Slot M → Edit) :
    (fun z => (mkE M ed z).apply (mkB M st z)) = mkB M (fun s => (ed s).apply (st s)) := by
  funext z; simp [mkE, mkB]

/-- The stack tops, read slot by slot. -/
noncomputable def topS (M : TM) (top : Fin (nst M + 1) → Option Bool) : Slot M → Option Bool :=
  fun s => top (ix M s)

@[simp] theorem topS_mkB (st : Slot M → Word) :
    topS M (fun z => (mkB M st z)[0]?) = fun s => (st s)[0]? := by
  funext s; simp [topS]

theorem input_mkB (w : Word) :
    input (nst M) w = mkB M (fun s => if s = inpS M then w else []) := by
  funext z
  show (if z = 0 then w else []) = _
  simp only [mkB]
  by_cases h : (ix M).symm z = inpS M
  · rw [if_pos h, if_pos (by rw [← Equiv.apply_symm_apply (ix M) z, h, ix_inp])]
  · refine (if_neg (fun hc : z = 0 => h ?_)).trans (if_neg h).symm
    apply (ix_eq_zero_iff ((ix M).symm z)).mp
    rw [Equiv.apply_symm_apply, hc]

/-! ## Stack contents as functions of an offset -/

/-- The stack whose `d`-th element from the top is `f d`. -/
def stackOf (f : ℕ → Bool) (len : ℕ) : Word := (List.range len).map f

@[simp] theorem stackOf_zero (f : ℕ → Bool) : stackOf f 0 = [] := rfl

theorem stackOf_top (f : ℕ → Bool) (len : ℕ) :
    (stackOf f len)[0]? = if 0 < len then some (f 0) else none := by
  cases len with
  | zero => simp [stackOf]
  | succ l => simp [stackOf, List.range_succ_eq_map]

theorem stackOf_tail (f : ℕ → Bool) (len : ℕ) :
    (stackOf f len).tail = stackOf (fun d => f (d+1)) (len - 1) := by
  cases len with
  | zero => simp [stackOf]
  | succ l => simp [stackOf, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem stackOf_cons (f : ℕ → Bool) (len : ℕ) (b : Bool) :
    b :: stackOf f len = stackOf (fun d => if d = 0 then b else f (d-1)) (len + 1) := by
  simp only [stackOf, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  simp

theorem stackOf_congr {f g : ℕ → Bool} {len len' : ℕ} (hl : len = len')
    (h : ∀ d, d < len' → f d = g d) : stackOf f len = stackOf g len' := by
  subst hl
  simp only [stackOf]
  exact List.map_congr_left (fun d hd => h d (List.mem_range.mp hd))

/-! ## One-hot encoding of the cell alphabet -/

/-- Symbol `c` lights stack `c-1`; the blank symbol `0` lights none. -/
def enc (c : Fin (M.symbols+3)) : Fin (M.symbols+2) → Bool := fun i => decide (i.val + 1 = c.val)

@[simp] theorem enc_zero : enc (M := M) 0 = fun _ => false := by
  funext i; simp [enc]

theorem enc_inj : Function.Injective (enc (M := M)) := by
  intro c c' h
  rcases Nat.eq_zero_or_pos c.val with hc | hc
  · rcases Nat.eq_zero_or_pos c'.val with hc' | hc'
    · exact Fin.ext (by omega)
    · obtain ⟨v, hv⟩ : ∃ v, c'.val = v + 1 := ⟨c'.val - 1, by omega⟩
      have hvlt : v < M.symbols + 2 := by have := c'.isLt; omega
      have hb := congrFun h ⟨v, hvlt⟩
      simp only [enc, decide_eq_decide] at hb
      omega
  · obtain ⟨v, hv⟩ : ∃ v, c.val = v + 1 := ⟨c.val - 1, by omega⟩
    have hvlt : v < M.symbols + 2 := by have := c.isLt; omega
    have hb := congrFun h ⟨v, hvlt⟩
    simp only [enc, decide_eq_decide] at hb
    exact Fin.ext (by omega)

open Classical in
/-- The symbol a tape's stack tops stand for; an exhausted stack reads blank. -/
noncomputable def decTops (g : Fin (M.symbols+2) → Option Bool) : Fin (M.symbols+3) :=
  Function.invFun (enc (M := M)) (fun i => (g i).getD false)

theorem decTops_eq (g : Fin (M.symbols+2) → Option Bool) (c : Fin (M.symbols+3))
    (h : ∀ i, (g i).getD false = enc c i) : decTops g = c := by
  have : (fun i => (g i).getD false) = enc c := funext h
  simp only [decTops, this]
  exact Function.leftInverse_invFun enc_inj c

/-! ## The invariant -/

/-- Cell at offset `d` from the head: to its left when `side`, else from it rightwards. -/
def cell (C : Config M) (k : Fin (M.tapes+1)) (side : Bool) (d : ℕ) : Fin (M.symbols+3) :=
  C.cells k (if side then C.head k - 1 - d else C.head k + d)

/-- One side of one tape is held by its stacks, with everything past them blank. -/
def EncSide (C : Config M) (st : Slot M → Word) (k : Fin (M.tapes+1)) (side : Bool) : Prop :=
  ∃ len : ℕ, (∀ i, st (tapeS k i side) = stackOf (fun d => enc (cell C k side d) i) len)
    ∧ (∀ d, len ≤ d → cell C k side d = 0)

def Encodes (C : Config M) (st : Slot M → Word) : Prop := ∀ k side, EncSide C st k side

theorem read_eq {C : Config M} {st : Slot M → Word} (h : Encodes C st) (k : Fin (M.tapes+1)) :
    decTops (fun i => (st (tapeS k i false))[0]?) = C.cells k (C.head k) := by
  obtain ⟨len, hcont, hblank⟩ := h k false
  have hc0 : cell C k false 0 = C.cells k (C.head k) := by
    simp [cell]
  refine decTops_eq _ _ (fun i => ?_)
  rw [hcont i, stackOf_top]
  by_cases hl : 0 < len
  · rw [if_pos hl, hc0]; rfl
  · rw [if_neg hl]
    have hz : cell C k false 0 = 0 := hblank 0 (by omega)
    rw [← hc0, hz, enc_zero]
    rfl

/-! ## The simulating program -/

abbrev Act (M : TM) := Fin (M.states+1) × (Fin (M.tapes+1) → Fin (M.symbols+3))

inductive Ctl (M : TM) where
  | rev
  | load
  | A (q : Fin (M.states+1))
  | B (a : Act M)
  | C (a : Act M)

/-- The symbol that `initial` writes for an input bit. -/
def symOf (b : Bool) : Fin (M.symbols+3) := if b then 2 else 1

/-- The edits of each phase, named so that proofs and program agree. -/
def edRev (b : Bool) : Slot M → Edit := fun s =>
  if s = inpS M then .pop else if s = bufS M then .push b else .keep

def edLoad (b : Bool) : Slot M → Edit := fun s =>
  match s with
  | .inr (.inl ()) => .pop
  | .inr (.inr (k, i, side)) => if k = 0 ∧ side = false then .push (enc (symOf b) i) else .keep
  | _ => .keep

def edA (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      if side then (match mv k with | .right => .push (enc (wr k) i) | _ => .keep) else .pop
  | _ => .keep

def edB (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      if side then .keep else (match mv k with | .right => .keep | _ => .push (enc (wr k) i))
  | _ => .keep

def edC (mv : Fin (M.tapes+1) → Move) (g : Fin (M.tapes+1) → Fin (M.symbols+2) → Bool) :
    Slot M → Edit := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      (match mv k with
       | .left => if side then .pop else .push (g k i)
       | _ => .keep)
  | _ => .keep

open Classical in
noncomputable def simProg (M : TM) : Program (Ctl M) (nst M) where
  start := .rev
  table pc top :=
    match pc with
    | .rev =>
      match topS M top (inpS M) with
      | none => some (.load, mkE M (fun _ => .keep), none)
      | some b => some (.rev, mkE M (edRev b), none)
    | .load =>
      match topS M top (bufS M) with
      | none => some (.A 0, mkE M (fun _ => .keep), none)
      | some b => some (.load, mkE M (edLoad b), none)
    | .A q =>
      let sym : Fin (M.tapes+1) → Fin (M.symbols+3) :=
        fun k => decTops (fun i => topS M top (tapeS k i false))
      match M.table q sym false with
      | .halt => none
      | .step _ wr mv out => some (.B (q, sym), mkE M (edA wr mv), out)
    | .B (q, sym) =>
      match M.table q sym false with
      | .halt => none
      | .step _ wr mv _ => some (.C (q, sym), mkE M (edB wr mv), none)
    | .C (q, sym) =>
      match M.table q sym false with
      | .halt => none
      | .step next _ mv _ =>
        some (.A next, mkE M (edC mv (fun k i => (topS M top (tapeS k i true)).getD false)), none)

/-! ## One machine step is three stack steps -/

theorem tbl_A {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table C.q (fun k => C.cells k (C.head k)) false = .step next wr mv out) :
    (simProg M).table (.A C.q) (fun z => (mkB M st z)[0]?)
      = some (.B (C.q, fun k => C.cells k (C.head k)), mkE M (edA wr mv), out) := by
  have hsym : (fun k => decTops (fun i => topS M (fun z => (mkB M st z)[0]?) (tapeS k i false)))
      = fun k => C.cells k (C.head k) := by
    funext k
    rw [topS_mkB]
    exact read_eq h k
  simp only [simProg, hsym, hstep]

theorem tbl_B {q : Fin (M.states+1)} {sym : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table q sym false = .step next wr mv out)
    (top : Fin (nst M + 1) → Option Bool) :
    (simProg M).table (.B (q, sym)) top = some (.C (q, sym), mkE M (edB wr mv), none) := by
  simp only [simProg, hstep]

theorem tbl_C {q : Fin (M.states+1)} {sym : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table q sym false = .step next wr mv out) (st : Slot M → Word) :
    (simProg M).table (.C (q, sym)) (fun z => (mkB M st z)[0]?)
      = some (.A next, mkE M (edC mv (fun k i => ((st (tapeS k i true))[0]?).getD false)), none) := by
  simp only [simProg, hstep, topS_mkB]

/-- The stacks after the three phases of one machine step. -/
def edits3 (st : Slot M → Word) (wr : Fin (M.tapes+1) → Fin (M.symbols+3))
    (mv : Fin (M.tapes+1) → Move) : Slot M → Word := fun s =>
  match s with
  | .inr (.inr (k, i, side)) =>
      (match mv k with
       | .right => if side then enc (wr k) i :: st (tapeS k i true) else (st (tapeS k i false)).tail
       | .stay => if side then st (tapeS k i true)
                  else enc (wr k) i :: (st (tapeS k i false)).tail
       | .left => if side then (st (tapeS k i true)).tail
                  else ((st (tapeS k i true))[0]?).getD false ::
                        enc (wr k) i :: (st (tapeS k i false)).tail)
  | s => st s

theorem three_run {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    {next : Fin (M.states+1)} {wr : Fin (M.tapes+1) → Fin (M.symbols+3)}
    {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    (hstep : M.table C.q (fun k => C.cells k (C.head k)) false = .step next wr mv out)
    (rev : Word) (f : ℕ) :
    run (simProg M) (f+3) (.A C.q) (mkB M st) rev
      = run (simProg M) f (.A next) (mkB M (edits3 st wr mv)) (out.toList ++ rev) := by
  rw [show f+3 = ((f+1)+1)+1 by ring, run, tbl_A h hstep]
  dsimp only
  rw [mkB_effect, run, tbl_B hstep]
  dsimp only
  rw [mkB_effect, run, tbl_C hstep]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg
    (fun b : Slot M → Word => run (simProg M) f (.A next) (mkB M b) (out.toList ++ rev)) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) =>
    cases side <;> cases hm : mv k <;>
      simp [edits3, edA, edB, edC, hm, Edit.apply]

/-! ## The invariant is preserved -/

theorem top_eq {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (k : Fin (M.tapes+1)) (side : Bool) (i : Fin (M.symbols+2)) :
    ((st (tapeS k i side))[0]?).getD false = enc (cell C k side 0) i := by
  obtain ⟨len, hcont, hblank⟩ := h k side
  rw [hcont i, stackOf_top]
  by_cases hl : 0 < len
  · rw [if_pos hl]; rfl
  · rw [if_neg hl, hblank 0 (by omega), enc_zero]; rfl

/-- The configuration `sim` moves to. -/
def nextCfg (C : Config M) (next : Fin (M.states+1))
    (wr : Fin (M.tapes+1) → Fin (M.symbols+3)) (mv : Fin (M.tapes+1) → Move)
    (out : Option Bool) : Config M where
  q := next
  head := fun i => match mv i with
    | .left => C.head i - 1 | .stay => C.head i | .right => C.head i + 1
  cells := fun i j => if j = C.head i then wr i else C.cells i j
  revOutput := out.toList ++ C.revOutput

theorem cell_next_miss {C : Config M} {next : Fin (M.states+1)}
    {wr : Fin (M.tapes+1) → Fin (M.symbols+3)} {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    {k : Fin (M.tapes+1)} {side : Bool} {d : ℕ} {pos : ℤ}
    (hpos : (if side then (nextCfg C next wr mv out).head k - 1 - (d:ℤ)
             else (nextCfg C next wr mv out).head k + (d:ℤ)) = pos)
    (hne : pos ≠ C.head k) :
    cell (nextCfg C next wr mv out) k side d = C.cells k pos := by
  have h1 : cell (nextCfg C next wr mv out) k side d
      = (nextCfg C next wr mv out).cells k pos := by rw [← hpos]; rfl
  rw [h1]
  show (if pos = C.head k then wr k else C.cells k pos) = _
  rw [if_neg hne]

theorem cell_next_hit {C : Config M} {next : Fin (M.states+1)}
    {wr : Fin (M.tapes+1) → Fin (M.symbols+3)} {mv : Fin (M.tapes+1) → Move} {out : Option Bool}
    {k : Fin (M.tapes+1)} {side : Bool} {d : ℕ}
    (hpos : (if side then (nextCfg C next wr mv out).head k - 1 - (d:ℤ)
             else (nextCfg C next wr mv out).head k + (d:ℤ)) = C.head k) :
    cell (nextCfg C next wr mv out) k side d = wr k := by
  have h1 : cell (nextCfg C next wr mv out) k side d
      = (nextCfg C next wr mv out).cells k (C.head k) := by rw [← hpos]; rfl
  rw [h1]
  show (if C.head k = C.head k then wr k else C.cells k (C.head k)) = _
  rw [if_pos rfl]

theorem cellR_eq (C : Config M) (k : Fin (M.tapes+1)) (d : ℕ) (pos : ℤ)
    (h : C.head k + (d:ℤ) = pos) : C.cells k pos = cell C k false d := by
  rw [← h]; rfl

theorem cellL_eq (C : Config M) (k : Fin (M.tapes+1)) (d : ℕ) (pos : ℤ)
    (h : C.head k - 1 - (d:ℤ) = pos) : C.cells k pos = cell C k true d := by
  rw [← h]; rfl

theorem encodes_step {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (next : Fin (M.states+1)) (wr : Fin (M.tapes+1) → Fin (M.symbols+3))
    (mv : Fin (M.tapes+1) → Move) (out : Option Bool) :
    Encodes (nextCfg C next wr mv out) (edits3 st wr mv) := by
  intro k side
  obtain ⟨lenR, contR, blankR⟩ := h k false
  obtain ⟨lenL, contL, blankL⟩ := h k true
  cases hm : mv k with
  | right =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d = cell C k false (d+1) := by
        intro d
        rw [cell_next_miss (pos := C.head k + ((d:ℤ)+1))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellR_eq C k (d+1) _ (by push_cast; ring)
      refine ⟨lenR - 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contR i, stackOf_tail]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankR (d+1) (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d
          = if d = 0 then wr k else cell C k true (d-1) := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl]
          exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
        · rw [if_neg (by omega), cell_next_miss (pos := C.head k - 1 - ((d:ℤ)-1))
            (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
          exact cellL_eq C k (d-1) _ (by push_cast [Nat.cast_sub hd0]; ring)
      refine ⟨lenL + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [hc d, if_neg (by omega)]
        exact blankL (d-1) (by omega)
  | stay =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d
          = if d = 0 then wr k else cell C k false d := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl]
          exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
        · rw [if_neg (by omega), cell_next_miss (pos := C.head k + (d:ℤ))
            (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
          exact cellR_eq C k d _ rfl
      refine ⟨(lenR - 1) + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contR i, stackOf_tail, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega), if_neg (by omega)]
          congr 2
          omega
      · rw [hc d, if_neg (by omega)]
        exact blankR d (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d = cell C k true d := by
        intro d
        rw [cell_next_miss (pos := C.head k - 1 - (d:ℤ))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellL_eq C k d _ rfl
      refine ⟨lenL, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankL d hd
  | left =>
    cases side with
    | false =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k false d
          = if d = 0 then cell C k true 0 else if d = 1 then wr k else cell C k false (d-1) := by
        intro d
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          rw [if_pos rfl, cell_next_miss (pos := C.head k - 1 - ((0:ℕ):ℤ))
            (by simp only [nextCfg, hm]; push_cast; ring) (by push_cast; omega)]
          exact cellL_eq C k 0 _ rfl
        · rw [if_neg (by omega)]
          by_cases hd1 : d = 1
          · subst hd1
            rw [if_pos rfl]
            exact cell_next_hit (by simp only [nextCfg, hm]; push_cast; ring)
          · rw [if_neg hd1, cell_next_miss (pos := C.head k + ((d:ℤ)-1))
              (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
            exact cellR_eq C k (d-1) _ (by push_cast [Nat.cast_sub hd0]; ring)
      refine ⟨(lenR - 1) + 1 + 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [top_eq h k true i, contR i, stackOf_tail, stackOf_cons, stackOf_cons]
        refine stackOf_congr rfl (fun d _ => ?_)
        rw [hc d]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp
        · rw [if_neg (by omega)]
          by_cases hd1 : d = 1
          · subst hd1; simp
          · rw [if_neg hd1, if_neg (by omega), if_neg (by omega)]
            congr 2
            omega
      · rw [hc d, if_neg (by omega), if_neg (by omega)]
        exact blankR (d-1) (by omega)
    | true =>
      have hc : ∀ d : ℕ, cell (nextCfg C next wr mv out) k true d = cell C k true (d+1) := by
        intro d
        rw [cell_next_miss (pos := C.head k - 1 - ((d:ℤ)+1))
          (by simp only [nextCfg, hm]; push_cast; ring) (by omega)]
        exact cellL_eq C k (d+1) _ (by push_cast; ring)
      refine ⟨lenL - 1, fun i => ?_, fun d hd => ?_⟩
      · simp only [edits3, hm]
        rw [contL i, stackOf_tail]
        exact stackOf_congr rfl (fun d _ => by rw [hc d])
      · rw [hc d]; exact blankL (d+1) (by omega)

/-! ## The whole run -/

theorem tbl_A_halt {C : Config M} {st : Slot M → Word} (h : Encodes C st)
    (hhalt : M.table C.q (fun k => C.cells k (C.head k)) false = .halt) :
    (simProg M).table (.A C.q) (fun z => (mkB M st z)[0]?) = none := by
  have hsym : (fun k => decTops (fun i => topS M (fun z => (mkB M st z)[0]?) (tapeS k i false)))
      = fun k => C.cells k (C.head k) := by
    funext k
    rw [topS_mkB]
    exact read_eq h k
  simp only [simProg, hsym, hhalt]

theorem sim_run : ∀ (t : ℕ) (C : Config M) (st : Slot M → Word), Encodes C st →
    ∀ ans : Word, sim M t (fun _ => false) C = some ans →
    ∀ f : ℕ, run (simProg M) (f + 3*t) (.A C.q) (mkB M st) C.revOutput = some ans := by
  intro t
  induction t with
  | zero => intro C st _ ans hans; simp [sim] at hans
  | succ t ih =>
    intro C st hEnc ans hans f
    rw [sim] at hans
    cases hstep : M.table C.q (fun i => C.cells i (C.head i)) false with
    | halt =>
      rw [hstep] at hans
      simp only [Option.some.injEq] at hans
      rw [show f + 3*(t+1) = (f + 3*t + 2) + 1 by ring, run, tbl_A_halt hEnc hstep, hans]
    | step next wr mv out =>
      rw [hstep] at hans
      have hnext := ih (nextCfg C next wr mv out) (edits3 st wr mv)
        (encodes_step hEnc next wr mv out) ans (by
          refine hans.symm ▸ ?_
          congr 1) f
      rw [show f + 3*(t+1) = (f + 3*t) + 3 by ring,
        three_run hEnc hstep C.revOutput (f + 3*t)]
      exact hnext

/-! ## Loading the input -/

/-- Input stack `u`, reversal buffer `v`, tape `0` holding `y` to the right of its head. -/
def stB (u v : Word) (y : Fin (M.symbols+2) → Word) : Slot M → Word := fun s =>
  match s with
  | .inl () => u
  | .inr (.inl ()) => v
  | .inr (.inr (k, i, side)) => if k = 0 ∧ side = false then y i else []

theorem tbl_rev_cons (b : Bool) (u v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .rev (fun z => (mkB M (stB (b :: u) v y) z)[0]?)
      = some (.rev, mkE M (edRev b), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_rev_nil (v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .rev (fun z => (mkB M (stB [] v y) z)[0]?)
      = some (.load, mkE M (fun _ => .keep), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_load_cons (b : Bool) (v : Word) (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .load (fun z => (mkB M (stB [] (b :: v) y) z)[0]?)
      = some (.load, mkE M (edLoad b), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem tbl_load_nil (y : Fin (M.symbols+2) → Word) :
    (simProg M).table .load (fun z => (mkB M (stB [] [] y) z)[0]?)
      = some (.A 0, mkE M (fun _ => .keep), none) := by
  simp only [simProg, topS_mkB]
  rfl

theorem rev_step (b : Bool) (u v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .rev (mkB M (stB (b :: u) v y)) rev
      = run (simProg M) f .rev (mkB M (stB u (b :: v) y)) rev := by
  rw [run, tbl_rev_cons]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg (fun z : Slot M → Word => run (simProg M) f .rev (mkB M z) rev) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) => simp [stB, edRev, Edit.apply]

theorem load_step (b : Bool) (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .load (mkB M (stB [] (b :: v) y)) rev
      = run (simProg M) f .load (mkB M (stB [] v (fun i => enc (symOf b) i :: y i))) rev := by
  rw [run, tbl_load_cons]
  dsimp only
  rw [mkB_effect]
  simp only [Option.toList_none, List.nil_append]
  refine congrArg (fun z : Slot M → Word => run (simProg M) f .load (mkB M z) rev) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => rfl
  | .inr (.inr (k, i, side)) =>
    by_cases hk : k = 0 ∧ side = false
    · simp [stB, edLoad, Edit.apply, hk.1, hk.2]
    · simp [stB, edLoad, Edit.apply, hk]

theorem rev_run : ∀ (u v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ),
    run (simProg M) (f + u.length) .rev (mkB M (stB u v y)) rev
      = run (simProg M) f .rev (mkB M (stB [] (u.reverse ++ v) y)) rev := by
  intro u
  induction u with
  | nil => intro v y rev f; simp
  | cons b u ih =>
    intro v y rev f
    rw [show f + (b :: u).length = (f + u.length) + 1 by simp; ring, rev_step, ih (b :: v) y rev f]
    simp

theorem load_run : ∀ (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ),
    run (simProg M) (f + v.length) .load (mkB M (stB [] v y)) rev
      = run (simProg M) f .load
        (mkB M (stB [] [] (fun i => (v.reverse.map (fun b => enc (symOf b) i)) ++ y i))) rev := by
  intro v
  induction v with
  | nil => intro y rev f; simp
  | cons b v ih =>
    intro y rev f
    rw [show f + (b :: v).length = (f + v.length) + 1 by simp; ring, load_step,
      ih (fun i => enc (symOf b) i :: y i) rev f]
    refine congrArg (fun z : Slot M → Word => run (simProg M) f .load (mkB M z) rev) ?_
    funext s
    match s with
    | .inl () => rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr (k, i, side)) =>
      by_cases hk : k = 0 ∧ side = false
      · simp [stB, hk.1, hk.2]
      · simp [stB, hk]

theorem keep_bank (y : Slot M → Word) :
    (fun s => (Edit.keep.apply (y s))) = y := by funext s; rfl

theorem rev_to_load (v : Word) (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .rev (mkB M (stB [] v y)) rev
      = run (simProg M) f .load (mkB M (stB [] v y)) rev := by
  rw [run, tbl_rev_nil]
  dsimp only
  rw [mkB_effect, keep_bank]
  simp

theorem load_to_A (y : Fin (M.symbols+2) → Word) (rev : Word) (f : ℕ) :
    run (simProg M) (f+1) .load (mkB M (stB [] [] y)) rev
      = run (simProg M) f (.A 0) (mkB M (stB [] [] y)) rev := by
  rw [run, tbl_load_nil]
  dsimp only
  rw [mkB_effect, keep_bank]
  simp

theorem input_stB (w : Word) : input (nst M) w = mkB M (stB w [] (fun _ => [])) := by
  rw [input_mkB]
  refine congrArg (mkB M) ?_
  funext s
  match s with
  | .inl () => rfl
  | .inr (.inl ()) => simp [stB]
  | .inr (.inr (k, i, side)) => simp [stB]

theorem symOf_match (b : Bool) :
    (match (some b : Option Bool) with
      | none => (0 : Fin (M.symbols+3)) | some false => 1 | some true => 2) = symOf b := by
  cases b <;> rfl

theorem encodes_initial (w : Word) :
    Encodes (initial M w) (stB [] [] (fun i => w.map (fun b => enc (symOf b) i))) := by
  intro k side
  cases side with
  | false =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨w.length, fun i => ?_, fun d hd => ?_⟩
      · show w.map (fun b => enc (symOf b) i) = _
        refine List.ext_getElem (by simp [stackOf]) (fun d h1 h2 => ?_)
        simp only [List.getElem_map, stackOf, List.getElem_range]
        have hdw : d < w.length := by simpa using h1
        congr 1
        show symOf w[d] = (initial M w).cells 0 (0 + (d:ℤ))
        simp only [initial]
        rw [if_pos ⟨trivial, by positivity⟩,
          show ((0 : ℤ) + (d:ℤ)).toNat = d by simp, List.getElem?_eq_getElem hdw]
        exact (symOf_match w[d]).symm
      · show (initial M w).cells 0 (0 + (d:ℤ)) = 0
        simp only [initial]
        rw [if_pos ⟨trivial, by positivity⟩, show ((0 : ℤ) + (d:ℤ)).toNat = d by simp,
          List.getElem?_eq_none (by omega)]
    · refine ⟨0, fun i => ?_, fun d _ => ?_⟩
      · show (if k = 0 ∧ false = false then _ else []) = _
        rw [if_neg (by simp [hk0])]
        rfl
      · show (initial M w).cells k (0 + (d:ℤ)) = 0
        simp only [initial]
        rw [if_neg (by rintro ⟨h1, -⟩; exact hk0 h1)]
  | true =>
    refine ⟨0, fun i => ?_, fun d _ => ?_⟩
    · show (if k = 0 ∧ true = false then _ else []) = _
      rw [if_neg (by simp)]
      rfl
    · show (initial M w).cells k (0 - 1 - (d:ℤ)) = 0
      simp only [initial]
      rw [if_neg (by rintro ⟨-, h2⟩; omega)]

/-! ## The whole simulation -/

theorem simProg_run (T : ℕ) (w ans : Word) (hdet : det M w T = some ans) (f : ℕ) :
    run (simProg M) (f + (2*w.length + 2 + 3*T)) (simProg M).start (input (nst M) w) []
      = some ans := by
  have hlen : (w.reverse).length = w.length := by simp
  rw [show (simProg M).start = (.rev : Ctl M) from rfl, input_stB,
    show f + (2*w.length + 2 + 3*T)
      = (((((f + 3*T) + 1) + (w.reverse).length) + 1) + w.length) by rw [hlen]; ring,
    rev_run w [] (fun _ => []) [] _, show w.reverse ++ ([] : Word) = w.reverse by simp,
    rev_to_load, load_run, load_to_A]
  have hbank : (fun i : Fin (M.symbols+2) =>
        ((w.reverse).reverse.map (fun b => enc (symOf b) i)) ++ ([] : Word))
      = fun i : Fin (M.symbols+2) => w.map (fun b => enc (M := M) (symOf b) i) := by
    funext i; simp
  rw [hbank]
  exact sim_run T (initial M w) _ (encodes_initial w) ans hdet f

/-! ## Relabelling the finite control -/

def relabel {Q Q' : Type} {t : ℕ} (P : Program Q t) (e : Q ≃ Q') : Program Q' t where
  start := e P.start
  table q top := (P.table (e.symm q) top).map (fun x => (e x.1, x.2.1, x.2.2))

theorem relabel_run {Q Q' : Type} {t : ℕ} (P : Program Q t) (e : Q ≃ Q') :
    ∀ (f : ℕ) (q : Q) (bank : Bank t) (rev : Word),
      run (relabel P e) f (e q) bank rev = run P f q bank rev := by
  intro f
  induction f with
  | zero => intro q bank rev; rfl
  | succ f ih =>
    intro q bank rev
    rw [run, run]
    simp only [relabel, Equiv.symm_apply_apply]
    cases hT : P.table q (fun i => (bank i)[0]?) with
    | none => rfl
    | some x =>
      obtain ⟨next, cmd, out⟩ := x
      simp only [Option.map_some]
      exact ih next _ _

/-! ## The control is finite -/

def ctlEquiv (M : TM) : Ctl M ≃
    (Unit ⊕ (Unit ⊕ (Fin (M.states+1) ⊕ (Act M ⊕ Act M)))) where
  toFun c := match c with
    | .rev => .inl ()
    | .load => .inr (.inl ())
    | .A q => .inr (.inr (.inl q))
    | .B a => .inr (.inr (.inr (.inl a)))
    | .C a => .inr (.inr (.inr (.inr a)))
  invFun x := match x with
    | .inl () => .rev
    | .inr (.inl ()) => .load
    | .inr (.inr (.inl q)) => .A q
    | .inr (.inr (.inr (.inl a))) => .B a
    | .inr (.inr (.inr (.inr a))) => .C a
  left_inv c := by cases c <;> rfl
  right_inv x := by
    match x with
    | .inl () => rfl
    | .inr (.inl ()) => rfl
    | .inr (.inr (.inl q)) => rfl
    | .inr (.inr (.inr (.inl a))) => rfl
    | .inr (.inr (.inr (.inr a))) => rfl

instance (M : TM) : Fintype (Ctl M) := Fintype.ofEquiv _ (ctlEquiv M).symm

def nctl (M : TM) : ℕ := Fintype.card (Ctl M) - 1

theorem card_ctl (M : TM) : Fintype.card (Ctl M) = nctl M + 1 := by
  have h : 0 < Fintype.card (Ctl M) := Fintype.card_pos_iff.mpr ⟨.rev⟩
  simp only [nctl]
  omega

noncomputable def ctlFin (M : TM) : Ctl M ≃ Fin (nctl M + 1) :=
  (Fintype.equivFin (Ctl M)).trans (finCongr (card_ctl M))

/-- The relabelled simulator: a bit-stack program with numbered control. -/
noncomputable def simProgFin (M : TM) : Program (Fin (nctl M + 1)) (nst M) :=
  relabel (simProg M) (ctlFin M)

theorem simProgFin_run (T : ℕ) (w ans : Word) (hdet : det M w T = some ans) (f : ℕ) :
    run (simProgFin M) (f + (2*w.length + 2 + 3*T)) (simProgFin M).start (input (nst M) w) []
      = some ans := by
  show run (relabel (simProg M) (ctlFin M)) _ ((ctlFin M) (simProg M).start) _ _ = _
  rw [relabel_run]
  exact simProg_run T w ans hdet f

/-! ## Every polynomial-time function has a bit-stack program -/

theorem stackfp_of_fp {g : Word → Word} (hg : FP g) : StackFP g := by
  obtain ⟨M, B, k, hM⟩ := hg
  refine ⟨nctl M, nst M, 2 + 3*B, max k 1, simProgFin M, fun w => ?_⟩
  set x := w.length + 1 with hx
  have hx1 : 1 ≤ x := by omega
  have h1 : x ≤ x ^ (max k 1) := Nat.le_self_pow (by omega) x
  have h2 : B * x ^ k ≤ B * x ^ (max k 1) :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_right hx1 (le_max_left _ _))
  have hfit : 2*w.length + 2 + 3*(polyBound B k w.length) ≤ polyBound (2 + 3*B) (max k 1) w.length := by
    simp only [polyBound, ← hx]
    calc 2*w.length + 2 + 3*(B * x ^ k) = 2*x + 3*(B * x^k) := by rw [hx]; ring
      _ ≤ 2*(x ^ (max k 1)) + 3*(B * x ^ (max k 1)) := by omega
      _ = (2 + 3*B) * x ^ (max k 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfit
  rw [hextra, Nat.add_comm (2*w.length + 2 + 3*(polyBound B k w.length)) extra]
  exact simProgFin_run (polyBound B k w.length) w (g w) (hM w) extra

/-- Bit-stack programs compute exactly the polynomial-time word functions. -/
theorem stackFP_iff_fp (g : Word → Word) : StackFP g ↔ FP g := by
  constructor
  · rintro ⟨n, t, B, k, P, hP⟩
    exact AtlasBitStacks.fp_of_program P B k g hP
  · exact stackfp_of_fp

end AtlasStackSim

/-! ===== Solutions.Atlas_fp_iterate_fp ===== -/

/-! # Bounded iteration, with no bit-stack hypothesis

With the two models shown equivalent, the step function of a bounded iteration
need only be polynomial time. -/

namespace AtlasIterate
open Atlas500.B AtlasBitStacks AtlasStackIter AtlasStackSim

/-- **Polynomial time is closed under bounded iteration.** The input's leading block
of ones says how many times to apply `F` to the rest of the input. -/
theorem fp_iterate_of_fp (F : Word → Word) (hF : FP F) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ (u.takeWhile id).length →
        (F^[i] (u.drop ((u.takeWhile id).length + 1))).length ≤ polyBound G e u.length) :
    FP (fun u => F^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))) :=
  fp_iterate F (stackfp_of_fp hF) G e hlen

/-- No growth hypothesis is needed for a step that never lengthens its argument. -/
theorem fp_iterate_of_fp_nonexpanding (F : Word → Word) (hF : FP F)
    (hmono : ∀ v, (F v).length ≤ v.length) :
    FP (fun u => F^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))) :=
  fp_iterate_nonexpanding F (stackfp_of_fp hF) hmono

/-- Iterating as many times as an FP-computable `c` is long. -/
theorem fp_iterate_count_of_fp (F c : Word → Word) (hF : FP F) (hc : FP c) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ (u.takeWhile id).length →
        (F^[i] (u.drop ((u.takeWhile id).length + 1))).length ≤ polyBound G e u.length) :
    FP (fun w => F^[(c w).length] w) :=
  fp_iterate_count F c (stackfp_of_fp hF) hc G e hlen

end AtlasIterate

/-! ===== Solutions.Atlas_fp_level ===== -/

/-! # The ISIS dimension schedule is polynomial-time computable

`level N` is the largest `j ≤ N` whose budget fits in `N`. Computing it needs a
loop with a test, and the test is available without branching: truncated
subtraction of measured lengths gives the comparison indicator. The loop state
carries `N`, the capped powers `2^j` and `j·2^j`, and the running count. -/

namespace AtlasFPLevel
open Atlas500.B AtlasTMScan AtlasTMEmit AtlasFPClip AtlasFPClipLen AtlasFPDropLen
open AtlasFPComp AtlasFPField AtlasFPConcat AtlasFPPack AtlasFPGauge AtlasFPArith AtlasFPMul
open TCS7167BinaryISIS AtlasFPFields

/-- The four fields of the loop state. -/
def f0 (u : Word) : Word := hdF u
def f1 (u : Word) : Word := hdF (tlF u)
def f2 (u : Word) : Word := hdF (tlF (tlF u))
def f3 (u : Word) : Word := hdF (tlF (tlF (tlF u)))

theorem fp_f0 : FP f0 := fp_hdF
theorem fp_f1 : FP f1 := by
  show FP (fun w => hdF (tlF w)); exact fp_comp _ _ fp_tlF fp_hdF
theorem fp_f2 : FP f2 := by
  show FP (fun w => hdF (tlF (tlF w))); exact fp_comp _ _ (fp_comp _ _ fp_tlF fp_tlF) fp_hdF
theorem fp_f3 : FP f3 := by
  show FP (fun w => hdF (tlF (tlF (tlF w))))
  exact fp_comp _ _ (fp_comp _ _ (fp_comp _ _ fp_tlF fp_tlF) fp_tlF) fp_hdF

theorem f0_le (u : Word) : (f0 u).length ≤ u.length := hdF_le u

@[simp] theorem f0_state (a b c d : Word) : f0 (tuple [a,b,c,d]) = a := hdF_tuple _ _
@[simp] theorem f1_state (a b c d : Word) : f1 (tuple [a,b,c,d]) = b := by
  rw [f1, tlF_tuple, hdF_tuple]
@[simp] theorem f2_state (a b c d : Word) : f2 (tuple [a,b,c,d]) = c := by
  rw [f2, tlF_tuple, tlF_tuple, hdF_tuple]
@[simp] theorem f3_state (a b c d : Word) : f3 (tuple [a,b,c,d]) = d := by
  rw [f3, tlF_tuple, tlF_tuple, tlF_tuple, hdF_tuple]

/-! ## Four-field states are FP-constructible -/

/-! ## One pass of the loop -/

/-- `2^j`, capped at `N+1`. -/
def pW (u : Word) : Word := unary (min (2*(f1 u).length) ((f0 u).length + 1))
/-- `j·2^j`, capped at `N+1`. -/
def qW (u : Word) : Word := unary (min (2*(f2 u).length + 2*(f1 u).length) ((f0 u).length + 1))
/-- `j²·4^j = (j·2^j)²`, capped at `N+1`. -/
def tW (u : Word) : Word := unary (min ((qW u).length * (qW u).length) ((f0 u).length + 1))
/-- One mark exactly when the next level's budget still fits. -/
def indW (u : Word) : Word :=
  unary (if 8*(qW u).length + 32*(tW u).length ≤ (f0 u).length then 1 else 0)

/-- One pass: advance `j` by one and add the indicator to the count. -/
def stepL (u : Word) : Word :=
  tuple [f0 u, pW u, qW u, unary (min ((f3 u).length + (indW u).length) ((f0 u).length + 1))]

@[simp] theorem pW_len (u : Word) :
    (pW u).length = min (2*(f1 u).length) ((f0 u).length + 1) := by simp [pW, unary]
@[simp] theorem qW_len (u : Word) :
    (qW u).length = min (2*(f2 u).length + 2*(f1 u).length) ((f0 u).length + 1) := by
  simp [qW, unary]
@[simp] theorem tW_len (u : Word) :
    (tW u).length = min ((qW u).length * (qW u).length) ((f0 u).length + 1) := by simp [tW, unary]
@[simp] theorem indW_len (u : Word) :
    (indW u).length = if 8*(qW u).length + 32*(tW u).length ≤ (f0 u).length then 1 else 0 := by
  simp [indW, unary]

theorem fp_capW : FP (fun u => unary ((f0 u).length + 1)) := by
  have h := fp_unary_add f0 (fun _ => [true]) fp_f0 (fp_const [true])
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  norm_num

theorem fp_pW : FP pW := by
  have h1 : FP (fun u => unary (2*(f1 u).length)) := fp_unary_smul 2 f1 fp_f1
  have h := fp_unary_min _ _ h1 fp_capW
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  simp [pW, unary]

theorem fp_qW : FP qW := by
  have h1 : FP (fun u => unary (2*(f2 u).length + 2*(f1 u).length)) := by
    have h := fp_unary_add (fun u => unary (2*(f2 u).length)) (fun u => unary (2*(f1 u).length))
      (fp_unary_smul 2 f2 fp_f2) (fp_unary_smul 2 f1 fp_f1)
    refine Eq.mp (congrArg FP (funext fun u => ?_)) h
    simp [unary]
  have h := fp_unary_min _ _ h1 fp_capW
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  simp [qW, unary]

theorem fp_tW : FP tW := by
  have h1 : FP (fun u => unary ((qW u).length * (qW u).length)) := fp_unary_mul qW qW fp_qW fp_qW
  have h := fp_unary_min _ _ h1 fp_capW
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  simp [tW, unary]

theorem fp_indW : FP indW := by
  have h1 : FP (fun u => unary (8*(qW u).length + 32*(tW u).length)) := by
    have h := fp_unary_add (fun u => unary (8*(qW u).length)) (fun u => unary (32*(tW u).length))
      (fp_unary_smul 8 qW fp_qW) (fp_unary_smul 32 tW fp_tW)
    refine Eq.mp (congrArg FP (funext fun u => ?_)) h
    simp [unary]
  have h := fp_le_indicator _ _ h1 fp_f0
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  simp [indW, unary]

theorem fp_stepL : FP stepL := by
  refine fp_state4 f0 pW qW _ fp_f0 fp_pW fp_qW ?_
  have h1 : FP (fun u => unary ((f3 u).length + (indW u).length)) :=
    fp_unary_add f3 indW fp_f3 fp_indW
  have h := fp_unary_min _ _ h1 fp_capW
  refine Eq.mp (congrArg FP (funext fun u => ?_)) h
  simp [unary]

/-! ## Lengths: every state after one pass is bounded by its first field -/

theorem tuple4_len (a b c d : Word) :
    (tuple [a,b,c,d]).length = (2*a.length+1) + ((2*b.length+1) + ((2*c.length+1)
      + (2*d.length+1))) := by
  simp [tuple, frame, List.flatMap, unary]
  ring

@[simp] theorem f0_stepL (v : Word) : f0 (stepL v) = f0 v := by rw [stepL, f0_state]

theorem stepL_len (v : Word) : (stepL v).length ≤ 8*(f0 v).length + 10 := by
  rw [stepL, tuple4_len]
  have h1 : (pW v).length ≤ (f0 v).length + 1 := by simp
  have h2 : (qW v).length ≤ (f0 v).length + 1 := by simp
  have h3 : (unary (min ((f3 v).length + (indW v).length) ((f0 v).length + 1))).length
      ≤ (f0 v).length + 1 := by simp [unary]
  omega

theorem f0_iter (x : Word) : ∀ i : ℕ, f0 (stepL^[i] x) = f0 x := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', f0_stepL, ih]

theorem stepL_iter_len (x : Word) (i : ℕ) : (stepL^[i] x).length ≤ 8*x.length + 10 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [Function.iterate_succ_apply']
    have h1 := stepL_len (stepL^[i] x)
    have h2 : f0 (stepL^[i] x) = f0 x := f0_iter x i
    have h3 : (f0 x).length ≤ x.length := f0_le x
    rw [h2] at h1
    omega

/-! ## What the loop computes -/

def cnt (N m : ℕ) : ℕ := ((List.range m).filter (fun j => decide (budget (j+1) ≤ N))).length

theorem cnt_le (N m : ℕ) : cnt N m ≤ m := by
  simpa [cnt] using List.length_filter_le (fun j => decide (budget (j+1) ≤ N)) (List.range m)

theorem cnt_succ (N m : ℕ) : cnt N (m+1) = cnt N m + (if budget (m+1) ≤ N then 1 else 0) := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]
  by_cases h : budget (m+1) ≤ N <;> simp [h]

theorem budget_pow (j : ℕ) : budget j = 8*(j*2^j) + 32*((j*2^j)*(j*2^j)) := by
  simp only [budget, cols, rows, ebits]
  ring

theorem ind_eq (N q : ℕ) :
    (8 * min q (N+1) + 32 * min (min q (N+1) * min q (N+1)) (N+1) ≤ N)
      ↔ (8*q + 32*(q*q) ≤ N) := by
  by_cases hq : q ≤ N+1
  · rw [min_eq_left hq]
    by_cases hqq : q*q ≤ N+1
    · rw [min_eq_left hqq]
    · rw [min_eq_right (by omega : N+1 ≤ q*q)]
      constructor
      · intro h; omega
      · intro h; omega
  · rw [min_eq_right (by omega : N+1 ≤ q)]
    constructor
    · intro h; omega
    · intro h
      have h8 : 8*(N+1) ≤ 8*q := by omega
      omega

theorem stepL_iter (N : ℕ) : ∀ m : ℕ, m ≤ N →
    stepL^[m] (tuple [unary N, unary 1, unary 0, unary 0])
      = tuple [unary N, unary (min (2^m) (N+1)), unary (min (m*2^m) (N+1)), unary (cnt N m)] := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [cnt, unary]
  | succ m ih =>
    intro hm
    have hp : (2:ℕ)^(m+1) = 2*2^m := by ring
    have hqe : (m+1)*2^(m+1) = 2*(m*2^m) + 2*2^m := by rw [hp]; ring
    have hcnt : cnt N m ≤ m := cnt_le N m
    rw [Function.iterate_succ_apply', ih (by omega), stepL]
    simp only [f0_state, f1_state, f2_state, f3_state, pW, qW, tW, indW, unary,
      List.length_replicate]
    have hA : min (2 * min (2^m) (N+1)) (N+1) = min (2^(m+1)) (N+1) := by omega
    have hB : min (2 * min (m*2^m) (N+1) + 2 * min (2^m) (N+1)) (N+1)
        = min ((m+1)*2^(m+1)) (N+1) := by omega
    rw [hA, hB]
    have hind : (if 8 * min ((m+1)*2^(m+1)) (N+1)
          + 32 * min (min ((m+1)*2^(m+1)) (N+1) * min ((m+1)*2^(m+1)) (N+1)) (N+1) ≤ N
        then 1 else 0) = (if budget (m+1) ≤ N then 1 else 0) := by
      rw [budget_pow]
      by_cases hb : 8*((m+1)*2^(m+1)) + 32*(((m+1)*2^(m+1))*((m+1)*2^(m+1))) ≤ N
      · rw [if_pos ((ind_eq N ((m+1)*2^(m+1))).mpr hb), if_pos hb]
      · rw [if_neg (fun hc => hb ((ind_eq N ((m+1)*2^(m+1))).mp hc)), if_neg hb]
    rw [hind, cnt_succ]
    have hmin : min (cnt N m + (if budget (m+1) ≤ N then 1 else 0)) (N+1)
        = cnt N m + (if budget (m+1) ≤ N then 1 else 0) := by
      by_cases hb : budget (m+1) ≤ N
      · rw [if_pos hb]; omega
      · rw [if_neg hb]; omega
    rw [hmin]

/-! ## The count is the level -/

theorem jpow_mono {a b : ℕ} (hab : a ≤ b) : a*2^a ≤ b*2^b :=
  Nat.mul_le_mul hab (Nat.pow_le_pow_right (by omega) hab)

theorem budget_mono {a b : ℕ} (hab : a ≤ b) : budget a ≤ budget b := by
  rw [budget_pow, budget_pow]
  have h := jpow_mono hab
  have h2 := Nat.mul_le_mul h h
  omega

theorem findGreatest_eq_cnt (N : ℕ) : ∀ m : ℕ,
    Nat.findGreatest (fun j => budget j ≤ N) m = cnt N m := by
  intro m
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [Nat.findGreatest_succ, cnt_succ]
    by_cases h : budget (m+1) ≤ N
    · rw [if_pos h, if_pos h]
      have hall : ∀ j ∈ List.range m, decide (budget (j+1) ≤ N) = true := by
        intro j hj
        rw [List.mem_range] at hj
        simp only [decide_eq_true_eq]
        exact le_trans (budget_mono (by omega)) h
      rw [cnt, List.filter_eq_self.mpr hall, List.length_range]
    · rw [if_neg h, if_neg h, ih]
      omega

theorem level_eq_cnt (N : ℕ) : level N = cnt N N := findGreatest_eq_cnt N N

/-! ## The level is polynomial-time computable -/

def initL (w : Word) : Word :=
  unary w.length ++ false :: tuple [unary w.length, unary 1, unary 0, unary 0]

theorem fp_unary_length : FP (fun w : Word => unary w.length) := by
  have h := fp_unary_len _ fp_id
  exact h

theorem fp_initL : FP initL := by
  have hs : FP (fun w : Word => tuple [unary w.length, unary 1, unary 0, unary 0]) :=
    fp_state4 _ _ _ _ fp_unary_length (fp_const _) (fp_const _) (fp_const _)
  have h2 : FP (fun w : Word => [false] ++ tuple [unary w.length, unary 1, unary 0, unary 0]) :=
    fp_concat _ _ (fp_const [false]) hs
  have h : FP (fun w : Word =>
      unary w.length ++ ([false] ++ tuple [unary w.length, unary 1, unary 0, unary 0])) :=
    fp_concat _ _ fp_unary_length h2
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  rfl

theorem fp_level : FP (fun w : Word => unary (level w.length)) := by
  have hiter := AtlasIterate.fp_iterate_of_fp stepL fp_stepL 18 1 (fun u i _ => by
    have h := stepL_iter_len (u.drop ((u.takeWhile id).length + 1)) i
    have h2 : (u.drop ((u.takeWhile id).length + 1)).length ≤ u.length := by
      simp only [List.length_drop]; omega
    have h3 : 8*u.length + 10 ≤ polyBound 18 1 u.length := by
      simp only [polyBound, pow_one]; omega
    omega)
  have hfin := fp_comp _ f3 (fp_comp initL _ fp_initL hiter) fp_f3
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hfin
  show f3 (stepL^[((initL w).takeWhile id).length]
      ((initL w).drop (((initL w).takeWhile id).length + 1))) = unary (level w.length)
  have hrun : ((initL w).takeWhile id).length = w.length := by
    show AtlasStackIter.runLen (initL w) = w.length
    rw [initL]
    exact AtlasStackIter.runLen_marked w.length _
  have hdrop : (initL w).drop (((initL w).takeWhile id).length + 1)
      = tuple [unary w.length, unary 1, unary 0, unary 0] := by
    rw [hrun, initL]
    exact AtlasStackIter.drop_marked w.length _
  rw [hrun] at hdrop
  rw [hrun, hdrop, stepL_iter w.length w.length (le_refl _), f3_state, level_eq_cnt]

/-! ## The whole dimension schedule -/

theorem budget_zero : budget 0 = 0 := by simp [budget, cols, rows, ebits]

theorem budget_cnt (N : ℕ) : ∀ m : ℕ, budget (cnt N m) ≤ N := by
  intro m
  induction m with
  | zero =>
    have : cnt N 0 = 0 := by simp [cnt]
    rw [this, budget_zero]
    omega
  | succ m ih =>
    rw [cnt_succ]
    by_cases h : budget (m+1) ≤ N
    · rw [if_pos h]
      refine le_trans (budget_mono ?_) h
      have := cnt_le N m
      omega
    · rw [if_neg h]
      simpa using ih

theorem budget_level (N : ℕ) : budget (level N) ≤ N := by
  rw [level_eq_cnt]; exact budget_cnt N N

theorem level_le (N : ℕ) : level N ≤ N := by
  rw [level_eq_cnt]; exact cnt_le N N

theorem jpow_le (N : ℕ) : (level N)*2^(level N) ≤ N := by
  have h := budget_level N
  rw [budget_pow] at h
  omega

theorem pow_le_cap (N : ℕ) : 2^(level N) ≤ N + 1 := by
  rcases Nat.eq_zero_or_pos (level N) with h0 | h0
  · rw [h0]; simp
  · have h := jpow_le N
    have h2 : 2^(level N) ≤ (level N)*2^(level N) := Nat.le_mul_of_pos_left _ h0
    omega

/-- The loop state after `level N` passes, where the caps no longer bind. -/
def init2 (w : Word) : Word :=
  unary (level w.length) ++ false :: tuple [unary w.length, unary 1, unary 0, unary 0]

theorem fp_init2 : FP init2 := by
  have hs : FP (fun w : Word => tuple [unary w.length, unary 1, unary 0, unary 0]) :=
    fp_state4 _ _ _ _ fp_unary_length (fp_const _) (fp_const _) (fp_const _)
  have h2 : FP (fun w : Word => [false] ++ tuple [unary w.length, unary 1, unary 0, unary 0]) :=
    fp_concat _ _ (fp_const [false]) hs
  have h : FP (fun w : Word => unary (level w.length)
      ++ ([false] ++ tuple [unary w.length, unary 1, unary 0, unary 0])) :=
    fp_concat _ _ fp_level h2
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  rfl

theorem state2 (w : Word) :
    stepL^[((init2 w).takeWhile id).length] ((init2 w).drop (((init2 w).takeWhile id).length + 1))
      = tuple [unary w.length, unary (2^(level w.length)),
          unary ((level w.length)*2^(level w.length)), unary (cnt w.length (level w.length))] := by
  have hrun : ((init2 w).takeWhile id).length = level w.length := by
    show AtlasStackIter.runLen (init2 w) = level w.length
    rw [init2]
    exact AtlasStackIter.runLen_marked _ _
  have hdrop : (init2 w).drop (((init2 w).takeWhile id).length + 1)
      = tuple [unary w.length, unary 1, unary 0, unary 0] := by
    rw [hrun, init2]
    exact AtlasStackIter.drop_marked _ _
  rw [hrun] at hdrop
  rw [hrun, hdrop, stepL_iter w.length (level w.length) (level_le _)]
  have h1 : min (2^(level w.length)) (w.length + 1) = 2^(level w.length) :=
    min_eq_left (pow_le_cap w.length)
  have h2 : min ((level w.length)*2^(level w.length)) (w.length + 1)
      = (level w.length)*2^(level w.length) := min_eq_left (by have := jpow_le w.length; omega)
  rw [h1, h2]

theorem fp_iter2 : FP (fun w : Word => stepL^[((init2 w).takeWhile id).length]
    ((init2 w).drop (((init2 w).takeWhile id).length + 1))) := by
  have hiter := AtlasIterate.fp_iterate_of_fp stepL fp_stepL 18 1 (fun u i _ => by
    have h := stepL_iter_len (u.drop ((u.takeWhile id).length + 1)) i
    have h2 : (u.drop ((u.takeWhile id).length + 1)).length ≤ u.length := by
      simp only [List.length_drop]; omega
    have h3 : 8*u.length + 10 ≤ polyBound 18 1 u.length := by
      simp only [polyBound, pow_one]; omega
    omega)
  exact fp_comp init2 _ fp_init2 hiter

/-- `2^j`: the number of rows. -/
theorem fp_rows : FP (fun w : Word => unary (rows (level w.length))) := by
  have h := fp_comp _ f1 fp_iter2 fp_f1
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show f1 (stepL^[_] _) = _
  rw [state2, f1_state]
  rfl

/-- `j·2^j`, from which the width follows. -/
theorem fp_jrows : FP (fun w : Word => unary ((level w.length)*2^(level w.length))) := by
  have h := fp_comp _ f2 fp_iter2 fp_f2
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show f2 (stepL^[_] _) = _
  rw [state2, f2_state]

/-- `8j·2^j`: the number of columns. -/
theorem fp_cols : FP (fun w : Word => unary (cols (level w.length))) := by
  have h := fp_unary_smul 8 _ fp_jrows
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  congr 1
  simp only [unary, List.length_replicate, cols]
  ring

/-- `4j`: the width of one residue. -/
theorem fp_ebits : FP (fun w : Word => unary (ebits (level w.length))) := by
  have h := fp_unary_smul 4 _ fp_level
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  congr 1
  simp only [unary, List.length_replicate, ebits]

theorem fp_smul_jrows (c : ℕ) :
    FP (fun w : Word => unary (c*((level w.length)*2^(level w.length)))) := by
  have h := fp_unary_smul c _ fp_jrows
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  congr 2
  simp [unary]

/-- The whole budget. -/
theorem fp_budget : FP (fun w : Word => unary (budget (level w.length))) := by
  have hsq : FP (fun w : Word => unary (((level w.length)*2^(level w.length))
      * ((level w.length)*2^(level w.length)))) := by
    have h := fp_unary_mul _ _ fp_jrows fp_jrows
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    congr 2 <;> simp [unary]
  have h32 : FP (fun w : Word => unary (32*(((level w.length)*2^(level w.length))
      * ((level w.length)*2^(level w.length))))) := by
    have h := fp_unary_smul 32 _ hsq
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    congr 2
    simp [unary]
  have h := fp_unary_add _ _ (fp_smul_jrows 8) h32
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  congr 1
  simp only [unary, List.length_replicate]
  rw [budget_pow]

end AtlasFPLevel

/-! ===== Solutions.ISIS_rebuild ===== -/

/-! # The inverse formatter

One pass of the loop moves the entry block of one row from the challenge payload
onto the accumulator and discards that row's syndrome block. Running it once per
row leaves the matrix, row-major, which is exactly the matrix region of a
preimage. -/

namespace TCS7167Rebuild
open Atlas500.B AtlasTMScan AtlasTMEmit AtlasFPClip AtlasFPClipLen AtlasFPDropLen
open AtlasFPComp AtlasFPField AtlasFPConcat AtlasFPPack AtlasFPGauge AtlasFPArith AtlasFPMul
open AtlasFPFields AtlasFPLevel TCS7167BinaryISIS TCS7167ISISPayload

/-! ## One pass of the deletion loop

The state is `⟨K, E, done, rest⟩`: the width of an entry block, the width of a
syndrome block, the matrix bits collected so far, and the payload still to read. -/

def stepD (u : Word) : Word :=
  tuple [f0 u, f1 u, f2 u ++ (f3 u).take (f0 u).length,
    (f3 u).drop ((f0 u).length + (f1 u).length)]

theorem fp_stepD : FP stepD := by
  have h1 : FP (fun u => f2 u ++ (f3 u).take (f0 u).length) :=
    fp_concat _ _ fp_f2 (fp_take_len f3 f0 fp_f3 fp_f0)
  have h2 : FP (fun u => (f3 u).drop ((f0 u).length + (f1 u).length)) := by
    have h := fp_drop_len f3 (fun u => unary ((f0 u).length + (f1 u).length))
      fp_f3 (fp_unary_add f0 f1 fp_f0 fp_f1)
    refine Eq.mp (congrArg FP (funext fun u => ?_)) h
    congr 1
    simp [unary]
  exact fp_state4 f0 f1 _ _ fp_f0 fp_f1 h1 h2

@[simp] theorem stepD_state (a b c d : Word) :
    stepD (tuple [a,b,c,d]) = tuple [a, b, c ++ d.take a.length, d.drop (a.length + b.length)] := by
  rw [stepD, f0_state, f1_state, f2_state, f3_state]

/-! ## The state never grows after the first pass -/

theorem f1_le (u : Word) : (f1 u).length ≤ u.length :=
  le_trans (hdF_le _) (tlF_le u)
theorem f2_le (u : Word) : (f2 u).length ≤ u.length :=
  le_trans (hdF_le _) (le_trans (tlF_le _) (tlF_le u))
theorem f3_le (u : Word) : (f3 u).length ≤ u.length :=
  le_trans (hdF_le _) (le_trans (tlF_le _) (le_trans (tlF_le _) (tlF_le u)))

theorem stepD_len_any (u : Word) : (stepD u).length ≤ 10*u.length + 4 := by
  rw [stepD, tuple4_len]
  have h0 := f0_le u
  have h1 := f1_le u
  have h2 := f2_le u
  have h3 := f3_le u
  have hc : (f2 u ++ (f3 u).take (f0 u).length).length ≤ (f2 u).length + (f3 u).length := by
    simp only [List.length_append, List.length_take]
    omega
  have hd : ((f3 u).drop ((f0 u).length + (f1 u).length)).length ≤ (f3 u).length := by
    simp only [List.length_drop]; omega
  omega

theorem stepD_len_tuple (a b c d : Word) :
    (stepD (tuple [a,b,c,d])).length ≤ (tuple [a,b,c,d]).length := by
  rw [stepD_state, tuple4_len, tuple4_len]
  have h : (c ++ d.take a.length).length + (d.drop (a.length + b.length)).length
      ≤ c.length + d.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  omega

theorem stepD_tuple (u : Word) : ∃ a b c d, stepD u = tuple [a,b,c,d] :=
  ⟨_, _, _, _, rfl⟩

theorem stepD_iter_tuple : ∀ (i : ℕ) (v : Word), (∃ a b c d, v = tuple [a,b,c,d]) →
    (stepD^[i] v).length ≤ v.length := by
  intro i
  induction i with
  | zero => intro v _; simp
  | succ i ih =>
    rintro v ⟨a, b, c, d, rfl⟩
    rw [Function.iterate_succ_apply]
    refine le_trans (ih (stepD (tuple [a,b,c,d])) (stepD_tuple _)) ?_
    exact stepD_len_tuple a b c d

theorem stepD_iter_len (x : Word) (i : ℕ) : (stepD^[i] x).length ≤ 10*x.length + 4 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact le_trans (stepD_iter_tuple i (stepD x) (stepD_tuple x)) (stepD_len_any x)

/-! ## What the loop computes -/

theorem stepD_pass (K E : ℕ) (acc P : Word) :
    stepD (tuple [unary K, unary E, acc, P])
      = tuple [unary K, unary E, acc ++ P.take K, P.drop (K+E)] := by
  rw [stepD_state]
  simp [unary]

theorem stepD_iter (K E : ℕ) : ∀ (i : ℕ) (acc P : Word),
    stepD^[i] (tuple [unary K, unary E, acc, P])
      = tuple [unary K, unary E, acc ++ chunks K E i P, P.drop (i*(K+E))] := by
  intro i
  induction i with
  | zero => intro acc P; simp [chunks_zero]
  | succ i ih =>
    intro acc P
    rw [Function.iterate_succ_apply, stepD_pass, ih, chunks_succ, List.drop_drop,
      List.append_assoc, show (K+E) + i*(K+E) = (i+1)*(K+E) by ring]

/-! ## A preimage, from its bits

To recognise a word as a preimage of a given challenge it is enough to know its
length and its bits in the plant region and the matrix region. -/

theorem ofFn_getD (w : Word) (N : ℕ) (hN : w.length = N) :
    List.ofFn (fun i : Fin N => w.getD i.val false) = w := by
  refine List.ext_getElem (by simp [hN]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem candidate_of_bits (N : ℕ) (w : Word) (hN : w.length = N)
    (A : Matrix (level N)) (x : Plant (level N))
    (hx : ∀ l : Fin (cols (level N)), x l = w.getD l.val false)
    (hA : ∀ (i : Fin (rows (level N))) (l : Fin (cols (level N))) (b : Fin (ebits (level N))),
      w.getD (cols (level N) + (b.val + ebits (level N) *
        (l.val + cols (level N) * i.val))) false
        = (residueBits (level N)).symm (A i l) b) :
    candidate w = output N A (syndrome A x) := by
  subst hN
  show output w.length ((layout w.length w.get).1.2)
    (syndrome ((layout w.length w.get).1.2) ((layout w.length w.get).1.1)) = _
  have h1 : (layout w.length w.get).1.1 = x :=
    funext fun l => by rw [plant_bit, hx]
  have h2 : (layout w.length w.get).1.2 = A := by
    funext i l
    rw [matrix_entry, show (fun b : Fin (ebits (level w.length)) => w.getD (cols (level w.length)
        + (b.val + ebits (level w.length) * (l.val + cols (level w.length) * i.val))) false)
      = (residueBits (level w.length)).symm (A i l) from funext fun b => hA i l b,
      Equiv.apply_symm_apply]
  rw [h1, h2]

/-! ## The formatter -/

/-- Strip a unary length tag. -/
def unframe (v : Word) : Word := v.drop (runLen v + 1)

theorem fp_unframe : FP unframe := fp_skip_header

theorem unframe_tag (N : ℕ) (p : Word) : unframe (tag N p) = p := by
  show (tag N p).drop (AtlasStackIter.runLen (tag N p) + 1) = p
  rw [tag, AtlasStackIter.runLen_marked N p]
  exact AtlasStackIter.drop_marked N p

/-- The loop input: one pass per row, over the challenge payload. -/
noncomputable def initD (c : Word) : Word :=
  unary (rows (level (f0 c).length)) ++ false ::
    tuple [unary (cols (level (f0 c).length) * ebits (level (f0 c).length)),
      unary (ebits (level (f0 c).length)), [], unframe (f1 c)]

/-- The loop itself: one pass per mark in the prefix. -/
noncomputable def iterD (u : Word) : Word :=
  stepD^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))

/-- The matrix region of the preimage: the payload with each row's syndrome block deleted. -/
noncomputable def matrixPart (c : Word) : Word := f2 (iterD (initD c))

/-- The formatter, as a function of `tuple [challenge, reply]`. -/
noncomputable def formatter (u : Word) : Word :=
  clip (f1 u) (cols (level (f0 (f0 u)).length))
    ++ (matrixPart (f0 u)
      ++ clip [] ((f0 (f0 u)).length - budget (level (f0 (f0 u)).length)))

/-! ## The formatter is polynomial time -/

theorem fp_dim (F : Word → Word) (hF : FP F) (d : ℕ → ℕ)
    (hd : FP (fun w : Word => unary (d (level w.length)))) :
    FP (fun u => unary (d (level (F u).length))) := fp_comp F _ hF hd

theorem fp_initD : FP initD := by
  have hN : FP (fun c : Word => f0 c) := fp_f0
  have hcols : FP (fun c : Word => unary (cols (level (f0 c).length))) :=
    fp_dim f0 fp_f0 cols fp_cols
  have hebits : FP (fun c : Word => unary (ebits (level (f0 c).length))) :=
    fp_dim f0 fp_f0 ebits fp_ebits
  have hrows : FP (fun c : Word => unary (rows (level (f0 c).length))) :=
    fp_dim f0 fp_f0 rows fp_rows
  have hK : FP (fun c : Word => unary (cols (level (f0 c).length)
      * ebits (level (f0 c).length))) := by
    have h := fp_unary_mul _ _ hcols hebits
    refine Eq.mp (congrArg FP (funext fun c => ?_)) h
    congr 1
    simp [unary]
  have hst : FP (fun c : Word => tuple [unary (cols (level (f0 c).length)
      * ebits (level (f0 c).length)), unary (ebits (level (f0 c).length)), [],
      unframe (f1 c)]) :=
    fp_state4 _ _ _ _ hK hebits (fp_const []) (fp_comp f1 _ fp_f1 fp_unframe)
  have h2 : FP (fun c : Word => [false] ++ tuple [unary (cols (level (f0 c).length)
      * ebits (level (f0 c).length)), unary (ebits (level (f0 c).length)), [],
      unframe (f1 c)]) := fp_concat _ _ (fp_const [false]) hst
  have h := fp_concat _ _ hrows h2
  refine Eq.mp (congrArg FP (funext fun c => ?_)) h
  rfl

theorem fp_iterD : FP iterD :=
  AtlasIterate.fp_iterate_of_fp stepD fp_stepD 14 1 (fun u i _ => by
    have h := stepD_iter_len (u.drop ((u.takeWhile id).length + 1)) i
    have h2 : (u.drop ((u.takeWhile id).length + 1)).length ≤ u.length := by
      simp only [List.length_drop]; omega
    have h3 : 10*u.length + 4 ≤ polyBound 14 1 u.length := by
      simp only [polyBound, pow_one]; omega
    omega)

theorem fp_iter_f2 : FP (fun w : Word => f2 (iterD w)) := fp_comp iterD f2 fp_iterD fp_f2

set_option maxHeartbeats 1000000 in
theorem fp_matrixPart : FP matrixPart := by
  show FP (fun c : Word => f2 (iterD (initD c)))
  exact fp_comp initD (fun w : Word => f2 (iterD w)) fp_initD fp_iter_f2

set_option maxHeartbeats 1000000 in
theorem fp_formatter : FP formatter := by
  have hNw : FP (fun u : Word => f0 (f0 u)) := fp_comp f0 f0 fp_f0 fp_f0
  have hcols : FP (fun u : Word => unary (cols (level (f0 (f0 u)).length))) :=
    fp_dim _ hNw cols fp_cols
  have hbud : FP (fun u : Word => unary (budget (level (f0 (f0 u)).length))) :=
    fp_dim _ hNw budget fp_budget
  have hpad : FP (fun u : Word => clip [] ((f0 (f0 u)).length
      - budget (level (f0 (f0 u)).length))) := by
    have h := fp_clip_len (fun _ => []) (fun u => unary ((f0 (f0 u)).length
      - (unary (budget (level (f0 (f0 u)).length))).length)) (fp_const [])
      (fp_unary_sub _ _ hNw hbud)
    refine Eq.mp (congrArg FP (funext fun u => ?_)) h
    simp only [unary, List.length_replicate]
  have hclip : FP (fun u : Word => clip (f1 u) (cols (level (f0 (f0 u)).length))) := by
    have h := fp_clip_len f1 (fun u => unary (cols (level (f0 (f0 u)).length))) fp_f1 hcols
    refine Eq.mp (congrArg FP (funext fun u => ?_)) h
    simp only [unary, List.length_replicate]
  have hmat : FP (fun u : Word => matrixPart (f0 u)) := fp_comp f0 _ fp_f0 fp_matrixPart
  have htail : FP (fun u : Word => matrixPart (f0 u)
      ++ clip [] ((f0 (f0 u)).length - budget (level (f0 (f0 u)).length))) :=
    fp_concat _ _ hmat hpad
  have hall : FP (fun u : Word => clip (f1 u) (cols (level (f0 (f0 u)).length))
      ++ (matrixPart (f0 u)
        ++ clip [] ((f0 (f0 u)).length - budget (level (f0 (f0 u)).length)))) :=
    fp_concat _ _ hclip htail
  exact hall

/-! ## Correctness -/

theorem getD_replicate_false (k r : ℕ) : (List.replicate k false).getD r false = false := by
  rcases lt_or_ge r k with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
    rfl

theorem clip_getD (z : Word) (m i : ℕ) (hi : i < m) :
    (clip z m).getD i false = z.getD i false := by
  rcases lt_or_ge i z.length with h | h
  · rw [clip, getD_append_left _ _ _ (by simp only [List.length_take]; omega),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
  · have h1 : z.getD i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    have hz : (z.take m).length = z.length := by
      simp only [List.length_take]; omega
    rw [h1, clip, show i = (z.take m).length + (i - z.length) by omega, getD_append_right,
      getD_replicate_false]

set_option maxHeartbeats 1000000 in
/-- The formatter turns a correct answer into a preimage of the challenge. -/
theorem formatter_correct (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word)
    (h : syndrome A (guess N z) = t) :
    candidate (formatter (tuple [tuple [unary N, output N A t, []], z])) = output N A t := by
  have hle : budget (level N) ≤ N := AtlasFPLevel.budget_level N
  set P : Word := List.ofFn ((publicBits (level N)).symm fun i => (A i, t i)) with hP
  have hPlen : P.length = rows (level N) * (cols (level N) * ebits (level N) + ebits (level N)) := by
    rw [hP]; exact List.length_ofFn
  -- fields
  have hu0 : f0 (tuple [tuple [unary N, output N A t, []], z])
      = tuple [unary N, output N A t, []] := hdF_tuple _ _
  have hu1 : f1 (tuple [tuple [unary N, output N A t, []], z]) = z := by
    rw [f1, tlF_tuple, hdF_tuple]
  have hc0 : f0 (tuple [unary N, output N A t, []]) = unary N := hdF_tuple _ _
  have hc1 : f1 (tuple [unary N, output N A t, []]) = output N A t := by
    rw [f1, tlF_tuple, hdF_tuple]
  have hcN : (f0 (tuple [unary N, output N A t, []])).length = N := by
    rw [hc0]; simp [unary]
  -- the loop reads the payload
  have hunf : unframe (f1 (tuple [unary N, output N A t, []])) = P := by
    rw [hc1, hP]
    exact unframe_tag N _
  have hinit : initD (tuple [unary N, output N A t, []])
      = unary (rows (level N)) ++ false :: tuple [unary (cols (level N) * ebits (level N)), unary (ebits (level N)), [], P] := by
    rw [initD, hcN, hunf]
  have hmat : matrixPart (tuple [unary N, output N A t, []])
      = chunks (cols (level N) * ebits (level N)) (ebits (level N)) (rows (level N)) P := by
    set st : Word := tuple [unary (cols (level N) * ebits (level N)), unary (ebits (level N)), [], P] with hst
    have hrun : ((unary (rows (level N)) ++ false :: st).takeWhile id).length = rows (level N) :=
      AtlasStackIter.runLen_marked (rows (level N)) st
    have hdr : (unary (rows (level N)) ++ false :: st).drop (rows (level N) + 1) = st :=
      AtlasStackIter.drop_marked (rows (level N)) st
    rw [matrixPart, hinit, iterD, hrun, hdr, hst, stepD_iter, f2_state, List.nil_append]
  -- the formatter's output
  have hform : formatter (tuple [tuple [unary N, output N A t, []], z])
      = clip z (cols (level N)) ++ (chunks (cols (level N) * ebits (level N)) (ebits (level N)) (rows (level N)) P
        ++ clip [] (N - budget (level N))) := by
    rw [formatter, hu0, hu1, hcN, hmat]
  have hchunklen : (chunks (cols (level N) * ebits (level N)) (ebits (level N)) (rows (level N)) P).length
      = rows (level N) * (cols (level N) * ebits (level N)) := chunks_len _ _ _ _ (by rw [hPlen])
  have hbudget : budget (level N) = cols (level N) + rows (level N) * (cols (level N) * ebits (level N)) := by
    simp only [budget]; ring
  have hwlen : (clip z (cols (level N)) ++ (chunks (cols (level N) * ebits (level N)) (ebits (level N)) (rows (level N)) P
      ++ clip [] (N - budget (level N)))).length = N := by
    simp only [List.length_append, clip_len, hchunklen]
    omega
  rw [hform]
  rw [show output N A t = output N A (syndrome A (guess N z)) by rw [h]]
  refine candidate_of_bits N _ hwlen A (guess N z) (fun l => ?_) (fun i l b => ?_)
  · rw [getD_append_left _ _ _ (by rw [clip_len]; exact l.isLt), clip_getD _ _ _ l.isLt]
    rfl
  · have hb : b.val < ebits (level N) := b.isLt
    have hin : l.val*ebits (level N) + b.val < cols (level N) * ebits (level N) := by
      calc l.val*ebits (level N) + b.val < l.val*ebits (level N) + ebits (level N) := by omega
        _ = (l.val+1)*ebits (level N) := by ring
        _ ≤ cols (level N) * ebits (level N) := Nat.mul_le_mul_right _ l.isLt
    have hidx : cols (level N) + (b.val + ebits (level N) * (l.val + cols (level N) * i.val))
        = (clip z (cols (level N))).length
          + (i.val*(cols (level N) * ebits (level N)) + (l.val*ebits (level N) + b.val)) := by
      rw [clip_len]; ring
    have hlt : i.val*(cols (level N) * ebits (level N)) + (l.val*ebits (level N) + b.val)
        < (chunks (cols (level N) * ebits (level N)) (ebits (level N)) (rows (level N)) P).length := by
      rw [hchunklen]
      calc i.val*(cols (level N) * ebits (level N)) + (l.val*ebits (level N) + b.val)
          < i.val*(cols (level N) * ebits (level N)) + cols (level N) * ebits (level N) := by omega
        _ = (i.val+1)*(cols (level N) * ebits (level N)) := by ring
        _ ≤ rows (level N) * (cols (level N) * ebits (level N)) := Nat.mul_le_mul_right _ i.isLt
    rw [hidx, getD_append_right, getD_append_left _ _ _ hlt,
      chunks_get _ _ _ _ (by rw [hPlen]) i.val i.isLt _ hin, hP, payload_bit]

end TCS7167Rebuild

/-! ===== Solutions.ISIS_schedule ===== -/

namespace TCS7167ISISFormatter
open Atlas500.B TCS7167BinaryISIS

/-- Unary registers maintained while scanning the input. -/
structure Counters where
  wait : ℕ
  u : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  f : ℕ
  cols : ℕ
  e : ℕ
  deriving DecidableEq, Repr

def origin : Counters := ⟨143, 1, 0, 1, 0, 0, 0, 0⟩

def tick (s : Counters) : Counters :=
  if s.wait = 0 then
    ⟨16*s.b + 48*s.u + 384*s.f + 1792*s.d + 1920*s.c - 1, 2*s.u, 2*s.b + 2*s.u, 4*s.c,
      4*s.d + 4*s.c, 4*s.f + 8*s.d + 4*s.c, 2*s.cols + 16*s.u, s.e + 4⟩
  else { s with wait := s.wait - 1 }

def scanLength : ℕ → Counters
  | 0 => origin
  | N+1 => tick (scanLength N)

def invariant (N j : ℕ) : Counters :=
  ⟨budget (j+1) - (N+1), 2^j, j*2^j, (2^j)^2, j*(2^j)^2, j^2*(2^j)^2, 8*j*2^j, 4*j⟩

theorem budget_eq (j : ℕ) : budget j = 8*j*2^j + 32*j^2*(2^j)^2 := by
  simp only [budget, cols, rows, ebits]; ring

theorem gap_identity (j : ℕ) :
    budget (j+1+1) = budget (j+1) + (16*(j*2^j) + 48*2^j + 384*(j^2*(2^j)^2) +
      1792*(j*(2^j)^2) + 1920*(2^j)^2) := by
  simp only [budget_eq, pow_succ]; push_cast; ring

theorem budget_succ_pos (j : ℕ) : budget j < budget (j+1) := by
  rw [budget_eq, budget_eq]
  have : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
  have : 8*j*2^j < 8*(j+1)*2^(j+1) := by rw [pow_succ]; nlinarith
  have : 32*j^2*(2^j)^2 ≤ 32*(j+1)^2*(2^(j+1))^2 := by gcongr <;> omega
  omega

theorem budget_mono : StrictMono budget := strictMono_nat_of_lt_succ budget_succ_pos

theorem schedule_invariant (N : ℕ) :
    ∃ j, budget j ≤ N ∧ N < budget (j+1) ∧ scanLength N = invariant N j := by
  induction N with
  | zero => exact ⟨0, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨j,hl,hh,he⟩ := ih
    rw [scanLength, he]
    by_cases h : N+1 = budget (j+1)
    · refine ⟨j+1, by omega, by rw [h]; exact budget_mono (Nat.lt_succ_self _), ?_⟩
      have hg := gap_identity j
      have hwait : budget (j+1+1) - (N+1+1) = 16*(j*2^j) + 48*2^j + 384*(j^2*(2^j)^2) +
          1792*(j*(2^j)^2) + 1920*(2^j)^2 - 1 := by omega
      have h0 : budget (j+1) - (N+1) = 0 := by omega
      simp only [tick, invariant, h0, if_pos, hwait]
      congr 1 <;> simp only [pow_succ] <;> push_cast <;> ring
    · refine ⟨j, by omega, by omega, ?_⟩
      have hn : budget (j+1) - (N+1) ≠ 0 := by omega
      simp only [tick, invariant, hn, if_false]
      congr 1
      try omega

theorem level_fits (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun j => budget j ≤ N) (Nat.zero_le _) (by simp [budget, cols])

theorem schedule_at (N : ℕ) : scanLength N = invariant N (level N) := by
  obtain ⟨j,hlo,hhi,hk⟩ := schedule_invariant N
  have hjN : j ≤ N := by
    have : j ≤ budget j := by
      rw [budget_eq]
      have : j < 2^j := Nat.lt_two_pow_self
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · nlinarith
    omega
  have hkl : j ≤ level N := Nat.le_findGreatest (P := fun i => budget i ≤ N) hjN hlo
  have eq : j = level N := by
    by_contra h
    have := budget_mono.monotone (show j+1 ≤ level N by omega)
    have := level_fits N
    omega
  simpa only [← eq] using hk

theorem dimensions (N : ℕ) : (scanLength N).u = rows (level N) ∧
    (scanLength N).cols = cols (level N) ∧ (scanLength N).e = ebits (level N) := by
  rw [schedule_at]; exact ⟨rfl, rfl, rfl⟩

def storage (s : Counters) := s.wait + s.u + s.b + s.c + s.d + s.f + s.cols + s.e

theorem storage_bound (N : ℕ) : storage (scanLength N) ≤ 4000*(N+1) := by
  obtain ⟨j,hlo,hhi,hk⟩ := schedule_invariant N
  rw [hk]
  unfold storage invariant
  simp only
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have : budget (0+1) = 144 := by decide
    simp only [this, pow_zero, zero_mul, mul_zero, one_pow, mul_one]
    omega
  · have hu : 1 ≤ 2^j := Nat.one_le_two_pow
    have hjb : j ≤ 2^j := (Nat.lt_two_pow_self).le
    have hb := budget_eq j
    have hb1 : budget (j+1) ≤ 16 * budget j := by
      rw [budget_eq, budget_eq, pow_succ]
      have : j + 1 ≤ 2*j := by omega
      have e1 : 8*(j+1)*(2^j*2) ≤ 32*(j*2^j) := by nlinarith
      have e2 : 32*(j+1)^2*(2^j*2)^2 ≤ 512*(j^2*(2^j)^2) := by
        have : (j+1)^2 ≤ (2*j)^2 := Nat.pow_le_pow_left this 2
        nlinarith
      nlinarith
    have hj2 : j ≤ j^2 := by nlinarith
    generalize hv : 2^j = v at hu hjb hb
    have hv2 : v ≤ v^2 := by nlinarith
    have f3 : v^2 ≤ j^2*v^2 := by nlinarith
    have f4 : j*v^2 ≤ j^2*v^2 := Nat.mul_le_mul_right _ hj2
    have f2 : j*v ≤ j*v^2 := Nat.mul_le_mul_left _ hv2
    have f1 : v ≤ j*v := by nlinarith
    have f5 : 8*j*v ≤ 8*(j^2*v^2) := by nlinarith
    have f6 : 4*j ≤ 4*(j^2*v^2) := by nlinarith
    have f7 : 32*(j^2*v^2) ≤ budget j := by rw [hb]; ring_nf; omega
    subst hv
    omega

end TCS7167ISISFormatter

/-! ===== Solutions.ISIS_formatter_program ===== -/

namespace TCS7167ISISFormatter
open Atlas500.B AtlasBitStacks

inductive Slot where
  | pw | jpw | sq | jsq | jjsq | cols | bits
  deriving DecidableEq, Repr

instance : Fintype Slot where
  elems := {.pw, .jpw, .sq, .jsq, .jjsq, .cols, .bits}
  complete f := by cases f <;> decide

inductive Reg where
  | raw | saved | bw | xs | xs2 | wait
  | counter (side : Bool) (field : Slot)
  deriving Fintype, DecidableEq, Repr

inductive Control where
  | init (index : Fin 144)
  | scan (s : Bool)
  | drain (s : Bool) (field : Slot) (phase : Fin 1920)
  | bonus (s : Bool) (index : Fin 5)
  | restore (s : Bool)
  | takeX (sR sM sE : Bool)
  | restoreX (sR sM sE : Bool)
  | row (sR sM sE : Bool)
  | header (sR sM sE : Bool)
  | col (sR sM sE : Bool)
  | sel (sR sM sE : Bool)
  | bit (sR sM sE : Bool)
  | lit (sR sM sE : Bool)
  | back (sR sM sE : Bool)
  deriving Fintype, DecidableEq, Repr

def initialCount : Reg → ℕ
  | .wait => 143
  | .counter false .pw => 1
  | .counter false .sq => 1
  | _ => 0

def successor : Slot → Option Slot
  | .pw => some .jpw
  | .jpw => some .sq
  | .sq => some .jsq
  | .jsq => some .jjsq
  | .jjsq => some .cols
  | .cols => some .bits
  | .bits => none

/-- Units of the destination field produced by one unit of the source field. -/
def mult : Slot → Slot → ℕ
  | .pw, .pw => 2 | .pw, .jpw => 2 | .pw, .cols => 16
  | .jpw, .jpw => 2
  | .sq, .sq => 4 | .sq, .jsq => 4 | .sq, .jjsq => 4
  | .jsq, .jsq => 4 | .jsq, .jjsq => 8
  | .jjsq, .jjsq => 4
  | .cols, .cols => 2
  | .bits, .bits => 1
  | _, _ => 0

/-- Units of the next countdown produced by one unit of the source field. -/
def waitMult : Slot → ℕ
  | .pw => 48 | .jpw => 16 | .sq => 1920 | .jsq => 1792 | .jjsq => 384 | _ => 0

/-- Pushes made in phase `p` of draining one unit of `src` from bank `s`. -/
def drainPush (s : Bool) (src : Slot) (p : ℕ) : Reg → Edit
  | .wait => if p < waitMult src then .push true else .keep
  | .counter bank dst =>
    if bank = s then (if p = 0 ∧ dst = src then .pop else .keep)
    else if p < mult src dst then .push true else .keep
  | _ => .keep

def moveBit (src dst : Reg) (b : Bool) (i : Reg) : Edit :=
  if i = src then .pop else if i = dst then .push b else .keep

def moveUnit (s : Bool) (fld : Slot) : Reg → Edit :=
  moveBit (.counter s fld) (.counter (!s) fld) true

abbrev Step := Control × (Reg → Edit) × Option Bool

def table (pc : Control) (top : Reg → Option Bool) : Option Step :=
  let stay := fun _ : Reg => Edit.keep
  let has := fun (s : Bool) (fld : Slot) => (top (.counter s fld)).isSome
  match pc with
  | .init j =>
    if j.val = 143 then some (.scan false, stay, none)
    else some (.init (j+1), fun i => if j.val < initialCount i then .push true else .keep, none)
  | .scan s =>
    match top .raw with
    | none => some (.restore s, stay, none)
    | some b =>
      some (if (top .wait).isNone then .drain s .pw 0 else .scan s,
        fun i => if i = .wait then .pop else moveBit .raw .saved b i, none)
  | .drain s fld p =>
    if p.val = 0 ∧ ¬ has s fld then
      some (match successor fld with | some g => .drain s g 0 | none => .bonus s 0, stay, none)
    else some (.drain s fld (if p.val = 1919 then 0 else p+1), drainPush s fld p.val, none)
  | .bonus s j =>
    if j.val = 4 then some (.scan (!s), fun i => if i = .wait then .pop else .keep, none)
    else some (.bonus s (j+1), fun i => if i = .counter (!s) .bits then .push true else .keep, none)
  | .restore s =>
    match top .saved with
    | some b => some (.restore s, moveBit .saved .raw b, none)
    | none => some (.takeX s s s, stay, none)
  | .takeX sR sM sE =>
    if has sM .cols then
      some (.takeX sR sM sE, fun i => if i = .raw then .pop else if i = .bw then
        .push ((top .raw).getD false) else moveUnit sM .cols i, none)
    else some (.restoreX sR (!sM) sE, stay, none)
  | .restoreX sR sM sE =>
    match top .bw with
    | some b => some (.restoreX sR sM sE, moveBit .bw .xs b, none)
    | none => some (.row sR sM sE, stay, none)
  | .row sR sM sE =>
    if has sR .pw then some (.header sR sM sE, moveUnit sR .pw, none) else none
  | .header sR sM sE =>
    if has sE .bits then some (.header sR sM sE, moveUnit sE .bits, some true)
    else some (.col sR sM (!sE), stay, some false)
  | .col sR sM sE =>
    if has sM .cols then some (.sel sR sM sE, moveUnit sM .cols, some true)
    else some (.back sR (!sM) sE, stay, some false)
  | .sel sR sM sE =>
    match top .xs with
    | some b => some (.bit sR sM sE, moveBit .xs .xs2 b, some b)
    | none => none
  | .bit sR sM sE =>
    if has sE .bits then some (.lit sR sM sE, moveUnit sE .bits, some true)
    else some (.col sR sM (!sE), stay, some false)
  | .lit sR sM sE =>
    some (.bit sR sM sE, fun i => if i = .raw then .pop else .keep, some ((top .raw).getD false))
  | .back sR sM sE =>
    match top .xs2 with
    | some b => some (.back sR sM sE, moveBit .xs2 .xs b, none)
    | none => some (.row sR sM sE, stay, none)

def namedRun : ℕ → Control → (Reg → Word) → Word → Option Word
  | 0, _, _, _ => none
  | fuel+1, pc, bank, rev =>
    match table pc (fun r => (bank r)[0]?) with
    | none => some rev.reverse
    | some (pc',edits,out) =>
      namedRun fuel pc' (fun r => (edits r).apply (bank r)) (out.toList ++ rev)

noncomputable def numbering {α : Type} [Fintype α] (start : α) :
    α ≃ Fin (Fintype.card α-1+1) := by
  classical
  haveI : Nonempty α := ⟨start⟩
  let e : α ≃ Fin (Fintype.card α-1+1) := (Fintype.equivFin α).trans
    (finCongr (by have := Fintype.card_pos (α := α); omega))
  exact e.trans (Equiv.swap (e start) 0)

noncomputable def program :
    Program (Fin (Fintype.card Control-1+1)) (Fintype.card Reg-1) where
  start := numbering (Control.init 0) (.init 0)
  table q read :=
    let regs := numbering Reg.raw
    (table ((numbering (Control.init 0)).symm q) (fun r => read (regs r))).map
      (fun (q',e,out) => (numbering (Control.init 0) q', fun i => e (regs.symm i), out))

theorem numbered_run (t : ℕ) (pc : Control) (bank : Reg → Word) (rev : Word) :
    run program t (numbering (Control.init 0) pc) (fun i => bank ((numbering Reg.raw).symm i)) rev =
      namedRun t pc bank rev := by
  induction t generalizing pc bank rev with
  | zero => rfl
  | succ t ih =>
    simp only [run, namedRun, program, Equiv.symm_apply_apply]
    cases he : table pc (fun r => (bank r)[0]?) with
    | none => rfl
    | some inst =>
      obtain ⟨next,e,o⟩ := inst
      exact ih next (fun r => (e r).apply (bank r)) _

theorem formatter_of_clock (B k : ℕ) (g : Word → Word)
    (h : ∀ w, namedRun (polyBound B k w.length) (.init 0)
      (fun r => if r = .raw then w else []) [] = some (g w)) :
    StackFP g := by
  refine ⟨_,_,B,k,program,fun w => ?_⟩
  have h0 : numbering Reg.raw .raw = 0 := by simp [numbering]
  have hb : input (Fintype.card Reg-1) w = fun i =>
      if (numbering Reg.raw).symm i = Reg.raw then w else [] := by
    funext i
    have hiff : (numbering Reg.raw).symm i = Reg.raw ↔ i = 0 := by
      rw [Equiv.symm_apply_eq,h0]
    simp [input,hiff]
  rw [hb]
  exact (numbered_run _ (.init 0) (fun r => if r = .raw then w else []) []).trans (h w)

end TCS7167ISISFormatter

/-! ===== Solutions.ISIS_formatter_run ===== -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace TCS7167ISISFormatter
open Atlas500.B AtlasBitStacks TCS7167BinaryISIS

abbrev Cfg := Control × (Reg → Word) × Word

def Leads (c c' : Cfg) (t : ℕ) : Prop :=
  ∀ fuel, namedRun (t+fuel) c.1 c.2.1 c.2.2 = namedRun fuel c'.1 c'.2.1 c'.2.2

theorem Leads.refl (c : Cfg) : Leads c c 0 := fun _ => by simp

theorem Leads.trans {a b c : Cfg} {t t' : ℕ} (h : Leads a b t) (h' : Leads b c t') :
    Leads a c (t+t') := fun f => by rw [Nat.add_assoc, h, h']

theorem Leads.congr_right {a b b' : Cfg} {t : ℕ} (h : Leads a b t) (e : b = b') : Leads a b' t :=
  e ▸ h

theorem Leads.step {pc pc' : Control} {B B' : Reg → Word} {rev rev' : Word}
    {e : Reg → Edit} {o : Option Bool}
    (h : table pc (fun r => (B r)[0]?) = some (pc',e,o))
    (hB : (fun r => (e r).apply (B r)) = B') (hr : o.toList ++ rev = rev') :
    Leads (pc,B,rev) (pc',B',rev') 1 := by
  intro f
  rw [Nat.add_comm]
  simp only [namedRun, h, hB, hr]

theorem run_halt {pc : Control} {B : Reg → Word} {rev : Word}
    (h : table pc (fun r => (B r)[0]?) = none) (f : ℕ) :
    namedRun (f+1) pc B rev = some rev.reverse := by
  simp only [namedRun, h]

theorem run_mono {f : ℕ} {pc : Control} {B : Reg → Word} {rev o : Word}
    (h : namedRun f pc B rev = some o) (g : ℕ) : namedRun (f+g) pc B rev = some o := by
  induction f generalizing pc B rev with
  | zero => simp [namedRun] at h
  | succ f ih =>
    rw [Nat.add_right_comm]
    simp only [namedRun] at h ⊢
    cases he : table pc (fun r => (B r)[0]?) with
    | none => rw [he] at h; exact h
    | some x => obtain ⟨a,b,c⟩ := x; rw [he] at h; exact ih h

def mk (raw saved bw xs xs2 : Word) (wt : ℕ) (cnt : Bool → Slot → ℕ) : Reg → Word
  | .raw => raw
  | .saved => saved
  | .bw => bw
  | .xs => xs
  | .xs2 => xs2
  | .wait => List.replicate wt true
  | .counter b f => List.replicate (cnt b f) true

theorem mk_congr {R S Bw X X2 : Word} {W W' : ℕ} {c c' : Bool → Slot → ℕ}
    (hW : W = W') (hc : ∀ b g, c b g = c' b g) : mk R S Bw X X2 W c = mk R S Bw X X2 W' c' := by
  subst hW; have : c = c' := funext fun b => funext fun g => hc b g
  subst this; rfl

theorem rep_cons {X Y : ℕ} (h : Y = X + 1) :
    true :: List.replicate X true = List.replicate Y true := by subst h; rfl

/-! ### Scan phase -/

def get : Slot → Counters → ℕ
  | .pw, c => c.u
  | .jpw, c => c.b
  | .sq, c => c.c
  | .jsq, c => c.d
  | .jjsq, c => c.f
  | .cols, c => c.cols
  | .bits, c => c.e

def cntOf (s : Bool) (c : Counters) : Bool → Slot → ℕ := fun b f => if b = s then get f c else 0

def side : ℕ → Bool
  | 0 => false
  | i+1 => if (scanLength i).wait = 0 then !side i else side i

def scanCfg (w : Word) (i : ℕ) : Cfg :=
  (.scan (side i), mk (w.drop i) (w.take i).reverse [] [] [] (scanLength i).wait
    (cntOf (side i) (scanLength i)), [])

def initBank (w : Word) (j : ℕ) : Reg → Word :=
  fun r => if r = .raw then w else List.replicate (min j (initialCount r)) true

theorem init_loop (w : Word) : ∀ j (hj : j ≤ 143),
    Leads (.init 0, initBank w 0, []) (.init ⟨j, by omega⟩, initBank w j, []) j := by
  intro j
  induction j with
  | zero => intro _; exact Leads.refl _
  | succ j ih =>
    intro hj
    refine (ih (by omega)).trans (Leads.step (pc' := .init ⟨j+1, by omega⟩) (o := none)
      (e := fun i => if j < initialCount i then .push true else .keep) ?_ ?_ rfl)
    · have h1 : ((⟨j, by omega⟩ : Fin 144) + 1) = ⟨j+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : j ≠ 143 := by omega
      simp [table, h1, h2]
    · funext r
      by_cases hr : r = .raw
      · subst hr; simp [initBank, initialCount, Edit.apply]
      · simp only [initBank, hr, if_false]
        split_ifs with hc
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) + 1 by omega,
            List.replicate_succ]; rfl
        · rw [show min (j+1) (initialCount r) = min j (initialCount r) by omega]; rfl

theorem init_phase (w : Word) : Leads (.init 0, fun r => if r = .raw then w else [], [])
    (scanCfg w 0) 144 := by
  have h0 : (fun r : Reg => if r = .raw then w else []) = initBank w 0 := by
    funext r; simp [initBank]
  rw [h0]
  show Leads _ (Control.scan false, _, []) (143+1)
  refine (init_loop w 143 le_rfl).trans (Leads.step (pc' := .scan false) (o := none)
    (e := fun _ => .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b f => cases b <;> cases f <;> simp [initBank, initialCount, Edit.apply, mk, cntOf, get, side, scanLength, origin]
    | _ => simp [initBank, initialCount, Edit.apply, mk, cntOf, get, side, scanLength, origin]

def nextPc (s : Bool) (f : Slot) : Control :=
  match successor f with
  | some g => .drain s g 0
  | none => .bonus s 0

theorem mult_le (f g : Slot) : mult f g ≤ 1920 := by cases f <;> cases g <;> decide
theorem waitMult_le (f : Slot) : waitMult f ≤ 1920 := by cases f <;> decide

/-- State after `p` phases of draining one unit. -/
def unitCnt (s : Bool) (fld : Slot) (p : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
    else cnt b g + min p (mult fld g)

theorem unit_loop (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (hpos : 0 < cnt s fld) :
    ∀ p (hp1 : 1 ≤ p) (hp : p ≤ 1919),
      Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
        (.drain s fld ⟨p, by omega⟩, mk R S Bw X X2 (W + min p (waitMult fld))
          (unitCnt s fld p cnt), rev) p := by
  intro p hp1
  induction p with
  | zero => omega
  | succ p ih =>
    intro hp
    rcases Nat.eq_zero_or_pos p with h0 | hppos
    · subst h0
      refine Leads.step (o := none) (e := drainPush s fld 0) ?_ ?_ rfl
      · have : (top : Bool) → True := fun _ => trivial
        simp only [table]
        have hs : ((mk R S Bw X X2 W cnt (.counter s fld))[0]?).isSome := by
          simp [mk]; omega
        simp [hs]
      · funext r
        cases r with
        | counter b g =>
          simp only [mk, drainPush, unitCnt]
          by_cases hb : b = s
          · subst hb; by_cases hg : g = fld
            · subst hg; simp [Edit.apply]
            · simp [Edit.apply, hg]
          · by_cases hm : 0 < mult fld g
            · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
            · simp [Edit.apply, hb, hm]; omega
        | wait =>
          simp only [mk, drainPush]
          by_cases hm : 0 < waitMult fld
          · simp [hm, Edit.apply]; exact rep_cons (by omega)
          · simp [hm, Edit.apply]; omega
        | _ => simp [mk, drainPush, Edit.apply]
    · have h1 : ((⟨p, by omega⟩ : Fin 1920) + 1) = ⟨p+1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add]; omega)
      have h2 : p ≠ 1919 := by omega
      refine (ih hppos (by omega)).trans (Leads.step (o := none) (e := drainPush s fld p) ?_ ?_ rfl)
      · simp [table, h1, h2, show p ≠ 0 by omega]
      · funext r
        cases r with
        | counter b g =>
          simp only [mk, drainPush, unitCnt]
          by_cases hb : b = s
          · subst hb; simp [Edit.apply, show p ≠ 0 by omega]
          · by_cases hm : p < mult fld g
            · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
            · simp [Edit.apply, hb, hm]; omega
        | wait =>
          simp only [mk, drainPush]
          by_cases hm : p < waitMult fld
          · simp [hm, Edit.apply]; exact rep_cons (by omega)
          · simp [hm, Edit.apply]; omega
        | _ => simp [mk, drainPush, Edit.apply]

/-- One full unit: 1920 steps from phase 0 back to phase 0. -/
theorem unit_drain (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (hpos : 0 < cnt s fld) :
    Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
      (.drain s fld 0, mk R S Bw X X2 (W + waitMult fld)
        (fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
          else cnt b g + mult fld g), rev) 1920 := by
  refine (unit_loop s fld R S Bw X X2 rev W cnt hpos 1919 (by omega) le_rfl).trans
    (Leads.step (o := none) (e := drainPush s fld 1919) ?_ ?_ rfl)
  · simp [table]
  · funext r
    cases r with
    | counter b g =>
      simp only [mk, drainPush, unitCnt]
      by_cases hb : b = s
      · subst hb; simp [Edit.apply]
      · have := mult_le fld g
        by_cases hm : 1919 < mult fld g
        · simp [Edit.apply, hb, hm]; exact rep_cons (by omega)
        · simp [Edit.apply, hb, hm]; omega
    | wait =>
      simp only [mk, drainPush]
      have := waitMult_le fld
      by_cases hm : 1919 < waitMult fld
      · simp [hm, Edit.apply]; exact rep_cons (by omega)
      · simp [hm, Edit.apply]; omega
    | _ => simp [mk, drainPush, Edit.apply]

def drainRes (s : Bool) (fld : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b g => if b = s then (if g = fld then 0 else cnt b g) else cnt b g + mult fld g * a

theorem drain_field (s : Bool) (fld : Slot) (R S Bw X X2 rev : Word) : ∀ a W cnt, cnt s fld = a →
    Leads (.drain s fld 0, mk R S Bw X X2 W cnt, rev)
      (nextPc s fld, mk R S Bw X X2 (W + waitMult fld * a) (drainRes s fld a cnt), rev)
      (1920*a+1) := by
  intro a
  induction a with
  | zero =>
    intro W cnt ha
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · cases fld <;> simp [table, mk, ha, successor, nextPc]
    · show mk _ _ _ _ _ _ _ = _
      apply mk_congr (by simp)
      intro b g; simp only [drainRes]
      split_ifs <;> simp_all
  | succ a ih =>
    intro W cnt ha
    have h1 := ih (W + waitMult fld) (fun b g => if b = s then (if g = fld then cnt b g - 1 else cnt b g)
          else cnt b g + mult fld g) (by simp [ha])
    rw [show 1920*(a+1)+1 = 1920 + (1920*a+1) by ring]
    refine (unit_drain s fld R S Bw X X2 rev W cnt (by omega)).trans (h1.congr_right ?_)
    congr 2
    apply mk_congr (by ring)
    intro b g; simp only [drainRes]
    split_ifs <;> simp_all <;> ring

theorem bonus_loop (s : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ j (hj : j ≤ 4), Leads (.bonus s 0, mk R S Bw X X2 W cnt, rev)
      (.bonus s ⟨j, by omega⟩, mk R S Bw X X2 W
        (fun b g => cnt b g + if b = !s ∧ g = .bits then j else 0), rev) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : (fun b g => cnt b g + if b = !s ∧ g = Slot.bits then 0 else 0) = cnt := by
      funext b g; simp
    rw [this]; exact Leads.refl _
  | succ j ih =>
    intro hj
    have h1 : ((⟨j, by omega⟩ : Fin 5) + 1) = ⟨j+1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_add]; omega)
    have h2 : j ≠ 4 := by omega
    refine (ih (by omega)).trans (Leads.step (pc' := .bonus s ⟨j+1, by omega⟩) (o := none)
      (e := fun i => if i = .counter (!s) .bits then .push true else .keep) ?_ ?_ rfl)
    · simp [table, h1, h2]
    · funext r
      cases r with
      | counter b g =>
        simp only [mk]
        by_cases h : b = !s ∧ g = .bits
        · obtain ⟨rfl, rfl⟩ := h; simp [Edit.apply]; exact rep_cons (by omega)
        · have h' : Reg.counter b g ≠ Reg.counter (!s) .bits := by
            intro e; injection e with e1 e2; exact h ⟨e1, e2⟩
          simp [Edit.apply, h, h']
      | _ => simp [mk, Edit.apply]

theorem bonus_phase (s : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    Leads (.bonus s 0, mk R S Bw X X2 W cnt, rev)
      (.scan (!s), mk R S Bw X X2 (W - 1)
        (fun b g => cnt b g + if b = !s ∧ g = .bits then 4 else 0), rev) 5 := by
  refine (bonus_loop s R S Bw X X2 rev W cnt 4 le_rfl).trans
    (Leads.step (o := none) (e := fun i => if i = .wait then .pop else .keep) ?_ ?_ rfl)
  · simp [table]
  · funext r; cases r <;> simp [mk, Edit.apply]

theorem drop_cons (w : Word) (i : ℕ) (hi : i < w.length) : w.drop i = w[i] :: w.drop (i+1) :=
  List.drop_eq_getElem_cons hi

theorem take_succ_rev (w : Word) (i : ℕ) (hi : i < w.length) :
    (w.take (i+1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp

theorem scan_cross (w : Word) (i : ℕ) (hi : i < w.length) (hz : (scanLength i).wait = 0) :
    ∃ t ≤ 1920 * storage (scanLength i) + 13, Leads (scanCfg w i) (scanCfg w (i+1)) t := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz ⊢
  have hside : side (i+1) = !s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = tick c := by simp [scanLength, hcdef]
  have hsc : scanCfg w (i+1) = (.scan (!s), mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] []
      (tick c).wait (cntOf (!s) (tick c)), []) := by
    simp only [scanCfg, hside, htick]
  have hstep : Leads (scanCfg w i) (.drain s .pw 0,
      mk (w.drop (i+1)) (w.take (i+1)).reverse [] [] [] 0 (cntOf s c), []) 1 := by
    simp only [scanCfg, hcdef, hsdef]
    rw [drop_cons w i hi, take_succ_rev w i hi]
    refine Leads.step (o := none)
      (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
    · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
    · funext r
      cases r <;> simp [mk, moveBit, Edit.apply, hz]
  rw [hsc]
  clear hsc
  generalize w.drop (i+1) = R at hstep ⊢
  generalize (w.take (i+1)).reverse = S at hstep ⊢
  have h := (((((((hstep.trans (drain_field s .pw R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jpw R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .sq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jsq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .jjsq R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .cols R S [] [] [] [] _ _ _ rfl)).trans
    (drain_field s .bits R S [] [] [] [] _ _ _ rfl)).trans (bonus_phase s R S [] [] [] [] _ _)
  refine ⟨_, ?_, h.congr_right ?_⟩
  · cases s <;> simp [drainRes, cntOf, get, storage, hz] <;> omega
  · congr 2
    apply mk_congr
    · cases s <;> simp [waitMult, tick, hz, drainRes, cntOf, get] <;> omega
    · intro b g
      cases s <;> cases b <;> cases g <;>
        simp [drainRes, cntOf, get, tick, hz, mult] <;> omega

theorem scan_plain (w : Word) (i : ℕ) (hi : i < w.length) (a : ℕ)
    (hz : (scanLength i).wait = a+1) : Leads (scanCfg w i) (scanCfg w (i+1)) 1 := by
  obtain ⟨c, hcdef⟩ : ∃ c, scanLength i = c := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, side i = s := ⟨_, rfl⟩
  rw [hcdef] at hz
  have hside : side (i+1) = s := by simp [side, hcdef, hz, hsdef]
  have htick : scanLength (i+1) = { c with wait := a } := by
    simp [scanLength, hcdef, tick, hz]
  simp only [scanCfg, hcdef, hsdef, hside, htick]
  rw [drop_cons w i hi, take_succ_rev w i hi]
  refine Leads.step (o := none)
    (e := fun r => if r = .wait then .pop else moveBit .raw .saved w[i] r) ?_ ?_ rfl
  · simp only [table, mk, hz]; simp [List.getElem?_eq_getElem hi]
  · funext r
    cases r with
    | counter b g => cases g <;> simp [mk, moveBit, Edit.apply, cntOf, get]
    | _ => simp [mk, moveBit, Edit.apply, hz]

def scanCost (N : ℕ) := 1920 * (4000 * (N+1)) + 13

theorem scan_phase (w : Word) : ∀ i ≤ w.length,
    ∃ t ≤ i * scanCost w.length, Leads (scanCfg w 0) (scanCfg w i) t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨0, Nat.zero_le _, Leads.refl _⟩
  | succ i ih =>
    intro hi
    obtain ⟨t, ht, h⟩ := ih (by omega)
    have hsb := storage_bound i
    rcases hz : (scanLength i).wait with _ | a
    · obtain ⟨t', ht', h'⟩ := scan_cross w i (by omega) hz
      refine ⟨t+t', ?_, h.trans h'⟩
      have : 1920 * storage (scanLength i) + 13 ≤ scanCost w.length := by
        unfold scanCost; have : storage (scanLength i) ≤ 4000*(w.length+1) := by omega
        omega
      rw [Nat.add_mul]; omega
    · refine ⟨t+1, ?_, h.trans (scan_plain w i (by omega) a hz)⟩
      have : 1 ≤ scanCost w.length := by unfold scanCost; omega
      rw [Nat.add_mul]; omega

/-! ### Output phase -/

def mv (s : Bool) (g : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) : Bool → Slot → ℕ :=
  fun b h => if h = g then (if b = s then cnt b h - a else cnt b h + a) else cnt b h

theorem mv_step (s : Bool) (g : Slot) (a : ℕ) (cnt : Bool → Slot → ℕ) (ha : cnt s g = a+1) :
    mv s g (a+1) cnt = mv s g a (mv s g 1 cnt) := by
  funext b h; simp only [mv]; split_ifs <;> simp_all <;> omega

theorem mv_zero (s : Bool) (g : Slot) (cnt : Bool → Slot → ℕ) : mv s g 0 cnt = cnt := by
  funext b h; simp only [mv]; split_ifs <;> simp

theorem moveUnit_bank (s : Bool) (g : Slot) (R S Bw X X2 : Word) (W : ℕ)
    (cnt : Bool → Slot → ℕ) (ha : 0 < cnt s g) :
    (fun r => (moveUnit s g r).apply (mk R S Bw X X2 W cnt r)) = mk R S Bw X X2 W (mv s g 1 cnt) := by
  funext r
  cases r with
  | counter b h =>
    simp only [mk, moveUnit, moveBit, mv]
    by_cases hb : b = s
    · subst hb
      by_cases hh : h = g
      · subst hh; simp [Edit.apply]
      · have : Reg.counter b h ≠ Reg.counter b g := by intro e; injection e with _ e2; exact hh e2
        simp [Edit.apply, hh, this]
    · by_cases hh : h = g
      · subst hh
        have hb' : b = !s := by cases b <;> cases s <;> simp_all
        subst hb'
        simp [Edit.apply]; exact rep_cons rfl
      · have h1 : Reg.counter b h ≠ Reg.counter s g := by intro e; injection e with e1 _; exact hb e1
        have h2 : Reg.counter b h ≠ Reg.counter (!s) g := by intro e; injection e with _ e2; exact hh e2
        simp [Edit.apply, hh, h1, h2]
  | _ => simp [mk, moveUnit, moveBit, Edit.apply]

theorem restore_loop (s : Bool) (Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ L R : Word, Leads (.restore s, mk R L Bw X X2 W cnt, rev)
      (.restore s, mk (L.reverse ++ R) [] Bw X X2 W cnt, rev) L.length := by
  intro L
  induction L with
  | nil => intro R; exact Leads.refl _
  | cons x L ih =>
    intro R
    rw [List.length_cons, Nat.add_comm]
    refine (Leads.step (pc' := .restore s) (o := none) (e := moveBit .saved .raw x)
      (B' := mk (x::R) L Bw X X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::R)

theorem restore_done (s : Bool) (R Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    Leads (.restore s, mk R [] Bw X X2 W cnt, rev) (.takeX s s s, mk R [] Bw X X2 W cnt, rev) 1 :=
  Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl

theorem takeX_loop (sR sM sE : Bool) (S X X2 rev : Word) (W : ℕ) : ∀ a L Bw cnt,
    cnt sM .cols = a → a ≤ L.length →
    Leads (.takeX sR sM sE, mk L S Bw X X2 W cnt, rev)
      (.restoreX sR (!sM) sE, mk (L.drop a) S ((L.take a).reverse ++ Bw) X X2 W
        (mv sM .cols a cnt), rev) (a+1) := by
  intro a
  induction a with
  | zero =>
    intro L Bw cnt ha _
    refine Leads.step (o := none) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]; simp
  | succ a ih =>
    intro L Bw cnt ha hL
    obtain ⟨x, L, rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L => exact ⟨x, L, rfl⟩
    rw [show a+1+1 = 1+(a+1) by omega, mv_step sM .cols a cnt ha]
    refine (Leads.step (pc' := .takeX sR sM sE) (o := none)
      (e := fun i => if i = .raw then .pop else if i = .bw then .push x else moveUnit sM .cols i)
      (B' := mk L S (x::Bw) X X2 W (mv sM .cols 1 cnt)) ?_ ?_ rfl).trans ?_
    · simp [table, mk, ha]
    · have hm := moveUnit_bank sM .cols (x::L) S Bw X X2 W cnt (by omega)
      funext r
      have hr := congrFun hm r
      cases r <;> simp_all [mk, Edit.apply, moveUnit, moveBit]
    · have := ih L (x::Bw) (mv sM .cols 1 cnt) (by simp [mv, ha]) (by simp at hL; omega)
      simpa using this

theorem restoreX_loop (sR sM sE : Bool) (R S X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ Bw X : Word, Leads (.restoreX sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.row sR sM sE, mk R S [] (Bw.reverse ++ X) X2 W cnt, rev) (Bw.length + 1) := by
  intro Bw
  induction Bw with
  | nil => intro X; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x Bw ih =>
    intro X
    rw [List.length_cons, show Bw.length + 1 + 1 = 1 + (Bw.length + 1) by omega]
    refine (Leads.step (pc' := .restoreX sR sM sE) (o := none) (e := moveBit .bw .xs x)
      (B' := mk R S Bw (x::X) X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::X)

theorem back_loop (sR sM sE : Bool) (R S Bw rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ) :
    ∀ X2 X : Word, Leads (.back sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.row sR sM sE, mk R S Bw (X2.reverse ++ X) [] W cnt, rev) (X2.length + 1) := by
  intro X2
  induction X2 with
  | nil => intro X; exact Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  | cons x X2 ih =>
    intro X
    rw [List.length_cons, show X2.length + 1 + 1 = 1 + (X2.length + 1) by omega]
    refine (Leads.step (pc' := .back sR sM sE) (o := none) (e := moveBit .xs2 .xs x)
      (B' := mk R S Bw (x::X) X2 W cnt) ?_ ?_ rfl).trans ?_
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, moveBit, Edit.apply]
    · simpa using ih (x::X)

theorem header_loop (sR sM sE : Bool) (R S Bw X X2 : Word) (W : ℕ) : ∀ a cnt rev,
    cnt sE .bits = a →
    Leads (.header sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.col sR sM (!sE), mk R S Bw X X2 W (mv sE .bits a cnt), false :: (List.replicate a true ++ rev))
      (a+1) := by
  intro a
  induction a with
  | zero =>
    intro cnt rev ha
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ rfl
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]
  | succ a ih =>
    intro cnt rev ha
    rw [show a+1+1 = 1+(a+1) by omega, mv_step sE .bits a cnt ha]
    refine (Leads.step (pc' := .header sR sM sE) (o := some true) (e := moveUnit sE .bits) ?_
      (moveUnit_bank sE .bits R S Bw X X2 W cnt (by omega)) rfl).trans ?_
    · simp [table, mk, ha]
    · have := ih (mv sE .bits 1 cnt) (true :: rev) (by simp [mv, ha])
      simpa [List.replicate_succ'] using this

open TCS7167RowMachine in
theorem bit_loop (sR sM sE : Bool) (S Bw X X2 : Word) (W : ℕ) : ∀ a R cnt rev,
    cnt sE .bits = a → a ≤ R.length →
    Leads (.bit sR sM sE, mk R S Bw X X2 W cnt, rev)
      (.col sR sM (!sE), mk (R.drop a) S Bw X X2 W (mv sE .bits a cnt),
        (digits (R.take a)).reverse ++ rev) (2*a+1) := by
  intro a
  induction a with
  | zero =>
    intro R cnt rev ha _
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ (by simp [digits])
    · simp [table, mk, ha]
    · show mk _ _ _ _ _ _ _ = _
      rw [mv_zero]; simp
  | succ a ih =>
    intro R cnt rev ha hR
    obtain ⟨x, R, rfl⟩ : ∃ x R', R = x :: R' := by
      cases R with
      | nil => simp at hR
      | cons x R => exact ⟨x, R, rfl⟩
    rw [show 2*(a+1)+1 = 1 + (1 + (2*a+1)) by omega, mv_step sE .bits a cnt ha]
    refine (Leads.step (pc' := .lit sR sM sE) (o := some true) (e := moveUnit sE .bits) ?_
      (moveUnit_bank sE .bits (x::R) S Bw X X2 W cnt (by omega)) rfl).trans
      ((Leads.step (pc' := .bit sR sM sE) (o := some x)
      (e := fun i => if i = .raw then .pop else .keep)
      (B' := mk R S Bw X X2 W (mv sE .bits 1 cnt)) ?_ ?_ rfl).trans ?_)
    · simp [table, mk, ha]
    · simp [table, mk]
    · funext r; cases r <;> simp [mk, Edit.apply]
    · have := ih R (mv sE .bits 1 cnt) (x :: true :: rev) (by simp [mv, ha]) (by simp at hR; omega)
      simpa [digits] using this

theorem row_halt (sR sM sE : Bool) (R S Bw X X2 rev : Word) (W : ℕ) (cnt : Bool → Slot → ℕ)
    (h : cnt sR .pw = 0) (fuel : ℕ) :
    namedRun (fuel+1) (.row sR sM sE) (mk R S Bw X X2 W cnt) rev = some rev.reverse :=
  run_halt (by simp [table, mk, h]) fuel

open TCS7167ISISFormat TCS7167RowMachine

theorem entries_succ (e m : ℕ) (d : Word) :
    entries e (m+1) d = d.take e :: entries e m (d.drop e) := by
  simp only [entries, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro l _
    simp only [Function.comp, List.drop_drop]
    congr 2; rw [Nat.succ_mul]; ring

theorem column_one (sR sM sE : Bool) (S Bw X X2 rev : Word) (W : ℕ) (x : Bool) (R : Word)
    (cnt : Bool → Slot → ℕ) (E : ℕ) (hc : 0 < cnt sM .cols) (hE : cnt sE .bits = E)
    (hR : E ≤ R.length) :
    Leads (.col sR sM sE, mk R S Bw (x::X) X2 W cnt, rev)
      (.col sR sM (!sE), mk (R.drop E) S Bw X (x::X2) W (mv sE .bits E (mv sM .cols 1 cnt)),
        (digits (R.take E)).reverse ++ (x :: true :: rev)) (2 + (2*E+1)) := by
  have h1 := Leads.step (pc := .col sR sM sE) (pc' := .sel sR sM sE) (o := some true)
    (e := moveUnit sM .cols) (rev := rev) (by simp [table, mk]; omega)
    (moveUnit_bank sM .cols R S Bw (x::X) X2 W cnt hc) rfl
  have h2 := Leads.step (pc := .sel sR sM sE) (pc' := .bit sR sM sE) (o := some x)
    (e := moveBit .xs .xs2 x) (B := mk R S Bw (x::X) X2 W (mv sM .cols 1 cnt))
    (B' := mk R S Bw X (x::X2) W (mv sM .cols 1 cnt)) (rev := true :: rev)
    (by simp [table, mk]) (by funext r; cases r <;> simp [mk, moveBit, Edit.apply]) rfl
  have h3 := bit_loop sR sM sE S Bw X (x::X2) W E R (mv sM .cols 1 cnt) (x :: true :: rev)
    (by simp [mv, hE]) hR
  exact (h1.trans h2).trans h3

theorem columns_loop (sR sM : Bool) (S Bw Xr : Word) (W E : ℕ) : ∀ (xsL : Word) sE R X2 cnt rev,
    cnt sM .cols = xsL.length → cnt sE .bits = E → cnt (!sE) .bits = 0 →
    xsL.length * E ≤ R.length → sM ≠ sE ∨ True →
    ∃ sE' cnt', Leads (.col sR sM sE, mk R S Bw (xsL ++ Xr) X2 W cnt, rev)
      (.back sR (!sM) sE', mk (R.drop (xsL.length*E)) S Bw Xr (xsL.reverse ++ X2) W cnt',
        (packetsM (xsL.zip (entries E xsL.length R))).reverse ++ rev)
      (xsL.length*(2*E+3) + 1) ∧
      cnt' sE' .bits = E ∧ cnt' (!sE') .bits = 0 ∧
      cnt' (!sM) .cols = cnt (!sM) .cols + xsL.length ∧ cnt' sM .cols = 0 ∧
      ∀ b, cnt' b .pw = cnt b .pw := by
  intro xsL
  induction xsL with
  | nil =>
    intro sE R X2 cnt rev hc hE hE' _ _
    refine ⟨sE, cnt, ?_, hE, hE', by simp, by simpa using hc, fun _ => rfl⟩
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, List.drop_zero, List.reverse_nil,
      List.zip_nil_left, Nat.zero_add]
    refine Leads.step (o := some false) (e := fun _ => .keep) ?_ ?_ ?_
    · simp [table, mk, hc]
    · show mk _ _ _ _ _ _ _ = _; simp
    · simp [packetsM]
  | cons x xsL ih =>
    intro sE R X2 cnt rev hc hE hE' hR _
    simp only [List.length_cons] at hc hR
    have hER : E ≤ R.length := by nlinarith
    have h1 := column_one sR sM sE S Bw (xsL ++ Xr) X2 rev W x R cnt E (by omega) hE hER
    let cnt1 := mv sE .bits E (mv sM .cols 1 cnt)
    have c1 : cnt1 sM .cols = xsL.length := by simp [cnt1, mv, hc]
    have c2 : cnt1 (!sE) .bits = E := by simp [cnt1, mv, hE']
    have c3 : cnt1 (!!sE) .bits = 0 := by simp [cnt1, mv, hE]
    obtain ⟨sE', cnt', h2, d1, d2, d3, d4, d5⟩ := ih (!sE) (R.drop E) (x::X2) cnt1
      ((digits (R.take E)).reverse ++ (x :: true :: rev)) c1 c2 c3
      (by simp; rw [Nat.succ_mul] at hR; omega) (Or.inr trivial)
    refine ⟨sE', cnt', ?_, d1, d2, ?_, d4, ?_⟩
    · have := h1.trans h2
      rw [show (x :: xsL).length * (2*E+3) + 1 = 2 + (2*E+1) + (xsL.length*(2*E+3)+1) by
        simp [Nat.succ_mul]; ring]
      refine this.congr_right ?_
      have hp : packetsM ((x :: xsL).zip (entries E (x :: xsL).length R)) =
          true :: x :: (digits (R.take E) ++ packetsM (xsL.zip (entries E xsL.length (R.drop E)))) := by
        rw [List.length_cons, entries_succ]; rfl
      have e1 : (R.drop E).drop (xsL.length*E) = R.drop ((x :: xsL).length*E) := by
        rw [List.drop_drop, List.length_cons]; congr 1; ring
      have e2 : xsL.reverse ++ x :: X2 = (x::xsL).reverse ++ X2 := by simp
      have e3 : (packetsM (xsL.zip (entries E xsL.length (R.drop E)))).reverse ++
          ((digits (R.take E)).reverse ++ x :: true :: rev) =
          (packetsM ((x::xsL).zip (entries E (x :: xsL).length R))).reverse ++ rev := by
        rw [hp]; simp
      rw [e1, e2, e3]
    · rw [d3]; simp [cnt1, mv]; omega
    · intro b; rw [d5]; simp [cnt1, mv]

def rowsOut (E M : ℕ) (xsL : Word) : ℕ → Word → Word
  | 0, _ => []
  | r+1, D => instanceWord E (xsL.zip (entries E M D)) ++ rowsOut E M xsL r (D.drop (M*E))

theorem rows_loop (S Bw : Word) (W E M : ℕ) (xsL : Word) (hx : xsL.length = M) :
    ∀ r sR sM sE D cnt rev, cnt sR .pw = r → cnt sM .cols = M → cnt (!sM) .cols = 0 →
      cnt sE .bits = E → cnt (!sE) .bits = 0 → r * (M*E) ≤ D.length →
      ∃ sM' sE' D' cnt', Leads (.row sR sM sE, mk D S Bw xsL [] W cnt, rev)
        (.row sR sM' sE', mk D' S Bw xsL [] W cnt', (rowsOut E M xsL r D).reverse ++ rev)
        (r * (E + M*(2*E+3) + M + 4)) ∧ cnt' sR .pw = 0 := by
  intro r
  induction r with
  | zero =>
    intro sR sM sE D cnt rev h0 _ _ _ _ _
    exact ⟨sM, sE, D, cnt, by simpa [rowsOut] using Leads.refl _, h0⟩
  | succ r ih =>
    intro sR sM sE D cnt rev hr hM hM' hE hE' hD
    have hME : M*E ≤ D.length := by rw [Nat.succ_mul] at hD; omega
    -- row step
    have s1 := Leads.step (pc := .row sR sM sE) (pc' := .header sR sM sE) (o := none)
      (e := moveUnit sR .pw) (rev := rev) (by simp [table, mk, hr])
      (moveUnit_bank sR .pw D S Bw xsL [] W cnt (by omega)) rfl
    let c1 := mv sR .pw 1 cnt
    have s2 := header_loop sR sM sE D S Bw xsL [] W E c1 rev (by simp [c1, mv, hE])
    let c2 := mv sE .bits E c1
    obtain ⟨sE', c3, s3, e1, e2, e3, e4, e5⟩ := columns_loop sR sM S Bw [] W E xsL (!sE) D []
      c2 _ (by simp [c2, c1, mv, hM, hx]) (by simp [c2, c1, mv, hE']) (by simp [c2, c1, mv, hE])
      (by rw [hx]; exact hME) (Or.inr trivial)
    simp only [List.append_nil] at s3
    have s4 := back_loop sR (!sM) sE' (D.drop (xsL.length*E)) S Bw
      ((packetsM (xsL.zip (entries E xsL.length D))).reverse ++
        false :: (List.replicate E true ++ rev)) W c3 xsL.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at s4
    obtain ⟨sM', sE'', D', cnt', s5, z⟩ := ih sR (!sM) sE' (D.drop (M*E)) c3
      ((packetsM (xsL.zip (entries E xsL.length D))).reverse ++
        false :: (List.replicate E true ++ rev))
      (by rw [e5]; simp [c2, c1, mv, hr])
      (by rw [e3]; simp [c2, c1, mv, hM', hx])
      (by simpa using e4) e1 e2
      (by simp; rw [Nat.succ_mul] at hD; omega)
    refine ⟨sM', sE'', D', cnt', ?_, z⟩
    rw [hx] at s3 s4 s5
    have := (((s1.trans s2).trans s3).trans s4).trans s5
    rw [show (r+1) * (E + M*(2*E+3) + M + 4) =
      1 + (E+1) + (M*(2*E+3)+1) + (M+1) + r * (E + M*(2*E+3) + M + 4) by ring]
    convert this using 3
    simp [rowsOut, instanceWord, List.reverse_append, hx]

theorem rowsOut_eq (E M : ℕ) (xs : Word) : ∀ r D, rowsOut E M xs r D =
    ((List.range r).map fun i => instanceWord E (xs.zip (entries E M (D.drop (i*(M*E)))))).flatten := by
  intro r
  induction r with
  | zero => intro D; rfl
  | succ r ih =>
    intro D
    rw [rowsOut, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.flatten_cons, Nat.zero_mul, List.drop_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, List.drop_drop]
    congr 4
    rw [Nat.succ_mul]; ring

theorem dims_bounds (N : ℕ) :
    rows (level N) * (cols (level N) * ebits (level N)) ≤ N ∧ rows (level N) * cols (level N) ≤ N ∧
      rows (level N) * ebits (level N) ≤ N ∧ cols (level N) ≤ N ∧
      cols (level N) + rows (level N) * cols (level N) * ebits (level N) ≤ N ∧
      rows (level N) ≤ N + 1 := by
  have hb := level_fits N
  unfold budget at hb
  simp only [rows, cols, ebits] at hb ⊢
  generalize level N = j at hb ⊢
  generalize hu : 2^j = u at hb ⊢
  have hu1 : 1 ≤ u := by rw [← hu]; exact Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0
    have : u = 1 := by rw [← hu]; rfl
    subst this; simp
  · have a1 : u * (8*j*u * (4*j)) = 8*j*u*u*(4*j) := by ring
    have hj4 : 1 ≤ 4*j := by omega
    have a2 : u * (8*j*u) ≤ u * (8*j*u) * (4*j) := Nat.le_mul_of_pos_right _ hj4
    have a3 : u * (4*j) ≤ u * (8*j*u) := by
      have : 4*j ≤ 8*j*u := by nlinarith
      exact Nat.mul_le_mul_left _ this
    have a4 : u ≤ 8*j*u := by nlinarith
    have a5 : u * (8*j*u) * (4*j) = 8*j*u*u*(4*j) := by ring
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem formatter_clock (w : Word) :
    namedRun (polyBound 7700000 2 w.length) (.init 0) (fun r => if r = .raw then w else []) [] =
      some (formatISIS w) := by
  obtain ⟨c, hc⟩ : ∃ c, scanLength w.length = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, side w.length = s := ⟨_, rfl⟩
  have hdim := dimensions w.length
  rw [hc] at hdim
  obtain ⟨hR, hMc, hEc⟩ := hdim
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dims_bounds w.length
  have b7 : rows (level w.length) * (cols (level w.length) * ebits (level w.length)) =
    rows (level w.length) * cols (level w.length) * ebits (level w.length) := by ring
  set j := level w.length
  obtain ⟨t1, ht1, hscan⟩ := scan_phase w w.length le_rfl
  have hend : scanCfg w w.length = (.scan s, mk [] w.reverse [] [] [] c.wait (cntOf s c), []) := by
    unfold scanCfg; rw [hc, hs]; simp
  rw [hend] at hscan
  have h1 : Leads (.scan s, mk [] w.reverse [] [] [] c.wait (cntOf s c), [])
      (.restore s, mk [] w.reverse [] [] [] c.wait (cntOf s c), []) 1 :=
    Leads.step (o := none) (e := fun _ => .keep) (by simp [table, mk]) rfl rfl
  have h2 := restore_loop s [] [] [] [] c.wait (cntOf s c) w.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := restore_done s w [] [] [] [] c.wait (cntOf s c)
  have h4 := takeX_loop s s s [] [] [] [] c.wait (cols j) w [] (cntOf s c)
    (by simp [cntOf, get, hMc]) (by omega)
  simp only [List.append_nil] at h4
  have h5 := restoreX_loop s (!s) s (w.drop (cols j)) [] [] [] c.wait
    (mv s .cols (cols j) (cntOf s c)) (w.take (cols j)).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_take,
    Nat.min_eq_left b4] at h5
  have hxl : (w.take (cols j)).length = cols j := by simp; omega
  obtain ⟨sM', sE', D', cnt', h6, hz⟩ := rows_loop [] [] c.wait (ebits j) (cols j)
    (w.take (cols j)) hxl (rows j) s (!s) s (w.drop (cols j)) (mv s .cols (cols j) (cntOf s c)) []
    (by simp [mv, cntOf, get, hR]) (by simp [mv, cntOf, get, hMc]) (by simp [mv, cntOf, get, hMc])
    (by simp [mv, cntOf, get, hEc]) (by simp [mv, cntOf, get])
    (by simp; omega)
  have hall := ((((((init_phase w).trans hscan).trans h1).trans h2).trans h3).trans h4).trans h5
    |>.trans h6
  have hT : 144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + 1 ≤
      polyBound 7700000 2 w.length := by
    have hsc : t1 ≤ w.length * (1920 * (4000 * (w.length+1)) + 13) := ht1
    have e1 : rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) =
        rows j * ebits j + 2 * (rows j * (cols j * ebits j)) + 4 * (rows j * cols j) + 4 * rows j := by
      ring
    rw [e1]
    unfold polyBound
    generalize w.length = n at *
    have p1 : n + 1 ≤ (n+1)^2 := by nlinarith
    have p2 : n * (1920 * (4000 * (n+1)) + 13) ≤ 7680013 * (n+1)^2 := by nlinarith
    omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hT
  rw [hg, show 144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + 1 + g =
      144 + t1 + 1 + w.length + 1 + (cols j + 1) + (cols j + 1) +
      rows j * (ebits j + cols j * (2 * ebits j + 3) + cols j + 4) + (g + 1) by omega]
  have := hall (g+1)
  simp only [List.append_nil] at this
  rw [this, row_halt s sM' sE' D' [] [] (w.take (cols j)) [] _ c.wait cnt' hz]
  rw [List.reverse_reverse, rowsOut_eq]
  unfold formatISIS rowPairs
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [List.drop_drop]
  rfl

theorem format_stackfp : StackFP formatISIS :=
  formatter_of_clock 7700000 2 formatISIS formatter_clock

end TCS7167ISISFormatter

/-! ===== Solutions.ISIS_multi_transducer ===== -/

namespace TCS7167ISISMulti
open Atlas500.B AtlasBitStacks TCS7167BitEvaluator TCS7167RowMachine TCS7167ISISFormat

inductive PC where
  | header | start | sel | flag (selected carry : Bool) | digit (selected carry : Bool)
  | rewind | flush
  deriving DecidableEq, Fintype

def ops (input acc tmp : Edit) (i : Fin 3) : Edit :=
  if i = 0 then input else if i = 1 then acc else tmp

def bank (input acc tmp : Word) (i : Fin 3) : Word :=
  if i = 0 then input else if i = 1 then acc else tmp

def program : Program PC 2 where
  start := .header
  table q top :=
    match q with
    | .header => match top 0 with
      | none => none
      | some true => some (.header, ops .pop (.push false) .keep, none)
      | some false => some (.start, ops .pop .keep .keep, none)
    | .start => match top 0 with
      | none => none
      | some true => some (.sel, ops .pop .keep .keep, none)
      | some false => some (.flush, ops .pop .keep .keep, none)
    | .sel => match top 0 with
      | none => none
      | some s => some (.flag s false, ops .pop .keep .keep, none)
    | .flag s c => match top 0 with
      | none => none
      | some false => some (.rewind, ops .pop .keep .keep, none)
      | some true => some (.digit s c, ops .pop .keep .keep, none)
    | .digit s c => match top 0 with
      | none => none
      | some b =>
        let a := (top 1).getD false
        let v := if s then b ^^ a ^^ c else a
        let nextCarry := s && ((b && a) || ((b ^^ a) && c))
        some (.flag s nextCarry, ops .pop .pop (.push v), some b)
    | .rewind => match top 2 with
      | none => some (.start, ops .keep .keep .keep, none)
      | some b => some (.rewind, ops .keep (.push b) .pop, none)
    | .flush => match top 1 with
      | none => some (.header, ops .keep .keep .keep, none)
      | some b => some (.flush, ops .keep .pop .keep, some b)

def rank : PC → ℕ
  | .rewind => 3
  | .start => 2
  | .flush => 1
  | _ => 0

def measure (q : PC) (st : Bank 2) :=
  6*(st 0).length + (st 1).length + 2*(st 2).length + rank q

theorem decrease {q q' : PC} {st : Bank 2} {edits out}
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    measure q' (fun i => (edits i).apply (st i)) < measure q st := by
  cases h0 : st 0 <;> cases h1 : st 1 <;> cases h2 : st 2 <;> cases q <;>
    simp [program, h0, h1, h2] at h <;>
    (repeat' split at h)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals simp [ops, measure, Edit.apply, rank, h0, h1, h2] <;> omega

theorem run_mono' {Q : Type} {t : ℕ} (P : Program Q t) (f g : ℕ)
    (hfg : f ≤ g) (q : Q) (st : Bank t) (rev ans : Word)
    (h : run P f q st rev = some ans) : run P g q st rev = some ans := by
  induction f generalizing g q st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

theorem halts (fuel : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (enough : measure q st < fuel) : ∃ ans, run program fuel q st rev = some ans := by
  induction fuel generalizing q st rev with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases he : program.table q (fun i => (st i)[0]?) with
    | none => exact ⟨_,rfl⟩
    | some inst =>
      obtain ⟨next,edits,out⟩ := inst
      exact ih _ _ _ (by have := decrease he; omega)

def eval (q : PC) (st : Bank 2) (rev : Word) : Word :=
  (run program (measure q st+1) q st rev).getD []

theorem eval_at (f : ℕ) (q : PC) (st : Bank 2) (rev : Word)
    (hf : measure q st < f) : run program f q st rev = some (eval q st rev) := by
  obtain ⟨ans,ha⟩ := halts (measure q st+1) q st rev (by omega)
  simpa [eval,ha] using run_mono' program _ f (by omega) _ _ _ _ ha

theorem eval_step {q q' : PC} {st : Bank 2} {edits out} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = some (q',edits,out)) :
    eval q st rev = eval q' (fun i => (edits i).apply (st i)) (out.toList ++ rev) := by
  conv_lhs => unfold eval
  simp only [run, h]
  rw [eval_at _ _ _ _ (decrease h)]
  rfl

theorem eval_halt {q : PC} {st : Bank 2} (rev : Word)
    (h : program.table q (fun i => (st i)[0]?) = none) : eval q st rev = rev.reverse := by
  simp [eval, run, h]

def transduce (w : Word) := eval .header (input 2 w) []

theorem transduce_clock (w : Word) :
    run program (polyBound 6 1 w.length) program.start (input 2 w) [] = some (transduce w) := by
  exact eval_at _ _ _ _ (by simp [measure, rank, program, input, polyBound])

theorem bank_step (q q' : PC) (x a b rev : Word) (u v z : Edit) (o : Option Bool)
    (h : program.table q (fun i => (bank x a b i)[0]?) = some (q',ops u v z,o)) :
    eval q (bank x a b) rev = eval q' (bank (u.apply x) (v.apply a) (z.apply b)) (o.toList ++ rev) := by
  rw [eval_step rev h]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem header_ok (m : ℕ) (tail acc rev : Word) :
    eval .header (bank (List.replicate m true ++ false :: tail) acc []) rev =
    eval .start (bank tail (List.replicate m false ++ acc) []) rev := by
  induction m generalizing acc with
  | zero =>
    exact bank_step .header .start _ _ _ _ .pop .keep .keep none rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    refine (bank_step .header .header _ _ _ _ .pop (.push false) .keep none rfl).trans ?_
    simpa [Edit.apply, List.replicate_succ' (n := m), List.append_assoc] using ih (false::acc)

theorem rewind_ok (x acc tmp rev : Word) :
    eval .rewind (bank x acc tmp) rev = eval .start (bank x (tmp.reverse ++ acc) []) rev := by
  induction tmp generalizing acc with
  | nil => exact bank_step .rewind .start _ _ _ _ .keep .keep .keep none rfl
  | cons b tmp ih =>
    refine (bank_step .rewind .rewind _ _ _ _ .keep (.push b) .pop none rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::acc)

theorem flush_ok (tail acc rev : Word) :
    eval .flush (bank tail acc []) rev = eval .header (bank tail [] []) (acc.reverse ++ rev) := by
  induction acc generalizing rev with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    exact bank_step .flush .header tail [] [] rev .keep .keep .keep none rfl
  | cons b acc ih =>
    refine (bank_step .flush .flush _ _ _ _ .keep .pop .keep (some b) rfl).trans ?_
    simpa [Edit.apply, List.reverse_cons, List.append_assoc] using ih (b::rev)

theorem digits_ok (s c : Bool) (row acc rest tmp rev : Word) (hl : row.length = acc.length) :
    eval (.flag s c) (bank (digits row ++ rest) acc tmp) rev =
    eval .start (bank rest (tmp.reverse ++ (if s then addRow row acc c else acc)) [])
      (row.reverse ++ rev) := by
  induction row generalizing c acc tmp rev with
  | nil =>
    cases acc with
    | nil =>
      refine (bank_step (.flag s c) .rewind _ _ _ _ .pop .keep .keep none rfl).trans ?_
      simpa [Edit.apply, digits, addRow] using rewind_ok rest [] tmp rev
    | cons => simp at hl
  | cons b row ih =>
    cases acc with
    | nil => simp at hl
    | cons a acc =>
      let new := if s then b ^^ a ^^ c else a
      let carry := s && ((b && a) || ((b ^^ a) && c))
      refine (bank_step (.flag s c) (.digit s c) _ _ _ _ .pop .keep .keep none rfl).trans ?_
      refine (bank_step (.digit s c) (.flag s carry) _ _ _ _ .pop .pop (.push new) (some b) rfl).trans ?_
      have step := ih carry acc (new::tmp) (b::rev) (by simpa using hl)
      cases s <;> simpa [Edit.apply, digits, new, carry, addRow, List.reverse_cons, List.append_assoc] using step

theorem rows_ok (m : ℕ) (rs : List (Bool × Word)) (tail acc rev : Word)
    (ha : acc.length = m) (hrows : ∀ p ∈ rs, p.2.length = m) :
    eval .start (bank (packetsM rs ++ tail) acc []) rev =
    eval .header (bank tail [] [])
      (((rs.map Prod.snd).flatten ++ foldRows rs acc).reverse ++ rev) := by
  induction rs generalizing acc rev with
  | nil =>
    refine (bank_step .start .flush _ _ _ _ .pop .keep .keep none rfl).trans ?_
    simpa [Edit.apply, packetsM, foldRows] using flush_ok tail acc rev
  | cons pair rs ih =>
    obtain ⟨s,row⟩ := pair
    have hr : row.length = m := hrows _ List.mem_cons_self
    have hl : (if s then addRow row acc false else acc).length = m := by
      split
      · exact (by rw [TCS7167BitEvaluator.length_add row acc false (hr.trans ha.symm), hr])
      · exact ha
    refine (bank_step .start .sel _ _ _ _ .pop .keep .keep none rfl).trans ?_
    refine (bank_step .sel (.flag s false) _ _ _ _ .pop .keep .keep none
      (by simp [program, bank, packetsM, Edit.apply])).trans ?_
    rw [show Edit.pop.apply (Edit.pop.apply (packetsM ((s,row)::rs) ++ tail)) =
      digits row ++ (packetsM rs ++ tail) by simp [packetsM, Edit.apply]]
    simp only [Edit.apply, Option.toList_none, List.nil_append]
    rw [digits_ok _ _ _ _ _ _ _ (hr.trans ha.symm)]
    simpa [foldRows, List.reverse_append, List.append_assoc] using
      ih _ (row.reverse ++ rev) hl (fun p hp => hrows p (List.mem_cons_of_mem _ hp))

theorem instance_ok (e : ℕ) (rs : List (Bool × Word)) (tail rev : Word)
    (hrows : ∀ p ∈ rs, p.2.length = e) :
    eval .header (bank (instanceWord e rs ++ tail) [] []) rev =
    eval .header (bank tail [] []) ((rowOut e rs).reverse ++ rev) := by
  unfold instanceWord
  rw [List.append_assoc, List.cons_append, header_ok]
  simpa [rowOut] using rows_ok e rs tail (List.replicate e false) rev (by simp) hrows

theorem multi_ok (e : ℕ) (insts : List (List (Bool × Word))) (rev : Word)
    (h : ∀ rs ∈ insts, ∀ p ∈ rs, p.2.length = e) :
    eval .header (bank ((insts.map (instanceWord e)).flatten) [] []) rev =
    rev.reverse ++ (insts.map (rowOut e)).flatten := by
  induction insts generalizing rev with
  | nil => simpa using eval_halt (q := .header) (st := bank [] [] []) rev rfl
  | cons rs insts ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [instance_ok e rs _ rev (h rs List.mem_cons_self),
      ih _ (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp

theorem multi_spec : ∃ (B : Type) (_ : Fintype B) (q : ℕ) (Q : Program B q) (C d : ℕ) (g : Word → Word),
    (∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) ∧
    ∀ (e : ℕ) (insts : List (List (Bool × Word))), (∀ rs ∈ insts, ∀ p ∈ rs, p.2.length = e) →
      g ((insts.map (instanceWord e)).flatten) = (insts.map (rowOut e)).flatten := by
  refine ⟨PC, inferInstance, 2, program, 6, 1, transduce, transduce_clock, ?_⟩
  intro e insts h
  have hb (w : Word) : input 2 w = bank w [] [] := by funext i; fin_cases i <;> rfl
  unfold transduce
  rw [hb]
  simpa using multi_ok e insts [] h

end TCS7167ISISMulti

/-! ===== Solutions.Atlas_bit_stack_composition ===== -/

namespace AtlasBitStacks
open Atlas500.B

private def pack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    Fin ((p+1)+(q+1)+1) → α := Fin.append (Fin.append a b) (fun _ => c)

private def lhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (p+1)) :=
  x (Fin.castAdd 1 (Fin.castAdd (q+1) i))
private def rhs {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) (i : Fin (q+1)) :=
  x (Fin.castAdd 1 (Fin.natAdd (p+1) i))
private def buf {p q : ℕ} {α : Type} (x : Fin ((p+1)+(q+1)+1) → α) :=
  x (Fin.natAdd ((p+1)+(q+1)) 0)

private theorem observe {p q : ℕ} {α β : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α)
    (f : α → β) : (fun i => f (pack a b c i)) = pack (fun i => f (a i)) (fun i => f (b i)) (f c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem effect {p q : ℕ} (a : Bank p) (b : Bank q) (c : Word)
    (u : Fin (p+1) → Edit) (v : Fin (q+1) → Edit) (e : Edit) :
    (fun i => (pack u v e i).apply (pack a b c i)) =
    pack (fun i => (u i).apply (a i)) (fun i => (v i).apply (b i)) (e.apply c) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j <;> simp [pack]
  · simp [pack]

private theorem keep (w : Word) : Edit.keep.apply w = w := rfl
private theorem pop (b : Bool) (w : Word) : Edit.pop.apply (b::w) = w := rfl

private abbrev Phase' (A B : Type) := A ⊕ (Unit ⊕ B)

private def emitToStack : Option Bool → Edit
  | none => .keep
  | some v => .push v

private def joinPrograms {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q) :
    Program (Phase' A B) (p+1+(q+1)) where
  start := .inl P.start
  table pc top :=
    match pc with
    | .inl a =>
      match P.table a (lhs top) with
      | none => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some (a',ed,o) => some (.inl a', pack ed (fun _ => .keep) (emitToStack o), none)
    | .inr (.inl _) =>
      match buf top with
      | none => some (.inr (.inr Q.start), pack (p := p) (q := q) (fun _ => .keep) (fun _ => .keep) .keep, none)
      | some v => some (.inr (.inl ()), pack (p := p) (q := q) (fun _ => .keep)
        (fun i => if i = 0 then .push v else .keep) .pop, none)
    | .inr (.inr b) =>
      match Q.table b (rhs top) with
      | none => none
      | some (b',ed,o) => some (.inr (.inr b'), pack (fun _ => .keep) ed .keep, o)

private theorem lpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    lhs (pack a b c) = a := by funext i; simp [lhs,pack]

private theorem rpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    rhs (pack a b c) = b := by funext i; simp [rhs,pack]

private theorem bpack {p q : ℕ} {α : Type} (a : Fin (p+1) → α) (b : Fin (q+1) → α) (c : α) :
    buf (pack a b c) = c := by simp [buf,pack]

private theorem right_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (current : B) (a : Bank p) (b : Bank q) (rev : Word) :
    run (joinPrograms P Q) fuel (.inr (.inr current)) (pack a b []) rev = run Q fuel current b rev := by
  induction fuel generalizing current b rev with
  | zero => rfl
  | succ fuel ih =>
    simp only [run]
    rw [observe a b [] (fun w : Word => w[0]?)]
    simp only [joinPrograms, rpack]
    cases h : Q.table current (fun i => (b i)[0]?) with
    | none => rfl
    | some instr =>
      obtain ⟨b',ed,out⟩ := instr
      simp only [effect (p := p) (q := q), keep]
      exact ih _ _ _

private theorem transfer {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (a : Bank p) (w stash : Word) :
    run (joinPrograms P Q) (fuel+1+stash.length) (.inr (.inl ())) (pack a (input q w) stash) [] =
      run Q fuel Q.start (input q (stash.reverse ++ w)) [] := by
  induction stash generalizing w with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,run,observe a (input q w) [] (fun w : Word => w[0]?),
      joinPrograms,bpack,List.getElem?_nil,effect (p := p) (q := q),keep,Option.toList_none,List.nil_append,List.reverse_nil]
    exact right_run P Q _ _ _ _ _
  | cons b stash ih =>
    rw [List.length_cons, ← Nat.add_assoc (fuel+1) stash.length 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,bpack,List.getElem?_cons_zero,effect (p := p) (q := q),keep,pop,Option.toList_none,List.nil_append]
    have hb : (fun i : Fin (q+1) => (if i = 0 then Edit.push b else .keep).apply (input q w i)) =
        input q (b::w) := by funext i; by_cases h : i = 0 <;> simp [input,h,Edit.apply]
    rw [hb]
    change run (joinPrograms P Q) _ (.inr (.inl ())) (pack a (input q (b::w)) stash) [] = _
    simpa [List.reverse_cons, List.append_assoc] using ih (b::w)

private theorem run_more {A : Type} {p : ℕ} (P : Program A p) (f g : ℕ) (hfg : f ≤ g)
    (a : A) (st : Bank p) (rev ans : Word) (h : run P f a st rev = some ans) :
    run P g a st rev = some ans := by
  induction f generalizing g a st rev with
  | zero => simp [run] at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih g (by omega) _ _ _ h

private theorem left_run {A B : Type} {p q : ℕ} (P : Program A p) (Q : Program B q)
    (fuel : ℕ) (qt : ℕ) (a : A) (st : Bank p) (rev y ans : Word)
    (hP : run P fuel a st rev = some y)
    (hQ : run Q qt Q.start (input q y) [] = some ans) :
    run (joinPrograms P Q) (qt+1+y.length+fuel) (.inl a) (pack st (input q []) rev) [] = some ans := by
  induction fuel generalizing a st rev with
  | zero => simp [run] at hP
  | succ fuel ih =>
    rw [← Nat.add_assoc (qt+1+y.length) fuel 1,run,observe _ _ _ (fun w : Word => w[0]?)]
    simp only [joinPrograms,lpack]
    rw [run] at hP
    cases ht : P.table a (fun i => (st i)[0]?) with
    | none =>
      simp only [ht,Option.some.injEq] at hP
      subst y
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      apply run_more (f := qt+1+rev.length) (hfg := by simp)
      exact (transfer P Q qt st [] rev).trans (by simpa using hQ)
    | some instr =>
      obtain ⟨a',ed,out⟩ := instr
      simp only [ht] at hP
      simp only [effect (p := p) (q := q),keep, Option.toList_none,List.nil_append]
      have ho : (emitToStack out).apply rev = out.toList ++ rev := by cases out <;> rfl
      rw [ho]
      exact ih _ _ _ hP

private theorem run_length {A : Type} {p : ℕ} (P : Program A p) (fuel : ℕ) (q : A) (st : Bank p)
    (rev y : Word) (h : run P fuel q st rev = some y) : y.length ≤ rev.length + fuel := by
  induction fuel generalizing q st rev with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · simp only [Option.some.injEq] at h; subst y; simp
    · rename_i next cmd out ht
      have h' := ih _ _ _ h
      cases out <;> simp_all <;> omega

private theorem initial_packed (p q : ℕ) (w : Word) :
    input (p+1+(q+1)) w = pack (input p w) (input q []) [] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) j
    · have he : Fin.castAdd 1 (Fin.castAdd (q+1) h) = 0 ↔ h = 0 := by
        simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_zero]
      simp [pack, input, he]
    · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this
  · simp [pack,input]; intro hbad; have := congrArg Fin.val hbad; simp at this

/-- Compile the two-stage pipeline with the specified stack-step budget.
The extra steps copy the output of the first program onto the next input. -/
theorem compile_pipeline {A B : Type} [Fintype A] [Fintype B] {p q : ℕ}
    (P : Program A p) (Q : Program B q) :
    ∃ M : TM, ∀ (w y z : Word) (t u budget : ℕ),
      run P t P.start (input p w) [] = some y →
      run Q u Q.start (input q y) [] = some z →
      u + 1 + y.length + t ≤ budget → det M w (2 * budget) = some z := by
  refine ⟨compile (joinPrograms P Q), fun w y z t u budget hp hq hb => ?_⟩
  rw [compile_det, initial_packed]
  exact run_more _ _ _ hb _ _ _ _ (left_run P Q _ _ _ _ _ _ _ hp hq)

theorem fp_after_stack_formatter {B : Type} [Fintype B] {q : ℕ} (Q : Program B q)
    (f g : Word → Word) (hf : StackFP f) (C d : ℕ)
    (hg : ∀ y, run Q (polyBound C d y.length) Q.start (input q y) [] = some (g y)) :
    FP (fun w => g (f w)) := by
  obtain ⟨n,p,D,k,P,hP⟩ := hf
  apply fp_of_program (joinPrograms P Q) (C*(D+1)^d+1+2*D) (k*d+k)
  intro w
  let X := w.length+1
  let cost := D*X^k
  have hlen : (f w).length ≤ cost := by simpa [cost,X,polyBound] using run_length P _ _ _ _ _ (hP w)
  have h1 : 1 ≤ X^k := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hbound : (f w).length+1 ≤ (D+1)*X^k := by dsimp [cost] at hlen; rw [Nat.add_mul]; omega
  have h := left_run P Q _ _ _ _ _ _ _ (hP w) (hg (f w))
  rw [initial_packed]
  apply run_more _ _ _ _ _ _ _ _ h
  change C*((f w).length+1)^d + 1 + (f w).length + cost ≤ (C*(D+1)^d+1+2*D)*X^(k*d+k)
  have hd : 1 ≤ X^(k*d) := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound d)
  rw [mul_pow, ← pow_mul] at h2
  rw [pow_add]
  dsimp [cost] at *
  nlinarith [Nat.mul_le_mul_left (C*(D+1)^d*X^(k*d)) h1,
    Nat.mul_le_mul_left (D*X^k) hd, Nat.mul_le_mul_left (X^(k*d)) h1]

end AtlasBitStacks

/-! ===== Solutions.AtlasFP_length_prefix ===== -/

namespace AtlasLengthPrefix
open Atlas500.B

private abbrev State (M : TM) := Fin (M.states + 1)
private abbrev Tape (M : TM) := Fin (M.tapes + 1)
private abbrev Cell (M : TM) := Fin (M.symbols + 3)

private def liftQ {M : TM} (q : State M) : Fin (M.states + 2 + 1) :=
  ⟨q.val + 2, by have := q.isLt; omega⟩

private def liftAction {M : TM} :
    Action (State M) (Cell M) (Tape M) →
    Action (Fin (M.states + 2 + 1)) (Cell M) (Tape M)
  | .halt => .halt
  | .step q wr mv out => .step (liftQ q) wr mv out

private def onInput {M : TM} (mv : Move) (i : Tape M) : Move :=
  if i = 0 then mv else .stay

/-- Two fresh states read the input without altering any tape, emit its unary
length and a delimiter, and rewind before transferring control. -/
def wrap (M : TM) : TM where
  states := M.states + 2
  symbols := M.symbols
  tapes := M.tapes
  table q read coin :=
    if q.val = 0 then
      if read 0 = 0 then .step 1 read (onInput (M := M) .left) (some false)
      else .step 0 read (onInput (M := M) .right) (some true)
    else if q.val = 1 then
      if read 0 = 0 then .step (liftQ (M := M) 0) read (onInput (M := M) .right) none
      else .step 1 read (onInput (M := M) .left) none
    else liftAction (M.table ⟨q.val-2, by have := q.isLt; omega⟩ read coin)

private def lifted {M : TM} (s : Config M) (rev : Word) : Config (wrap M) where
  q := liftQ s.q
  head := s.head
  cells := s.cells
  revOutput := s.revOutput ++ rev

private theorem relay (M : TM) (t : ℕ) (r : ℕ → Bool) (s : Config M) (rev : Word) :
    sim (wrap M) t r (lifted s rev) =
      (sim M t r s).map (fun w => rev.reverse ++ w) := by
  induction t generalizing r s with
  | zero => rfl
  | succ t ih =>
    unfold sim
    simp only [lifted, wrap, liftQ, Nat.add_eq_zero_iff, and_false, Nat.reduceEqDiff,
      ↓reduceIte, Nat.add_sub_cancel]
    cases h : M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | halt => simp [liftAction, List.reverse_append]
    | step q wr mv out =>
      simp only [liftAction]
      rw [← List.append_assoc]
      exact ih (fun j => r (j+1)) ⟨q, (fun i => match mv i with
        | .left => s.head i - 1 | .stay => s.head i | .right => s.head i + 1),
        (fun i j => if j = s.head i then wr i else s.cells i j), out.toList ++ s.revOutput⟩

private def pos {M : TM} (j : ℤ) (i : Tape M) : ℤ := if i = 0 then j else 0
private def scanCfg (M : TM) (w : Word) (q : Fin (M.states+2+1)) (j : ℤ) (rev : Word) :
    Config (wrap M) := ⟨q, pos (M := M) j, (initial M w).cells, rev⟩

private theorem sameWrite {M : TM} (cells : Tape M → ℤ → Cell M) (head : Tape M → ℤ) :
    (fun i j => if j = head i then cells i (head i) else cells i j) = cells := by
  funext i j
  split <;> simp_all

private theorem seek_right {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .right i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j+1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem seek_left {M : TM} (j : ℤ) :
    (fun i : Tape M => match onInput (M := M) .left i with
      | .left => pos j i - 1 | .stay => pos j i | .right => pos j i + 1) = pos (M := M) (j-1) := by
  funext i
  by_cases h : i = 0 <;> simp [onInput, pos, h]

private theorem activeCell (M : TM) (w : Word) (j : ℕ) (hj : j < w.length) :
    (initial M w).cells 0 (pos (M := M) j 0) ≠ 0 := by
  simp [initial, pos, List.getElem?_eq_getElem hj]
  cases w[j] <;> intro h <;> have hv := congrArg Fin.val h <;> simp [Nat.mod_eq_of_lt (by omega : 2 < M.symbols+3)] at hv

private theorem scanOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 0 (j+1 : ℤ) (true :: rev)) := by
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_right (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem scanEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 0 w.length rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((w.length:ℤ)-1) (false :: rev)) := by
  have hz : (initial M w).cells 0 (pos (M := M) w.length 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, Fin.val_zero, ↓reduceIte, hz, Option.toList_some, List.singleton_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) w.length
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindOne (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j < w.length) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 j rev) =
    sim (wrap M) t (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, activeCell M w j hj,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  congr 1
  · exact seek_left (M := M) j
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewindEnd (M : TM) (w : Word) (t : ℕ) (rev : Word) :
    sim (wrap M) (t+1) (fun _ => false) (scanCfg M w 1 (-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  have h1 : ((1 : Fin (M.states+2+1)):ℕ) = 1 := by simp
  have hz : (initial M w).cells 0 (pos (M := M) (-1) 0) = 0 := by simp [initial, pos]
  simp only [sim, scanCfg, wrap, h1, Nat.one_ne_zero, ↓reduceIte, hz,
    Option.toList_none, List.nil_append]
  apply congrArg (sim (wrap M) t (fun _ => false))
  change Config.mk _ _ _ _ = Config.mk _ _ _ _
  congr 1
  · exact (seek_right (M := M) (-1)).trans (by funext i; simp [pos, initial])
  · exact sameWrite (M := M) (initial M w).cells _

private theorem rewind (M : TM) (w : Word) (j t : ℕ) (rev : Word) (hj : j ≤ w.length) :
    sim (wrap M) (t+1+j) (fun _ => false) (scanCfg M w 1 ((j:ℤ)-1) rev) =
    sim (wrap M) t (fun _ => false) (lifted (initial M w) rev) := by
  induction j with
  | zero => simpa using rewindEnd M w t rev
  | succ j ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact (rewindOne M w j (t+1+j) rev (by omega)).trans (ih (by omega))

private theorem scan (M : TM) (w : Word) (j left t : ℕ) (rev : Word) (hj : j+left = w.length) :
    sim (wrap M) (t+left) (fun _ => false) (scanCfg M w 0 j rev) =
    sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 w.length (List.replicate left true ++ rev)) := by
  induction left generalizing j rev with
  | zero => simpa using congrArg (fun (a : ℕ) => sim (wrap M) t (fun _ => false)
      (scanCfg M w 0 a rev)) hj
  | succ left ih =>
    rw [← Nat.add_assoc, scanOne M w j (t+left) rev (by omega)]
    simpa [List.replicate_succ', List.append_assoc] using
      ih (j+1) (true::rev) (by omega)

/-- Exact overhead, including the empty input case and timeouts. -/
theorem wrap_det (M : TM) (w : Word) (t : ℕ) :
    det (wrap M) w (t + 2*(w.length+1)) =
      (det M w t).map (fun y => List.replicate w.length true ++ false :: y) := by
  let n := w.length
  have hi : initial (wrap M) w = scanCfg M w 0 0 [] := by
    unfold initial scanCfg
    congr 1
    funext i
    simp [pos]
  unfold det
  rw [hi, show t+2*(w.length+1) = (t+1+w.length+1)+w.length by omega]
  rw [show (0:ℤ) = (↑(0:ℕ):ℤ) by rfl,
    scan M w 0 w.length (t+1+w.length+1) [] (by omega)]
  rw [scanEnd, rewind M w w.length t _ le_rfl, relay]
  simp [List.reverse_cons, List.append_assoc]

private theorem sim_more (M : TM) (t u : ℕ) (htu : t ≤ u) (r : ℕ → Bool)
    (s : Config M) (y : Word) (h : sim M t r s = some y) : sim M u r s = some y := by
  induction t generalizing u r s with
  | zero => simp [sim] at h
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp only [sim] at h ⊢
      split at h
      · exact h
      · exact ih u (by omega) _ _ h

theorem fp_length_prefix (f : Word → Word) (hf : FP f) :
    FP (fun w => List.replicate w.length true ++ false :: f w) := by
  obtain ⟨M,B,k,hM⟩ := hf
  refine ⟨wrap M, B+2, k+1, fun w => ?_⟩
  have enough : polyBound B k w.length + 2*(w.length+1) ≤ polyBound (B+2) (k+1) w.length := by
    unfold polyBound
    rw [pow_succ, Nat.add_mul]
    have hpow : 1 ≤ (w.length+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (B*(w.length+1)^k) (Nat.le_add_left 1 w.length),
      Nat.mul_le_mul_right (w.length+1) hpow]
  apply sim_more _ _ _ enough
  change det (wrap M) w _ = _
  rw [wrap_det, hM]
  rfl

end AtlasLengthPrefix

/-! ===== Solutions.ISIS_candidate_fp ===== -/

namespace TCS7167ISISCandidate
open Atlas500.B AtlasBitStacks TCS7167BinaryISIS TCS7167ISISFormat

theorem pair_lengths (w : Word) (i : ℕ) (hi : i < rows (level w.length)) :
    ∀ p ∈ rowPairs w i, p.2.length = ebits (level w.length) := by
  intro p hp
  obtain ⟨_, _, _, _, b5, _⟩ := TCS7167ISISFormatter.dims_bounds w.length
  unfold rowPairs at hp
  have hz := List.of_mem_zip hp
  obtain ⟨_, h2⟩ := hz
  unfold entries at h2
  obtain ⟨l, hl, hl2⟩ := List.mem_map.mp h2
  rw [← hl2]
  rw [List.mem_range] at hl
  clear hl2 h2 hp
  generalize hj : level w.length = j at *
  simp only [List.length_take, List.length_drop]
  have h3 : (i+1) * (cols j * ebits j) ≤ rows j * (cols j * ebits j) :=
    Nat.mul_le_mul_right _ hi
  have h4 : (l+1) * ebits j ≤ cols j * ebits j := Nat.mul_le_mul_right _ hl
  have e1 : rows j * (cols j * ebits j) = rows j * cols j * ebits j := by ring
  rw [Nat.add_mul, Nat.one_mul] at h3 h4
  apply Nat.min_eq_left
  omega

theorem format_eq (w : Word) : formatISIS w =
    ((((List.range (rows (level w.length))).map (rowPairs w)).map
      (instanceWord (ebits (level w.length))))).flatten := by
  unfold formatISIS; simp [List.map_map, Function.comp_def]

theorem payload_eq (w : Word) : payloadISIS w =
    ((((List.range (rows (level w.length))).map (rowPairs w)).map
      (rowOut (ebits (level w.length))))).flatten := by
  unfold payloadISIS; simp [List.map_map, Function.comp_def]

theorem solution : FP TCS7167BinaryISIS.candidate := by
  obtain ⟨B, hB, q, Q, C, d, g, hclock, hspec⟩ := TCS7167ISISMulti.multi_spec
  haveI := hB
  have hfp := fp_after_stack_formatter Q formatISIS g TCS7167ISISFormatter.format_stackfp C d hclock
  have hgf : (fun w => g (formatISIS w)) = payloadISIS := by
    funext w
    rw [format_eq, payload_eq]
    apply hspec
    intro rs hrs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrs
    exact pair_lengths w i (List.mem_range.mp hi)
  rw [hgf] at hfp
  have := AtlasLengthPrefix.fp_length_prefix payloadISIS hfp
  have hc : TCS7167BinaryISIS.candidate =
      fun w => List.replicate w.length true ++ false :: payloadISIS w :=
    funext TCS7167ISISPayload.candidate_eq
  rw [hc]; exact this

end TCS7167ISISCandidate

theorem TCS7167BinaryISIS.candidate_fp' : Atlas500.B.FP TCS7167BinaryISIS.candidate :=
  TCS7167ISISCandidate.solution

#print axioms TCS7167ISISCandidate.solution

/-! ===== Solutions.ISIS_equivalence ===== -/

/-! # One-wayness of the Ajtai candidate is equivalent to binary ISIS hardness

The forward direction is the published transfer bound; the converse is the
reduction of `ISIS_converse` with the formatter of `ISIS_rebuild` supplied. -/

namespace TCS7167BinaryISIS
open Atlas500.B TCS7167Rebuild

/-- The reduction's reply formatter. -/
noncomputable def rebuild (c z : Word) : Word := formatter (tuple [c, z])

theorem isis_hard_of_oneWay_candidate : oneWay false false candidate → ISISHard :=
  isis_hard_of_oneWay rebuild ⟨formatter, fp_formatter, fun _ _ => rfl⟩
    (fun N A t z h => formatter_correct N A t z h)

theorem oneWay_of_isis_hard : ISISHard → oneWay false false candidate := by
  intro hard
  refine ⟨candidate_fp', ?_⟩
  intro I hI ad _ had
  have had' : ad = fun _ => [] := funext (had rfl)
  subst had'
  have hind : ∀ (n : ℕ) (v z : Word), ((false = true → z.length = n) ∧ candidate z = v)
      = (candidate z = v) := by
    intro n v z
    simp
  simp only [hind]
  exact negligible_of_close (hard I hI) loss_negligible (fun N => word_inversion_bound I N)

/-- The candidate is one way exactly when binary ISIS is hard. -/
theorem oneWay_candidate_iff : oneWay false false candidate ↔ ISISHard :=
  ⟨isis_hard_of_oneWay_candidate, oneWay_of_isis_hard⟩

end TCS7167BinaryISIS

open Atlas500.B TCS7167BinaryISIS in
theorem solution :
    ∃ rebuild : Word → Word → Word,
      (∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z) ∧
      ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
        syndrome A (guess N z) = t →
        candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t :=
  ⟨TCS7167BinaryISIS.rebuild, ⟨TCS7167Rebuild.formatter, TCS7167Rebuild.fp_formatter,
    fun _ _ => rfl⟩, fun N A t z h => TCS7167Rebuild.formatter_correct N A t z h⟩