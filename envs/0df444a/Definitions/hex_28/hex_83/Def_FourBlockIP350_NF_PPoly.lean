-- Prove2me | Definitions.hex_28.hex_83.Def_FourBlockIP350_NF_PPoly
-- name    : FourBlockIP350_NF_PPoly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:41:08.854319+00:00
-- url     : https://prove2.me/theorems/28831f57-b782-59bc-8033-808846560812
-- title:
--   Polynomial running time of the generalized hmBcfold augmentation solver
-- statement:
--   A library certifying that the Graver-best augmentation solver of Theorem 2.8 runs in polynomial time whenever its best-step oracle does.
--
--   Whenever `bs` is a polynomial-time function, the two-phase solver $(\text{data},\text{pad})\mapsto \mathrm{solveL}(bs,\text{data},\text{pad})$ is polynomial time. Its parts are the box check, the auxiliary slack program, and the two augmentation loops with power-of-two step lengths and the iteration budget. The library also contains general fold lemmas and arithmetic and list combinators for the `Automatic.Poly` calculus.
--
--   **Formalization Note** The main theorem is `FourBlockIP350.NF.solve_poly'`; helpers are in `FourBlockIP350.NF.POLY`.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation of Eisenbrand–Hunkenschröder–Klein (arXiv:1802.06289)

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
namespace FourBlockIP350.NF.POLY
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.NF
theorem out_bound {α β : Type} [Coding α] [Coding β] {f : α → β} (hf : Poly f) :
    ∃ P : Polynomial ℕ, ∀ a, (enc (f a)).length ≤ P.eval (enc a).length := by
  obtain ⟨p⟩ := hf
  refine ⟨Polynomial.X + p.time * Polynomial.C p.machine.growth, fun a => ?_⟩
  have := Machine.output_length p.machine (p.outputs a)
  simpa [Polynomial.eval_add, Polynomial.eval_mul] using this
theorem pmono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  polynomial_eval_mono p h
theorem enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length := by
  show (encodePair enc enc (a, b)).length = _
  simp
theorem enc_cons_len {α : Type} [Coding α] (a : α) (l : List α) :
    (enc (a :: l)).length = 2 * (enc a).length + 1 + (enc l).length :=
  EncodedList.cons_length enc a l
theorem enc_nil_len {α : Type} [Coding α] : (enc ([] : List α)).length = 0 := rfl
theorem enc_mem_len {α : Type} [Coding α] (l : List α) (a : α) (h : a ∈ l) :
    (enc a).length ≤ (enc l).length := EncodedList.member_length enc l a h
theorem len_le_enc {α : Type} [Coding α] (l : List α) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem fold_mem {α β γ δ : Type} [Coding α] [Coding β] [Coding γ] [Coding δ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0) (v : α × β → δ) (hv : Poly v) (c : ℕ)
    (h : ∀ a g b, b ∈ xs a →
      (enc (op a g b)).length ≤ (enc g).length + c * ((enc (v (a, b))).length + 1)) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  obtain ⟨Px, hPx⟩ := out_bound hxs
  obtain ⟨Pg, hPg⟩ := out_bound hg
  obtain ⟨Pv, hPv⟩ := out_bound hv
  refine FptBridge.poly_foldl hop hxs hg
    (Pg + Px * Polynomial.C c * (Pv.comp (2 * Polynomial.X + 1 + Px) + 1)) ?_
  intro a pre suf hps
  set n := (enc a).length
  have hvb : ∀ b ∈ xs a, (enc (v (a, b))).length ≤ Pv.eval (2 * n + 1 + Px.eval n) := by
    intro b hb
    refine (hPv _).trans (pmono _ ?_)
    rw [enc_pair_len]
    have : (enc b).length ≤ Px.eval n := (enc_mem_len _ b hb).trans (hPx a)
    omega
  have key : ∀ (l : List β) (g : γ), (∀ b ∈ l, b ∈ xs a) →
      (enc (l.foldl (op a) g)).length ≤
        (enc g).length + l.length * (c * (Pv.eval (2 * n + 1 + Px.eval n) + 1)) := by
    intro l
    induction l with
    | nil => intro g _; simp
    | cons b l ih =>
      intro g hl
      rw [List.foldl_cons]
      have h1 := ih (op a g b) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have h2 := h a g b (hl b (by simp))
      have h3 := hvb b (hl b (by simp))
      have h4 : c * ((enc (v (a, b))).length + 1) ≤ c * (Pv.eval (2 * n + 1 + Px.eval n) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [List.length_cons, Nat.succ_mul]
      omega
  have hpre : ∀ b ∈ pre, b ∈ xs a := fun b hb => by rw [hps]; exact List.mem_append_left _ hb
  have hlen : pre.length ≤ Px.eval n := by
    have : pre.length ≤ (xs a).length := by rw [hps, List.length_append]; omega
    exact this.trans ((len_le_enc _).trans (hPx a : _ ≤ Px.eval n))
  refine (key pre (g0 a) hpre).trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  have : (enc (g0 a)).length ≤ Pg.eval n := hPg a
  have h5 := Nat.mul_le_mul_right (c * (Pv.eval (2 * n + 1 + Px.eval n) + 1)) hlen
  nlinarith
section prim
variable {α : Type} [Coding α]
@[fun_prop] theorem int_add_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Automatic.Poly.comp (f := fun x : ℤ × ℤ => x.1 + x.2) ⟨PolyProgram.intAdd⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_sub_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Automatic.Poly.comp (f := fun x : ℤ × ℤ => x.1 - x.2) ⟨PolyProgram.intSub⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_mul_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Automatic.Poly.comp (f := fun x : ℤ × ℤ => x.1 * x.2) ⟨PolyProgram.intMul⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_neg_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => -f x) :=
  Automatic.Poly.comp (f := fun x : ℤ => -x) ⟨PolyProgram.intNeg⟩ hf
@[fun_prop] theorem int_lt_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) :=
  Automatic.Poly.comp (f := fun x : ℤ × ℤ => decide (x.1 < x.2)) ⟨PolyProgram.intLT⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_eq_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) :=
  Automatic.Poly.comp (f := fun x : ℤ × ℤ => decide (x.1 = x.2)) ⟨PolyProgram.intEQ⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_natAbs_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => (f x).natAbs) :=
  Automatic.Poly.comp (f := Int.natAbs) ⟨PolyProgram.intAbs⟩ hf
@[fun_prop] theorem int_ofNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => ((f x : ℕ) : ℤ)) :=
  Automatic.Poly.comp (f := fun n : ℕ => (n : ℤ)) ⟨PolyProgram.intOfNat⟩ hf
@[fun_prop] theorem bool_not_c {f : α → Bool} (hf : Poly f) : Poly (fun x => !f x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not hf
@[fun_prop] theorem bool_and_c {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair hf hg)
@[fun_prop] theorem int_le_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have e : (fun x => decide (f x ≤ g x)) = fun x => !decide (g x < f x) := by
    funext x
    by_cases h : f x ≤ g x
    · have h' : ¬ g x < f x := not_lt.mpr h
      simp [h, h']
    · have h' : g x < f x := lt_of_not_ge h
      simp [h, h']
  rw [e]; fun_prop
@[fun_prop] theorem int_abs_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => |f x|) := by
  have e : (fun x => |f x|) = fun x => (((f x).natAbs : ℕ) : ℤ) := by
    funext x; exact (Int.natCast_natAbs _).symm
  rw [e]; fun_prop
@[fun_prop] theorem int_max_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have e : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x; by_cases h : f x ≤ g x <;> simp [h, max_def]
  rw [e]; exact Automatic.Poly.ite (int_le_c hf hg) hg hf
@[fun_prop] theorem int_toNat_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => (f x).toNat) := by
  have e : (fun x => (f x).toNat) = fun x => if decide (f x < 0) then 0 else (f x).natAbs := by
    funext x; by_cases h : f x < 0
    · simp [h]; omega
    · simp [h]; omega
  rw [e]; exact Automatic.Poly.ite (int_lt_c hf (Automatic.Poly.const 0)) (Automatic.Poly.const 0) (int_natAbs_c hf)
@[fun_prop] theorem nat_add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_max_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have e : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x; by_cases h : f x ≤ g x <;> simp [h, max_def]
  rw [e]; exact Automatic.Poly.ite (Automatic.Poly.nat_le_comp hf hg) hg hf
@[fun_prop] theorem nat_min_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => min (f x) (g x)) := by
  have e : (fun x => min (f x) (g x)) = fun x => if decide (f x ≤ g x) then f x else g x := by
    funext x; by_cases h : f x ≤ g x <;> simp [h, min_def]
  rw [e]; exact Automatic.Poly.ite (Automatic.Poly.nat_le_comp hf hg) hf hg
@[fun_prop] theorem nat_bits_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => (f x).bits) :=
  Automatic.Poly.comp (f := fun n : ℕ => n.bits) ⟨PolyProgram.natAsList⟩ hf
@[fun_prop] theorem list_take_c {β : Type} [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).take (g x)) :=
  Automatic.Poly.comp QMCNumericRuntime.parser_take_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem list_drop_c {β : Type} [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).drop (g x)) :=
  Automatic.Poly.comp QMCNumericRuntime.parser_drop_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem list_append_c {β : Type} [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x ++ g x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair hf hg)
@[fun_prop] theorem list_cons_c {β : Type} [Coding β] {f : α → β} {g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x :: g x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair hf hg)
@[fun_prop] theorem list_zip_c {β γ : Type} [Coding β] [Coding γ] [Inhabited β] [Inhabited γ]
    {f : α → List β} {g : α → List γ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).zip (g x)) :=
  Automatic.Poly.comp Automatic.Poly.list_zip (Automatic.Poly.pair hf hg)
@[fun_prop] theorem list_length_c {β : Type} [Coding β] [Inhabited β] {f : α → List β}
    (hf : Poly f) : Poly (fun x => (f x).length) := Automatic.Poly.comp Automatic.Poly.list_length hf
@[fun_prop] theorem list_range_len_c {β : Type} [Coding β] [Inhabited β] {f : α → List β}
    (hf : Poly f) : Poly (fun x => List.range (f x).length) := Automatic.Poly.comp (f := fun xs : List β => List.range xs.length) Automatic.Poly.list_indices hf
@[fun_prop] theorem list_isEmpty_c {β : Type} [Coding β] {f : α → List β}
    (hf : Poly f) : Poly (fun x => (f x).isEmpty) := Automatic.Poly.comp Automatic.Poly.list_empty hf
end prim
theorem enc_nat_len (n : ℕ) : (enc n).length = n.size := by
  show n.bits.length = n.size
  exact Nat.size_eq_bits_len n
theorem enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.size := by
  show (Signed.encode z).length = _
  simp [Signed.encode, Signed.parts, encodeBool, Nat.size_eq_bits_len]
theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_max_le (a b : ℕ) : (max a b).size ≤ a.size + b.size := by
  rcases max_choice a b with h | h <;> rw [h] <;> omega
theorem enc_int_add_le (x y : ℤ) : (enc (x + y)).length ≤ (enc x).length + (enc y).length := by
  rw [enc_int_len, enc_int_len, enc_int_len]
  have h1 := Nat.size_le_size (Int.natAbs_add_le x y)
  have h2 := size_add_le x.natAbs y.natAbs
  omega
theorem enc_int_mul_le (x y : ℤ) : (enc (x * y)).length ≤ (enc x).length + (enc y).length := by
  rw [enc_int_len, enc_int_len, enc_int_len, Int.natAbs_mul]
  have h2 := size_mul_le x.natAbs y.natAbs
  omega
theorem foldl_add_eq (l : List ℤ) (a : ℤ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring
theorem list_sum_poly : Poly (fun l : List ℤ => l.sum) := by
  have e : (fun l : List ℤ => l.sum) = fun l => (id l).foldl (fun g b => g + b) ((fun _ => (0 : ℤ)) l) := by
    funext l; rw [foldl_add_eq]; simp
  rw [e]
  refine fold_mem (op := fun (_ : List ℤ) (g : ℤ) (b : ℤ) => g + b) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun p : List ℤ × ℤ => p.2) (by fun_prop) 1 ?_
  intro a g b _
  have := enc_int_add_le g b
  simp only at this ⊢
  omega
@[fun_prop] theorem list_sum_c {α : Type} [Coding α] {f : α → List ℤ} (hf : Poly f) :
    Poly (fun x => (f x).sum) := Automatic.Poly.comp list_sum_poly hf
theorem nat_maxfold_poly : Poly (fun l : List ℕ => l.foldl max 0) := by
  have e : (fun l : List ℕ => l.foldl max 0) = fun l => (id l).foldl (fun g b => max g b) ((fun _ => (0 : ℕ)) l) := by
    funext l; rfl
  rw [e]
  refine fold_mem (op := fun (_ : List ℕ) (g : ℕ) (b : ℕ) => max g b) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun p : List ℕ × ℕ => p.2) (by fun_prop) 1 ?_
  intro a g b _
  simp only [enc_nat_len]
  have := size_max_le g b
  omega
@[fun_prop] theorem nat_maxfold_c {α : Type} [Coding α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun x => (f x).foldl max 0) := Automatic.Poly.comp nat_maxfold_poly hf
theorem rep_mul_eq {β : Type} (c : ℕ) (l : List β) {γ : Type} (v : γ) :
    List.replicate (c * l.length) v = (List.range c).flatMap (fun _ => l.map (fun _ => v)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, List.replicate_add, ih, List.range_succ, List.flatMap_append]
    simp [List.map_const']
section rep
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ] [Inhabited β] [Inhabited γ]
@[fun_prop] theorem rep_len_c {k : α → List β} {g : α → γ} (hk : Poly k) (hg : Poly g) :
    Poly (fun x => List.replicate (k x).length (g x)) := by
  have e : (fun x => List.replicate (k x).length (g x)) = fun x => (k x).map (fun _ => g x) := by
    funext x; simp [List.map_const']
  rw [e]; fun_prop
@[fun_prop] theorem rep_mul_len_c (c : ℕ) {k : α → List β} {g : α → γ} (hk : Poly k) (hg : Poly g) :
    Poly (fun x => List.replicate (c * (k x).length) (g x)) := by
  have e : (fun x => List.replicate (c * (k x).length) (g x)) =
      fun x => (List.range c).flatMap (fun _ => (k x).map (fun _ => g x)) := by
    funext x; exact rep_mul_eq c (k x) (g x)
  rw [e]; fun_prop
@[fun_prop] theorem zeros_len_c {k : α → List β} (hk : Poly k) :
    Poly (fun x => zerosL (k x).length) := by unfold zerosL; fun_prop
@[fun_prop] theorem zeros_mul_len_c (c : ℕ) {k : α → List β} (hk : Poly k) :
    Poly (fun x => zerosL (c * (k x).length)) := by unfold zerosL; fun_prop
@[fun_prop] theorem unitRow_c {k : α → List β} {r : α → ℕ} {s : α → ℤ}
    (hk : Poly k) (hr : Poly r) (hs : Poly s) :
    Poly (fun x => unitRow (k x).length (r x) (s x)) := by unfold unitRow; fun_prop
end rep
section arith
variable {α : Type} [Coding α]
@[fun_prop] theorem vadd_c {f g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => vadd (f x) (g x)) := by unfold vadd; fun_prop
@[fun_prop] theorem vsub_c {f g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => vsub (f x) (g x)) := by unfold vsub; fun_prop
@[fun_prop] theorem smulL_c {t : α → ℤ} {f : α → List ℤ} (ht : Poly t) (hf : Poly f) :
    Poly (fun x => smulL (t x) (f x)) := by unfold smulL; fun_prop
@[fun_prop] theorem dotL_c {f g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => dotL (f x) (g x)) := by unfold dotL; fun_prop
@[fun_prop] theorem mvL_c {f : α → List (List ℤ)} {g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => mvL (f x) (g x)) := by unfold mvL; fun_prop
@[fun_prop] theorem sumAbs_c {f : α → List ℤ} (hf : Poly f) :
    Poly (fun x => sumAbs (f x)) := by unfold sumAbs; fun_prop
@[fun_prop] theorem boxOK_c {f g h : α → List ℤ} (hf : Poly f) (hg : Poly g) (hh : Poly h) :
    Poly (fun x => boxOK (f x) (g x) (h x)) := by unfold boxOK; fun_prop
@[fun_prop] theorem boxNonempty_c {f g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => boxNonempty (f x) (g x)) := by unfold boxNonempty; fun_prop
@[fun_prop] theorem posL_c {f : α → List ℤ} (hf : Poly f) :
    Poly (fun x => posL (f x)) := by unfold posL; fun_prop
@[fun_prop] theorem negL_c {f : α → List ℤ} (hf : Poly f) :
    Poly (fun x => negL (f x)) := by unfold negL; fun_prop
@[fun_prop] theorem blk_c {k : α → ℕ} {f : α → List ℤ} {i : α → ℕ}
    (hk : Poly k) (hf : Poly f) (hi : Poly i) :
    Poly (fun x => blk (k x) (f x) (i x)) := by unfold blk; fun_prop
@[fun_prop] theorem rangeMax_c {f g : α → List ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => rangeMax (f x) (g x)) := by unfold rangeMax; fun_prop
end arith
section inst
variable {α : Type} [Coding α]
@[fun_prop] theorem K_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).K) := by
  unfold Inst.K; fun_prop
@[fun_prop] theorem n_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).n) := by
  unfold Inst.n; fun_prop
@[fun_prop] theorem Bs_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).Bs) := by
  unfold Inst.Bs; fun_prop
@[fun_prop] theorem Ds_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).Ds) := by
  unfold Inst.Ds; fun_prop
@[fun_prop] theorem b_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).b) := by
  unfold Inst.b; fun_prop
@[fun_prop] theorem c_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).c) := by
  unfold Inst.c; fun_prop
@[fun_prop] theorem lo_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).lo) := by
  unfold Inst.lo; fun_prop
@[fun_prop] theorem hi_c {f : α → Inst} (hf : Poly f) : Poly (fun x => (f x).hi) := by
  unfold Inst.hi; fun_prop
def kU (I : Inst) : List Unit := (I.b.take I.K).map (fun _ => ())
def nU (I : Inst) : List Unit := (I.Bs.take I.n).map (fun _ => ())
theorem kc_eq (I : Inst) : I.Kc = (kU I).length := by
  simp [kU, Inst.Kc]
theorem nc_eq (I : Inst) : I.nc = (nU I).length := by
  simp [nU, Inst.nc]
@[fun_prop] theorem kU_c {f : α → Inst} (hf : Poly f) : Poly (fun x => kU (f x)) := by
  unfold kU; fun_prop
@[fun_prop] theorem nU_c {f : α → Inst} (hf : Poly f) : Poly (fun x => nU (f x)) := by
  unfold nU; fun_prop
@[fun_prop] theorem list_getD_c {β : Type} [Coding β] {f : α → List β} {i : α → ℕ} (d : β)
    (hf : Poly f) (hi : Poly i) : Poly (fun x => (f x).getD (i x) d) := by
  simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem maxEntryL_c {f : α → Inst} (hf : Poly f) : Poly (fun x => maxEntryL (f x)) := by
  have e : (fun x => maxEntryL (f x)) = fun x =>
      (((((f x).Bs ++ (f x).Ds).flatMap id).flatMap id).map Int.natAbs).foldl max 0 := by
    funext x; unfold maxEntryL; rw [List.foldl_map]
  rw [e]; fun_prop
@[fun_prop] theorem wL_c {f : α → Inst} (hf : Poly f) : Poly (fun x => wL (f x)) := by
  unfold wL; fun_prop
@[fun_prop] theorem slackBound_c {f : α → Inst} (hf : Poly f) :
    Poly (fun x => slackBound (f x)) := by
  unfold slackBound; fun_prop
end inst
def powF (x : ℕ) (l : List Unit) : ℕ := l.foldl (fun acc _ => acc * x) 1
theorem foldl_mulc (x : ℕ) (l : List Unit) (a : ℕ) :
    l.foldl (fun acc _ => acc * x) a = a * x ^ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
theorem powF_eq (x : ℕ) (l : List Unit) : powF x l = x ^ l.length := by
  rw [powF, foldl_mulc]; ring
theorem powF_poly : Poly (fun p : ℕ × List Unit => powF p.1 p.2) := by
  unfold powF
  refine fold_mem (op := fun (p : ℕ × List Unit) (g : ℕ) (_ : Unit) => g * p.1) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun q : (ℕ × List Unit) × Unit => q.1.1) (by fun_prop) 1 ?_
  intro a g b _
  simp only [enc_nat_len]
  have := size_mul_le g a.1
  omega
@[fun_prop] theorem powF_c {α : Type} [Coding α] {f : α → ℕ} {l : α → List Unit}
    (hf : Poly f) (hl : Poly l) : Poly (fun x => powF (f x) (l x)) :=
  Automatic.Poly.comp powF_poly (Automatic.Poly.pair hf hl)
def gbW (l : List Unit) (Δ : ℕ) : ℕ :=
  powF (2 * l.length * (l.length * Δ * (l.length * powF (2 * l.length * Δ + 1) l)) + 1) l *
    (l.length * powF (2 * l.length * Δ + 1) l)
theorem gbW_eq (l : List Unit) (Δ : ℕ) : gbW l Δ = graverBound l.length Δ := by
  simp only [gbW, graverBound, g1, powF_eq]
@[fun_prop] theorem gbW_c {α : Type} [Coding α] {l : α → List Unit} {d : α → ℕ}
    (hl : Poly l) (hd : Poly d) : Poly (fun x => gbW (l x) (d x)) := by
  unfold gbW; fun_prop
theorem gOf_eq (I : Inst) : gOf I = gbW (kU I ++ kU I ++ kU I) (maxEntryL I + 1) := by
  rw [gbW_eq, gOf, kc_eq]; simp; ring_nf
@[fun_prop] theorem gOf_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => gOf (f x)) := by
  simp only [gOf_eq]; fun_prop
def pw2 (l : List Bool) : ℤ := l.foldl (fun acc _ => 2 * acc) 1
theorem foldl_two (l : List Bool) (a : ℤ) :
    l.foldl (fun acc _ => 2 * acc) a = a * 2 ^ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
theorem pw2_poly : Poly pw2 := by
  have e : pw2 = fun l => (id l).foldl (fun g (_ : Bool) => 2 * g) ((fun _ => (1 : ℤ)) l) := by
    funext l; rfl
  rw [e]
  refine fold_mem (op := fun (_ : List Bool) (g : ℤ) (_ : Bool) => 2 * g) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun q : List Bool × Bool => q.2) (by fun_prop) 5 ?_
  intro a g b _
  have h := enc_int_mul_le 2 g
  have h2 : (enc (2 : ℤ)).length = 5 := by rw [enc_int_len]; decide
  have h3 : (enc b).length = 1 := rfl
  simp only at h ⊢
  omega
theorem powsL_eq (R : ℕ) :
    powsL R = (List.range (true :: R.bits).length).map (fun j => pw2 ((true :: R.bits).take j)) := by
  unfold powsL
  have hs : Nat.size R + 1 = (true :: R.bits).length := by
    simp [Nat.size_eq_bits_len]
  rw [hs]
  apply List.map_congr_left
  intro j hj
  rw [pw2, foldl_two, List.length_take]
  simp only [List.mem_range] at hj
  rw [min_eq_left hj.le]; ring
@[fun_prop] theorem powsL_c {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => powsL (f x)) := by
  simp only [powsL_eq]
  have := pw2_poly
  fun_prop
theorem flatMap_const_len {β γ δ : Type} (f : List δ) :
    ∀ (L : List β) (M : List γ), L.length = M.length →
      L.flatMap (fun _ => f) = M.flatMap (fun _ => f)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: L, _ :: M, h => by
    simp only [List.flatMap_cons]
    rw [flatMap_const_len f L M (by simpa using h)]
theorem flatMap_const_length {β δ : Type} (A : List β) (B : List δ) :
    (A.flatMap fun _ => B).length = A.length * B.length := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; ring
def itersW (L : List Unit) (G W : ℕ) (pad : List Unit) : List Unit :=
  L.flatMap fun _ => (pad.take (G + 1)).flatMap fun _ => (true :: W.bits).map (fun _ => ())
theorem itersW_eq (L : List Unit) (N G W : ℕ) (pad : List Unit) (h : L.length = 2 * N) :
    itersL N G W pad = itersW L G W pad := by
  unfold itersL itersW
  have hr : List.replicate (Nat.size W + 1) () = (true :: W.bits).map (fun _ => ()) := by
    rw [List.map_const']; simp [Nat.size_eq_bits_len]
  rw [hr]
  exact flatMap_const_len _ _ _ (by simp [h])
@[fun_prop] theorem itersW_c {α : Type} [Coding α] {L : α → List Unit} {G W : α → ℕ}
    {pad : α → List Unit} (hL : Poly L) (hG : Poly G) (hW : Poly W) (hp : Poly pad) :
    Poly (fun x => itersW (L x) (G x) (W x) (pad x)) := by
  unfold itersW; fun_prop
theorem bestOf_poly : Poly bestOf := by
  have e : bestOf = fun tries => (id tries).foldl
      (fun (acc : ℤ × (ℤ × List ℤ)) (t : ℤ × (ℤ × List ℤ)) =>
        if decide (t.1 * t.2.1 < acc.1 * acc.2.1) then t else acc)
      ((fun _ => ((0 : ℤ), ((0 : ℤ), ([] : List ℤ)))) tries) := by
    funext tries; unfold bestOf; simp
  rw [e]
  refine fold_mem (op := fun (_ : List (ℤ × (ℤ × List ℤ))) (acc : ℤ × (ℤ × List ℤ))
      (t : ℤ × (ℤ × List ℤ)) => if decide (t.1 * t.2.1 < acc.1 * acc.2.1) then t else acc)
    ?_ (by fun_prop) (by fun_prop) (fun q : List (ℤ × (ℤ × List ℤ)) × (ℤ × (ℤ × List ℤ)) => q.2)
    (by fun_prop) 1 ?_
  · exact Automatic.Poly.ite (by fun_prop) (by fun_prop) (by fun_prop)
  · intro a g b _
    simp only
    split <;> omega
@[fun_prop] theorem bestOf_c {α : Type} [Coding α] {f : α → List (ℤ × (ℤ × List ℤ))}
    (hf : Poly f) : Poly (fun x => bestOf (f x)) := Automatic.Poly.comp bestOf_poly hf
theorem natAbs_le_of_between {lo z hi : ℤ} (h1 : lo ≤ z) (h2 : z ≤ hi) :
    z.natAbs ≤ lo.natAbs + hi.natAbs := by
  have : (z.natAbs : ℤ) ≤ (lo.natAbs : ℤ) + (hi.natAbs : ℤ) := by
    simp only [Int.natCast_natAbs]
    rw [abs_le]
    constructor
    · have := neg_abs_le lo; have := abs_nonneg hi; linarith
    · have := le_abs_self hi; have := abs_nonneg lo; linarith
  exact_mod_cast this
theorem enc_box_le : ∀ (lo hi z : List ℤ), z.length = lo.length → hi.length = lo.length →
    (∀ p ∈ lo.zip (hi.zip z), p.1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1) →
    (enc z).length ≤ (enc lo).length + (enc hi).length
  | [], _, [], _, _, _ => by simp [enc_nil_len]
  | [], _, _ :: _, h, _, _ => by simp at h
  | _ :: _, _, [], h, _, _ => by simp at h
  | _ :: _, [], _ :: _, _, h, _ => by simp at h
  | a :: lo, b :: hi, c :: z, h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have hh := h3 (a, (b, c)) (by simp)
    simp only at hh
    have ih := enc_box_le lo hi z h1 h2 (fun p hp => h3 p (by simp [hp]))
    rw [enc_cons_len, enc_cons_len, enc_cons_len, enc_int_len, enc_int_len, enc_int_len]
    have := Nat.size_le_size (natAbs_le_of_between hh.1 hh.2)
    have := size_add_le a.natAbs b.natAbs
    omega
theorem boxOK_spec {lo hi z : List ℤ} (h : boxOK lo hi z = true) :
    z.length = lo.length ∧ hi.length = lo.length ∧
      ∀ p ∈ lo.zip (hi.zip z), p.1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 := by
  unfold boxOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  refine ⟨h.1.1, h.1.2, fun p hp => ?_⟩
  have := h.2 p hp
  simpa using this
theorem enc_fst_le {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.1).length ≤ (enc x).length := by
  obtain ⟨u, v⟩ := x
  show (enc u).length ≤ _
  rw [enc_pair_len]; omega
theorem enc_snd_le {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x.2).length ≤ (enc x).length := by
  obtain ⟨u, v⟩ := x
  show (enc v).length ≤ _
  rw [enc_pair_len]; omega
theorem enc_lo_le (I : Inst) : (enc I.lo).length ≤ (enc I).length := by
  unfold Inst.lo
  refine (enc_fst_le _).trans ?_
  exact (enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans
    ((enc_snd_le _).trans (enc_snd_le _)))))
theorem enc_hi_le (I : Inst) : (enc I.hi).length ≤ (enc I).length := by
  unfold Inst.hi
  refine (enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans
    ((enc_snd_le _).trans ((enc_snd_le _).trans (enc_snd_le _))))))
abbrev LoopIn := Inst × ℕ × List Unit × List ℤ × List Unit × List ℤ
theorem augRound_cases (bs : BS) (I : Inst) (G : ℕ) (pad : List Unit) (pows z : List ℤ) :
    augRound bs I G pad pows z = z ∨ boxOK I.lo I.hi (augRound bs I G pad pows z) = true := by
  unfold augRound
  simp only
  split
  · right
    rename_i h
    simp only [Bool.and_eq_true] at h
    exact h.2
  · left; rfl
section loop
variable (bs : Inst × List ℤ × ℤ × ℕ × List Unit → ℤ × List ℤ) (hbs : Poly bs)
include hbs
theorem augRound_poly :
    Poly (fun q : LoopIn × (List ℤ × Unit) =>
      augRound bs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.2.1) := by
  unfold augRound
  simp only
  fun_prop
theorem augLoop_poly :
    Poly (fun p : LoopIn => augLoop bs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold augLoop
  refine FptBridge.poly_foldl (op := fun (p : LoopIn) (z : List ℤ) (_ : Unit) =>
      augRound bs p.1 p.2.1 p.2.2.1 p.2.2.2.1 z) (augRound_poly bs hbs) (by fun_prop) (by fun_prop)
    (3 * Polynomial.X) ?_
  intro a pre suf _
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  have inv : ∀ (l : List Unit) (z : List ℤ), (z = a.2.2.2.2.2 ∨ boxOK a.1.lo a.1.hi z = true) →
      (l.foldl (fun z _ => augRound bs a.1 a.2.1 a.2.2.1 a.2.2.2.1 z) z = a.2.2.2.2.2 ∨
        boxOK a.1.lo a.1.hi (l.foldl (fun z _ => augRound bs a.1 a.2.1 a.2.2.1 a.2.2.2.1 z) z)
          = true) := by
    intro l
    induction l with
    | nil => intro z hz; exact hz
    | cons u l ih =>
      intro z hz
      rw [List.foldl_cons]
      apply ih
      rcases augRound_cases bs a.1 a.2.1 a.2.2.1 a.2.2.2.1 z with h | h
      · rw [h]; exact hz
      · exact Or.inr h
  have hlo : (enc a.1.lo).length ≤ (enc a).length := (enc_lo_le _).trans (enc_fst_le _)
  have hhi : (enc a.1.hi).length ≤ (enc a).length := (enc_hi_le _).trans (enc_fst_le _)
  have hz0 : (enc a.2.2.2.2.2).length ≤ (enc a).length :=
    (enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans ((enc_snd_le _).trans
      (enc_snd_le _))))
  rcases inv pre a.2.2.2.2.2 (Or.inl rfl) with h | h
  · rw [h]; omega
  · obtain ⟨h1, h2, h3⟩ := boxOK_spec h
    have := enc_box_le _ _ _ h1 h2 h3
    omega
end loop
@[fun_prop] theorem augLoop_c (bs : Inst × List ℤ × ℤ × ℕ × List Unit → ℤ × List ℤ)
    (hbs : Automatic.Poly bs) {α : Type} [Coding α] {fI : α → Inst}
    {fG : α → ℕ} {fp : α → List Unit} {fw : α → List ℤ} {fi : α → List Unit} {fz : α → List ℤ}
    (hI : Automatic.Poly fI) (hG : Automatic.Poly fG) (hp : Automatic.Poly fp)
    (hw : Automatic.Poly fw) (hi : Automatic.Poly fi) (hz : Automatic.Poly fz) :
    Automatic.Poly (fun x => augLoop bs (fI x) (fG x) (fp x) (fw x) (fi x) (fz x)) := by
  have h := augLoop_poly bs hbs
  have hg : Automatic.Poly (fun x => ((fI x, fG x, fp x, fw x, fi x, fz x) : LoopIn)) := by
    fun_prop
  exact Automatic.Poly.comp (f := fun p : LoopIn => augLoop bs p.1 p.2.1 p.2.2.1 p.2.2.2.1
    p.2.2.2.2.1 p.2.2.2.2.2) (g := fun x => ((fI x, fG x, fp x, fw x, fi x, fz x) : LoopIn)) h hg
section aux
variable {α β : Type} [Coding α] [Coding β] [Inhabited β]
@[fun_prop] theorem zeroRows_c (c : ℕ) {k : α → List β} (hk : Poly k) :
    Poly (fun x => zeroRows (k x).length (c * (k x).length)) := by
  unfold zeroRows; fun_prop
@[fun_prop] theorem auxB_c {k : α → List β} {B : α → List (List ℤ)} (hk : Poly k) (hB : Poly B) :
    Poly (fun x => auxB (k x).length (B x)) := by
  unfold auxB; fun_prop
@[fun_prop] theorem auxD_c {k : α → List β} {B : α → List (List ℤ)} (hk : Poly k) (hB : Poly B) :
    Poly (fun x => auxD (k x).length (B x)) := by
  unfold auxD; fun_prop
@[fun_prop] theorem auxBn_c {k : α → List β} (hk : Poly k) :
    Poly (fun x => auxBn (k x).length) := by
  unfold auxBn; fun_prop
@[fun_prop] theorem projL_c {k n : α → List β} {z : α → List ℤ} (hk : Poly k) (hn : Poly n)
    (hz : Poly z) : Poly (fun x => projL (k x).length (n x).length (z x)) := by
  unfold projL; fun_prop
end aux
@[fun_prop] theorem auxInst_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => auxInst (f x)) := by
  simp only [auxInst, kc_eq, nc_eq]
  fun_prop
theorem enc_vadd_le : ∀ (a b : List ℤ), (enc (vadd a b)).length ≤ (enc a).length + 2 * (enc b).length
  | [], _ => by simp [vadd, enc_nil_len]
  | _ :: _, [] => by simp [vadd, enc_nil_len]
  | x :: a, y :: b => by
    have ih := enc_vadd_le a b
    have h := enc_int_add_le x y
    simp only [vadd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [enc_cons_len, enc_cons_len, enc_cons_len]
    omega
theorem res0fold_poly : Poly (fun I : Inst =>
    (List.range (nU I).length).foldl
      (fun acc i => vadd acc (mvL (I.Bs.getD i []) (blk (kU I).length I.lo i)))
      (zerosL (kU I).length)) := by
  refine fold_mem (op := fun (I : Inst) (acc : List ℤ) (i : ℕ) =>
      vadd acc (mvL (I.Bs.getD i []) (blk (kU I).length I.lo i))) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun q : Inst × ℕ => mvL (q.1.Bs.getD q.2 []) (blk (kU q.1).length q.1.lo q.2))
    (by fun_prop) 2 ?_
  intro a g b _
  have := enc_vadd_le g (mvL (a.Bs.getD b []) (blk (kU a).length a.lo b))
  simp only
  omega
@[fun_prop] theorem res0_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => res0 (f x)) := by
  simp only [res0, kc_eq, nc_eq]
  have := Automatic.Poly.comp res0fold_poly hf
  fun_prop
@[fun_prop] theorem resI_c {α : Type} [Coding α] {f : α → Inst} {i : α → ℕ} (hf : Poly f)
    (hi : Poly i) : Poly (fun x => resI (f x) (i x)) := by
  simp only [resI, kc_eq]
  fun_prop
@[fun_prop] theorem auxStart_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => auxStart (f x)) := by
  simp only [auxStart, kc_eq, nc_eq]
  fun_prop
def L1 (I : Inst) : List Unit :=
  (kU I ++ kU I ++ kU I ++ kU I ++ kU I ++ kU I).flatMap (fun _ => () :: nU I)
def L2 (I : Inst) : List Unit := (kU I ++ kU I).flatMap (fun _ => nU I)
theorem iters1_eq (I : Inst) (G W : ℕ) (pad : List Unit) :
    itersL (3 * I.Kc * (I.nc + 1)) G W pad = itersW (L1 I) G W pad := by
  apply itersW_eq
  rw [L1, flatMap_const_length, kc_eq, nc_eq]
  simp only [List.length_append, List.length_cons]
  ring
theorem iters2_eq (I : Inst) (G W : ℕ) (pad : List Unit) :
    itersL (I.Kc * I.nc) G W pad = itersW (L2 I) G W pad := by
  apply itersW_eq
  rw [L2, flatMap_const_length, kc_eq, nc_eq]
  simp only [List.length_append]
  ring
@[fun_prop] theorem L1_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => L1 (f x)) := by unfold L1; fun_prop
@[fun_prop] theorem L2_c {α : Type} [Coding α] {f : α → Inst} (hf : Poly f) :
    Poly (fun x => L2 (f x)) := by unfold L2; fun_prop
theorem solve_poly_aux (bs : Inst × List ℤ × ℤ × ℕ × List Unit → ℤ × List ℤ)
    (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x : Inst × List Unit => solveL bs x.1 x.2) := by
  simp only [solveL]
  simp only [iters1_eq, iters2_eq]
  simp only [kc_eq, nc_eq]
  fun_prop
theorem solve_poly' (bs : BS) (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x : Inst × List Unit => solveL bs x.1 x.2) :=
  solve_poly_aux bs hbs
end FourBlockIP350.NF.POLY


