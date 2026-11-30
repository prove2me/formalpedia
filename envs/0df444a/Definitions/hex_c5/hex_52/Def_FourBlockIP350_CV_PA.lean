-- Prove2me | Definitions.hex_c5.hex_52.Def_FourBlockIP350_CV_PA
-- name    : FourBlockIP350_CV_PA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:22.65265+00:00
-- url     : https://prove2.me/theorems/c552900e-b7ff-4861-8735-c2729dfb7960
-- title:
--   Convic minimization: polynomial-time building blocks
-- statement:
--   Polynomial-time bounds for the building blocks of the convic minimization algorithm: accessors, vector and matrix helpers, the rational constants, the shallow-cut update, and the per-step operations. These are stated in the `Automatic.Poly` calculus. The output sizes are bounded through the size invariant $\mathrm{Good}$.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
import Definitions.hex_28.hex_83.Def_FourBlockIP350_NF_PPoly
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV
theorem pcongr {α β : Type} [Coding α] [Coding β] {f g : α → β} (h : Poly f) (e : ∀ x, f x = g x) :
    Poly g := by
  have : f = g := funext e
  exact this ▸ h
section prim
variable {α : Type} [Coding α]
@[fun_prop] theorem q_add_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Automatic.Poly.comp Automatic.Poly.rat_add (Automatic.Poly.pair hf hg)
@[fun_prop] theorem q_sub_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Automatic.Poly.comp Automatic.Poly.rat_sub (Automatic.Poly.pair hf hg)
@[fun_prop] theorem q_mul_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Automatic.Poly.comp Automatic.Poly.rat_mul (Automatic.Poly.pair hf hg)
@[fun_prop] theorem q_div_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Automatic.Poly.comp Automatic.Poly.rat_div (Automatic.Poly.pair hf hg)
@[fun_prop] theorem q_neg_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => -f x) :=
  Automatic.Poly.comp Automatic.Poly.rat_neg hf
@[fun_prop] theorem q_ofInt_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => ((f x : ℤ) : ℚ)) :=
  Automatic.Poly.comp Automatic.Poly.rat_ofInt hf
@[fun_prop] theorem q_ofNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => ((f x : ℕ) : ℚ)) :=
  Automatic.Poly.comp Automatic.Poly.rat_ofNat hf
@[fun_prop] theorem q_num_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => (f x).num) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.ratNum) hf
@[fun_prop] theorem q_den_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => (f x).den) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.ratDen) hf
@[fun_prop] theorem q_sum_c {f : α → List ℚ} (hf : Poly f) : Poly (fun x => (f x).sum) :=
  Automatic.Poly.comp QMCNumericRuntime.rationalSum_poly hf
@[fun_prop] theorem nat_div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.natDiv) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.natMod) (Automatic.Poly.pair hf hg)
theorem int_div_nat_eq (x : ℤ) (M : ℕ) :
    x / (M : ℤ) = if decide (x < 0) then -((((-x).toNat + M - 1) / M : ℕ) : ℤ)
      else ((x.toNat / M : ℕ) : ℤ) := by
  by_cases hx : x < 0
  · simp only [hx, decide_true, if_true]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
      have hr0 := Int.emod_nonneg x hMz
      have hr1 := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
      have hq := Int.mul_ediv_add_emod x (M : ℤ)
      set q := x / (M : ℤ)
      set r := x % (M : ℤ)
      have hn : (((-x).toNat + M - 1 : ℕ) : ℤ) = (M - 1 - r) + (M : ℤ) * (-q) := by
        have h1 : (((-x).toNat : ℕ) : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have h2 : 1 ≤ (-x).toNat + M := by omega
        push_cast [h2]
        rw [h1]; linarith
      have : ((((-x).toNat + M - 1) / M : ℕ) : ℤ) = -q := by
        rw [Int.natCast_div, hn, Int.add_mul_ediv_left _ _ hMz,
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]
        simp
      rw [this]; ring
  · simp only [hx, decide_false]
    have : (0 : ℤ) ≤ x := by omega
    rw [show x = ((x.toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg this).symm]
    simp only [Int.toNat_natCast]
    exact (Int.natCast_div _ _).symm
@[fun_prop] theorem int_div_nat_c {f : α → ℤ} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / ((g x : ℕ) : ℤ)) := by
  simp only [int_div_nat_eq]
  exact Automatic.Poly.ite (by fun_prop) (by fun_prop) (by fun_prop)
theorem int_div2_c {f : α → ℤ} (hf : Poly f) : Poly (fun x => f x / 2) := by
  have h := int_div_nat_c hf (Automatic.Poly.const (2 : ℕ))
  exact pcongr h (fun x => by norm_num)
theorem floor_eq (q : ℚ) : ⌊q⌋ = q.num / ((q.den : ℕ) : ℤ) := Rat.floor_def'
@[fun_prop] theorem q_floor_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => ⌊f x⌋) := by
  simp only [floor_eq]; fun_prop
@[fun_prop] theorem q_ceil_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => ⌈f x⌉) := by
  have h : Poly (fun x => -⌊-f x⌋) := by fun_prop
  exact pcongr h (fun x => by rw [Int.floor_neg, neg_neg])
@[fun_prop] theorem rnd_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => rnd (f x)) := by
  unfold rnd; fun_prop
@[fun_prop] theorem q_abs_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => |f x|) := by
  have h : Poly (fun x => if f x < 0 then -f x else f x) :=
    Automatic.Poly.ite_prop (by fun_prop) (by fun_prop) hf
  refine pcongr h (fun x => ?_)
  split_ifs with h1
  · exact (abs_of_neg h1).symm
  · exact (abs_of_nonneg (not_lt.mp h1)).symm
theorem q_pow_c (k : ℕ) {f : α → ℚ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => exact pcongr (Automatic.Poly.const (1 : ℚ)) (fun x => by simp)
  | succ k ih => exact pcongr (q_mul_c ih hf) (fun x => by rw [pow_succ])
theorem nat_pow_c (k : ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => exact pcongr (Automatic.Poly.const (1 : ℕ)) (fun x => by simp)
  | succ k ih => exact pcongr (nat_mul_c ih hf) (fun x => by rw [pow_succ])
theorem int_pow_c (k : ℕ) {f : α → ℤ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => exact pcongr (Automatic.Poly.const (1 : ℤ)) (fun x => by simp)
  | succ k ih => exact pcongr (int_mul_c ih hf) (fun x => by rw [pow_succ])
@[fun_prop] theorem nat_size_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => (f x).size) := by
  have h : Poly (fun x => (f x).bits.length) := by fun_prop
  exact pcongr h (fun x => Nat.size_eq_bits_len _)
theorem zpow2_c {k : α → ℕ} {L : α → List Bool} (hk : Poly k) (hL : Poly L)
    (hb : ∀ x, k x ≤ (L x).length) : Poly (fun x => (2 : ℤ) ^ (k x)) := by
  have h : Poly (fun x => pw2 ((L x).take (k x))) := Automatic.Poly.comp pw2_poly (by fun_prop)
  refine pcongr h (fun x => ?_)
  rw [pw2, foldl_two, List.length_take, min_eq_left (hb x)]; ring
theorem npow2_c {k : α → ℕ} {L : α → List Bool} (hk : Poly k) (hL : Poly L)
    (hb : ∀ x, k x ≤ (L x).length) : Poly (fun x => (2 : ℕ) ^ (k x)) := by
  have h : Poly (fun x => ((2 : ℤ) ^ (k x)).toNat) := int_toNat_c (zpow2_c hk hL hb)
  refine pcongr h (fun x => ?_)
  rw [show (2 : ℤ) ^ k x = (((2 : ℕ) ^ k x : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
theorem qpow2_c {k : α → ℕ} {L : α → List Bool} (hk : Poly k) (hL : Poly L)
    (hb : ∀ x, k x ≤ (L x).length) : Poly (fun x => (2 : ℚ) ^ (k x)) := by
  have h : Poly (fun x => (((2 : ℤ) ^ (k x) : ℤ) : ℚ)) := q_ofInt_c (zpow2_c hk hL hb)
  exact pcongr h (fun x => by push_cast; rfl)
theorem pow2Q_c {e : α → ℤ} {L : α → List Bool} (he : Poly e) (hL : Poly L)
    (hb : ∀ x, (e x).natAbs ≤ (L x).length) : Poly (fun x => pow2Q (e x)) := by
  unfold pow2Q
  have h1 : Poly (fun x => (2 : ℚ) ^ (e x).toNat) :=
    qpow2_c (by fun_prop) hL (fun x => le_trans (by omega) (hb x))
  have h2 : Poly (fun x => (2 : ℚ) ^ (-e x).toNat) :=
    qpow2_c (by fun_prop) hL (fun x => le_trans (by omega) (hb x))
  exact Automatic.Poly.ite_prop (by fun_prop) h1 (by fun_prop)
theorem foldl_fact (l : ℕ) (a : ℕ) :
    (List.range l).foldl (fun acc i => acc * (i + 1)) a = a * l.factorial := by
  induction l generalizing a with
  | zero => simp
  | succ l ih => rw [List.range_succ, List.foldl_append, ih]; simp [Nat.factorial_succ]; ring
theorem fact_poly {γ : Type} [Coding γ] [Inhabited γ] :
    Poly (fun l : List γ => (List.range l.length).foldl (fun acc i => acc * (i + 1)) 1) := by
  refine fold_mem (op := fun (_ : List γ) (g : ℕ) (i : ℕ) => g * (i + 1)) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun q : List γ × ℕ => q.2) (by fun_prop) 2 ?_
  intro a g b _
  simp only [enc_nat_len]
  have h1 := size_mul_le g (b + 1)
  have h2 := size_add_le b 1
  have h3 : (1 : ℕ).size = 1 := by decide
  omega
theorem fact_c {γ : Type} [Coding γ] [Inhabited γ] {L : α → List γ} (hL : Poly L) :
    Poly (fun x => (L x).length.factorial) := by
  have h := Automatic.Poly.comp (fact_poly (γ := γ)) hL
  exact pcongr h (fun x => by simp only [foldl_fact, one_mul])
theorem nat_prod_poly : Poly (fun l : List ℕ => l.prod) := by
  have e : (fun l : List ℕ => l.prod) = fun l => (id l).foldl (fun g b => g * b) ((fun _ => (1 : ℕ)) l) := by
    funext l; simp [List.prod_eq_foldl]
  rw [e]
  refine fold_mem (op := fun (_ : List ℕ) (g : ℕ) (b : ℕ) => g * b) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun p : List ℕ × ℕ => p.2) (by fun_prop) 1 ?_
  intro a g b _
  simp only [enc_nat_len]
  have := size_mul_le g b
  omega
@[fun_prop] theorem nat_prod_c {f : α → List ℕ} (hf : Poly f) : Poly (fun x => (f x).prod) :=
  Automatic.Poly.comp nat_prod_poly hf
end prim
section lists
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ] [Inhabited β] [Inhabited γ]
theorem zipWith_eq {δ : Type} (f : β → γ → δ) (a : List β) (b : List γ) :
    List.zipWith f a b = (a.zip b).map (fun p => f p.1 p.2) := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b with
    | nil => simp
    | cons y b => simp [ih]
theorem any_eq (l : List β) (p : β → Bool) : l.any p = decide (l.findIdx p < l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.any_cons, List.findIdx_cons, ih]
    cases h : p a <;> simp
@[fun_prop] theorem list_any_c {f : α → List β} {p : α → β → Bool}
    (hp : Poly (fun y : α × β => p y.1 y.2)) (hf : Poly f) : Poly (fun x => (f x).any (p x)) := by
  simp only [any_eq]
  have h1 : Poly (fun x => (f x).findIdx (p x)) := Automatic.Poly.list_findIdx hp hf
  fun_prop
theorem all_eq (l : List β) (p : β → Bool) : l.all p = !(l.any (fun a => !p a)) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.all_cons, List.any_cons, ih]; cases p a <;> simp
@[fun_prop] theorem list_all_c {f : α → List β} {p : α → β → Bool}
    (hp : Poly (fun y : α × β => p y.1 y.2)) (hf : Poly f) : Poly (fun x => (f x).all (p x)) := by
  simp only [all_eq]
  have : Poly (fun y : α × β => !p y.1 y.2) := by fun_prop
  have h := list_any_c (p := fun x a => !p x a) this hf
  fun_prop
theorem headD_eq (l : List β) (d : β) : l.headD d = l.head?.getD d := by cases l <;> rfl
@[fun_prop] theorem list_headD_c (d : β) {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).headD d) := by
  simp only [headD_eq]; exact Automatic.Poly.list_head_comp d hf
@[fun_prop] theorem list_tail_c {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).tail) :=
  Automatic.Poly.comp Automatic.Poly.list_tail hf
theorem flatten_eq (l : List (List β)) : l.flatten = l.flatMap id := by
  simp [List.flatMap]
@[fun_prop] theorem list_flatten_c {f : α → List (List β)} (hf : Poly f) :
    Poly (fun x => (f x).flatten) := by
  simp only [flatten_eq]
  exact Automatic.Poly.list_flatMap (f := fun _ (l : List β) => id l) Automatic.Poly.snd hf
@[fun_prop] theorem list_zipWith_c {δ : Type} [Coding δ] [Inhabited δ] {h : α → β → γ → δ}
    {f : α → List β} {g : α → List γ}
    (hh : Poly (fun y : α × (β × γ) => h y.1 y.2.1 y.2.2)) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => List.zipWith (h x) (f x) (g x)) := by
  simp only [zipWith_eq]
  exact Automatic.Poly.list_map hh (by fun_prop)
theorem range_cap_c {k : α → ℕ} {L : α → List β} (hk : Poly k) (hL : Poly L) :
    Poly (fun x => List.range (min (k x) (L x).length)) := by
  have h : Poly (fun x => (List.range (L x).length).take (k x)) := by fun_prop
  exact pcongr h (fun x => List.take_range)
end lists
end FourBlockIP350.CV.P
end
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV
section acc
variable {α : Type} [Coding α]
@[fun_prop] theorem sX0_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).X0) := by
  unfold Sec.X0; fun_prop
@[fun_prop] theorem sMc_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).Mc) := by
  unfold Sec.Mc; fun_prop
@[fun_prop] theorem sc_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).c) := by
  unfold Sec.c; fun_prop
@[fun_prop] theorem sB_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).B) := by
  unfold Sec.B; fun_prop
@[fun_prop] theorem sBi_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).Bi) := by
  unfold Sec.Bi; fun_prop
@[fun_prop] theorem sr0_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).r0) := by
  unfold Sec.r0; fun_prop
@[fun_prop] theorem skc_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).kc) := by
  unfold Sec.kc; fun_prop
@[fun_prop] theorem sm_c {f : α → Sec} (hf : Poly f) : Poly (fun x => (f x).m) := by
  unfold Sec.m; fun_prop
theorem srange_m_c {f : α → Sec} (hf : Poly f) : Poly (fun x => List.range (f x).m) := by
  unfold Sec.m; fun_prop
end acc
section vec
variable {α : Type} [Coding α]
@[fun_prop] theorem dotZ_c {f g : α → ZV} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => dotZ (f x) (g x)) := by
  unfold dotZ
  exact list_sum_c (list_zipWith_c (h := fun _ a b => a * b) (by fun_prop) hf hg)
@[fun_prop] theorem dotQ_c {f g : α → QV} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => dotQ (f x) (g x)) := by
  unfold dotQ
  exact q_sum_c (list_zipWith_c (h := fun _ a b => a * b) (by fun_prop) hf hg)
@[fun_prop] theorem vaddZ_c {f g : α → ZV} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => vaddZ (f x) (g x)) := by
  unfold vaddZ; exact list_zipWith_c (h := fun _ a b => a + b) (by fun_prop) hf hg
@[fun_prop] theorem vaddQ_c {f g : α → QV} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => vaddQ (f x) (g x)) := by
  unfold vaddQ; exact list_zipWith_c (h := fun _ a b => a + b) (by fun_prop) hf hg
@[fun_prop] theorem vsubQ_c {f g : α → QV} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => vsubQ (f x) (g x)) := by
  unfold vsubQ; exact list_zipWith_c (h := fun _ a b => a - b) (by fun_prop) hf hg
@[fun_prop] theorem smulZ_c {t : α → ℤ} {f : α → ZV} (ht : Poly t) (hf : Poly f) :
    Poly (fun x => smulZ (t x) (f x)) := by
  unfold smulZ; fun_prop
@[fun_prop] theorem smulQ_c {t : α → ℚ} {f : α → QV} (ht : Poly t) (hf : Poly f) :
    Poly (fun x => smulQ (t x) (f x)) := by
  unfold smulQ; fun_prop
theorem castV_eq (a : ZV) : castV a = a.map (fun x : ℤ => (x : ℚ)) := by
  unfold castV; induction a with
  | nil => rfl
  | cons x a ih => simp_all
@[fun_prop] theorem castV_c {f : α → ZV} (hf : Poly f) : Poly (fun x => castV (f x)) := by
  simp only [castV_eq]; fun_prop
@[fun_prop] theorem mvQ_c {A : α → QM} {v : α → QV} (hA : Poly A) (hv : Poly v) :
    Poly (fun x => mvQ (A x) (v x)) := by
  unfold mvQ; fun_prop
@[fun_prop] theorem mvZ_c {A : α → ZM} {v : α → ZV} (hA : Poly A) (hv : Poly v) :
    Poly (fun x => mvZ (A x) (v x)) := by
  unfold mvZ; fun_prop
@[fun_prop] theorem colQ_c {A : α → QM} {j : α → ℕ} (hA : Poly A) (hj : Poly j) :
    Poly (fun x => colQ (A x) (j x)) := by
  unfold colQ; fun_prop
@[fun_prop] theorem colZ_c {A : α → ZM} {j : α → ℕ} (hA : Poly A) (hj : Poly j) :
    Poly (fun x => colZ (A x) (j x)) := by
  unfold colZ; fun_prop
theorem trQ_c {m : α → ℕ} {A : α → QM} (hr : Poly (fun x => List.range (m x))) (hA : Poly A) :
    Poly (fun x => trQ (m x) (A x)) := by
  unfold trQ; fun_prop
theorem trZ_c {m : α → ℕ} {A : α → ZM} (hr : Poly (fun x => List.range (m x))) (hA : Poly A) :
    Poly (fun x => trZ (m x) (A x)) := by
  unfold trZ; fun_prop
theorem mmQ_c {m : α → ℕ} {A C : α → QM} (hr : Poly (fun x => List.range (m x))) (hA : Poly A)
    (hC : Poly C) : Poly (fun x => mmQ (m x) (A x) (C x)) := by
  unfold mmQ
  have hr' : Poly (fun y : α × List ℚ => List.range (m y.1)) :=
    Automatic.Poly.comp (f := fun x => List.range (m x)) hr Automatic.Poly.fst
  fun_prop
@[fun_prop] theorem addM_c {A C : α → QM} (hA : Poly A) (hC : Poly C) :
    Poly (fun x => addM (A x) (C x)) := by
  unfold addM; exact list_zipWith_c (h := fun _ a b => vaddQ a b) (by fun_prop) hA hC
@[fun_prop] theorem smulM_c {t : α → ℚ} {A : α → QM} (ht : Poly t) (hA : Poly A) :
    Poly (fun x => smulM (t x) (A x)) := by
  unfold smulM; fun_prop
theorem idQ_c {m : α → ℕ} {a : α → ℚ} (hr : Poly (fun x => List.range (m x))) (ha : Poly a) :
    Poly (fun x => idQ (m x) (a x)) := by
  unfold idQ
  have hr' : Poly (fun y : α × ℕ => List.range (m y.1)) :=
    Automatic.Poly.comp (f := fun x => List.range (m x)) hr Automatic.Poly.fst
  fun_prop
theorem idZ_c {m : α → ℕ} (hr : Poly (fun x => List.range (m x))) :
    Poly (fun x => idZ (m x)) := by
  unfold idZ
  have hr' : Poly (fun y : α × ℕ => List.range (m y.1)) :=
    Automatic.Poly.comp (f := fun x => List.range (m x)) hr Automatic.Poly.fst
  fun_prop
@[fun_prop] theorem castM_c {A : α → ZM} (hA : Poly A) : Poly (fun x => castM (A x)) := by
  unfold castM; fun_prop
theorem zerosZ_c {m : α → ℕ} (hr : Poly (fun x => List.range (m x))) :
    Poly (fun x => zerosZ (m x)) := by
  have h : Poly (fun x => (List.range (m x)).map (fun _ => (0 : ℤ))) := by fun_prop
  exact pcongr h (fun x => by simp [zerosZ, List.map_const'])
theorem zerosQ_c {m : α → ℕ} (hr : Poly (fun x => List.range (m x))) :
    Poly (fun x => zerosQ (m x)) := by
  have h : Poly (fun x => (List.range (m x)).map (fun _ => (0 : ℚ))) := by fun_prop
  exact pcongr h (fun x => by simp [zerosQ, List.map_const'])
theorem combZ_c {n : α → ℕ} {Mc : α → ZM} {y : α → ZV} (hr : Poly (fun x => List.range (n x)))
    (hM : Poly Mc) (hy : Poly y) : Poly (fun x => combZ (n x) (Mc x) (y x)) := by
  unfold combZ; fun_prop
@[fun_prop] theorem eraseAt_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    (hl : Poly l) (hi : Poly i) : Poly (fun x => eraseAt (l x) (i x)) := by
  unfold eraseAt; fun_prop
@[fun_prop] theorem minorZ_c {A : α → ZM} {i j : α → ℕ} (hA : Poly A) (hi : Poly i) (hj : Poly j) :
    Poly (fun x => minorZ (A x) (i x) (j x)) := by
  unfold minorZ; fun_prop
theorem adjZ_c {detL : ZM → ℤ} (hdt : Poly detL) {m : α → ℕ} {A : α → ZM}
    (hr : Poly (fun x => List.range (m x))) (hA : Poly A) :
    Poly (fun x => adjZ detL (m x) (A x)) := by
  unfold adjZ
  have hr' : Poly (fun y : α × ℕ => List.range (m y.1)) :=
    Automatic.Poly.comp (f := fun x => List.range (m x)) hr Automatic.Poly.fst
  have hd : ∀ {γ : Type} [Coding γ] {g : γ → ZM}, Poly g → Poly (fun x => detL (g x)) :=
    fun hg => Automatic.Poly.comp hdt hg
  fun_prop
@[fun_prop] theorem sqNormQ_c {f : α → QV} (hf : Poly f) : Poly (fun x => sqNormQ (f x)) := by
  unfold sqNormQ; fun_prop
@[fun_prop] theorem sqNormZ_c {f : α → ZV} (hf : Poly f) : Poly (fun x => sqNormZ (f x)) := by
  unfold sqNormZ; fun_prop
@[fun_prop] theorem sumAbsQ_c {f : α → QV} (hf : Poly f) : Poly (fun x => sumAbsQ (f x)) := by
  unfold sumAbsQ; fun_prop
end vec
section consts
variable {α : Type} [Coding α]
@[fun_prop] theorem szQ_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => szQ (f x)) := by
  unfold szQ; fun_prop
def bl (r : ℚ) : List Bool := true :: (r.num.natAbs.bits ++ r.den.bits)
@[fun_prop] theorem bl_c {f : α → ℚ} (hf : Poly f) : Poly (fun x => bl (f x)) := by
  unfold bl; fun_prop
theorem bl_len (r : ℚ) : (bl r).length = 1 + r.num.natAbs.size + r.den.size := by
  simp [bl, Nat.size_eq_bits_len]; omega
theorem szQ_half_bound (r : ℚ) : ((szQ r - 1) / 2).natAbs ≤ (bl r).length := by
  rw [bl_len]; unfold szQ; omega
@[fun_prop] theorem Rsq_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => Rsq (m x)) := by
  unfold Rsq; exact q_div_c (by fun_prop) (q_pow_c 2 (by fun_prop))
@[fun_prop] theorem sigSq_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => sigSq (m x)) := by
  unfold sigSq
  exact q_div_c (by fun_prop) (q_pow_c 2 (q_mul_c (by fun_prop) (q_pow_c 4 (by fun_prop))))
@[fun_prop] theorem dlt_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => dlt (m x)) := by
  unfold dlt; fun_prop
@[fun_prop] theorem apar_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => apar (m x)) := by
  unfold apar; fun_prop
@[fun_prop] theorem aperp_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => aperp (m x)) := by
  unfold aperp
  exact q_add_c (by fun_prop) (q_div_c (by fun_prop) (q_mul_c (by fun_prop) (q_pow_c 2 (by fun_prop))))
@[fun_prop] theorem grid_c {m : α → ℕ} (hm : Poly m) : Poly (fun x => grid (m x)) := by
  unfold grid; exact q_mul_c (by fun_prop) (q_pow_c 2 (by fun_prop))
theorem Ym_c {γ : Type} [Coding γ] [Inhabited γ] {L : α → List γ} (hL : Poly L) :
    Poly (fun x => Ym (L x).length) := by
  unfold Ym
  have h1 := fact_c hL
  have h2 : Poly (fun x => (2 : ℕ) ^ ((L x).length * (L x).length)) := by
    refine npow2_c (L := fun x => (L x).flatMap (fun _ => (L x).map (fun _ => false))) (by fun_prop)
      (by fun_prop) (fun x => ?_)
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have h3 := nat_pow_c 3 (list_length_c hL)
  fun_prop
end consts
section cut
variable {α : Type} [Coding α]
theorem cutUpd_c {S : α → Sec} {q : α → QV} (hS : Poly S) (hq : Poly q) :
    Poly (fun x => cutUpd (S x) (q x)) := by
  have hm : Poly (fun x => List.range (S x).m) := srange_m_c hS
  have hnu : Poly (fun x => pow2Q (-((szQ (sqNormQ (q x)) - 1) / 2))) := by
    refine pow2Q_c (L := fun x => bl (sqNormQ (q x))) ?_ (by fun_prop) (fun x => ?_)
    · exact int_neg_c (int_div2_c (by fun_prop))
    · rw [Int.natAbs_neg]; exact szQ_half_bound _
  have hpt : Poly (fun x => (q x).map (fun y => (rnd (grid (S x).m *
      pow2Q (-((szQ (sqNormQ (q x)) - 1) / 2)) * y) : ℚ) / grid (S x).m)) := by
    have : Poly (fun z : α × ℚ => (rnd (grid (S z.1).m *
        pow2Q (-((szQ (sqNormQ (q z.1)) - 1) / 2)) * z.2) : ℚ) / grid (S z.1).m) := by
      have h1 : Poly (fun z : α × ℚ => pow2Q (-((szQ (sqNormQ (q z.1)) - 1) / 2))) :=
        Automatic.Poly.comp (f := fun x => pow2Q (-((szQ (sqNormQ (q x)) - 1) / 2))) hnu
          Automatic.Poly.fst
      fun_prop
    fun_prop
  set pt := fun x => (q x).map (fun y => (rnd (grid (S x).m *
      pow2Q (-((szQ (sqNormQ (q x)) - 1) / 2)) * y) : ℚ) / grid (S x).m) with hptdef
  have hPr : Poly (fun x => (pt x).map (fun a => (pt x).map (fun b => a * b / sqNormQ (pt x)))) := by
    fun_prop
  have hs : Poly (fun x => if sqNormQ (pt x) ≤ 1 then (1 : ℚ) else
      if sqNormQ (pt x) ≤ 4 then 2 else 3) := by
    exact Automatic.Poly.ite_prop (by fun_prop) (by fun_prop)
      (Automatic.Poly.ite_prop (by fun_prop) (by fun_prop) (by fun_prop))
  have hMt : Poly (fun x => addM (idQ (S x).m (aperp (S x).m)) (smulM (apar (S x).m - aperp (S x).m)
      ((pt x).map (fun a => (pt x).map (fun b => a * b / sqNormQ (pt x)))))) :=
    addM_c (idQ_c hm (by fun_prop)) (smulM_c (by fun_prop) hPr)
  have hMti : Poly (fun x => addM (idQ (S x).m (1 / aperp (S x).m))
      (smulM (1 / apar (S x).m - 1 / aperp (S x).m)
      ((pt x).map (fun a => (pt x).map (fun b => a * b / sqNormQ (pt x)))))) :=
    addM_c (idQ_c hm (by fun_prop)) (smulM_c (by fun_prop) hPr)
  have h := Automatic.Poly.pair (sX0_c hS) (Automatic.Poly.pair (sMc_c hS)
    (Automatic.Poly.pair (vsubQ_c (sc_c hS) (smulQ_c (q_div_c (q_mul_c (Automatic.Poly.const 2)
      (dlt_c (sm_c hS))) hs) (mvQ_c (sB_c hS) hpt)))
    (Automatic.Poly.pair (mmQ_c hm (sB_c hS) hMt)
    (Automatic.Poly.pair (mmQ_c hm hMti (sBi_c hS))
    (Automatic.Poly.pair (sr0_c hS) (nat_add_c (skc_c hS) (Automatic.Poly.const 1)))))))
  exact pcongr h (fun x => rfl)
end cut
end FourBlockIP350.CV.P
end
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV
theorem range_fst {α γ : Type} [Coding α] [Coding γ] {m : α → ℕ}
    (hr : Poly (fun x => List.range (m x))) : Poly (fun y : α × γ => List.range (m y.1)) :=
  Automatic.Poly.comp (f := fun x => List.range (m x)) hr Automatic.Poly.fst
section lat
variable {α : Type} [Coding α]
@[fun_prop] theorem denProd_c {A : α → QM} (hA : Poly A) : Poly (fun x => denProd (A x)) := by
  unfold denProd; fun_prop
@[fun_prop] theorem latInt_c {A : α → QM} (hA : Poly A) : Poly (fun x => latInt (A x)) := by
  unfold latInt; fun_prop
theorem basisH_c {lll : ZM → ZM} (hl : Poly lll) {S : α → Sec} (hS : Poly S) :
    Poly (fun x => basisH lll (S x)) := by
  have h1 : Poly (fun x => lll (latInt (S x).Bi)) := Automatic.Poly.comp hl (by fun_prop)
  have h2 := mmQ_c (srange_m_c hS) (sB_c hS) (castM_c h1)
  have h : Poly (fun x => (mmQ (S x).m (S x).B (castM (lll (latInt (S x).Bi)))).map
      (fun r => r.map (fun y => (y / (denProd (S x).Bi : ℚ)).num))) := by fun_prop
  exact pcongr h (fun x => rfl)
theorem tauSq_c {S : α → Sec} {H : α → ZM} (hS : Poly S) (hH : Poly H) :
    Poly (fun x => tauSq (S x) (H x)) := by
  unfold tauSq
  have := srange_m_c hS
  fun_prop
theorem hiOf_c {detL : ZM → ℤ} (hdt : Poly detL) {m : α → ℕ} {H : α → ZM}
    (hr : Poly (fun x => List.range (m x))) (hH : Poly H) :
    Poly (fun x => hiOf detL (m x) (H x)) := by
  unfold hiOf
  have h1 := adjZ_c hdt hr hH
  have h2 : Poly (fun x => detL (H x)) := Automatic.Poly.comp hdt hH
  fun_prop
theorem isThin_c {S : α → Sec} {H : α → ZM} (hS : Poly S) (hH : Poly H) :
    Poly (fun x => isThin (S x) (H x)) := by
  unfold isThin
  have := tauSq_c hS hH
  fun_prop
theorem argmaxQ_poly : Poly argmaxQ := by
  have e : argmaxQ = fun l : QV => ((l.zip (List.range l.length)).foldl
      (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0)).2 := rfl
  rw [e]
  have h : Poly (fun l : QV => (l.zip (List.range l.length)).foldl
      (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0)) := by
    refine fold_mem (op := fun (_ : QV) (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc)
      ?_ ?_ ?_ (fun q : QV × (ℚ × ℕ) => q.2) ?_ 1 ?_
    · exact Automatic.Poly.ite_prop (by fun_prop) (by fun_prop) (by fun_prop)
    · fun_prop
    · fun_prop
    · fun_prop
    intro a g b _
    split_ifs <;> simp only <;> omega
  fun_prop
theorem argmaxZ_poly : Poly argmaxZ := by
  have e : argmaxZ = fun l : List ℤ => ((l.zip (List.range l.length)).foldl
      (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0)).2 := rfl
  rw [e]
  have h : Poly (fun l : List ℤ => (l.zip (List.range l.length)).foldl
      (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0)) := by
    refine fold_mem (op := fun (_ : List ℤ) (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc)
      ?_ ?_ ?_ (fun q : List ℤ × (ℤ × ℕ) => q.2) ?_ 1 ?_
    · exact Automatic.Poly.ite_prop (by fun_prop) (by fun_prop) (by fun_prop)
    · fun_prop
    · fun_prop
    · fun_prop
    intro a g b _
    split_ifs <;> simp only <;> omega
  fun_prop
@[fun_prop] theorem argmaxQ_c {f : α → QV} (hf : Poly f) : Poly (fun x => argmaxQ (f x)) :=
  Automatic.Poly.comp argmaxQ_poly hf
@[fun_prop] theorem argmaxZ_c {f : α → List ℤ} (hf : Poly f) : Poly (fun x => argmaxZ (f x)) :=
  Automatic.Poly.comp argmaxZ_poly hf
end lat
section thin
variable {α : Type} [Coding α]
theorem rangeTail_c {S : α → Sec} (hS : Poly S) : Poly (fun x => List.range ((S x).m - 1)) := by
  have h : Poly (fun x => List.range (S x).c.tail.length) := by fun_prop
  exact pcongr h (fun x => by simp [Sec.m])
theorem child_c {n : α → ℕ} {S : α → Sec} {H Hi : α → ZM} {i0 : α → ℕ} {a : α → ℤ}
    (hr : Poly (fun x => List.range (n x))) (hS : Poly S) (hH : Poly H) (hHi : Poly Hi)
    (hi0 : Poly i0) (ha : Poly a) :
    Poly (fun x => child (n x) (S x) (H x) (Hi x) (i0 x) (a x)) := by
  unfold child
  have hm := srange_m_c hS
  have hm1 := rangeTail_c hS
  have hX : Poly (fun x => vaddZ (S x).X0 (combZ (n x) (S x).Mc (smulZ (a x) (colZ (H x) (i0 x))))) :=
    vaddZ_c (sX0_c hS) (combZ_c hr (sMc_c hS) (by fun_prop))
  have hMc : Poly (fun x => eraseAt ((List.range (S x).m).map
      (fun j => combZ (n x) (S x).Mc (colZ (H x) j))) (i0 x)) := by
    have : Poly (fun y : α × ℕ => combZ (n y.1) (S y.1).Mc (colZ (H y.1) y.2)) :=
      combZ_c (range_fst hr) (by fun_prop) (by fun_prop)
    fun_prop
  have hc : Poly (fun x => (eraseAt (mvQ (castM (Hi x)) (S x).c) (i0 x)).map
      (fun y => ((rnd y : ℤ) : ℚ))) := by fun_prop
  have hrN : Poly (fun x => (⌈sumAbsQ (eraseAt (mmQ (S x).m (castM (Hi x)) (S x).B) (i0 x)).flatten⌉).toNat
      + (S x).m + 1) := by
    have := mmQ_c hm (castM_c hHi) (sB_c hS)
    fun_prop
  have h := Automatic.Poly.pair hX (Automatic.Poly.pair hMc (Automatic.Poly.pair hc
    (Automatic.Poly.pair (idQ_c hm1 (q_ofNat_c hrN))
    (Automatic.Poly.pair (idQ_c hm1 (q_div_c (Automatic.Poly.const 1) (q_ofNat_c hrN)))
    (Automatic.Poly.pair hrN (Automatic.Poly.const 0))))))
  exact pcongr h (fun x => rfl)
theorem brW_c {S : α → Sec} {Hi : α → ZM} {i0 : α → ℕ} (hS : Poly S) (hHi : Poly Hi)
    (hi0 : Poly i0) : Poly (fun x => brW (S x) (Hi x) (i0 x)) := by
  unfold brW
  have := trQ_c (srange_m_c hS) (sB_c hS)
  fun_prop
theorem bind_cast_eq (l : List ℕ) : (do let a ← l; pure (a : ℤ) : List ℤ) = l.map (Nat.cast : ℕ → ℤ) := by
  induction l with
  | nil => rfl
  | cons x a ih => simp_all
theorem children_c {n : α → ℕ} {pad : α → List Unit} {S : α → Sec} {H Hi : α → ZM} {i0 : α → ℕ}
    (hr : Poly (fun x => List.range (n x))) (hp : Poly pad) (hS : Poly S) (hH : Poly H)
    (hHi : Poly Hi) (hi0 : Poly i0) :
    Poly (fun x => children (n x) (pad x).length (S x) (H x) (Hi x) (i0 x)) := by
  have hW := brW_c hS hHi hi0
  have hR : Poly (fun x => List.range (min (2 * brW (S x) (Hi x) (i0 x) + 2).toNat (pad x).length)) :=
    range_cap_c (by fun_prop) hp
  have hch : Poly (fun y : α × ℕ => child (n y.1) (S y.1) (H y.1) (Hi y.1) (i0 y.1)
      (⌊dotQ (castV ((Hi y.1).getD (i0 y.1) [])) (S y.1).c⌋ - brW (S y.1) (Hi y.1) (i0 y.1) + (y.2 : ℤ))) := by
    have hW' : Poly (fun y : α × ℕ => brW (S y.1) (Hi y.1) (i0 y.1)) :=
      Automatic.Poly.comp (f := fun x => brW (S x) (Hi x) (i0 x)) hW Automatic.Poly.fst
    exact child_c (range_fst hr) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  refine pcongr (Automatic.Poly.list_map (f := fun x (k : ℕ) => child (n x) (S x) (H x) (Hi x) (i0 x)
      (⌊dotQ (castV ((Hi x).getD (i0 x) [])) (S x).c⌋ - brW (S x) (Hi x) (i0 x) + (k : ℤ))) hch hR)
    (fun x => ?_)
  unfold children
  simp only []
  rw [bind_cast_eq, List.map_map]
  rfl
end thin
end FourBlockIP350.CV.P
end
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV
section scale
variable {α : Type} [Coding α]
theorem scaleExp_bound (m : ℕ) (t2 : ℚ) : scaleExp m t2 ≤ (bl (sigSq m / t2)).length := by
  have h := szQ_half_bound (sigSq m / t2)
  unfold scaleExp
  omega
theorem dsOf_c {S : α → Sec} {H : α → ZM} (hS : Poly S) (hH : Poly H) :
    Poly (fun x => dsOf (S x) (H x)) := by
  unfold dsOf
  have h1 := tauSq_c hS hH
  have h2 : Poly (fun y : α × ℚ => (2 : ℤ) ^ scaleExp (S y.1).m y.2) := by
    refine zpow2_c (L := fun y : α × ℚ => bl (sigSq (S y.1).m / y.2)) ?_ (by fun_prop)
      (fun y => scaleExp_bound _ _)
    unfold scaleExp; fun_prop
  exact Automatic.Poly.list_map (f := fun x (t : ℚ) => (2 : ℤ) ^ scaleExp (S x).m t) h2 h1
end scale
theorem size_le_self (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
theorem enc_list_le {β : Type} [Coding β] (l : List β) (s : ℕ) (h : ∀ y ∈ l, (enc y).length ≤ s) :
    (enc l).length ≤ l.length * (2 * s + 1) := by
  induction l with
  | nil => simp [enc_nil_len]
  | cons a l ih =>
    rw [enc_cons_len, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith
def ebOp (K P : ℕ) (acc : List ZV) (l : ℤ) : List ZV :=
  (acc.flatMap (fun v => (List.range (min K P)).map (fun (k : ℕ) => v ++ [l + (k : ℤ)]))).take P
theorem enumBox_eq (lo : ZV) (K P : ℕ) : enumBox lo K P = lo.foldl (ebOp K P) [[]] := by
  unfold enumBox ebOp
  rw [bind_cast_eq]
  simp only [List.map_map]
  rfl
def EInv (P j s : ℕ) (acc : List ZV) : Prop :=
  acc.length ≤ P + 1 ∧ ∀ v ∈ acc, v.length ≤ j ∧ ∀ z ∈ v, (enc z).length ≤ s
theorem ebOp_inv (K P j s : ℕ) (acc : List ZV) (l : ℤ) (hl : (enc l).length + 3 + P ≤ s)
    (h : EInv P j s acc) : EInv P (j + 1) s (ebOp K P acc l) := by
  refine ⟨?_, ?_⟩
  · unfold ebOp; rw [List.length_take]; omega
  · intro v hv
    unfold ebOp at hv
    have hv' := List.mem_of_mem_take hv
    rw [List.mem_flatMap] at hv'
    obtain ⟨u, hu, hv2⟩ := hv'
    rw [List.mem_map] at hv2
    obtain ⟨k, hk, rfl⟩ := hv2
    rw [List.mem_range] at hk
    obtain ⟨h1, h2⟩ := h.2 u hu
    refine ⟨by simp; omega, fun z hz => ?_⟩
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact h2 z hz
    · simp only [List.mem_singleton] at hz
      subst hz
      have h3 := enc_int_add_le l (k : ℤ)
      have h4 : (enc ((k : ℕ) : ℤ)).length ≤ 3 + P := by
        rw [enc_int_len, Int.natAbs_natCast]
        have := size_le_self k
        omega
      omega
theorem eb_fold_inv (K P s : ℕ) (lo : ZV) (hs : ∀ l ∈ lo, (enc l).length + 3 + P ≤ s) :
    ∀ (pre : List ℤ) (acc : List ZV) (j : ℕ), (∀ l ∈ pre, l ∈ lo) → EInv P j s acc →
      EInv P (j + pre.length) s (pre.foldl (ebOp K P) acc) := by
  intro pre
  induction pre with
  | nil => intro acc j _ h; simpa using h
  | cons l pre ih =>
    intro acc j hpre h
    rw [List.foldl_cons, List.length_cons, show j + (pre.length + 1) = (j + 1) + pre.length by omega]
    exact ih _ _ (fun x hx => hpre x (by simp [hx]))
      (ebOp_inv K P j s acc l (hs l (hpre l (by simp))) h)
theorem EInv_enc (P j s : ℕ) (acc : List ZV) (h : EInv P j s acc) :
    (enc acc).length ≤ (P + 1) * (2 * (j * (2 * s + 1)) + 1) := by
  have h1 : ∀ v ∈ acc, (enc v).length ≤ j * (2 * s + 1) := by
    intro v hv
    obtain ⟨hl, hz⟩ := h.2 v hv
    exact (enc_list_le v s hz).trans (Nat.mul_le_mul_right _ hl)
  exact (enc_list_le acc _ h1).trans (Nat.mul_le_mul_right _ h.1)
theorem enumBox_poly :
    Poly (fun a : (ZV × ℕ) × List Unit => enumBox a.1.1 a.1.2 a.2.length) := by
  have e : (fun a : (ZV × ℕ) × List Unit => enumBox a.1.1 a.1.2 a.2.length) =
      fun a => a.1.1.foldl (fun acc l => ebOp a.1.2 a.2.length acc l) ((fun _ => [[]]) a) := by
    funext a; rw [enumBox_eq]
  rw [e]
  have hR : Poly (fun p : ((ZV × ℕ) × List Unit) × (List ZV × ℤ) =>
      List.range (min p.1.1.2 p.1.2.length)) := range_cap_c (by fun_prop) (by fun_prop)
  have hR' : Poly (fun q : (((ZV × ℕ) × List Unit) × (List ZV × ℤ)) × ZV =>
      List.range (min q.1.1.1.2 q.1.1.2.length)) :=
    Automatic.Poly.comp (f := fun p : ((ZV × ℕ) × List Unit) × (List ZV × ℤ) =>
      List.range (min p.1.1.2 p.1.2.length)) hR Automatic.Poly.fst
  have hin : Poly (fun q : (((ZV × ℕ) × List Unit) × (List ZV × ℤ)) × ZV =>
      (List.range (min q.1.1.1.2 q.1.1.2.length)).map (fun (k : ℕ) => q.2 ++ [q.1.2.2 + (k : ℤ)])) := by
    exact Automatic.Poly.list_map
      (f := fun q (k : ℕ) => q.2 ++ [q.1.2.2 + (k : ℤ)]) (by fun_prop) hR'
  have hop : Poly (fun p : ((ZV × ℕ) × List Unit) × (List ZV × ℤ) =>
      ebOp p.1.1.2 p.1.2.length p.2.1 p.2.2) := by
    unfold ebOp
    have : Poly (fun p : ((ZV × ℕ) × List Unit) × (List ZV × ℤ) => p.2.1.flatMap
        (fun v => (List.range (min p.1.1.2 p.1.2.length)).map (fun (k : ℕ) => v ++ [p.2.2 + (k : ℤ)]))) :=
      Automatic.Poly.list_flatMap
        (f := fun (p : ((ZV × ℕ) × List Unit) × (List ZV × ℤ)) (v : ZV) =>
          (List.range (min p.1.1.2 p.1.2.length)).map
          (fun (k : ℕ) => v ++ [p.2.2 + (k : ℤ)])) hin (by fun_prop)
    fun_prop
  refine FptBridge.poly_foldl (op := fun (a : (ZV × ℕ) × List Unit) (acc : List ZV) (l : ℤ) =>
    ebOp a.1.2 a.2.length acc l) (xs := fun a => a.1.1) (g0 := fun _ => [[]]) hop (by fun_prop)
    (by fun_prop) ((Polynomial.X + 1) * (2 * (Polynomial.X * (2 * (2 * Polynomial.X + 3) + 1)) + 1))
    ?_
  intro a pre suf hps
  set N := (enc a).length
  have hN : 2 * (2 * (enc a.1.1).length + 1 + (enc a.1.2).length) + 1 + (enc a.2).length = N := by
    rw [← enc_pair_len, ← enc_pair_len]
  have hP : a.2.length ≤ N := (len_le_enc a.2).trans (by omega)
  have hlo : a.1.1.length ≤ N := (len_le_enc a.1.1).trans (by omega)
  have hs : ∀ l ∈ a.1.1, (enc l).length + 3 + a.2.length ≤ 2 * N + 3 := by
    intro l hl
    have := enc_mem_len a.1.1 l hl
    omega
  have hinv := eb_fold_inv a.1.2 a.2.length (2 * N + 3) a.1.1 hs pre [[]] 0
    (fun l hl => by rw [hps]; exact List.mem_append_left _ hl)
    ⟨by simp, fun v hv => by simp at hv; subst hv; simp⟩
  have hpre : pre.length ≤ N := by
    have : pre.length ≤ a.1.1.length := by rw [hps, List.length_append]; omega
    omega
  have hb := EInv_enc _ _ _ _ hinv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  refine hb.trans ?_
  have h1 : 0 + pre.length ≤ N := by omega
  gcongr
section fat
variable {α : Type} [Coding α]
theorem genL_c {S : α → Sec} {H : α → ZM} (hS : Poly S) (hH : Poly H) :
    Poly (fun x => genL (S x) (H x)) := by
  unfold genL
  have := srange_m_c hS
  have h1 : Poly (fun y : α × ℕ => dsOf (S y.1) (H y.1)) :=
    Automatic.Poly.comp (f := fun x => dsOf (S x) (H x)) (dsOf_c hS hH) Automatic.Poly.fst
  have h2 : Poly (fun y : α × ℕ => H y.1) := Automatic.Poly.comp hH Automatic.Poly.fst
  fun_prop
theorem latPt_c {S : α → Sec} {H : α → ZM} {s : α → ZV} (hS : Poly S) (hH : Poly H) (hs : Poly s) :
    Poly (fun x => latPt (S x) (H x) (s x)) := by
  unfold latPt
  have := srange_m_c hS
  have h1 : Poly (fun y : α × ℕ => genL (S y.1) (H y.1)) :=
    Automatic.Poly.comp (f := fun x => genL (S x) (H x)) (genL_c hS hH) Automatic.Poly.fst
  have h2 : Poly (fun y : α × ℕ => s y.1) := Automatic.Poly.comp hs Automatic.Poly.fst
  fun_prop
theorem filter_eq_flatMap {γ : Type} (l : List γ) (p : γ → Bool) :
    l.filter p = l.flatMap (fun y => if p y then [y] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]
theorem enumPts_c {pad : α → List Unit} {S : α → Sec} {H Hi : α → ZM} (hp : Poly pad)
    (hS : Poly S) (hH : Poly H) (hHi : Poly Hi) :
    Poly (fun x => enumPts (pad x).length (S x) (H x) (Hi x)) := by
  have hds := dsOf_c hS hH
  have hY : Poly (fun x => Ym (S x).m) := by
    have := Ym_c (sc_c hS); exact pcongr this (fun x => rfl)
  have hlo : Poly (fun x => (List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
      (mvQ (castM (Hi x)) (vsubQ (S x).c (castV ((S x).c.map rnd)))) (dsOf (S x) (H x))).map
      (fun y => ⌊y⌋ - (Ym (S x).m : ℤ))) := by
    have h1 : Poly (fun x => List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
        (mvQ (castM (Hi x)) (vsubQ (S x).c (castV ((S x).c.map rnd)))) (dsOf (S x) (H x))) :=
      list_zipWith_c (h := fun _ a (dd : ℤ) => a / (dd : ℚ)) (by fun_prop) (by fun_prop) hds
    have h2 : Poly (fun y : α × ℚ => ⌊y.2⌋ - (Ym (S y.1).m : ℤ)) := by
      have : Poly (fun y : α × ℚ => Ym (S y.1).m) :=
        Automatic.Poly.comp (f := fun x => Ym (S x).m) hY Automatic.Poly.fst
      fun_prop
    exact Automatic.Poly.list_map (f := fun x (y : ℚ) => ⌊y⌋ - (Ym (S x).m : ℤ)) h2 h1
  have hbox : Poly (fun x => enumBox ((List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
      (mvQ (castM (Hi x)) (vsubQ (S x).c (castV ((S x).c.map rnd)))) (dsOf (S x) (H x))).map
      (fun y => ⌊y⌋ - (Ym (S x).m : ℤ))) (2 * Ym (S x).m + 1) (pad x).length) :=
    Automatic.Poly.comp (f := fun a : (ZV × ℕ) × List Unit => enumBox a.1.1 a.1.2 a.2.length)
      enumBox_poly (Automatic.Poly.pair (Automatic.Poly.pair hlo
        (nat_add_c (nat_mul_c (Automatic.Poly.const 2) hY) (Automatic.Poly.const 1))) hp)
  have hmap : Poly (fun x => (enumBox ((List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ))
      (mvQ (castM (Hi x)) (vsubQ (S x).c (castV ((S x).c.map rnd)))) (dsOf (S x) (H x))).map
      (fun y => ⌊y⌋ - (Ym (S x).m : ℤ))) (2 * Ym (S x).m + 1) (pad x).length).map
      (fun s => vaddZ ((S x).c.map rnd) (latPt (S x) (H x) s))) := by
    have : Poly (fun y : α × ZV => vaddZ ((S y.1).c.map rnd) (latPt (S y.1) (H y.1) y.2)) :=
      vaddZ_c (by fun_prop) (latPt_c (by fun_prop) (by fun_prop) (by fun_prop))
    exact Automatic.Poly.list_map
      (f := fun x (s : ZV) => vaddZ ((S x).c.map rnd) (latPt (S x) (H x) s)) this hbox
  have hfil : Poly (fun y : α × ZV =>
      decide (sqNormQ (mvQ (S y.1).Bi (vsubQ (castV y.2) (S y.1).c)) ≤ Rsq (S y.1).m)) := by
    fun_prop
  have hfm : Poly (fun y : α × ZV =>
      if sqNormQ (mvQ (S y.1).Bi (vsubQ (castV y.2) (S y.1).c)) ≤ Rsq (S y.1).m then [y.2] else []) :=
    Automatic.Poly.ite_prop hfil (by fun_prop) (by fun_prop)
  refine pcongr (Automatic.Poly.list_flatMap
    (f := fun x (y : ZV) => if sqNormQ (mvQ (S x).Bi (vsubQ (castV y) (S x).c)) ≤ Rsq (S x).m
      then [y] else []) hfm hmap) (fun x => ?_)
  unfold enumPts
  simp only [filter_eq_flatMap, decide_eq_true_eq]
theorem toOrig_c {n : α → ℕ} {S : α → Sec} {y : α → ZV} (hr : Poly (fun x => List.range (n x)))
    (hS : Poly S) (hy : Poly y) : Poly (fun x => toOrig (n x) (S x) (y x)) := by
  unfold toOrig
  exact vaddZ_c (sX0_c hS) (combZ_c hr (sMc_c hS) hy)
@[fun_prop] theorem inDom_c {ρ : α → ℕ} {f : α → ZV} (hρ : Poly ρ) (hf : Poly f) :
    Poly (fun x => inDom (ρ x) (f x)) := by
  unfold inDom
  exact int_le_c (by fun_prop) (int_pow_c 2 (by fun_prop))
@[fun_prop] theorem better_c {f g : α → Inc} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => better (f x) (g x)) := by
  unfold better
  exact Automatic.Poly.ite_prop (by fun_prop) hg hf
theorem better_fold_c {xs : α → List Inc} {g : α → Inc} (hxs : Poly xs) (hg : Poly g) :
    Poly (fun x => (xs x).foldl better (g x)) := by
  refine fold_mem (op := fun (_ : α) (a : Inc) (b : Inc) => better a b) ?_ hxs hg
    (fun q : α × Inc => q.2) (by fun_prop) 1 ?_
  · fun_prop
  intro a g b _
  unfold better
  split_ifs <;> simp only <;> omega
end fat
end FourBlockIP350.CV.P
end
section
namespace FourBlockIP350.CV.P
set_option linter.unusedSectionVars false
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.NF.POLY FourBlockIP350.CV
theorem lift1 {α γ δ : Type} [Coding α] [Coding γ] [Coding δ] {f : α → δ} (h : Poly f) :
    Poly (fun q : α × γ => f q.1) := Automatic.Poly.comp h Automatic.Poly.fst
theorem stepC_poly {β : Type} [Coding β] (lll : ZM → ZM) (detL : ZM → ℤ) (hl : Poly lll)
    (hdt : Poly detL) (d ρ : β → ℕ) (hd : Poly d) (hρ : Poly ρ) (J : β × List ℤ → ℤ)
    (hJ : Poly J) :
    Poly (fun p : (β × List Unit) × St =>
      step lll detL (fun c => min (d c) p.1.2.length) ρ J p.1 p.2) := by
  have hr : Poly (fun p : (β × List Unit) × St => List.range (min (d p.1.1) p.1.2.length)) :=
    range_cap_c (by fun_prop) (by fun_prop)
  have hpad : Poly (fun p : (β × List Unit) × St => p.1.2) := by fun_prop
  have hS : Poly (fun p : (β × List Unit) × St => p.2.1.headD default) := by fun_prop
  have hrest : Poly (fun p : (β × List Unit) × St => p.2.1.tail) := by fun_prop
  have hH : Poly (fun p : (β × List Unit) × St => basisH lll (p.2.1.headD default)) :=
    basisH_c hl hS
  have hHi : Poly (fun p : (β × List Unit) × St =>
      hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default))) :=
    hiOf_c hdt (srange_m_c hS) hH
  have hrho : Poly (fun p : (β × List Unit) × St => ρ p.1.1) :=
    Automatic.Poly.comp hρ (by fun_prop)
  have hJ0 : Poly (fun p : (β × List Unit) × St =>
      J (p.1.1, (p.2.1.headD default).X0)) := Automatic.Poly.comp hJ (by fun_prop)
  have hB0 : Poly (fun p : (β × List Unit) × St =>
      ((p.2.1.tail, if inDom (ρ p.1.1) (p.2.1.headD default).X0 then
        better p.2.2 ((p.2.1.headD default).X0, J (p.1.1, (p.2.1.headD default).X0)) else p.2.2) : St)) :=
    Automatic.Poly.pair hrest (Automatic.Poly.ite (inDom_c hrho (sX0_c hS))
      (better_c (by fun_prop) (Automatic.Poly.pair (sX0_c hS) hJ0)) (by fun_prop))
  have hT : Poly (fun p : (β × List Unit) × St =>
      ((children (min (d p.1.1) p.1.2.length) p.1.2.length (p.2.1.headD default)
        (basisH lll (p.2.1.headD default))
        (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))
        (argmaxQ (tauSq (p.2.1.headD default) (basisH lll (p.2.1.headD default)))) ++ p.2.1.tail,
        p.2.2) : St)) :=
    Automatic.Poly.pair (list_append_c (children_c hr hpad hS hH hHi
      (argmaxQ_c (tauSq_c hS hH))) hrest) (by fun_prop)
  have hpts : Poly (fun p : (β × List Unit) × St => enumPts p.1.2.length (p.2.1.headD default)
      (basisH lll (p.2.1.headD default))
      (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))) :=
    enumPts_c hpad hS hH hHi
  have hbadf : Poly (fun q : ((β × List Unit) × St) × ZV =>
      !inDom (ρ q.1.1.1) (toOrig (min (d q.1.1.1) q.1.1.2.length) (q.1.2.1.headD default) q.2)) := by
    have := toOrig_c (range_fst (γ := ZV) hr) (lift1 (γ := ZV) hS) Automatic.Poly.snd
    have := lift1 (γ := ZV) hrho
    fun_prop
  have hiBad : Poly (fun p : (β × List Unit) × St =>
      (enumPts p.1.2.length (p.2.1.headD default) (basisH lll (p.2.1.headD default))
        (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))).findIdx
        (fun y => !inDom (ρ p.1.1) (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y))) :=
    Automatic.Poly.list_findIdx hbadf hpts
  have hv : Poly (fun p : (β × List Unit) × St =>
      toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default)
        ((enumPts p.1.2.length (p.2.1.headD default) (basisH lll (p.2.1.headD default))
          (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))).getD
          ((enumPts p.1.2.length (p.2.1.headD default) (basisH lll (p.2.1.headD default))
            (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))).findIdx
            (fun y => !inDom (ρ p.1.1) (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y)))
          [])) :=
    toOrig_c hr hS (list_getD_c [] hpts hiBad)
  set vf := fun p : (β × List Unit) × St =>
      toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default)
        ((enumPts p.1.2.length (p.2.1.headD default) (basisH lll (p.2.1.headD default))
          (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))).getD
          ((enumPts p.1.2.length (p.2.1.headD default) (basisH lll (p.2.1.headD default))
            (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))).findIdx
            (fun y => !inDom (ρ p.1.1) (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y)))
          []) with hvf
  have hg : Poly (fun p : (β × List Unit) × St =>
      (p.2.1.headD default).Mc.map (fun col => dotZ col (vf p))) := by
    have : Poly (fun q : ((β × List Unit) × St) × ZV => dotZ q.2 (vf q.1)) :=
      dotZ_c Automatic.Poly.snd (lift1 hv)
    exact Automatic.Poly.list_map (f := fun p (col : ZV) => dotZ col (vf p)) this (sMc_c hS)
  set gf := fun p : (β × List Unit) × St =>
      (p.2.1.headD default).Mc.map (fun col => dotZ col (vf p)) with hgf
  have hD : Poly (fun p : (β × List Unit) × St =>
      (if (gf p).all (· = 0) then (p.2.1.tail, p.2.2)
        else (cutUpd (p.2.1.headD default) (mvQ (trQ (p.2.1.headD default).m
          (p.2.1.headD default).B) (castV (gf p))) :: p.2.1.tail, p.2.2) : St)) := by
    refine Automatic.Poly.ite (list_all_c (by fun_prop) hg) (by fun_prop)
      (Automatic.Poly.pair (list_cons_c (cutUpd_c hS (mvQ_c (trQ_c (srange_m_c hS) (sB_c hS))
        (castV_c hg))) hrest) (by fun_prop))
  set ptsf := fun p : (β × List Unit) × St => enumPts p.1.2.length (p.2.1.headD default)
      (basisH lll (p.2.1.headD default))
      (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default))) with hptsf
  have hxs : Poly (fun p : (β × List Unit) × St =>
      (ptsf p).map (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default))) := by
    have : Poly (fun q : ((β × List Unit) × St) × ZV =>
        toOrig (min (d q.1.1.1) q.1.1.2.length) (q.1.2.1.headD default) q.2) :=
      toOrig_c (range_fst hr) (lift1 hS) Automatic.Poly.snd
    exact Automatic.Poly.list_map
      (f := fun p (y : ZV) => toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y) this hpts
  set xsf := fun p : (β × List Unit) × St =>
      (ptsf p).map (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default)) with hxsf
  have hvals : Poly (fun p : (β × List Unit) × St => (xsf p).map (fun x => J (p.1.1, x))) := by
    have : Poly (fun q : ((β × List Unit) × St) × ZV => J (q.1.1.1, q.2)) :=
      Automatic.Poly.comp hJ (by fun_prop)
    exact Automatic.Poly.list_map (f := fun p (x : ZV) => J (p.1.1, x)) this hxs
  set valsf := fun p : (β × List Unit) × St => (xsf p).map (fun x => J (p.1.1, x)) with hvalsf
  have hinc : Poly (fun p : (β × List Unit) × St => ((xsf p).zip (valsf p)).foldl better p.2.2) :=
    better_fold_c (by fun_prop) (by fun_prop)
  have hq : Poly (fun p : (β × List Unit) × St => mvQ (p.2.1.headD default).Bi
      (vsubQ (castV ((ptsf p).getD (argmaxZ (valsf p)) [])) (p.2.1.headD default).c)) := by
    have := argmaxZ_c hvals
    fun_prop
  set qf := fun p : (β × List Unit) × St => mvQ (p.2.1.headD default).Bi
      (vsubQ (castV ((ptsf p).getD (argmaxZ (valsf p)) [])) (p.2.1.headD default).c) with hqf
  have hE : Poly (fun p : (β × List Unit) × St =>
      (if (qf p).all (· = 0) then (p.2.1.tail, ((xsf p).zip (valsf p)).foldl better p.2.2)
        else (cutUpd (p.2.1.headD default) (qf p) :: p.2.1.tail,
          ((xsf p).zip (valsf p)).foldl better p.2.2) : St)) := by
    refine Automatic.Poly.ite (list_all_c (by fun_prop) hq) (Automatic.Poly.pair hrest hinc)
      (Automatic.Poly.pair (list_cons_c (cutUpd_c hS hq) hrest) hinc)
  have hF : Poly (fun p : (β × List Unit) × St =>
      (if (ptsf p).findIdx (fun y => !inDom (ρ p.1.1)
          (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y)) < (ptsf p).length then
        (if (gf p).all (· = 0) then (p.2.1.tail, p.2.2)
          else (cutUpd (p.2.1.headD default) (mvQ (trQ (p.2.1.headD default).m
            (p.2.1.headD default).B) (castV (gf p))) :: p.2.1.tail, p.2.2))
      else if (ptsf p).isEmpty then (p.2.1.tail, p.2.2)
      else (if (qf p).all (· = 0) then (p.2.1.tail, ((xsf p).zip (valsf p)).foldl better p.2.2)
        else (cutUpd (p.2.1.headD default) (qf p) :: p.2.1.tail,
          ((xsf p).zip (valsf p)).foldl better p.2.2)) : St)) := by
    refine Automatic.Poly.ite_prop (Automatic.Poly.nat_lt_comp hiBad (list_length_c hpts)) hD
      (Automatic.Poly.ite (list_isEmpty_c hpts) (by fun_prop) hE)
  have hAll : Poly (fun p : (β × List Unit) × St =>
      (if p.2.1.isEmpty then p.2
      else if (p.2.1.headD default).m = 0 then
        ((p.2.1.tail, if inDom (ρ p.1.1) (p.2.1.headD default).X0 then
          better p.2.2 ((p.2.1.headD default).X0, J (p.1.1, (p.2.1.headD default).X0)) else p.2.2) : St)
      else if isThin (p.2.1.headD default) (basisH lll (p.2.1.headD default)) then
        ((children (min (d p.1.1) p.1.2.length) p.1.2.length (p.2.1.headD default)
          (basisH lll (p.2.1.headD default))
          (hiOf detL (p.2.1.headD default).m (basisH lll (p.2.1.headD default)))
          (argmaxQ (tauSq (p.2.1.headD default) (basisH lll (p.2.1.headD default)))) ++ p.2.1.tail,
          p.2.2) : St)
      else
        (if (ptsf p).findIdx (fun y => !inDom (ρ p.1.1)
            (toOrig (min (d p.1.1) p.1.2.length) (p.2.1.headD default) y)) < (ptsf p).length then
          (if (gf p).all (· = 0) then (p.2.1.tail, p.2.2)
            else (cutUpd (p.2.1.headD default) (mvQ (trQ (p.2.1.headD default).m
              (p.2.1.headD default).B) (castV (gf p))) :: p.2.1.tail, p.2.2))
        else if (ptsf p).isEmpty then (p.2.1.tail, p.2.2)
        else (if (qf p).all (· = 0) then (p.2.1.tail, ((xsf p).zip (valsf p)).foldl better p.2.2)
          else (cutUpd (p.2.1.headD default) (qf p) :: p.2.1.tail,
            ((xsf p).zip (valsf p)).foldl better p.2.2)) : St))) := by
    refine Automatic.Poly.ite (list_isEmpty_c (by fun_prop)) (by fun_prop)
      (Automatic.Poly.ite_prop (by fun_prop) hB0
        (Automatic.Poly.ite (isThin_c hS hH) hT hF))
  exact pcongr hAll (fun p => rfl)
end FourBlockIP350.CV.P
end


