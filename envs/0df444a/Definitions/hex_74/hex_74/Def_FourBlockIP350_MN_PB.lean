-- Prove2me | Definitions.hex_74.hex_74.Def_FourBlockIP350_MN_PB
-- name    : FourBlockIP350_MN_PB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:31.903592+00:00
-- url     : https://prove2.me/theorems/7474ad13-dc4c-59a8-80ef-ff9445229a83
-- title:
--   Polynomial running time of the 4-block algorithm
-- statement:
--   Polynomial-time bounds for the 4-block algorithm of `FourBlockIP350_MN_Alg`.
--
--   1. The dimension and radius maps $c\mapsto d(c)$ and $c\mapsto\rho(c)$ of the convic minimization contexts are polynomial-time computable.
--   2. For every polynomial-time value/witness oracle $vw$, the penalized value function $J_{vw}$ is polynomial-time computable.
--   3. For every polynomial-time oracle $vw$ and convic minimizer $m$, the finite-bounds solver $\mathrm{mainL}(vw,m)$ is polynomial-time computable in the input and the padding.
--
--   Together with the padding argument, these bounds give the running time $f(k,\bar\Delta)\cdot|I|^{O(1)}$ of Theorem 1.1.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, proof of Theorem 5.2 and Theorem 1.1 (pp. 14-16)

import Mathlib
import Definitions.hex_96.hex_e8.Def_FourBlockIP350_MN_Spec
import Definitions.hex_28.hex_83.Def_FourBlockIP350_NF_PPoly
import Definitions.hex_cd.hex_9b.Def_FourBlockIP350_NF_PParse
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
namespace FourBlockIP350.MN.B
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN FourBlockIP350.NF.POLY
attribute [local irreducible] kapM convNeed
section prim
variable {α : Type} [Coding α]
@[fun_prop] theorem nat_div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) :=
  Automatic.Poly.comp PARSE.nat_div_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem nat_mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := by
  have e : (fun x => f x % g x) = fun x => f x - g x * (f x / g x) := by
    funext x; exact Nat.mod_def _ _
  rw [e]; fun_prop
@[fun_prop] theorem nat_gcd_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => Nat.gcd (f x) (g x)) :=
  Automatic.Poly.comp PARSE.nat_gcd_poly (Automatic.Poly.pair hf hg)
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
end prim
section acc
variable {α : Type} [Coding α]
@[fun_prop] theorem D_k_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).k) := by
  unfold Data4.k; fun_prop
@[fun_prop] theorem D_n_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).n) := by
  unfold Data4.n; fun_prop
@[fun_prop] theorem D_rows_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).rows) := by
  unfold Data4.rows; fun_prop
@[fun_prop] theorem D_b_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).b) := by
  unfold Data4.b; fun_prop
@[fun_prop] theorem D_c_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).c) := by
  unfold Data4.c; fun_prop
@[fun_prop] theorem D_lo_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).lo) := by
  unfold Data4.lo; fun_prop
@[fun_prop] theorem D_hi_c {f : α → Data4} (hf : Poly f) : Poly (fun x => (f x).hi) := by
  unfold Data4.hi; fun_prop
@[fun_prop] theorem C_D_c {f : α → Ctx} (hf : Poly f) : Poly (fun x => (f x).D) := by
  unfold Ctx.D; fun_prop
@[fun_prop] theorem C_xs_c {f : α → Ctx} (hf : Poly f) : Poly (fun x => (f x).xs) := by
  unfold Ctx.xs; fun_prop
@[fun_prop] theorem C_M_c {f : α → Ctx} (hf : Poly f) : Poly (fun x => (f x).M) := by
  unfold Ctx.M; fun_prop
@[fun_prop] theorem C_R_c {f : α → Ctx} (hf : Poly f) : Poly (fun x => (f x).R) := by
  unfold Ctx.R; fun_prop
@[fun_prop] theorem C_pad_c {f : α → Ctx} (hf : Poly f) : Poly (fun x => (f x).pad) := by
  unfold Ctx.pad; fun_prop
@[fun_prop] theorem sumAbsN_c {f : α → List ℤ} (hf : Poly f) : Poly (fun x => sumAbsN (f x)) := by
  unfold sumAbsN; fun_prop
@[fun_prop] theorem maxNat_c {f : α → List ℕ} (hf : Poly f) : Poly (fun x => maxNat (f x)) := by
  unfold maxNat; fun_prop
@[fun_prop] theorem tL_c {f : α → Data4} {X : α → ℕ} (hf : Poly f) (hX : Poly X) :
    Poly (fun x => tL (f x) (X x)) := by
  unfold tL; fun_prop
@[fun_prop] theorem distL_c {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => distL (f x) (g x)) := by
  unfold distL; fun_prop
end acc
theorem dCtx_poly' : Poly dCtx := by
  have e : dCtx = fun c : Ctx => c.D.k := rfl
  rw [e]; fun_prop
@[fun_prop] theorem rhoCtx_c {α : Type} [Coding α] {f : α → Ctx} (hf : Poly f) :
    Poly (fun x => rhoCtx (f x)) := by
  unfold rhoCtx; fun_prop
theorem rhoCtx_poly' : Poly rhoCtx := by
  have e : rhoCtx = fun c : Ctx => rhoCtx (id c) := rfl
  rw [e]; fun_prop
theorem jt_poly' (vw : VW) (hvw : Poly vw) : Poly (jtL vw) := by
  have e : jtL vw = fun x : Ctx × List ℤ =>
      (vw (x.1.D, vadd x.1.xs (smulL (x.1.M : ℤ) x.2), x.1.pad)).1 +
        (2 * (tL x.1.D (sumAbsN x.1.xs + x.1.M * rhoCtx x.1) : ℤ) + 1) *
          ((x.2.zip x.1.R).map fun p => distL p.1 p.2).sum := by
    funext x; rfl
  rw [e]
  have h1 : Poly (fun x : Ctx × List ℤ => (vw (x.1.D, vadd x.1.xs (smulL (x.1.M : ℤ) x.2), x.1.pad)).1) := by
    have hin : Poly (fun x : Ctx × List ℤ => (x.1.D, vadd x.1.xs (smulL (x.1.M : ℤ) x.2), x.1.pad)) := by
      fun_prop
    exact Automatic.Poly.comp (f := fun p : ℤ × List ℤ => p.1)
      (g := fun x : Ctx × List ℤ => vw (x.1.D, vadd x.1.xs (smulL (x.1.M : ℤ) x.2), x.1.pad))
      Automatic.Poly.fst (Automatic.Poly.comp (f := vw) hvw hin)
  have h2 : Poly (fun x : Ctx × List ℤ =>
      (2 * (tL x.1.D (sumAbsN x.1.xs + x.1.M * rhoCtx x.1) : ℤ) + 1) *
          ((x.2.zip x.1.R).map fun p => distL p.1 p.2).sum) := by
    fun_prop
  exact int_add_c h1 h2
end FourBlockIP350.MN.B
namespace FourBlockIP350.MN.B
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN FourBlockIP350.NF.POLY
attribute [local irreducible] kapM convNeed
theorem rngL_poly : Poly (fun x : ℕ × List Unit => rngL x.1 x.2) := by
  unfold rngL
  apply Poly.list_filter (f := fun (x : ℕ × List Unit) (i : ℕ) => decide (i < x.1))
    (as := fun x : ℕ × List Unit => List.range x.2.length)
  · fun_prop
  · exact Poly.comp (f := fun xs : List Unit => List.range xs.length)
      (g := fun x : ℕ × List Unit => x.2) Poly.list_indices Poly.snd
theorem powL_poly : Poly powL := by
  unfold powL
  apply FptBridge.poly_foldl_grow (op := fun (x : ℕ × ℕ × List Unit) (acc : ℕ) (_ : ℕ) => acc * x.1)
    (xs := fun x => rngL x.2.1 x.2.2) (g0 := fun _ => 1)
  · fun_prop
  · exact Poly.comp rngL_poly (Poly.comp Poly.snd Poly.identity)
  · fun_prop
  · intro a g b
    show (enc (g * a.1)).length ≤ (enc g).length + 0 * _ + Polynomial.X.eval (enc a).length
    rw [PARSE.enc_nat_length, PARSE.enc_nat_length, Polynomial.eval_X, zero_mul, add_zero]
    have h1 := PARSE.size_mul_le g a.1
    have h2 : a.1.size ≤ (enc a).length := by
      show a.1.size ≤ (encodePair enc enc a).length
      rw [encodePair_length, PARSE.enc_nat_length]; omega
    omega
theorem lcmL_poly : Poly lcmL := by
  unfold lcmL
  apply FptBridge.poly_foldl_grow
    (op := fun (_ : ℕ × List Unit) (acc : ℕ) (i : ℕ) => acc * (i + 1) / Nat.gcd acc (i + 1))
    (xs := fun x => rngL x.1 x.2) (g0 := fun _ => 1)
  · fun_prop
  · exact rngL_poly
  · fun_prop
  · intro a g b
    show (enc (g * (b + 1) / Nat.gcd g (b + 1))).length ≤
      (enc g).length + 1 * (2 * (enc b).length + 1) + (0 : Polynomial ℕ).eval (enc a).length
    rw [PARSE.enc_nat_length, PARSE.enc_nat_length, PARSE.enc_nat_length, Polynomial.eval_zero,
      add_zero, one_mul]
    have h1 := PARSE.size_le_of_le (Nat.div_le_self (g * (b + 1)) (Nat.gcd g (b + 1)))
    have h2 := PARSE.size_mul_le g (b + 1)
    have h3 := PARSE.size_succ_le b
    omega
section loops
variable {α : Type} [Coding α]
@[fun_prop] theorem powL_c {f g : α → ℕ} {p : α → List Unit} (hf : Poly f) (hg : Poly g)
    (hp : Poly p) : Poly (fun x => powL (f x, g x, p x)) :=
  Poly.comp (f := powL) (g := fun x => (f x, g x, p x)) powL_poly (by fun_prop)
@[fun_prop] theorem lcmL_c {f : α → ℕ} {p : α → List Unit} (hf : Poly f) (hp : Poly p) :
    Poly (fun x => lcmL (f x, p x)) :=
  Poly.comp (f := lcmL) (g := fun x => (f x, p x)) lcmL_poly (by fun_prop)
@[fun_prop] theorem perL_c {k d : α → ℕ} {p : α → List Unit} (hk : Poly k) (hd : Poly d)
    (hp : Poly p) : Poly (fun x => perL (k x) (d x) (p x)) := by
  unfold perL; fun_prop
end loops
theorem foldl_mul_const (m : ℕ) {β : Type} : ∀ (l : List β) (c : ℕ),
    l.foldl (fun acc _ => acc * m) c = c * m ^ l.length
  | [], c => by simp
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_mul_const m l, List.length_cons, pow_succ]; ring
theorem powFold_eq (b m : ℕ) (u : List Unit) (hu : u.length = m) : powFold b m = powF b u := by
  unfold powFold; rw [foldl_mul_const, powF_eq, hu]; simp
section data
variable {α : Type} [Coding α]
@[fun_prop] theorem maxLocL_c {f : α → Data4} (hf : Poly f) : Poly (fun x => maxLocL (f x)) := by
  unfold maxLocL; fun_prop
@[fun_prop] theorem boxNonemptyE_c {f : α → Data4} (hf : Poly f) :
    Poly (fun x => boxNonemptyE (f x)) := by
  unfold boxNonemptyE; fun_prop
def gU (D : Data4) : List Unit := (D.b.map fun _ => ()) ++ (D.c.map fun _ => ()) ++ [()]
theorem gamL_eq (D : Data4) : gamL D =
    powF (2 * (gU D).length * (1 + sumAbsN (D.rows.flatMap id) + sumAbsN D.b +
      (sumAbsN (D.rows.flatMap id) + 1) *
        (sumAbsN (D.lo.map Prod.snd) + sumAbsN (D.hi.map Prod.snd))) + 1) (gU D) := by
  unfold gamL
  rw [powFold_eq _ _ (gU D) (by simp [gU])]
  simp [gU]
@[fun_prop] theorem gamL_c {f : α → Data4} (hf : Poly f) : Poly (fun x => gamL (f x)) := by
  simp only [gamL_eq]; unfold gU; fun_prop
@[fun_prop] theorem tLoL_c {g : α → ℤ} {l u : α → Bool × ℤ} (hg : Poly g) (hl : Poly l)
    (hu : Poly u) : Poly (fun x => tLoL (g x) (l x) (u x)) := by
  unfold tLoL; fun_prop
@[fun_prop] theorem tHiL_c {g : α → ℤ} {l u : α → Bool × ℤ} (hg : Poly g) (hl : Poly l)
    (hu : Poly u) : Poly (fun x => tHiL (g x) (l x) (u x)) := by
  unfold tHiL; fun_prop
@[fun_prop] theorem truncL_c {f : α → Data4} {g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => truncL (f x) (g x)) := by
  unfold truncL; fun_prop
@[fun_prop] theorem recL_c {f : α → Data4} {g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => recL (f x) (g x)) := by
  unfold recL; fun_prop
end data
theorem list_eq_iff_zip : ∀ (a b : List ℤ),
    decide (a = b) = (decide (a.length = b.length) &&
      ((a.zip b).filter fun p => !decide (p.1 = p.2)).isEmpty)
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by
    have ih := list_eq_iff_zip a b
    by_cases hxy : x = y
    · subst hxy
      simp only [List.cons.injEq, true_and, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg]
      exact ih
    · simp [hxy]
@[fun_prop] theorem list_eq_c {α : Type} [Coding α] {f g : α → List ℤ} (hf : Poly f)
    (hg : Poly g) : Poly (fun x => decide (f x = g x)) := by
  simp only [list_eq_iff_zip]; fun_prop
theorem digitsQ_eq (M i : ℕ) : ∀ k,
    digitsQ M k i = ((List.range k).map (fun j => i / M ^ j % M), i / M ^ k)
  | 0 => by simp [digitsQ]
  | k + 1 => by
    have ih := digitsQ_eq M i k
    unfold digitsQ at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      Prod.mk.injEq, true_and]
    rw [Nat.div_div_eq_div_mul, pow_succ]
theorem quot_zero_iff (M i k C : ℕ) (hi : i < C) :
    (i / M ^ k = 0) ↔ (i / M ^ (min k C) = 0) := by
  rcases le_total k C with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases Nat.lt_trichotomy M 1 with hM | hM | hM
    · have hM0 : M = 0 := by omega
      subst hM0
      rw [zero_pow (by omega), zero_pow (by omega)]
    · subst hM; simp
    · have h2 : i < M ^ C := lt_of_lt_of_le hi
        ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) C))
      have h3 : M ^ C ≤ M ^ k := Nat.pow_le_pow_right (by omega) h
      rw [Nat.div_eq_zero_iff, Nat.div_eq_zero_iff]
      constructor <;> intro _ <;> right <;> omega
def dgL (M i k : ℕ) (u : List Unit) : List ℕ :=
  (List.range (u.take k).length).map (fun j => i / powF M (u.take j) % M)
theorem dgL_eq (M i k : ℕ) (u : List Unit) :
    dgL M i k u = (List.range (min k u.length)).map (fun j => i / M ^ j % M) := by
  unfold dgL
  rw [List.length_take]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [powF_eq, List.length_take, min_eq_left (by omega)]
theorem take_digits (M i k : ℕ) (u : List Unit) (n : ℕ) (hn : n ≤ u.length) :
    (List.map (fun d : ℕ => (d : ℤ)) (digitsQ M k i).1).take n =
      (List.map (fun d : ℕ => (d : ℤ)) (dgL M i k u)).take n := by
  rw [digitsQ_eq, dgL_eq, List.map_map, List.map_map, ← List.map_take, ← List.map_take,
    List.take_range, List.take_range]
  congr 2
  omega
theorem zip_take_right {β γ : Type} : ∀ (l : List β) (q : List γ) (n : ℕ), l.length ≤ n →
    l.zip q = l.zip (q.take n)
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: l, b :: q, n + 1, h => by
    simp only [List.zip_cons_cons, List.take_succ_cons]
    rw [zip_take_right l q n (by simp at h; omega)]
  | _ :: _, _ :: _, 0, h => by simp at h
theorem zip_take_left {β γ : Type} (q : List β) (l : List γ) (n : ℕ) (h : l.length ≤ n) :
    q.zip l = (q.take n).zip l := by
  rw [← List.zip_swap, zip_take_right l q n h, List.zip_swap]
theorem vadd_take (q y : List ℤ) (n : ℕ) (h : y.length ≤ n) : vadd q y = vadd (q.take n) y := by
  unfold vadd; rw [zip_take_left q y n h]
theorem len_vadd_le (a b : List ℤ) : (vadd a b).length ≤ a.length := by
  unfold vadd; simp
theorem resCand_take (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) (M : ℕ) (q : List ℤ)
    (n : ℕ) (hlo : D.lo.length ≤ n) (hhi : D.hi.length ≤ n) :
    resCand vw cmin D pad M q = resCand vw cmin D pad M (q.take n) := by
  have hl : ((D.lo.take D.k).map Prod.snd).length ≤ n := by
    rw [List.length_map, List.length_take]; omega
  have hh : ((D.hi.take D.k).map Prod.snd).length ≤ n := by
    rw [List.length_map, List.length_take]; omega
  set al : List ℤ := (((D.lo.take D.k).map Prod.snd).zip q).map fun p : ℤ × ℤ =>
      -((-(p.1 - p.2)) / (M : ℤ)) with hal_def
  have hal : al.length ≤ n := by
    have := hl; simp only [List.length_map] at this
    simp only [al, List.length_map, List.length_zip]; omega
  have k1 : ∀ w : List ℤ, vadd q (smulL (M : ℤ) (vadd al w)) =
      vadd (q.take n) (smulL (M : ℤ) (vadd al w)) := fun w =>
    vadd_take q _ n (by simp only [smulL, List.length_map]; exact (len_vadd_le _ _).trans hal)
  have k2 : vadd q (smulL (M : ℤ) al) = vadd (q.take n) (smulL (M : ℤ) al) :=
    vadd_take q _ n (by simp only [smulL, List.length_map]; exact hal)
  unfold resCand
  simp only
  rw [← zip_take_right _ q n hl, ← zip_take_right _ q n hh]
  rw [← hal_def, k2]
  simp only [k1]
end FourBlockIP350.MN.B
namespace FourBlockIP350.MN.B
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.MN FourBlockIP350.NF.POLY
attribute [local irreducible] kapM convNeed
abbrev Cand := Bool × ℤ × List ℤ × List ℤ
section cand
variable (vw : VW) (cmin : CM)
abbrev RIn := (Data4 × List Unit × ℕ) × List ℤ
def alR (x : RIn) : List ℤ :=
  (((x.1.1.lo.take x.1.1.k).map Prod.snd).zip x.2).map fun p : ℤ × ℤ =>
    -((-(p.1 - p.2)) / ((x.1.2.2 : ℕ) : ℤ))
def beR (x : RIn) : List ℤ :=
  (((x.1.1.hi.take x.1.1.k).map Prod.snd).zip x.2).map fun p : ℤ × ℤ =>
    (p.1 - p.2) / ((x.1.2.2 : ℕ) : ℤ)
def condR (x : RIn) : Bool := (((alR x).zip (beR x)).filter fun p : ℤ × ℤ => decide (p.2 < p.1)).isEmpty
def wR (x : RIn) : List ℤ :=
  cmin ((x.1.1, vadd x.2 (smulL (x.1.2.2 : ℤ) (alR x)), x.1.2.2, vsub (beR x) (alR x), x.1.2.1),
    x.1.2.1)
def xR (x : RIn) : List ℤ := vadd x.2 (smulL (x.1.2.2 : ℤ) (vadd (alR x) (wR cmin x)))
def rR (x : RIn) : ℤ × List ℤ := vw (x.1.1, xR cmin x, x.1.2.1)
theorem resCand_eq (x : RIn) :
    resCand vw cmin x.1.1 x.1.2.1 x.1.2.2 x.2 =
      if condR x then (true, (rR vw cmin x).1, xR cmin x, (rR vw cmin x).2)
      else (false, 0, [], []) := rfl
theorem alR_c : Poly alR := by unfold alR; fun_prop
theorem beR_c : Poly beR := by unfold beR; fun_prop
theorem condR_c : Poly condR := by
  unfold condR
  have h1 := alR_c; have h2 := beR_c
  fun_prop
variable {vw cmin}
theorem wR_c (hcm : Poly cmin) : Poly (wR cmin) := by
  unfold wR
  have h1 := alR_c; have h2 := beR_c
  have hin : Poly (fun x : RIn =>
      ((x.1.1, vadd x.2 (smulL (x.1.2.2 : ℤ) (alR x)), x.1.2.2, vsub (beR x) (alR x), x.1.2.1),
        x.1.2.1)) := by clear hcm; fun_prop
  exact Automatic.Poly.comp (f := cmin) hcm hin
theorem xR_c (hcm : Poly cmin) : Poly (xR cmin) := by
  unfold xR
  have h1 := alR_c; have h2 := wR_c hcm
  clear hcm; fun_prop
theorem rR_c (hvw : Poly vw) (hcm : Poly cmin) : Poly (rR vw cmin) := by
  unfold rR
  have h2 := xR_c hcm
  have hin : Poly (fun x : RIn => (x.1.1, xR cmin x, x.1.2.1)) := by clear hvw hcm; fun_prop
  exact Automatic.Poly.comp (f := vw) hvw hin
theorem resCand_c (hvw : Poly vw) (hcm : Poly cmin) :
    Poly (fun x : RIn => resCand vw cmin x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  simp only [resCand_eq]
  have h0 := condR_c
  have h1 := rR_c hvw hcm
  have h2 := xR_c hcm
  have h3 : Poly (fun x : RIn => (rR vw cmin x).1) :=
    Automatic.Poly.comp (f := fun p : ℤ × List ℤ => p.1) Automatic.Poly.fst h1
  have h4 : Poly (fun x : RIn => (rR vw cmin x).2) :=
    Automatic.Poly.comp (f := fun p : ℤ × List ℤ => p.2) Automatic.Poly.snd h1
  clear hvw hcm h1
  exact Automatic.Poly.ite h0 (by fun_prop) (by fun_prop)
end cand
def bestOp (acc c : Cand) : Cand :=
  if c.1 && (!acc.1 || decide (c.2.1 < acc.2.1)) then c else acc
theorem bestCand_eq (cs : List Cand) : bestCand cs = cs.foldl bestOp (false, 0, [], []) := rfl
theorem bestCand_poly : Poly bestCand := by
  have e : bestCand = fun cs : List Cand =>
      (id cs).foldl ((fun (_ : List Cand) (acc c : Cand) => bestOp acc c) cs) (false, 0, [], []) := by
    funext cs; rfl
  rw [e]
  refine fold_mem (op := fun (_ : List Cand) (acc c : Cand) => bestOp acc c) ?_ ?_ ?_
    (fun p : List Cand × Cand => p.2) Automatic.Poly.snd 1 ?_
  · unfold bestOp
    have hor : ∀ a b : Bool, (a || b) = !(!a && !b) := by decide
    simp only [hor]
    fun_prop
  · fun_prop
  · fun_prop
  · intro a g b _
    unfold bestOp
    split <;> simp only [] <;> omega
@[fun_prop] theorem bestCand_c {α : Type} [Coding α] {f : α → List Cand} (hf : Poly f) :
    Poly (fun x => bestCand (f x)) := Automatic.Poly.comp (f := bestCand) bestCand_poly hf
def uL (D : Data4) (pad : List Unit) : List Unit := (D.lo ++ D.hi).map (fun _ => ()) ++ pad
def MfL (D : Data4) (pad : List Unit) : ℕ := D.k * perL (3 * D.k) (maxLocL D + 1) pad
def idxC (D : Data4) (pad : List Unit) : List ℕ :=
  (List.range pad.length).filter fun i =>
    decide (i / powF (MfL D pad) ((uL D pad).take D.k) = 0)
def candsC (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) : List Cand :=
  (idxC D pad).map fun i =>
    resCand vw cmin D pad (MfL D pad) ((dgL (MfL D pad) i D.k (uL D pad)).map fun d : ℕ => (d : ℤ))
def finC (D : Data4) (best : Cand) : Bool × List ℤ × ℤ :=
  if best.1 && decide (mvL D.rows (best.2.2.1 ++ best.2.2.2) = D.b) then
    (true, best.2.2.1 ++ best.2.2.2, best.2.1) else (false, [], 0)
def fbC (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) : Bool × List ℤ × ℤ :=
  if boxNonemptyE D then finC D (bestCand (candsC vw cmin D pad)) else (false, [], 0)
theorem castL (l : List ℕ) :
    List.map (fun d : ℤ => d) (l >>= fun a => pure (a : ℤ)) = l.map (fun d : ℕ => (d : ℤ)) := by
  induction l <;> simp_all
theorem fbL_eq (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) :
    fbL vw cmin D pad = fbC vw cmin D pad := by
  have hu : (uL D pad).length = D.lo.length + D.hi.length + pad.length := by
    simp [uL]
  have hidx : ((List.range pad.length).filter fun i =>
      decide ((digitsQ (MfL D pad) D.k i).2 = 0)) = idxC D pad := by
    unfold idxC
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [digitsQ_eq, powF_eq, List.length_take]
    simp only [decide_eq_decide]
    exact quot_zero_iff _ _ _ _ (by omega)
  have hc : ∀ i ∈ idxC D pad,
      resCand vw cmin D pad (MfL D pad)
        ((digitsQ (MfL D pad) D.k i).1.map fun d : ℕ => (d : ℤ)) =
      resCand vw cmin D pad (MfL D pad)
        ((dgL (MfL D pad) i D.k (uL D pad)).map fun d : ℕ => (d : ℤ)) := by
    intro i _
    rw [resCand_take vw cmin D pad _ _ (D.lo.length + D.hi.length) (by omega) (by omega),
      resCand_take vw cmin D pad _ ((dgL (MfL D pad) i D.k (uL D pad)).map fun d : ℕ => (d : ℤ))
        (D.lo.length + D.hi.length) (by omega) (by omega),
      take_digits _ _ _ (uL D pad) _ (by omega)]
  unfold fbL
  simp only [castL]
  rw [show D.k * perL (3 * D.k) (maxLocL D + 1) pad = MfL D pad from rfl, hidx,
    List.map_congr_left hc]
  rfl
section fbpoly
variable {vw : VW} {cmin : CM}
theorem uL_c : Poly (fun x : Data4 × List Unit => uL x.1 x.2) := by unfold uL; fun_prop
theorem MfL_c : Poly (fun x : Data4 × List Unit => MfL x.1 x.2) := by unfold MfL; fun_prop
theorem idxC_c : Poly (fun x : Data4 × List Unit => idxC x.1 x.2) := by
  unfold idxC
  have h1 := uL_c; have h2 := MfL_c
  fun_prop
theorem dgL_c {α : Type} [Coding α] {M i k : α → ℕ} {u : α → List Unit}
    (hM : Poly M) (hi : Poly i) (hk : Poly k) (hu : Poly u) :
    Poly (fun x => dgL (M x) (i x) (k x) (u x)) := by
  unfold dgL; fun_prop
theorem candsC_c (hvw : Poly vw) (hcm : Poly cmin) :
    Poly (fun x : Data4 × List Unit => candsC vw cmin x.1 x.2) := by
  unfold candsC
  have h1 := uL_c; have h2 := MfL_c; have h3 := idxC_c
  have hr := resCand_c hvw hcm
  clear hvw hcm
  have hin : Poly (fun y : (Data4 × List Unit) × ℕ =>
      (((y.1.1, y.1.2, MfL y.1.1 y.1.2),
        (dgL (MfL y.1.1 y.1.2) y.2 y.1.1.k (uL y.1.1 y.1.2)).map fun d : ℕ => (d : ℤ)) : RIn)) := by
    have : Poly (fun y : (Data4 × List Unit) × ℕ =>
        dgL (MfL y.1.1 y.1.2) y.2 y.1.1.k (uL y.1.1 y.1.2)) :=
      dgL_c (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop
  have hf : Poly (fun y : (Data4 × List Unit) × ℕ =>
      resCand vw cmin y.1.1 y.1.2 (MfL y.1.1 y.1.2)
        ((dgL (MfL y.1.1 y.1.2) y.2 y.1.1.k (uL y.1.1 y.1.2)).map fun d : ℕ => (d : ℤ))) :=
    Automatic.Poly.comp (f := fun x : RIn => resCand vw cmin x.1.1 x.1.2.1 x.1.2.2 x.2)
      (g := fun y : (Data4 × List Unit) × ℕ =>
      (((y.1.1, y.1.2, MfL y.1.1 y.1.2),
        (dgL (MfL y.1.1 y.1.2) y.2 y.1.1.k (uL y.1.1 y.1.2)).map fun d : ℕ => (d : ℤ)) : RIn)) hr hin
  clear hr
  exact Automatic.Poly.list_map
    (f := fun (x : Data4 × List Unit) (i : ℕ) => resCand vw cmin x.1 x.2 (MfL x.1 x.2)
        ((dgL (MfL x.1 x.2) i x.1.k (uL x.1 x.2)).map fun d : ℕ => (d : ℤ)))
    (as := fun x : Data4 × List Unit => idxC x.1 x.2) hf h3
theorem finC_c : Poly (fun x : Data4 × Cand => finC x.1 x.2) := by
  unfold finC; fun_prop
theorem fbC_c (hvw : Poly vw) (hcm : Poly cmin) :
    Poly (fun x : Data4 × List Unit => fbC vw cmin x.1 x.2) := by
  unfold fbC
  have h1 := candsC_c hvw hcm
  clear hvw hcm
  have h2 : Poly (fun x : Data4 × List Unit => finC x.1 (bestCand (candsC vw cmin x.1 x.2))) :=
    Automatic.Poly.comp (f := fun x : Data4 × Cand => finC x.1 x.2)
      (g := fun x : Data4 × List Unit => (x.1, bestCand (candsC vw cmin x.1 x.2))) finC_c
      (by fun_prop)
  exact Automatic.Poly.ite (by fun_prop) h2 (by fun_prop)
theorem fbL_c (hvw : Poly vw) (hcm : Poly cmin) :
    Poly (fun x : Data4 × List Unit => fbL vw cmin x.1 x.2) := by
  simp only [fbL_eq]; exact fbC_c hvw hcm
end fbpoly
theorem main_poly' (vw : VW) (cmin : CM) (hvw : Poly vw) (hcm : Poly cmin) :
    Poly (fun x : Data4 × List Unit => mainL vw cmin x.1 x.2) := by
  have hfb := fbL_c hvw hcm
  clear hvw hcm
  have r1 : Poly (fun x : Data4 × List Unit => fbL vw cmin (truncL x.1 (gamL x.1)) x.2) :=
    Automatic.Poly.comp (f := fun x : Data4 × List Unit => fbL vw cmin x.1 x.2)
      (g := fun x : Data4 × List Unit => (truncL x.1 (gamL x.1), x.2)) hfb (by fun_prop)
  have r2 : Poly (fun x : Data4 × List Unit => fbL vw cmin (recL x.1 (gamL x.1)) x.2) :=
    Automatic.Poly.comp (f := fun x : Data4 × List Unit => fbL vw cmin x.1 x.2)
      (g := fun x : Data4 × List Unit => (recL x.1 (gamL x.1), x.2)) hfb (by fun_prop)
  have e : (fun x : Data4 × List Unit => mainL vw cmin x.1 x.2) = fun x =>
      if (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).1 then
        (if decide ((fbL vw cmin (recL x.1 (gamL x.1)) x.2).2.2 < 0) then [false, true]
         else [true] ++ PARSE.encLI (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.1 ++
           PARSE.encI (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.2)
      else [false, false] := by
    funext x
    simp only [PARSE.encLI_eq, PARSE.encI_eq]
    rfl
  rw [e]
  have a1 : Poly (fun x : Data4 × List Unit => (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).1) :=
    Automatic.Poly.comp (f := fun p : Bool × List ℤ × ℤ => p.1)
      (g := fun x : Data4 × List Unit => fbL vw cmin (truncL x.1 (gamL x.1)) x.2) Automatic.Poly.fst r1
  have a2 : Poly (fun x : Data4 × List Unit => (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2) :=
    Automatic.Poly.comp (f := fun p : Bool × List ℤ × ℤ => p.2)
      (g := fun x : Data4 × List Unit => fbL vw cmin (truncL x.1 (gamL x.1)) x.2) Automatic.Poly.snd r1
  have a3 : Poly (fun x : Data4 × List Unit => (fbL vw cmin (recL x.1 (gamL x.1)) x.2).2) :=
    Automatic.Poly.comp (f := fun p : Bool × List ℤ × ℤ => p.2)
      (g := fun x : Data4 × List Unit => fbL vw cmin (recL x.1 (gamL x.1)) x.2) Automatic.Poly.snd r2
  have b1 : Poly (fun x : Data4 × List Unit =>
      PARSE.encLI (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.1) :=
    Automatic.Poly.comp (f := PARSE.encLI)
      (g := fun x : Data4 × List Unit => (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.1)
      PARSE.encLI_poly (by fun_prop)
  have b2 : Poly (fun x : Data4 × List Unit =>
      PARSE.encI (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.2) :=
    Automatic.Poly.comp (f := PARSE.encI)
      (g := fun x : Data4 × List Unit => (fbL vw cmin (truncL x.1 (gamL x.1)) x.2).2.2)
      PARSE.encI_poly (by fun_prop)
  exact Automatic.Poly.ite a1 (Automatic.Poly.ite (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop)
end FourBlockIP350.MN.B


