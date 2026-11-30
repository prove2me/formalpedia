-- Prove2me | Definitions.hex_27.hex_9e.Def_IPPComplexities_Unconditional_DiagMacro
-- name    : IPPComplexities_Unconditional_DiagMacro
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:30:45.406617+00:00
-- url     : https://prove2.me/theorems/279e7a71-6c2c-4166-a40f-ec03d05a98e1
-- title:
--   LOOP-program arithmetic macros
-- statement:
--   A library of arithmetic macros for the LOOP language $\mathrm{IProg}$ (definition `IPPComplexities_Unconditional_DiagLang`), together with their exact semantics and explicit cost bounds.
--
--   For variables $x,y,z$ and a scratch base $t$, each macro computes one operation into $x$, leaving the other program variables unchanged and the scratch variables $t,\dots,t+k-1$ zeroed. The operations are:
--
--   1. constants $x:=c$;
--   2. $x:=y+z$, $x:=y\dot- z$, $x:=y\cdot z$ and $x:=2^y$;
--   3. $x:=\lfloor y/2\rfloor$, $x:=\lfloor y/2^z\rfloor$, $x:=\lfloor y/z\rfloor$ and $x:=y\bmod z$;
--   4. $x:=\mathrm{bit}(y,z)$;
--   5. the comparisons $[y<z]$, $[y\le z]$, $[y=z]$ and the Boolean connectives on $\{0,1\}$.
--
--   For each macro, the library states its effect on the state and an upper bound on its cost in the IProg cost model, polynomial in the values involved. These macros are the arithmetic layer of the LOOP implementation of the decision procedure of the diagonal property in Theorem 1.1.
--
--   **Formalization Note** Macro and lemma names live in the namespace `IPPComplexities.Unconditional.Diag.Alg`; the specifications are stated in a frame form (`x := val`, temporaries zeroed).
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9: Π_n found by exhaustive search in double-exponential time)

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
def seqs (p : IProg) : List IProg → IProg
  | [] => p
  | q :: qs => .seq p (seqs q qs)
def zeroRange (t : ℕ) : ℕ → List IProg
  | 0 => []
  | k + 1 => zeroRange t k ++ [.zero (t + k)]
def frame (s : ℕ → ℕ) (x val t k : ℕ) : ℕ → ℕ :=
  fun v => if v = x then val else if t ≤ v ∧ v < t + k then 0 else s v
def mSetc (x : ℕ) : ℕ → IProg
  | 0 => .zero x
  | c + 1 => .seq (mSetc x c) (.inc x)
def mAdd (x y z t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) z, .rep (t+1) (.inc t), .copy x t, .zero t, .zero (t+1)]
def mSub (x y z t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) z, .rep (t+1) (.dec t), .copy x t, .zero t, .zero (t+1)]
def mMul (x y z t : ℕ) : IProg :=
  seqs (.zero t) [.copy (t+1) y, .rep (t+1) (.rep z (.inc t)), .copy x t, .zero t, .zero (t+1)]
def mPow2 (x y t : ℕ) : IProg :=
  seqs (.zero t) [.inc t, .zero (t+2), .copy (t+1) y,
    .rep (t+1) (.seq (.copy (t+2) t) (.rep (t+2) (.inc t))),
    .copy x t, .zero t, .zero (t+1), .zero (t+2)]
def mHalve (x y t : ℕ) : IProg :=
  seqs (.zero t) [.zero (t+1), .copy (t+2) y,
    .rep (t+2) (.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1))),
    .copy x t, .zero t, .zero (t+1), .zero (t+2)]
def mShr (x y i t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) i, .rep (t+1) (mHalve t t (t+2)), .copy x t,
    .zero t, .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4)]
def mLt (x y z t : ℕ) : IProg :=
  seqs (mSub t z y (t+1)) [.ifnz t (mSetc x 1) (.zero x), .zero t, .zero (t+1), .zero (t+2)]
def mLe (x y z t : ℕ) : IProg :=
  seqs (mLt t z y (t+1)) [.ifnz t (.zero x) (mSetc x 1), .zero t, .zero (t+1), .zero (t+2),
    .zero (t+3)]
def mEq (x y z t : ℕ) : IProg :=
  seqs (mLt t y z (t+2)) [mLt (t+1) z y (t+2), .ifnz t (.zero x) (.ifnz (t+1) (.zero x) (mSetc x 1)),
    .zero t, .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4)]
def dmCore (y z t : ℕ) : IProg :=
  seqs (.zero (t+1)) [.zero (t+3), .copy t y, .copy (t+2) y,
    .ifnz z (.rep (t+2) (.seq (mLt (t+3) t z (t+4))
      (.ifnz (t+3) (.zero (t+3)) (.seq (mSub t t z (t+4)) (.inc (t+1))))))
      (.zero (t+1))]
def mDiv (x y z t : ℕ) : IProg := seqs (dmCore y z t) ([.copy x (t+1)] ++ zeroRange t 7)
def mMod (x y z t : ℕ) : IProg := seqs (dmCore y z t) ([.copy x t] ++ zeroRange t 7)
def mBit (x a i t : ℕ) : IProg :=
  seqs (mShr t a i (t+1)) ([mSetc (t+1) 2, mMod x t (t+1) (t+2)] ++ zeroRange t 9)
def mAnd (x y z : ℕ) : IProg := .ifnz y (.ifnz z (mSetc x 1) (.zero x)) (.zero x)
def mOr (x y z : ℕ) : IProg := .ifnz y (mSetc x 1) (.ifnz z (mSetc x 1) (.zero x))
def mNot (x y : ℕ) : IProg := .ifnz y (.zero x) (mSetc x 1)
namespace PMacro
open IPPComplexities.Unconditional.Diag
@[simp] theorem seqs_nil (p : IProg) : seqs p [] = p := rfl
@[simp] theorem seqs_cons (p q : IProg) (qs : List IProg) : seqs p (q :: qs) = .seq p (seqs q qs) := rfl
@[simp] theorem ex_seq (p q : IProg) (s : IState) : (IProg.seq p q).exec s = q.exec (p.exec s) := rfl
@[simp] theorem ex_zero (x : ℕ) (s : IState) : (IProg.zero x).exec s = (Function.update s.1 x 0, s.2) := rfl
@[simp] theorem ex_inc (x : ℕ) (s : IState) : (IProg.inc x).exec s = (Function.update s.1 x (s.1 x + 1), s.2) := rfl
@[simp] theorem ex_dec (x : ℕ) (s : IState) : (IProg.dec x).exec s = (Function.update s.1 x (s.1 x - 1), s.2) := rfl
@[simp] theorem ex_copy (x y : ℕ) (s : IState) : (IProg.copy x y).exec s = (Function.update s.1 x (s.1 y), s.2) := rfl
@[simp] theorem ex_rep (x : ℕ) (p : IProg) (s : IState) : (IProg.rep x p).exec s = p.exec^[s.1 x] s := rfl
@[simp] theorem ex_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).exec s = if s.1 x ≠ 0 then p.exec s else q.exec s := rfl
@[simp] theorem co_seq (p q : IProg) (s : IState) : (IProg.seq p q).cost s = p.cost s + q.cost (p.exec s) + 1 := rfl
@[simp] theorem co_zero (x : ℕ) (s : IState) : (IProg.zero x).cost s = s.1 x + 1 := rfl
@[simp] theorem co_inc (x : ℕ) (s : IState) : (IProg.inc x).cost s = 1 := rfl
@[simp] theorem co_dec (x : ℕ) (s : IState) : (IProg.dec x).cost s = 1 := rfl
@[simp] theorem co_copy (x y : ℕ) (s : IState) : (IProg.copy x y).cost s = s.1 x + s.1 y + 1 := rfl
@[simp] theorem co_rep (x : ℕ) (p : IProg) (s : IState) :
    (IProg.rep x p).cost s = s.1 x + 1 + ∑ i ∈ Finset.range (s.1 x), p.cost (p.exec^[i] s) := rfl
@[simp] theorem co_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).cost s = s.1 x + 1 + if s.1 x ≠ 0 then p.cost s else q.cost s := rfl
theorem zr7 (t : ℕ) : zeroRange t 7 = [.zero (t+0), .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4),
    .zero (t+5), .zero (t+6)] := rfl
theorem zr9 (t : ℕ) : zeroRange t 9 = [.zero (t+0), .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4),
    .zero (t+5), .zero (t+6), .zero (t+7), .zero (t+8)] := rfl
theorem iter_inc (t n : ℕ) (s : IState) :
    (IProg.inc t).exec^[n] s = (Function.update s.1 t (s.1 t + n), s.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [add_assoc]
theorem iter_dec (t n : ℕ) (s : IState) :
    (IProg.dec t).exec^[n] s = (Function.update s.1 t (s.1 t - n), s.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Nat.sub_add_eq]
theorem iter_mul (t z n : ℕ) (h : z ≠ t) (s : IState) :
    (IProg.rep z (.inc t)).exec^[n] s = (Function.update s.1 t (s.1 t + n * s.1 z), s.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_rep, iter_inc, Function.update_of_ne h, Function.update_self, Function.update_idem]
    congr 2; ring
theorem frame_x (f : ℕ → ℕ) (x val t k : ℕ) : frame f x val t k x = val := by simp [frame]
theorem frame_ne (f : ℕ → ℕ) (x val t k w : ℕ) (h1 : w ≠ x) (h2 : w < t ∨ t + k ≤ w) :
    frame f x val t k w = f w := by
  simp only [frame, if_neg h1]; rw [if_neg]; omega
theorem frame_in (f : ℕ → ℕ) (x val t k w : ℕ) (h1 : w ≠ x) (h2 : t ≤ w) (h3 : w < t + k) :
    frame f x val t k w = 0 := by
  simp only [frame, if_neg h1]; rw [if_pos]; omega
end PMacro
open PMacro
theorem mSetc_exec (x c : ℕ) (s : IState) :
    (mSetc x c).exec s = (Function.update s.1 x c, s.2) := by
  induction c with
  | zero => rfl
  | succ c ih => simp [mSetc, ih]
theorem mAdd_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mAdd x y z t).exec s = (frame s.1 x (s.1 y + s.1 z) t 2, s.2) := by
  simp only [mAdd, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_inc]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem mSub_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mSub x y z t).exec s = (frame s.1 x (s.1 y - s.1 z) t 2, s.2) := by
  simp only [mSub, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_dec]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem mMul_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mMul x y z t).exec s = (frame s.1 x (s.1 y * s.1 z) t 2, s.2) := by
  simp only [mMul, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_mul t z _ (by omega)]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem PMacro.iter_pow2 (t n : ℕ) (f : ℕ → ℕ) (l : List Bool) (h1 : f t = 1) (h2 : f (t+2) = 0) :
    (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).exec^[n] (f, l) =
      (Function.update (Function.update f t (2 ^ n)) (t+2) (2 ^ n / 2), l) := by
  induction n with
  | zero =>
    refine Prod.ext (funext fun v => ?_) rfl
    simp only [Function.iterate_zero, id, Function.update_apply]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_seq, ex_copy, ex_rep, iter_inc]
    refine Prod.ext (funext fun v => ?_) rfl
    have e1 : 2 ^ (n+1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    simp only [Function.update_apply]
    split_ifs <;> omega
theorem PMacro.iter_halve (t n : ℕ) (f : ℕ → ℕ) (l : List Bool) (h1 : f (t+1) = 0) :
    (IProg.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1))).exec^[n] (f, l) =
      (Function.update (Function.update f t (f t + n / 2)) (t+1) (n % 2), l) := by
  induction n with
  | zero =>
    refine Prod.ext (funext fun v => ?_) rfl
    simp only [Function.iterate_zero, id, Function.update_apply]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_seq, ex_inc, ex_zero, ex_ifnz, Function.update_self]
    split_ifs with hc <;> refine Prod.ext (funext fun v => ?_) rfl <;>
      simp only [Function.update_apply] <;> split_ifs <;> omega
theorem mPow2_exec (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) :
    (mPow2 x y t).exec s = (frame s.1 x (2 ^ s.1 y) t 3, s.2) := by
  simp only [mPow2, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, ex_inc]
  rw [iter_pow2]
  · refine Prod.ext (funext fun v => ?_) rfl
    simp only [frame, Function.update_apply]
    split_ifs <;> omega
  · simp
  · simp
theorem mHalve_exec (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) :
    (mHalve x y t).exec s = (frame s.1 x (s.1 y / 2) t 3, s.2) := by
  simp only [mHalve, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero]
  rw [iter_halve]
  · refine Prod.ext (funext fun v => ?_) rfl
    simp only [frame, Function.update_apply]
    split_ifs <;> omega
  · simp
theorem PMacro.iter_shr (t n : ℕ) (s : IState) :
    (mHalve t t (t+2)).exec^[n] s = if n = 0 then s else (frame s.1 t (s.1 t / 2 ^ n) (t+2) 3, s.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, mHalve_exec t t (t+2) (by omega) (by omega)]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, if_false, Nat.add_one_ne_zero]
      refine Prod.ext (funext fun v => ?_) rfl
      simp only [frame]
      split_ifs <;> first | omega | (simp [Nat.div_div_eq_div_mul, pow_succ]) 
theorem mShr_exec (x y i t : ℕ) (hx : x < t) (hy : y < t) (hi : i < t) (s : IState) :
    (mShr x y i t).exec s = (frame s.1 x (s.1 y / 2 ^ s.1 i) t 5, s.2) := by
  simp only [mShr, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_shr, Function.update_self]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mLt_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mLt x y z t).exec s = (frame s.1 x (if s.1 y < s.1 z then 1 else 0) t 3, s.2) := by
  simp only [mLt, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mSub_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mLe_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mLe x y z t).exec s = (frame s.1 x (if s.1 y ≤ s.1 z then 1 else 0) t 4, s.2) := by
  simp only [mLe, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mLt_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mEq_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mEq x y z t).exec s = (frame s.1 x (if s.1 y = s.1 z then 1 else 0) t 5, s.2) := by
  simp only [mEq, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mLt_exec t y z (t+2) (by omega) (by omega) (by omega),
    mLt_exec (t+1) z y (t+2) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  by_cases h1 : s.1 y < s.1 z <;> by_cases h2 : s.1 z < s.1 y <;>
    simp only [h1, h2, if_true, if_false, ne_eq, one_ne_zero, not_true, not_false_eq_true] <;>
    (try omega) <;>
    (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
     split_ifs <;> omega)
theorem mAnd_exec (x y z : ℕ) (s : IState) :
    (mAnd x y z).exec s =
      (Function.update s.1 x (if s.1 y ≠ 0 ∧ s.1 z ≠ 0 then 1 else 0), s.2) := by
  simp only [mAnd, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
theorem mOr_exec (x y z : ℕ) (s : IState) :
    (mOr x y z).exec s =
      (Function.update s.1 x (if s.1 y ≠ 0 ∨ s.1 z ≠ 0 then 1 else 0), s.2) := by
  simp only [mOr, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
theorem mNot_exec (x y : ℕ) (s : IState) :
    (mNot x y).exec s = (Function.update s.1 x (if s.1 y = 0 then 1 else 0), s.2) := by
  simp only [mNot, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
namespace PMacro
def dmBody (t z : ℕ) : IProg :=
  .seq (mLt (t+3) t z (t+4)) (.ifnz (t+3) (.zero (t+3)) (.seq (mSub t t z (t+4)) (.inc (t+1))))
theorem dmCore_eq (y z t : ℕ) : dmCore y z t = seqs (.zero (t+1)) [.zero (t+3), .copy t y, .copy (t+2) y,
    .ifnz z (.rep (t+2) (dmBody t z)) (.zero (t+1))] := rfl
theorem body_exec (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) :
    (dmBody t z).exec (f, l) = (Function.update (Function.update (frame f (t+3) 0 (t+4) 3) t
      (if f t < f z then f t else f t - f z)) (t+1)
      (if f t < f z then f (t+1) else f (t+1) + 1), l) := by
  simp only [dmBody, ex_seq, ex_ifnz, ex_zero, ex_inc, mLt_exec (t+3) t z (t+4) (by omega) (by omega) (by omega),
    mSub_exec t t z (t+4) (by omega) (by omega) (by omega)]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  by_cases h : f t < f z <;>
    simp only [h, if_true, if_false, ne_eq, one_ne_zero, not_true, not_false_eq_true] <;>
    (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
     split_ifs <;> first | omega | (subst_vars; omega))
theorem upd7 (g : ℕ → ℕ) (t : ℕ) : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update g t 0) (t+1) 0) (t+2) 0) (t+3) 0) (t+4) 0) (t+5) 0)
    (t+6) 0 = fun v => if t ≤ v ∧ v < t + 7 then 0 else g v := by
  funext v; simp only [Function.update_apply]; split_ifs <;> omega
theorem upd9 (g : ℕ → ℕ) (t : ℕ) : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update g t 0) (t+1) 0)
    (t+2) 0) (t+3) 0) (t+4) 0) (t+5) 0) (t+6) 0) (t+7) 0) (t+8) 0 =
    fun v => if t ≤ v ∧ v < t + 9 then 0 else g v := by
  funext v; simp only [Function.update_apply]; split_ifs <;> omega
theorem iter_inv {g : IState → IState} (P : ℕ → IState → Prop) (s : IState) (h0 : P 0 s)
    (hs : ∀ k st, P k st → P (k+1) (g st)) (n : ℕ) : P n (g^[n] s) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [Function.iterate_succ_apply']; exact hs n _ ih
def DmInv (t z : ℕ) (f : ℕ → ℕ) (l : List Bool) (n : ℕ) (st : IState) : Prop :=
  st.2 = l ∧ st.1 t = f t - min n (f t / f z) * f z ∧ st.1 (t+1) = min n (f t / f z) ∧
    (∀ w, w ≠ t → w ≠ t+1 → (w < t+3 ∨ t+7 ≤ w) → st.1 w = f w) ∧
    (∀ w, t+3 ≤ w → w < t+7 → st.1 w ≤ f w)
theorem dm_loop (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) (hZ : f z ≠ 0) (h1 : f (t+1) = 0)
    (n : ℕ) : DmInv t z f l n ((dmBody t z).exec^[n] (f, l)) := by
  refine iter_inv (DmInv t z f l) (f, l) ?_ ?_ n
  · refine ⟨rfl, by simp, by simp [h1], fun w _ _ _ => rfl, fun w _ _ => le_refl _⟩
  · rintro k ⟨g, l'⟩ ⟨h2, ht, ht1, hfr, hle⟩
    simp only at h2 ht ht1 hfr hle
    subst h2
    rw [body_exec t z hz]
    have hgz : g z = f z := hfr z (by omega) (by omega) (by omega)
    have hZpos : 0 < f z := Nat.pos_of_ne_zero hZ
    have hmod := Nat.div_add_mod' (f t) (f z)
    have hlt := Nat.mod_lt (f t) hZpos
    have a2 : f t / f z * f z ≤ f t := Nat.div_mul_le_self _ _
    have e : (k+1) * f z = k * f z + f z := by ring
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [hgz]
      rcases Nat.lt_or_ge k (f t / f z) with h | h
      · have a1 : (k+1) * f z ≤ f t / f z * f z := Nat.mul_le_mul_right _ h
        rw [Nat.min_eq_left (by omega)] at ht; rw [Nat.min_eq_left (by omega), if_neg (by omega)]
        omega
      · rw [Nat.min_eq_right h] at ht; rw [Nat.min_eq_right (by omega), if_pos (by omega)]
        omega
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [hgz]
      rcases Nat.lt_or_ge k (f t / f z) with h | h
      · have a1 : (k+1) * f z ≤ f t / f z * f z := Nat.mul_le_mul_right _ h
        rw [Nat.min_eq_left (by omega)] at ht ht1; rw [Nat.min_eq_left (by omega), if_neg (by omega)]
        omega
      · rw [Nat.min_eq_right h] at ht ht1; rw [Nat.min_eq_right (by omega), if_pos (by omega)]
        omega
    · intro w hw1 hw2 hw3
      simp only
      rw [Function.update_of_ne hw2, Function.update_of_ne hw1,
        frame_ne _ _ _ _ _ _ (by omega) (by omega)]
      exact hfr w hw1 hw2 hw3
    · intro w hw1 hw2
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hw : w = t+3
      · subst hw; rw [frame_x]; exact Nat.zero_le _
      · rw [frame_in _ _ _ _ _ _ hw (by omega) (by omega)]; exact Nat.zero_le _
theorem dmCore_spec (y z t : ℕ) (hy : y < t) (hz : z < t) (s : IState) :
    ((dmCore y z t).exec s).2 = s.2 ∧ ((dmCore y z t).exec s).1 t = s.1 y % s.1 z ∧
    ((dmCore y z t).exec s).1 (t+1) = s.1 y / s.1 z ∧
    (∀ w, (w < t ∨ t + 7 ≤ w) → ((dmCore y z t).exec s).1 w = s.1 w) ∧
    (∀ w, t + 2 ≤ w → w < t + 7 → ((dmCore y z t).exec s).1 w ≤ s.1 y + s.1 w) := by
  rw [dmCore_eq]
  simp only [seqs_cons, seqs_nil, ex_seq, ex_zero, ex_copy, ex_ifnz, ex_rep]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  split_ifs with hz0
  · obtain ⟨h2, ht, ht1, hfr, hle⟩ := dm_loop t z hz (Function.update (Function.update (Function.update
      (Function.update s.1 (t+1) 0) (t+3) 0) t (s.1 y)) (t+2) (s.1 y)) s.2
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hz0)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]) (s.1 y)
    simp (disch := omega) only [Function.update_self, Function.update_of_ne] at ht ht1
    have hq : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
    rw [Nat.min_eq_right hq] at ht ht1
    have hmod := Nat.div_add_mod' (s.1 y) (s.1 z)
    refine ⟨h2, by omega, ht1, ?_, ?_⟩
    · intro w hw
      rw [hfr w (by omega) (by omega) (by omega)]
      simp (disch := omega) only [Function.update_of_ne]
    · intro w hw1 hw2
      by_cases hw : w = t + 2
      · subst hw
        rw [hfr _ (by omega) (by omega) (by omega)]
        simp only [Function.update_self]; omega
      · have := hle w (by omega) hw2
        revert this
        simp only [Function.update_apply]
        split_ifs <;> omega
  · simp only [not_not] at hz0
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, hz0, Nat.mod_zero]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, hz0, Nat.div_zero]
    · intro w hw
      simp only [Function.update_apply]
      split_ifs <;> omega
    · intro w hw1 hw2
      simp only [Function.update_apply]
      split_ifs <;> omega
end PMacro
theorem mDiv_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mDiv x y z t).exec s = (frame s.1 x (s.1 y / s.1 z) t 7, s.2) := by
  simp only [mDiv, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_zero, add_zero, upd7]
  obtain ⟨h2, ht, ht1, hfr, -⟩ := dmCore_spec y z t hy hz s
  generalize (dmCore y z t).exec s = st at h2 ht ht1 hfr
  refine Prod.ext (funext fun v => ?_) h2
  simp only [frame, Function.update_apply]
  split_ifs <;> first | omega | (have := hfr v (by omega); omega)
theorem mMod_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mMod x y z t).exec s = (frame s.1 x (s.1 y % s.1 z) t 7, s.2) := by
  simp only [mMod, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_zero, add_zero, upd7]
  obtain ⟨h2, ht, ht1, hfr, -⟩ := dmCore_spec y z t hy hz s
  generalize (dmCore y z t).exec s = st at h2 ht ht1 hfr
  refine Prod.ext (funext fun v => ?_) h2
  simp only [frame, Function.update_apply]
  split_ifs <;> first | omega | (have := hfr v (by omega); omega)
theorem mBit_exec (x a i t : ℕ) (hx : x < t) (ha : a < t) (hi : i < t) (s : IState) :
    (mBit x a i t).exec s = (frame s.1 x (bit (s.1 a) (s.1 i)) t 9, s.2) := by
  simp only [mBit, zr9, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_zero, mSetc_exec,
    mShr_exec t a i (t+1) (by omega) (by omega) (by omega),
    mMod_exec x t (t+1) (t+2) (by omega) (by omega) (by omega), add_zero, upd9]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply, bit]
  split_ifs <;> first | omega | (subst_vars; omega)
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
open PMacro
def TB (s : ℕ → ℕ) (t k B : ℕ) : Prop := ∀ v, t ≤ v → v < t + k → s v ≤ B
namespace PMacro
theorem mSetc_cost_eq (x c : ℕ) (s : IState) : (mSetc x c).cost s = s.1 x + 1 + 2 * c := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih =>
    simp only [mSetc, co_seq, co_inc, ih]; ring
theorem sum_le_const (n C : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ C) :
    ∑ i ∈ Finset.range n, f i ≤ n * C := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f C (fun i hi => h i (Finset.mem_range.mp hi))
  simpa using this
theorem geom2 (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
theorem mAdd_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y + s.1 z ≤ B) : (mAdd x y z t).cost s ≤ 10 * B + 11 := by
  simp only [mAdd, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, iter_inc, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  omega
theorem mSub_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B) :
    (mSub x y z t).cost s ≤ 10 * B + 11 := by
  simp only [mSub, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_dec, co_zero, ex_copy, ex_rep,
    ex_zero, iter_dec, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  omega
end PMacro
theorem mSetc_cost (x c : ℕ) (s : IState) (B : ℕ) (hx : s.1 x ≤ B) (hc : c ≤ B) :
    (mSetc x c).cost s ≤ 4 * (B + 1) := by
  rw [mSetc_cost_eq]; omega
theorem mAdd_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y + s.1 z ≤ B) : (mAdd x y z t).cost s ≤ 20 * (B + 1) := by
  have := mAdd_tight x y z t hx hy hz s B hxB hyB hzB htB hv; omega
theorem mSub_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B) :
    (mSub x y z t).cost s ≤ 20 * (B + 1) := by
  have := mSub_tight x y z t hx hy hz s B hxB hyB hzB htB; omega
theorem mMul_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y * s.1 z ≤ B) : (mMul x y z t).cost s ≤ 20 * (B + 1) ^ 2 := by
  simp only [mMul, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, iter_mul t z _ (by omega : z ≠ t), iter_inc, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have e : s.1 y * (s.1 z + 1 + s.1 z) = 2 * (s.1 y * s.1 z) + s.1 y := by ring
  have e2 : (B + 1) ^ 2 = B * B + 2 * B + 1 := by ring
  rw [e, e2]
  omega
namespace PMacro
theorem pow2_body_cost (t i : ℕ) (f : ℕ → ℕ) (l : List Bool) :
    (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).cost
      (Function.update (Function.update f t (2 ^ i)) (t+2) (2 ^ i / 2), l) ≤ 4 * 2 ^ i + 3 := by
  simp only [co_seq, co_copy, co_rep, co_inc, ex_copy, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  omega
end PMacro
theorem PMacro.pow2_loop_cost (t : ℕ) (st : IState) (h1 : st.1 t = 1) (h2 : st.1 (t+2) = 0) :
    (IProg.rep (t+1) (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t)))).cost st ≤
      st.1 (t+1) + 1 + (4 * 2 ^ st.1 (t+1) + 3 * st.1 (t+1)) := by
  obtain ⟨f, l⟩ := st
  simp only at h1 h2
  simp only [co_rep]
  rw [Finset.sum_congr rfl (fun i _ => by rw [iter_pow2 _ _ _ _ h1 h2])]
  have : ∀ n, ∑ i ∈ Finset.range n, (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).cost
      (Function.update (Function.update f t (2 ^ i)) (t+2) (2 ^ i / 2), l) ≤ 4 * (2 ^ n) + 3 * n := by
    intro n
    calc _ ≤ ∑ i ∈ Finset.range n, (4 * 2 ^ i + 3) := Finset.sum_le_sum (fun i _ => pow2_body_cost _ _ _ _)
      _ = 4 * (∑ i ∈ Finset.range n, 2 ^ i) + 3 * n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ 4 * 2 ^ n + 3 * n := by have := geom2 n; omega
  have := this (f (t+1))
  omega
theorem mPow2_cost (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (htB : TB s.1 t 3 B) (hv : 2 ^ s.1 y ≤ B) :
    (mPow2 x y t).cost s ≤ 40 * (B + 1) := by
  simp only [mPow2, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, ex_inc]
  rw [iter_pow2 _ _ _ _ (by simp) (by simp)]
  generalize hR : (IProg.rep (t+1) _).cost _ = R
  have hRb := hR ▸ pow2_loop_cost t _ (by simp) (by simp)
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  have hy2 : s.1 y < 2 ^ s.1 y := Nat.lt_two_pow_self
  have hd : 2 ^ s.1 y / 2 ≤ 2 ^ s.1 y := Nat.div_le_self _ _
  omega
theorem PMacro.halve_loop_cost (t : ℕ) (st : IState) (h1 : st.1 (t+1) = 0) :
    (IProg.rep (t+2) (IProg.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1)))).cost st ≤
      st.1 (t+2) + 1 + st.1 (t+2) * 6 := by
  obtain ⟨f, l⟩ := st
  simp only at h1 ⊢
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  rw [iter_halve _ _ _ _ h1]
  simp only [co_ifnz, co_seq, co_inc, co_zero, ex_inc]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  split_ifs <;> omega
theorem mHalve_cost (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (htB : TB s.1 t 3 B) :
    (mHalve x y t).cost s ≤ 40 * (B + 1) := by
  simp only [mHalve, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_zero, ex_copy, ex_rep, ex_zero]
  rw [iter_halve _ _ _ _ (by simp)]
  generalize hR : (IProg.rep (t+2) _).cost _ = R
  have hRb := hR ▸ halve_loop_cost t _ (by simp)
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  have hm : s.1 y * 6 ≤ B * 6 := Nat.mul_le_mul_right _ hyB
  omega
theorem PMacro.shr_loop_cost (t : ℕ) (st : IState) (B : ℕ) (hB : st.1 t ≤ B) (htB : TB st.1 (t+2) 3 B) :
    (IProg.rep (t+1) (mHalve t t (t+2))).cost st ≤ st.1 (t+1) + 1 + st.1 (t+1) * (40 * (B + 1)) := by
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  rw [iter_shr]
  split_ifs with h0
  · exact mHalve_cost t t (t+2) (by omega) (by omega) st B hB hB htB
  · have hd : st.1 t / 2 ^ i ≤ B := le_trans (Nat.div_le_self _ _) hB
    refine mHalve_cost t t (t+2) (by omega) (by omega) _ B ?_ ?_ ?_
    · simp only [frame_x]; exact hd
    · simp only [frame_x]; exact hd
    · intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) h1 h2]; exact Nat.zero_le _
theorem mShr_cost (x y i t : ℕ) (hx : x < t) (hy : y < t) (hi : i < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hiB : s.1 i ≤ B) (htB : TB s.1 t 5 B) :
    (mShr x y i t).cost s ≤ 100 * (B + 1) ^ 2 := by
  simp only [mShr, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_zero, ex_copy, ex_rep, ex_zero, iter_shr]
  generalize hR : (IProg.rep (t+1) _).cost _ = R
  have hRb := hR ▸ shr_loop_cost t _ B (by simp; exact hyB)
    (by intro v h1 h2; simp (disch := omega) only [Function.update_of_ne]; exact htB v (by omega) (by omega))
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  have h5 := htB (t+4) (by omega) (by omega)
  have hm : s.1 i * (40 * (B + 1)) ≤ B * (40 * (B + 1)) := Nat.mul_le_mul_right _ hiB
  have e1 : B * (40 * (B + 1)) = 40 * (B * B) + 40 * B := by ring
  have e2 : 100 * (B + 1) ^ 2 = 100 * (B * B) + 200 * B + 100 := by ring
  have hd : s.1 y / 2 ^ s.1 i ≤ s.1 y := Nat.div_le_self _ _
  rw [e2]
  split_ifs with h0 <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] <;>
    omega
theorem PMacro.mLt_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 3 B) :
    (mLt x y z t).cost s ≤ 16 * B + 24 := by
  have hS := mSub_tight t z y (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hzB hyB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mLt, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mSub_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mLt_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 3 B) :
    (mLt x y z t).cost s ≤ 40 * (B + 1) := by
  have := mLt_tight x y z t hx hy hz s B hxB hyB hzB htB; omega
theorem mLe_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 4 B) :
    (mLe x y z t).cost s ≤ 60 * (B + 1) := by
  have hS := mLt_tight t z y (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hzB hyB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mLe, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mLt_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mEq_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 5 B) :
    (mEq x y z t).cost s ≤ 100 * (B + 1) := by
  have hS := mLt_tight t y z (t+2) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hyB hzB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mEq, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mLt_exec t y z (t+2) (by omega) (by omega) (by omega),
    mLt_exec (t+1) z y (t+2) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  generalize hR : (mLt (t+1) z y (t+2)).cost _ = R
  have hRb := hR ▸ mLt_tight (t+1) z y (t+2) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne]; exact htB (t+1) (by omega) (by omega))
    (by simp (disch := omega) only [frame_ne]; exact hzB)
    (by simp (disch := omega) only [frame_ne]; exact hyB)
    (by intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _)
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  have h5 := htB (t+4) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mAnd_cost (x y z : ℕ) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) :
    (mAnd x y z).cost s ≤ 10 * (B + 1) := by
  simp only [mAnd, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
theorem mOr_cost (x y z : ℕ) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) :
    (mOr x y z).cost s ≤ 10 * (B + 1) := by
  simp only [mOr, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
theorem mNot_cost (x y : ℕ) (s : IState) (B : ℕ) (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) :
    (mNot x y).cost s ≤ 10 * (B + 1) := by
  simp only [mNot, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
namespace PMacro
theorem dm_body_cost (t z : ℕ) (hz : z < t) (st : IState) (B : ℕ) (ht : st.1 t ≤ B) (hzB : st.1 z ≤ B)
    (h3 : ∀ w, t + 3 ≤ w → w < t + 7 → st.1 w ≤ B) : (dmBody t z).cost st ≤ 26 * B + 40 := by
  have hL := mLt_tight (t+3) t z (t+4) (by omega) (by omega) (by omega) st B (h3 (t+3) (by omega) (by omega))
    ht hzB (fun v h1 h2 => h3 v (by omega) (by omega))
  simp only [dmBody, co_seq, co_ifnz, co_zero, co_inc, mLt_exec (t+3) t z (t+4) (by omega) (by omega) (by omega)]
  generalize hR : (mSub t t z (t+4)).cost _ = R
  have hRb := hR ▸ mSub_tight t t z (t+4) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne]; exact ht)
    (by simp (disch := omega) only [frame_ne]; exact ht)
    (by simp (disch := omega) only [frame_ne]; exact hzB)
    (by intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem dm_loop_cost (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) (hZ : f z ≠ 0) (h1 : f (t+1) = 0)
    (B : ℕ) (hft : f t ≤ B) (hfz : f z ≤ B) (h3 : ∀ w, t + 3 ≤ w → w < t + 7 → f w ≤ B) :
    (IProg.rep (t+2) (dmBody t z)).cost (f, l) ≤ f (t+2) + 1 + f (t+2) * (26 * B + 40) := by
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dm_loop t z hz f l hZ h1 i
  refine dm_body_cost t z hz _ B ?_ ?_ ?_
  · rw [ht]; omega
  · rw [hfr z (by omega) (by omega) (by omega)]; exact hfz
  · intro w a b; exact le_trans (hle w a b) (h3 w a b)
theorem dmCore_tight (y z t : ℕ) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (dmCore y z t).cost s ≤ 26 * (B * B) + 50 * B + 20 := by
  rw [dmCore_eq]
  simp only [seqs_cons, seqs_nil, co_seq, ex_seq, co_zero, co_copy, co_ifnz, ex_zero, ex_copy]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h0 := htB t (by omega) (by omega); have h1 := htB (t+1) (by omega) (by omega)
  have h2 := htB (t+2) (by omega) (by omega); have h3 := htB (t+3) (by omega) (by omega)
  split_ifs with hz0
  · generalize hR : (IProg.rep (t+2) _).cost _ = R
    have hRb := hR ▸ dm_loop_cost t z hz _ s.2
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hz0)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]) B
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hyB)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hzB)
      (by intro w a b; simp only [Function.update_apply]
          split_ifs <;> first | omega | exact htB w (by omega) (by omega))
    simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb
    have hm : s.1 y * (26 * B + 40) ≤ B * (26 * B + 40) := Nat.mul_le_mul_right _ hyB
    have e1 : B * (26 * B + 40) = 26 * (B * B) + 40 * B := by ring
    omega
  · omega
end PMacro
theorem mDiv_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (mDiv x y z t).cost s ≤ 200 * (B + 1) ^ 2 := by
  have hD := dmCore_tight y z t hy hz s B hyB hzB htB
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dmCore_spec y z t hy hz s
  simp only [mDiv, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy,
    co_zero, ex_copy, ex_zero, add_zero]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have hxx := hfr x (Or.inl hx)
  have k2 := hle (t+2) (by omega) (by omega); have k3 := hle (t+3) (by omega) (by omega)
  have k4 := hle (t+4) (by omega) (by omega); have k5 := hle (t+5) (by omega) (by omega)
  have k6 := hle (t+6) (by omega) (by omega)
  have j2 := htB (t+2) (by omega) (by omega); have j3 := htB (t+3) (by omega) (by omega)
  have j4 := htB (t+4) (by omega) (by omega); have j5 := htB (t+5) (by omega) (by omega)
  have j6 := htB (t+6) (by omega) (by omega)
  have hm1 : s.1 y % s.1 z ≤ s.1 y := Nat.mod_le _ _
  have hm2 : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
  have e2 : 200 * (B + 1) ^ 2 = 200 * (B * B) + 400 * B + 200 := by ring
  omega
theorem mMod_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (mMod x y z t).cost s ≤ 200 * (B + 1) ^ 2 := by
  have hD := dmCore_tight y z t hy hz s B hyB hzB htB
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dmCore_spec y z t hy hz s
  simp only [mMod, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy,
    co_zero, ex_copy, ex_zero, add_zero]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have hxx := hfr x (Or.inl hx)
  have k2 := hle (t+2) (by omega) (by omega); have k3 := hle (t+3) (by omega) (by omega)
  have k4 := hle (t+4) (by omega) (by omega); have k5 := hle (t+5) (by omega) (by omega)
  have k6 := hle (t+6) (by omega) (by omega)
  have j2 := htB (t+2) (by omega) (by omega); have j3 := htB (t+3) (by omega) (by omega)
  have j4 := htB (t+4) (by omega) (by omega); have j5 := htB (t+5) (by omega) (by omega)
  have j6 := htB (t+6) (by omega) (by omega)
  have hm1 : s.1 y % s.1 z ≤ s.1 y := Nat.mod_le _ _
  have hm2 : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
  have e2 : 200 * (B + 1) ^ 2 = 200 * (B * B) + 400 * B + 200 := by ring
  omega
theorem mBit_cost (x a i t : ℕ) (hx : x < t) (ha : a < t) (hi : i < t) (s : IState) (B : ℕ)
    (hB : 2 ≤ B) (hxB : s.1 x ≤ B) (haB : s.1 a ≤ B) (hiB : s.1 i ≤ B) (htB : TB s.1 t 9 B) :
    (mBit x a i t).cost s ≤ 400 * (B + 1) ^ 2 := by
  have hS := mShr_cost t a i (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    haB hiB (fun v h1 h2 => htB v (by omega) (by omega))
  have hd : s.1 a / 2 ^ s.1 i ≤ B := le_trans (Nat.div_le_self _ _) haB
  simp only [mBit, zr9, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_zero,
    ex_zero, mSetc_exec, mSetc_cost_eq, mShr_exec t a i (t+1) (by omega) (by omega) (by omega),
    mMod_exec x t (t+1) (t+2) (by omega) (by omega) (by omega), add_zero]
  generalize hR : (mMod x t (t+1) (t+2)).cost _ = R
  have hRb := hR ▸ mMod_cost x t (t+1) (t+2) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne, Function.update_of_ne]; exact hxB)
    (by simp (disch := omega) only [frame_x, Function.update_of_ne]; exact hd)
    (by simp only [Function.update_self]; exact hB)
    (by
      intro w h1 h2; simp only; rw [Function.update_of_ne (by omega)]
      by_cases hw : w < t + 6
      · rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _
      · rw [frame_ne _ _ _ _ _ _ (by omega) (by omega)]; exact htB w (by omega) (by omega))
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  have hP : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega
end IPPComplexities.Unconditional.Diag.Alg


