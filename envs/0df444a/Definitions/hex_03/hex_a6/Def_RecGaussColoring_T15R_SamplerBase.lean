-- Prove2me | Definitions.hex_03.hex_a6.Def_RecGaussColoring_T15R_SamplerBase
-- name    : RecGaussColoring_T15R_SamplerBase
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:20:46.557155+00:00
-- url     : https://prove2.me/theorems/03a6cc90-e3fa-582e-a54f-8c3079885a48
-- title:
--   Polynomial-time quantile sampler of Lemma 7.3 (library)
-- statement:
--   Polynomial-time certificates for the quantile sampler of Lemma 7.3 (STOC2027BoolCSP): `samplerW w` computes the explicit sampler output from the random word $w$, it is computable tidily in polynomial time on multitape Turing machines (`samplerW_pt`), and $\mathrm{samplerW}(\mathrm{ofFn}\, s) = \mathrm{sampleOut}\, b\, s$ for every $b$ and $s : \{0,1\}^b$ (`samplerW_spec`). Also included: polynomial-time rational powers, factorials and the truncated Taylor series `taylorS` of the normal integral.
--
--   This is the body of the accepted proof of `STOC2027BoolCSP.Approximation.Raw.sampler_polytime`, published as a reusable library.
-- source:
--   Accepted Prove2Me proofs of STOC2027BoolCSP.Approximation.Raw.sdp_polytime (submission f950abd4) and Raw.sampler_polytime (submission cd1a1b10); Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization, Ch. 3 (rounded central-cut ellipsoid method), Edmonds 1967 (Gaussian elimination heights)

import Mathlib
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

open Turing.MultiTapeTM

namespace STOC2027BoolCSP.Approximation.SamplerPT
open Encoding (encRat)

theorem rat_pow_pt : ComputableInPolyTime (fun p : ℚ × ℕ => p.1 ^ p.2) (encPair encRat encUnary) encRat := by
  have h : ComputableTidilyInPolyTime (fun p : ℚ × ℕ => List.replicate p.2 p.1) (encPair encRat encUnary) (encList encRat) := by
    fun_prop
  have := ComputableInPolyTime.rat_prod' (ComputableInPolyTime.of_tidy h)
  simpa [List.prod_replicate] using this

@[fun_prop]
theorem rat_pow' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => f a ^ g a) input encRat :=
  rat_pow_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

lemma factorial_eq (j : ℕ) : (j.factorial : ℚ) = ((List.range j).map (fun i => (((i + 1 : ℕ)) : ℚ))).prod := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.factorial_succ, List.range_succ, List.map_append, List.prod_append, ← ih]; push_cast; simp; ring

theorem rat_factorial_pt : ComputableInPolyTime (fun j : ℕ => (j.factorial : ℚ)) encUnary encRat := by
  have h : ComputableTidilyInPolyTime (fun j : ℕ => (List.range j).map (fun i => (((i + 1 : ℕ)) : ℚ))) encUnary (encList encRat) := by
    refine ComputableTidilyInPolyTime.mapWithInput (f := fun _ i => (((i + 1 : ℕ)) : ℚ)) ComputableTidilyInPolyTime.range ?_
    have : ComputableInPolyTime (fun p : ℕ × ℕ => (((p.2 + 1 : ℕ)) : ℚ)) (encPair encUnary encUnary) encRat := by
      fun_prop
    exact this.tidy
  have := ComputableInPolyTime.rat_prod' (ComputableInPolyTime.of_tidy h)
  have e : (fun j : ℕ => (j.factorial : ℚ)) = fun j => ((List.range j).map (fun i => (((i + 1 : ℕ)) : ℚ))).prod :=
    funext factorial_eq
  rw [e]; exact this

@[fun_prop]
theorem rat_factorial' {α : Type} {input : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => ((g a).factorial : ℚ)) input encRat :=
  rat_factorial_pt.comp hg

theorem natUnary_rat {α : Type} {input : α ↪ List Bool} {g : α → ℕ} (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => ((g a : ℕ) : ℚ)) input encRat :=
  ComputableInPolyTime.rat_natCast' (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp hg.tidy))

/-- Taylor term, in a form built from polynomial-time operations. -/
def termI (j : ℕ) (x : ℚ) : ℚ := x * (-(x * x)) ^ j / (2 ^ j * (j.factorial : ℚ) * (2 * (j : ℚ) + 1))

lemma termI_eq (j : ℕ) (x : ℚ) : termI j x = (-1) ^ j * x ^ (2 * j + 1) / (2 ^ j * (j.factorial : ℚ) * (2 * j + 1)) := by
  unfold termI
  rw [neg_pow, pow_succ, pow_mul]; ring

theorem termI_pt : ComputableInPolyTime (fun p : ℕ × ℚ => termI p.1 p.2) (encPair encUnary encRat) encRat := by
  unfold termI
  have hj : ComputableInPolyTime (fun p : ℕ × ℚ => p.1) (encPair encUnary encRat) encUnary := ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hx : ComputableInPolyTime (fun p : ℕ × ℚ => p.2) (encPair encUnary encRat) encRat := ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have h0 := ComputableInPolyTime.rat_mul' hx hx
  have h0' := ComputableInPolyTime.rat_neg' h0
  have h0'' := rat_pow' h0' hj
  have h1 := ComputableInPolyTime.rat_mul' hx h0''
  have h2 := ComputableInPolyTime.rat_two_pow' hj
  have hjq := natUnary_rat hj
  have h3 := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (encIn := encPair encUnary encRat) (encOut := encRat) (2 : ℚ)) hjq)
    (ComputableInPolyTime.const (encIn := encPair encUnary encRat) (encOut := encRat) (1 : ℚ))
  have h4 := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' h2 (rat_factorial' hj)) h3
  exact ComputableInPolyTime.rat_div' h1 h4

/-- The truncated Taylor sum as a list sum. -/
def taylorI (L : ℕ) (x : ℚ) : ℚ := ((List.range (L + 1)).map (fun j => termI j x)).sum

lemma list_sum_range (f : ℕ → ℚ) (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma taylorI_eq (L : ℕ) (x : ℚ) : taylorI L x = Sampler.taylorS L x := by
  unfold taylorI Sampler.taylorS
  rw [list_sum_range]
  simp only [termI_eq]

theorem taylorI_pt : ComputableInPolyTime (fun p : ℕ × ℚ => taylorI p.1 p.2) (encPair encUnary encRat) encRat := by
  unfold taylorI
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × ℚ => List.range (p.1 + 1)) (encPair encUnary encRat) (encList encUnary) := by
    fun_prop
  have hf : ComputableTidilyInPolyTime (fun q : (ℕ × ℚ) × ℕ => termI q.2 q.1.2) (encPair (encPair encUnary encRat) encUnary) encRat := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × ℚ) × ℕ => q.2) (encPair (encPair encUnary encRat) encUnary) encUnary :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    have h2 : ComputableInPolyTime (fun q : (ℕ × ℚ) × ℕ => q.1.2) (encPair (encPair encUnary encRat) encUnary) encRat :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have := termI_pt.comp (g := fun q : (ℕ × ℚ) × ℕ => (q.2, q.1.2)) (h1.prod h2)
    exact this.tidy
  have hm := ComputableTidilyInPolyTime.mapWithInput (f := fun p j => termI j p.2) hr hf
  exact ComputableInPolyTime.rat_sum' (ComputableInPolyTime.of_tidy hm)

theorem taylorS_pt : ComputableInPolyTime (fun p : ℕ × ℚ => Sampler.taylorS p.1 p.2) (encPair encUnary encRat) encRat := by
  simpa only [taylorI_eq] using taylorI_pt

/-! ### Size of the rational encoding -/

theorem length_encRat (q : ℚ) :
    (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have hb : ∀ n, (Encoding.encNat n).length = n.size := fun n => by
    rw [← Nat.size_eq_bits_len]; exact congrArg List.length (rfl : Encoding.encNat n = n.bits)
  have hi : ∀ z, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    rw [← hb]; rfl
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, hi, hb]
  ring

lemma den_div_le (A : ℤ) (d : ℕ) (hd : 0 < d) : ((A : ℚ) / (d : ℚ)).den ≤ d := by
  rw [div_eq_mul_inv]
  have := Rat.den_dvd A d
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  have h2 := Int.le_of_dvd (by exact_mod_cast hd) this
  rw [div_eq_mul_inv] at h2
  exact_mod_cast h2

lemma num_div_le (A : ℤ) (d : ℕ) (hd : 0 < d) : ((A : ℚ) / (d : ℚ)).num.natAbs ≤ A.natAbs := by
  have := Rat.num_dvd A (b := (d:ℤ)) (by exact_mod_cast hd.ne')
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  rcases eq_or_ne A 0 with h | h
  · subst h; simp
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr this)

/-- A dyadic rational `A / 2^i` with `|A| ≤ T 2^i` has an encoding of size `O(T + i)`. -/
lemma length_encRat_dyadic (A : ℤ) (i T : ℕ) (hA : A.natAbs ≤ T * 2 ^ i) :
    (encRat ((A : ℚ) / (2 : ℚ) ^ i)).length ≤ 3 * (T + i) + 6 := by
  have e : ((2 : ℚ) ^ i) = ((2 ^ i : ℕ) : ℚ) := by push_cast; rfl
  rw [length_encRat, e]
  have hpos : 0 < 2 ^ i := by positivity
  have h1 := num_div_le A (2 ^ i) hpos
  have h2 := den_div_le A (2 ^ i) hpos
  have s1 : (((A : ℚ) / ((2 ^ i : ℕ) : ℚ)).num.natAbs).size ≤ T + i := by
    refine (Nat.size_le_size (h1.trans hA)).trans ?_
    rw [Nat.size_le]
    calc T * 2 ^ i < 2 ^ T * 2 ^ i := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hpos
      _ = 2 ^ (T + i) := by rw [pow_add]
  have s2 : (((A : ℚ) / ((2 ^ i : ℕ) : ℚ)).den).size ≤ i + 1 := by
    refine (Nat.size_le_size h2).trans ?_
    rw [Nat.size_pow]
  omega

/-! ### Integer square root, radius and number of terms in unary -/

lemma countP_range_lt (s m : ℕ) :
    (List.range m).countP (fun i => decide (i < s)) = min s m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : m < s <;> simp [h] <;> omega

lemma sqrt_eq_countP (n : ℕ) :
    (List.range n).countP (fun i => decide ((i + 1) * (i + 1) ≤ n)) = Nat.sqrt n := by
  have : (List.range n).countP (fun i => decide ((i + 1) * (i + 1) ≤ n)) =
      (List.range n).countP (fun i => decide (i < Nat.sqrt n)) := by
    apply List.countP_congr
    intro i _
    simp only [decide_eq_true_eq]
    rw [← Nat.le_sqrt]
    omega
  rw [this, countP_range_lt]
  exact Nat.min_eq_left (Nat.sqrt_le_self n)

theorem sqrt_pt : ComputableInPolyTime (fun n : ℕ => Nat.sqrt n) encUnary encUnary := by
  have h : ComputableInPolyTime
      (fun n : ℕ => (List.range n).countP (fun i => decide ((i + 1) * (i + 1) ≤ n))) encUnary encUnary := by
    refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.range) ?_
    fun_prop
  simpa only [sqrt_eq_countP] using h

theorem radius_pt : ComputableInPolyTime Sampler.radius encUnary encUnary := by
  unfold Sampler.radius
  have := sqrt_pt.comp (g := fun b : ℕ => b + 1) (by fun_prop)
  fun_prop

theorem terms_pt : ComputableInPolyTime Sampler.terms encUnary encUnary := by
  unfold Sampler.terms
  have := radius_pt
  fun_prop

/-! ### The certified comparison and one bisection step -/

abbrev encPar : ℕ × ℕ ↪ List Bool := encPair encUnary encNat

theorem test_pt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => Sampler.test p.1.1 p.1.2 p.2)
    (encPair encPar encRat) encBool := by
  unfold Sampler.test
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.1) (encPair encPar encRat) encUnary :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hJ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.2) (encPair encPar encRat) encNat :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.2) (encPair encPar encRat) encRat :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hL := terms_pt.comp hb
  have hT := natUnary_rat (radius_pt.comp hb)
  have hS1 := taylorS_pt.comp (g := fun p : (ℕ × ℕ) × ℚ => (Sampler.terms p.1.1, (Sampler.radius p.1.1 : ℚ)))
    (hL.prod hT)
  have hS2 := taylorS_pt.comp (g := fun p : (ℕ × ℕ) × ℚ => (Sampler.terms p.1.1, p.2)) (hL.prod hx)
  have h2 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℚ => (2 : ℚ)) (encPair encPar encRat) encRat :=
    ComputableInPolyTime.const _
  have h1 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℚ => (1 : ℚ)) (encPair encPar encRat) encRat :=
    ComputableInPolyTime.const _
  have hc := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' h2 (ComputableInPolyTime.rat_natCast' hJ)) h1)
    (ComputableInPolyTime.rat_two_pow' hb)) h1
  exact ComputableInPolyTime.rat_le' (ComputableInPolyTime.rat_mul' hc hS1) hS2

/-- One bisection step with parameters `(b, J)`. -/
def stepB (par : ℕ × ℕ) (s : ℚ × ℚ) : ℚ × ℚ :=
  if Sampler.test par.1 par.2 ((s.1 + s.2) / 2) then (s.1, (s.1 + s.2) / 2) else ((s.1 + s.2) / 2, s.2)

theorem stepB_pt : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℚ × ℚ) => stepB p.1 p.2)
    (encPair encPar (encPair encRat encRat)) (encPair encRat encRat) := by
  unfold stepB
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℚ × ℚ) => p.1) (encPair encPar (encPair encRat encRat)) encPar :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hlo : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℚ × ℚ) => p.2.1) (encPair encPar (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hhi : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℚ × ℚ) => p.2.2) (encPair encPar (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have h2 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℚ × ℚ) => (2 : ℚ)) (encPair encPar (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.const _
  have hm := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' hlo hhi) h2
  have ht := test_pt.comp (g := fun p : (ℕ × ℕ) × (ℚ × ℚ) => (p.1, (p.2.1 + p.2.2) / 2)) (hpar.prod hm)
  exact ComputableInPolyTime.ite' ht (hlo.prod hm) (hm.prod hhi)

/-! ### The seed index -/

lemma ofBits_ofFn : ∀ (b : ℕ) (s : Fin b → Bool), ofBits (List.ofFn s) = Sampler.seedIndex s
  | 0, s => by simp [ofBits, Sampler.seedIndex]
  | b + 1, s => by
    rw [List.ofFn_succ]
    have ih := ofBits_ofFn b (fun i => s i.succ)
    have e : ofBits (s 0 :: List.ofFn fun i => s i.succ) = 2 * ofBits (List.ofFn fun i => s i.succ) + (s 0).toNat := by
      simp only [ofBits, List.foldr_cons]
      rw [Nat.bit_val]
    rw [e, ih]
    unfold Sampler.seedIndex
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    have : ∀ i : Fin b, 2 * (if s i.succ then 2 ^ (i : ℕ) else 0) = (if s i.succ then 2 ^ ((i.succ : Fin (b+1)) : ℕ) else 0) := by
      intro i; split_ifs <;> simp [pow_succ]; ring
    simp only [this]
    cases s 0 <;> simp; ring

/-! ### Bisection as an iteration -/

lemma bisect_iterate (b J n : ℕ) :
    Sampler.bisect b J n = (stepB (b, J))^[n] (-(Sampler.radius b : ℚ), (Sampler.radius b : ℚ)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- The dyadic invariant of the bisection brackets. -/
def dyadicInv (T i : ℕ) (s : ℚ × ℚ) : Prop :=
  ∃ A B : ℤ, s = ((A : ℚ) / (2 : ℚ) ^ i, (B : ℚ) / (2 : ℚ) ^ i) ∧ A.natAbs ≤ T * 2 ^ i ∧ B.natAbs ≤ T * 2 ^ i

lemma dyadicInv_zero (T : ℕ) : dyadicInv T 0 (-(T : ℚ), (T : ℚ)) :=
  ⟨-(T : ℤ), T, by simp, by simp, by simp⟩

lemma dyadicInv_step (T i : ℕ) (par : ℕ × ℕ) (s : ℚ × ℚ) (h : dyadicInv T i s) :
    dyadicInv T (i + 1) (stepB par s) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have hm : ((A : ℚ) / 2 ^ i + (B : ℚ) / 2 ^ i) / 2 = ((A + B : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2A : (A : ℚ) / 2 ^ i = ((2 * A : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2B : (B : ℚ) / 2 ^ i = ((2 * B : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have hAB : (A + B).natAbs ≤ T * 2 ^ (i + 1) := by
    have := Int.natAbs_add_le A B; rw [pow_succ]; nlinarith
  have hA2 : (2 * A).natAbs ≤ T * 2 ^ (i + 1) := by
    rw [Int.natAbs_mul, pow_succ]; simp; nlinarith
  have hB2 : (2 * B).natAbs ≤ T * 2 ^ (i + 1) := by
    rw [Int.natAbs_mul, pow_succ]; simp; nlinarith
  unfold stepB
  simp only
  rw [hm]
  split_ifs
  · exact ⟨2 * A, A + B, by rw [h2A], hA2, hAB⟩
  · exact ⟨A + B, 2 * B, by rw [h2B], hAB, hB2⟩

lemma length_dyadic_state (T i : ℕ) (s : ℚ × ℚ) (h : dyadicInv T i s) :
    (encPair encRat encRat s).length ≤ 9 * (T + i) + 20 := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have h1 := length_encRat_dyadic A i T hA
  have h2 := length_encRat_dyadic B i T hB
  rw [length_encPair]
  dsimp only
  omega

lemma radius_le (b : ℕ) : Sampler.radius b ≤ 2 * b + 4 := by
  unfold Sampler.radius
  have := Nat.sqrt_le_self (b + 1)
  omega

/-- The sampler as a function of the random word. -/
def samplerW (w : List Bool) : ℚ :=
  ((stepB (w.length, ofBits w))^[Sampler.steps w.length]
    (-(Sampler.radius w.length : ℚ), (Sampler.radius w.length : ℚ))).2

theorem samplerW_pt : ComputableTidilyInPolyTime samplerW encBits encRat := by
  have hpar : ComputableTidilyInPolyTime (fun w : List Bool => (w.length, ofBits w)) encBits encPar :=
    ComputableTidilyInPolyTime.length_bits.prod ComputableTidilyInPolyTime.bitsToNat
  have hcount : ComputableTidilyInPolyTime (fun w : List Bool => Sampler.steps w.length) encBits encUnary := by
    unfold Sampler.steps
    fun_prop
  have hT : ComputableInPolyTime (fun w : List Bool => (Sampler.radius w.length : ℚ)) encBits encRat :=
    natUnary_rat (radius_pt.comp (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.length_bits))
  have hinit : ComputableTidilyInPolyTime
      (fun w : List Bool => (-(Sampler.radius w.length : ℚ), (Sampler.radius w.length : ℚ))) encBits
      (encPair encRat encRat) :=
    ((ComputableInPolyTime.rat_neg' hT).prod hT).tidy
  have h := (ComputableTidilyInPolyTime.iterateWith_spec hpar hcount hinit stepB_pt.tidy
    (fun w i s => dyadicInv (Sampler.radius w.length) i s)
    (fun w => dyadicInv_zero _)
    (fun w i s _ hs => dyadicInv_step _ _ _ _ hs)
    (size := fun w : List Bool => 9 * (Sampler.radius w.length + Sampler.steps w.length) + 20)
    (PolyBounded.of_forall_le 100 1 (fun w => by
      have := radius_le w.length
      simp only [encBits_apply, Sampler.steps]
      nlinarith))
    (fun w i s hi hs => (length_dyadic_state _ _ _ hs).trans (by omega))).1
  exact (ComputableTidilyInPolyTime.snd encRat encRat).comp h

theorem samplerW_spec (b : ℕ) (s : Fin b → Bool) : samplerW (List.ofFn s) = Sampler.sampleOut b s := by
  unfold samplerW Sampler.sampleOut Sampler.sampleJ
  rw [List.length_ofFn, ofBits_ofFn, bisect_iterate]

end STOC2027BoolCSP.Approximation.SamplerPT


