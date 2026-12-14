-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighLargeW1SmallCoeff
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T09:29:02.943735+00:00
-- url     : https://prove2.me/submissions/9b8d9092-0c75-449d-a5ad-6a0c5b1b7766
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_22.hex_d7.Thm_SymQStab_Nine_levelOneCapSmallCoeff
import Theorems.hex_89.hex_a5.Thm_SymQStab_Nine_exteriorHighMidCoeffLargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseKernel noiseOp F9)
open SymQStab.Structure (IsMonotone chi fc W1)

private lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

private lemma expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

private lemma expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or,
      not_and, Classical.not_not]
    exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

private lemma noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have hpow : ∀ x, (noiseOp ρ f x) ^ 2 =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma expect_noiseOp_mul {N : ℕ} (a b : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => noiseOp a f x * noiseOp b f x) =
      ∑ S : Finset (Fin N), a ^ S.card * b ^ S.card * fc f S ^ 2 := by
  have hpow : ∀ x, noiseOp a f x * noiseOp b f x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  rw [noiseOp_walsh]
  simp only [one_pow, one_mul]
  exact (walsh_expansion f x).symm

private lemma expect_mono {N : ℕ} {f h : (Fin N → Bool) → ℝ} (hfh : ∀ x, f x ≤ h x) :
    expect f ≤ expect h := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfh x) (by positivity)

private def dF9 (t : ℝ) : ℝ := 72 * t + 504 * t ^ 3 + 504 * t ^ 5 + 72 * t ^ 7

/-- The separable majorant `V`, written with `ρ = 1 - e/16`. -/
private noncomputable def Vf (e x : ℝ) : ℝ :=
  1 / 2 * (F9 (1 - e / 16 - (2 - e / 16) * x) - F9 (1 - e / 16)) +
    e / 32 * dF9 (1 - e / 16) * x + 9 / 2 * e ^ 2 * x ^ 2

private noncomputable def cr0 (e : ℝ) : ℝ := 868 - 3333 * (e / 16) - 3750 * (e / 16) ^ 2
private noncomputable def crp (e : ℝ) : ℝ := -2475 + 4109 * (e / 16) + 50250 * (e / 16) ^ 2
private noncomputable def csp (e : ℝ) : ℝ := -868 + 2888 * (e / 16) + 4410 * (e / 16) ^ 2
private noncomputable def cu (e : ℝ) : ℝ := 1607 + 382 * (e / 16) - 48490 * (e / 16) ^ 2


/-! ## Exact Bernstein certificates for the two one-variable inequalities

On each box the polynomial is rewritten (by `ring`) as a nonnegative combination of
`s^a (1-s)^b e^c (1-e)^d`, where `s` is the rescaled `x`. -/

set_option maxHeartbeats 1000000 in
private noncomputable def pzB0 (s t e f : ℝ) : ℝ :=
    s * t ^ 7 * ((71 / 2) * f ^ 8 +
      (4185 / 16) * e * f ^ 7 +
      (865565 / 1024) * e ^ 2 * f ^ 6 +
      (801979 / 512) * e ^ 3 * f ^ 5 +
      (59715219 / 32768) * e ^ 4 * f ^ 4 +
      (715485959 / 524288) * e ^ 5 * f ^ 3 +
      (10790272987 / 16777216) * e ^ 6 * f ^ 2 +
      (5859240483 / 33554432) * e ^ 7 * f +
      (89916446345 / 4294967296) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((12903 / 64) * f ^ 8 +
      (755935 / 512) * e * f ^ 7 +
      (38853107 / 8192) * e ^ 2 * f ^ 6 +
      (35793237 / 4096) * e ^ 3 * f ^ 5 +
      (662798779 / 65536) * e ^ 4 * f ^ 4 +
      (15811032955 / 2097152) * e ^ 5 * f ^ 3 +
      (118802031501 / 33554432) * e ^ 6 * f ^ 2 +
      (4119265535675 / 4294967296) * e ^ 7 * f +
      (15790990364417 / 137438953472) * e ^ 8) +
    s ^ 3 * t ^ 5 * ((15525 / 32) * f ^ 8 +
      (903141 / 256) * e * f ^ 7 +
      (46093989 / 4096) * e ^ 2 * f ^ 6 +
      (168707475 / 8192) * e ^ 3 * f ^ 5 +
      (12418017291 / 524288) * e ^ 4 * f ^ 4 +
      (294623720709 / 16777216) * e ^ 5 * f ^ 3 +
      (8817374634639 / 1073741824) * e ^ 6 * f ^ 2 +
      (76222807240731 / 34359738368) * e ^ 7 * f +
      (145963861982343 / 549755813888) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((40973 / 64) * f ^ 8 +
      (295503 / 64) * e * f ^ 7 +
      (119660687 / 8192) * e ^ 2 * f ^ 6 +
      (3475615355 / 131072) * e ^ 3 * f ^ 5 +
      (253912121391 / 8388608) * e ^ 4 * f ^ 4 +
      (11969441316835 / 536870912) * e ^ 5 * f ^ 3 +
      (5568288070273 / 536870912) * e ^ 6 * f ^ 2 +
      (767636053264041 / 274877906944) * e ^ 7 * f +
      (5873885157566437 / 17592186044416) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((63927 / 128) * f ^ 8 +
      (14613769 / 4096) * e * f ^ 7 +
      (366288031 / 32768) * e ^ 2 * f ^ 6 +
      (21075602805 / 1048576) * e ^ 3 * f ^ 5 +
      (3051723632899 / 134217728) * e ^ 4 * f ^ 4 +
      (71360177008153 / 4294967296) * e ^ 5 * f ^ 3 +
      (527845667718219 / 68719476736) * e ^ 6 * f ^ 2 +
      (4530087455056685 / 2199023255552) * e ^ 7 * f +
      (8656249999049911 / 35184372088832) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((117735 / 512) * f ^ 8 +
      (26623113 / 16384) * e * f ^ 7 +
      (659859807 / 131072) * e ^ 2 * f ^ 6 +
      (150178539711 / 16777216) * e ^ 3 * f ^ 5 +
      (1344683301195 / 134217728) * e ^ 4 * f ^ 4 +
      (124589482204167 / 17179869184) * e ^ 5 * f ^ 3 +
      (228685555190781 / 68719476736) * e ^ 6 * f ^ 2 +
      (15628976726610033 / 17592186044416) * e ^ 7 * f +
      (59664294388553073 / 562949953421312) * e ^ 8) +
    s ^ 7 * t * ((236761 / 4096) * f ^ 8 +
      (52901343 / 131072) * e * f ^ 7 +
      (5179792283 / 4194304) * e ^ 2 * f ^ 6 +
      (291042992635 / 134217728) * e ^ 3 * f ^ 5 +
      (10299003711537 / 4294967296) * e ^ 4 * f ^ 4 +
      (236017844645981 / 137438953472) * e ^ 5 * f ^ 3 +
      (3436914055904473 / 4398046511104) * e ^ 6 * f ^ 2 +
      (29216813919274761 / 140737488355328) * e ^ 7 * f +
      (55730096803735009 / 2251799813685248) * e ^ 8) +
    s ^ 8 * ((802839 / 131072) * f ^ 8 +
      (22156741 / 524288) * e * f ^ 7 +
      (4285402457 / 33554432) * e ^ 2 * f ^ 6 +
      (118902818475 / 536870912) * e ^ 3 * f ^ 5 +
      (16631680706389 / 68719476736) * e ^ 4 * f ^ 4 +
      (94304955199987 / 549755813888) * e ^ 5 * f ^ 3 +
      (2725522795032009 / 35184372088832) * e ^ 6 * f ^ 2 +
      (11539348941184813 / 562949953421312) * e ^ 7 * f +
      (352384348979654711 / 144115188075855872) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pz_box0 (x e : ℝ) (hx0 : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 / 8 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ csp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (0 : ℝ)) * 8 := ⟨_, rfl⟩
  have key : csp e * x + cu e * x ^ 2 - Vf e x = pzB0 s (1 - s) e (1 - e) := by
    subst hs; simp only [pzB0, csp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [pzB0]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def pzB1 (s t e f : ℝ) : ℝ :=
    t ^ 8 * ((802839 / 131072) * f ^ 8 +
      (22156741 / 524288) * e * f ^ 7 +
      (4285402457 / 33554432) * e ^ 2 * f ^ 6 +
      (118902818475 / 536870912) * e ^ 3 * f ^ 5 +
      (16631680706389 / 68719476736) * e ^ 4 * f ^ 4 +
      (94304955199987 / 549755813888) * e ^ 5 * f ^ 3 +
      (2725522795032009 / 35184372088832) * e ^ 6 * f ^ 2 +
      (11539348941184813 / 562949953421312) * e ^ 7 * f +
      (352384348979654711 / 144115188075855872) * e ^ 8) +
    s * t ^ 7 * ((329317 / 8192) * f ^ 8 +
      (35725621 / 131072) * e * f ^ 7 +
      (3391012631 / 4194304) * e ^ 2 * f ^ 6 +
      (184568281265 / 134217728) * e ^ 3 * f ^ 5 +
      (1583169248713 / 1073741824) * e ^ 4 * f ^ 4 +
      (141201976153967 / 137438953472) * e ^ 5 * f ^ 3 +
      (2014131534159545 / 4398046511104) * e ^ 6 * f ^ 2 +
      (16940581845464491 / 140737488355328) * e ^ 7 * f +
      (129463961764714675 / 9007199254740992) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((874325 / 8192) * f ^ 8 +
      (46377425 / 65536) * e * f ^ 7 +
      (2148514065 / 1048576) * e ^ 2 * f ^ 6 +
      (228052669049 / 67108864) * e ^ 3 * f ^ 5 +
      (15265578621445 / 4294967296) * e ^ 4 * f ^ 4 +
      (166502389094619 / 68719476736) * e ^ 5 * f ^ 3 +
      (146137433749859 / 137438953472) * e ^ 6 * f ^ 2 +
      (19549094648104187 / 70368744177664) * e ^ 7 * f +
      (300433732065271641 / 9007199254740992) * e ^ 8) +
    s ^ 3 * t ^ 5 * ((304359 / 2048) * f ^ 8 +
      (31505105 / 32768) * e * f ^ 7 +
      (2845320935 / 1048576) * e ^ 2 * f ^ 6 +
      (147241735269 / 33554432) * e ^ 3 * f ^ 5 +
      (2409247426987 / 536870912) * e ^ 4 * f ^ 4 +
      (103430164868819 / 34359738368) * e ^ 5 * f ^ 3 +
      (1444219869592641 / 1099511627776) * e ^ 6 * f ^ 2 +
      (12162720206138615 / 35184372088832) * e ^ 7 * f +
      (95248442055195421 / 2251799813685248) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((484717 / 4096) * f ^ 8 +
      (6211859 / 8192) * e * f ^ 7 +
      (2240731561 / 1048576) * e ^ 2 * f ^ 6 +
      (14647150925 / 4194304) * e ^ 3 * f ^ 5 +
      (7869996067891 / 2147483648) * e ^ 4 * f ^ 4 +
      (22016421726415 / 8589934592) * e ^ 5 * f ^ 3 +
      (1295994028961029 / 1099511627776) * e ^ 6 * f ^ 2 +
      (718630045977203 / 2199023255552) * e ^ 7 * f +
      (187173912254906677 / 4503599627370496) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((29755 / 512) * f ^ 8 +
      (3283823 / 8192) * e * f ^ 7 +
      (328993389 / 262144) * e ^ 2 * f ^ 6 +
      (19623061715 / 8388608) * e ^ 3 * f ^ 5 +
      (47554938407 / 16777216) * e ^ 4 * f ^ 4 +
      (19499742223293 / 8589934592) * e ^ 5 * f ^ 3 +
      (319235690346995 / 274877906944) * e ^ 6 * f ^ 2 +
      (3019219480258529 / 8796093022208) * e ^ 7 * f +
      (25011598778318997 / 562949953421312) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((11349 / 512) * f ^ 8 +
      (789983 / 4096) * e * f ^ 7 +
      (12208831 / 16384) * e ^ 2 * f ^ 6 +
      (6911602503 / 4194304) * e ^ 3 * f ^ 5 +
      (606996279049 / 268435456) * e ^ 4 * f ^ 4 +
      (8421100147133 / 4294967296) * e ^ 5 * f ^ 3 +
      (71827676636313 / 68719476736) * e ^ 6 * f ^ 2 +
      (1373660060391317 / 4398046511104) * e ^ 7 * f +
      (22486563823113161 / 562949953421312) * e ^ 8) +
    s ^ 7 * t * ((1057 / 128) * f ^ 8 +
      (174331 / 2048) * e * f ^ 7 +
      (23708693 / 65536) * e ^ 2 * f ^ 6 +
      (1764171671 / 2097152) * e ^ 3 * f ^ 5 +
      (39630935891 / 33554432) * e ^ 4 * f ^ 4 +
      (2213214893441 / 2147483648) * e ^ 5 * f ^ 3 +
      (37613878242035 / 68719476736) * e ^ 6 * f ^ 2 +
      (356121671403517 / 2199023255552) * e ^ 7 * f +
      (2874900175719691 / 140737488355328) * e ^ 8) +
    s ^ 8 * ((935 / 512) * f ^ 8 +
      (38767 / 2048) * e * f ^ 7 +
      (10481901 / 131072) * e ^ 2 * f ^ 6 +
      (385930861 / 2097152) * e ^ 3 * f ^ 5 +
      (68529436813 / 268435456) * e ^ 4 * f ^ 4 +
      (472575689889 / 2147483648) * e ^ 5 * f ^ 3 +
      (15875863329317 / 137438953472) * e ^ 6 * f ^ 2 +
      (74347312719235 / 2199023255552) * e ^ 7 * f +
      (2377865148582999 / 562949953421312) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pz_box1 (x e : ℝ) (hx0 : (1 / 8 : ℝ) ≤ x) (hx1 : x ≤ (1 / 4 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ csp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (1 / 8 : ℝ)) * 8 := ⟨_, rfl⟩
  have key : csp e * x + cu e * x ^ 2 - Vf e x = pzB1 s (1 - s) e (1 - e) := by
    subst hs; simp only [pzB1, csp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [pzB1]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def pzB2 (s t e f : ℝ) : ℝ :=
    t ^ 8 * ((935 / 512) * f ^ 8 +
      (38767 / 2048) * e * f ^ 7 +
      (10481901 / 131072) * e ^ 2 * f ^ 6 +
      (385930861 / 2097152) * e ^ 3 * f ^ 5 +
      (68529436813 / 268435456) * e ^ 4 * f ^ 4 +
      (472575689889 / 2147483648) * e ^ 5 * f ^ 3 +
      (15875863329317 / 137438953472) * e ^ 6 * f ^ 2 +
      (74347312719235 / 2199023255552) * e ^ 7 * f +
      (2377865148582999 / 562949953421312) * e ^ 8) +
    s * t ^ 7 * ((437 / 16) * f ^ 8 +
      (290873 / 1024) * e * f ^ 7 +
      (39182713 / 32768) * e ^ 2 * f ^ 6 +
      (2866998661 / 1048576) * e ^ 3 * f ^ 5 +
      (126326438657 / 33554432) * e ^ 4 * f ^ 4 +
      (3457693385227 / 1073741824) * e ^ 5 * f ^ 3 +
      (57641301733867 / 34359738368) * e ^ 6 * f ^ 2 +
      (536046081227303 / 1099511627776) * e ^ 7 * f +
      (2129347635014653 / 35184372088832) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((6465 / 32) * f ^ 8 +
      (1006837 / 512) * e * f ^ 7 +
      (130073929 / 16384) * e ^ 2 * f ^ 6 +
      (9245642949 / 524288) * e ^ 3 * f ^ 5 +
      (12463688933 / 524288) * e ^ 4 * f ^ 4 +
      (10744062155443 / 536870912) * e ^ 5 * f ^ 3 +
      (176971649968431 / 17179869184) * e ^ 6 * f ^ 2 +
      (1631433181770535 / 549755813888) * e ^ 7 * f +
      (12886565200903769 / 35184372088832) * e ^ 8) +
    s ^ 3 * t ^ 5 * ((3083 / 4) * f ^ 8 +
      (1823791 / 256) * e * f ^ 7 +
      (227573469 / 8192) * e ^ 2 * f ^ 6 +
      (15780267109 / 262144) * e ^ 3 * f ^ 5 +
      (668414321947 / 8388608) * e ^ 4 * f ^ 4 +
      (17762416780209 / 268435456) * e ^ 5 * f ^ 3 +
      (289653504824371 / 8589934592) * e ^ 6 * f ^ 2 +
      (2651558531815531 / 274877906944) * e ^ 7 * f +
      (10428481937608083 / 8796093022208) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((13091 / 8) * f ^ 8 +
      (935983 / 64) * e * f ^ 7 +
      (7126493 / 128) * e ^ 2 * f ^ 6 +
      (15535097215 / 131072) * e ^ 3 * f ^ 5 +
      (1298583035581 / 8388608) * e ^ 4 * f ^ 4 +
      (17081154562495 / 134217728) * e ^ 5 * f ^ 3 +
      (17280122512999 / 268435456) * e ^ 6 * f ^ 2 +
      (2518063549934393 / 137438953472) * e ^ 7 * f +
      (39498453113043157 / 17592186044416) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((16239 / 8) * f ^ 8 +
      (567767 / 32) * e * f ^ 7 +
      (136068493 / 2048) * e ^ 2 * f ^ 6 +
      (9153637335 / 65536) * e ^ 3 * f ^ 5 +
      (378908931487 / 2097152) * e ^ 4 * f ^ 4 +
      (9895125438757 / 67108864) * e ^ 5 * f ^ 3 +
      (159297823145577 / 2147483648) * e ^ 6 * f ^ 2 +
      (1445413806776293 / 68719476736) * e ^ 7 * f +
      (5656508014866427 / 2199023255552) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((23515 / 16) * f ^ 8 +
      (1619287 / 128) * e * f ^ 7 +
      (95887161 / 2048) * e ^ 2 * f ^ 6 +
      (3196073743 / 32768) * e ^ 3 * f ^ 5 +
      (65683038599 / 524288) * e ^ 4 * f ^ 4 +
      (3411956874477 / 33554432) * e ^ 5 * f ^ 3 +
      (54705832142617 / 1073741824) * e ^ 6 * f ^ 2 +
      (495009087531901 / 34359738368) * e ^ 7 * f +
      (3868496415130377 / 2199023255552) * e ^ 8) +
    s ^ 7 * t * ((2309 / 4) * f ^ 8 +
      (157255 / 32) * e * f ^ 7 +
      (9232063 / 512) * e ^ 2 * f ^ 6 +
      (611276095 / 16384) * e ^ 3 * f ^ 5 +
      (24991012517 / 524288) * e ^ 4 * f ^ 4 +
      (646405435423 / 16777216) * e ^ 5 * f ^ 3 +
      (10332175078201 / 536870912) * e ^ 6 * f ^ 2 +
      (93293456926217 / 17179869184) * e ^ 7 * f +
      (364124491461253 / 549755813888) * e ^ 8) +
    s ^ 8 * ((381 / 4) * f ^ 8 +
      (25735 / 32) * e * f ^ 7 +
      (375251 / 128) * e ^ 2 * f ^ 6 +
      (772413 / 128) * e ^ 3 * f ^ 5 +
      (8050818241 / 1048576) * e ^ 4 * f ^ 4 +
      (202702177 / 32768) * e ^ 5 * f ^ 3 +
      (1654861596651 / 536870912) * e ^ 6 * f ^ 2 +
      (233085774665 / 268435456) * e ^ 7 * f +
      (232678792797431 / 2199023255552) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pz_box2 (x e : ℝ) (hx0 : (1 / 4 : ℝ) ≤ x) (hx1 : x ≤ (1 / 2 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ csp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (1 / 4 : ℝ)) * 4 := ⟨_, rfl⟩
  have key : csp e * x + cu e * x ^ 2 - Vf e x = pzB2 s (1 - s) e (1 - e) := by
    subst hs; simp only [pzB2, csp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [pzB2]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def pzB3 (s t e f : ℝ) : ℝ :=
    t ^ 8 * ((381 / 4) * f ^ 8 +
      (25735 / 32) * e * f ^ 7 +
      (375251 / 128) * e ^ 2 * f ^ 6 +
      (772413 / 128) * e ^ 3 * f ^ 5 +
      (8050818241 / 1048576) * e ^ 4 * f ^ 4 +
      (202702177 / 32768) * e ^ 5 * f ^ 3 +
      (1654861596651 / 536870912) * e ^ 6 * f ^ 2 +
      (233085774665 / 268435456) * e ^ 7 * f +
      (232678792797431 / 2199023255552) * e ^ 8) +
    s * t ^ 7 * ((2263 / 2) * f ^ 8 +
      (151565 / 16) * e * f ^ 7 +
      (8779985 / 256) * e ^ 2 * f ^ 6 +
      (575150273 / 8192) * e ^ 3 * f ^ 5 +
      (23313896929 / 262144) * e ^ 4 * f ^ 4 +
      (598996740065 / 8388608) * e ^ 5 * f ^ 3 +
      (9526164081611 / 268435456) * e ^ 6 * f ^ 2 +
      (85716418016503 / 8589934592) * e ^ 7 * f +
      (10434746466595 / 8589934592) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((22549 / 4) * f ^ 8 +
      (1499797 / 32) * e * f ^ 7 +
      (86393523 / 512) * e ^ 2 * f ^ 6 +
      (704188153 / 2048) * e ^ 3 * f ^ 5 +
      (28439090881 / 65536) * e ^ 4 * f ^ 4 +
      (1457082786609 / 4194304) * e ^ 5 * f ^ 3 +
      (23121358339211 / 134217728) * e ^ 6 * f ^ 2 +
      (6491409046561 / 134217728) * e ^ 7 * f +
      (6316468203117 / 1073741824) * e ^ 8) +
    s ^ 3 * t ^ 5 * (15396 * f ^ 8 +
      (509245 / 4) * e * f ^ 7 +
      (116815073 / 256) * e ^ 2 * f ^ 6 +
      (1897342317 / 2048) * e ^ 3 * f ^ 5 +
      (152794193731 / 131072) * e ^ 4 * f ^ 4 +
      (3904904031313 / 4194304) * e ^ 5 * f ^ 3 +
      (1932834886089 / 4194304) * e ^ 6 * f ^ 2 +
      (17342320798973 / 134217728) * e ^ 7 * f +
      (33724395889411 / 2147483648) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((101173 / 4) * f ^ 8 +
      (6665069 / 32) * e * f ^ 7 +
      (380901107 / 512) * e ^ 2 * f ^ 6 +
      (192778315 / 128) * e ^ 3 * f ^ 5 +
      (123901498817 / 65536) * e ^ 4 * f ^ 4 +
      (395049328745 / 262144) * e ^ 5 * f ^ 3 +
      (1561946327213 / 2097152) * e ^ 6 * f ^ 2 +
      (27997647266237 / 134217728) * e ^ 7 * f +
      (108811735013437 / 4294967296) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((51379 / 2) * f ^ 8 +
      (3373987 / 16) * e * f ^ 7 +
      (96150777 / 128) * e ^ 2 * f ^ 6 +
      (776836367 / 512) * e ^ 3 * f ^ 5 +
      (3893163397 / 2048) * e ^ 4 * f ^ 4 +
      (396577649271 / 262144) * e ^ 5 * f ^ 3 +
      (1565916003877 / 2097152) * e ^ 6 * f ^ 2 +
      (28039334866475 / 134217728) * e ^ 7 * f +
      (54444385972833 / 2147483648) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((63051 / 4) * f ^ 8 +
      (4130803 / 32) * e * f ^ 7 +
      (234958289 / 512) * e ^ 2 * f ^ 6 +
      (236866221 / 256) * e ^ 3 * f ^ 5 +
      (2370406349 / 2048) * e ^ 4 * f ^ 4 +
      (241125150701 / 262144) * e ^ 5 * f ^ 3 +
      (950920258707 / 2097152) * e ^ 6 * f ^ 2 +
      (17008430591353 / 134217728) * e ^ 7 * f +
      (4124150646193 / 268435456) * e ^ 8) +
    s ^ 7 * t * (5315 * f ^ 8 +
      (347719 / 8) * e * f ^ 7 +
      (39503213 / 256) * e ^ 2 * f ^ 6 +
      (19886347 / 64) * e ^ 3 * f ^ 5 +
      (795034997 / 2048) * e ^ 4 * f ^ 4 +
      (80771515291 / 262144) * e ^ 5 * f ^ 3 +
      (318127997665 / 2097152) * e ^ 6 * f ^ 2 +
      (5682532174399 / 134217728) * e ^ 7 * f +
      (11007423709321 / 2147483648) * e ^ 8) +
    s ^ 8 * (739 * f ^ 8 +
      (48355 / 8) * e * f ^ 7 +
      (343287 / 16) * e ^ 2 * f ^ 6 +
      (690935 / 16) * e ^ 3 * f ^ 5 +
      (220810555 / 4096) * e ^ 4 * f ^ 4 +
      (2801044995 / 65536) * e ^ 5 * f ^ 3 +
      (44064079283 / 2097152) * e ^ 6 * f ^ 2 +
      (49100507407 / 8388608) * e ^ 7 * f +
      (6072646437969 / 8589934592) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pz_box3 (x e : ℝ) (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ csp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (1 / 2 : ℝ)) * 2 := ⟨_, rfl⟩
  have key : csp e * x + cu e * x ^ 2 - Vf e x = pzB3 s (1 - s) e (1 - e) := by
    subst hs; simp only [pzB3, csp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [pzB3]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def ppB0 (s t e f : ℝ) : ℝ :=
    t ^ 8 * (868 * f ^ 8 +
      (107771 / 16) * e * f ^ 7 +
      (2922389 / 128) * e ^ 2 * f ^ 6 +
      (2825315 / 64) * e ^ 3 * f ^ 5 +
      (6815915 / 128) * e ^ 4 * f ^ 4 +
      (1312771 / 32) * e ^ 5 * f ^ 3 +
      (2522843 / 128) * e ^ 6 * f ^ 2 +
      (345467 / 64) * e ^ 7 * f +
      (82565 / 128) * e ^ 8) +
    s * t ^ 7 * ((12565 / 2) * f ^ 8 +
      (1553341 / 32) * e * f ^ 7 +
      (41955597 / 256) * e ^ 2 * f ^ 6 +
      (40418855 / 128) * e ^ 3 * f ^ 5 +
      (3110646419 / 8192) * e ^ 4 * f ^ 4 +
      (38244393735 / 131072) * e ^ 5 * f ^ 3 +
      (586768613339 / 4194304) * e ^ 6 * f ^ 2 +
      (320932473379 / 8388608) * e ^ 7 * f +
      (4905111656073 / 1073741824) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((75693 / 4) * f ^ 8 +
      (2328353 / 16) * e * f ^ 7 +
      (250452257 / 512) * e ^ 2 * f ^ 6 +
      (240311103 / 256) * e ^ 3 * f ^ 5 +
      (9213976679 / 8192) * e ^ 4 * f ^ 4 +
      (14116137725 / 16384) * e ^ 5 * f ^ 3 +
      (1728138168867 / 4194304) * e ^ 6 * f ^ 2 +
      (30186438740699 / 268435456) * e ^ 7 * f +
      (115192345150745 / 8589934592) * e ^ 8) +
    s ^ 3 * t ^ 5 * (31559 * f ^ 8 +
      (7722395 / 32) * e * f ^ 7 +
      (103282657 / 128) * e ^ 2 * f ^ 6 +
      (197226209 / 128) * e ^ 3 * f ^ 5 +
      (7528257059 / 4096) * e ^ 4 * f ^ 4 +
      (367621709839 / 262144) * e ^ 5 * f ^ 3 +
      (11214012364283 / 16777216) * e ^ 6 * f ^ 2 +
      (97686474978191 / 536870912) * e ^ 7 * f +
      (186058041640861 / 8589934592) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((128263 / 4) * f ^ 8 +
      (1947851 / 8) * e * f ^ 7 +
      (414039387 / 512) * e ^ 2 * f ^ 6 +
      (785693665 / 512) * e ^ 3 * f ^ 5 +
      (59637015031 / 32768) * e ^ 4 * f ^ 4 +
      (2897377015275 / 2097152) * e ^ 5 * f ^ 3 +
      (11000058505939 / 16777216) * e ^ 6 * f ^ 2 +
      (190994939083891 / 1073741824) * e ^ 7 * f +
      (1451765069751957 / 68719476736) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((40725 / 2) * f ^ 8 +
      (4903691 / 32) * e * f ^ 7 +
      (129173069 / 256) * e ^ 2 * f ^ 6 +
      (972504405 / 1024) * e ^ 3 * f ^ 5 +
      (146520290851 / 131072) * e ^ 4 * f ^ 4 +
      (3535232077585 / 4194304) * e ^ 5 * f ^ 3 +
      (26689492537971 / 67108864) * e ^ 6 * f ^ 2 +
      (230667641974445 / 2147483648) * e ^ 7 * f +
      (437033180348449 / 34359738368) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((31579 / 4) * f ^ 8 +
      (939749 / 16) * e * f ^ 7 +
      (97909895 / 512) * e ^ 2 * f ^ 6 +
      (1458370859 / 4096) * e ^ 3 * f ^ 5 +
      (54375667433 / 131072) * e ^ 4 * f ^ 4 +
      (650008584709 / 2097152) * e ^ 5 * f ^ 3 +
      (9738406085593 / 67108864) * e ^ 6 * f ^ 2 +
      (167321562943583 / 4294967296) * e ^ 7 * f +
      (631631877014177 / 137438953472) * e ^ 8) +
    s ^ 7 * t * (1712 * f ^ 8 +
      (401641 / 32) * e * f ^ 7 +
      (10308927 / 256) * e ^ 2 * f ^ 6 +
      (605425727 / 8192) * e ^ 3 * f ^ 5 +
      (22266256675 / 262144) * e ^ 4 * f ^ 4 +
      (525740091423 / 8388608) * e ^ 5 * f ^ 3 +
      (7793333498765 / 268435456) * e ^ 6 * f ^ 2 +
      (66414231739657 / 8589934592) * e ^ 7 * f +
      (124770059717319 / 137438953472) * e ^ 8) +
    s ^ 8 * ((639 / 4) * f ^ 8 +
      (18401 / 16) * e * f ^ 7 +
      (57943 / 16) * e ^ 2 * f ^ 6 +
      (834879 / 128) * e ^ 3 * f ^ 5 +
      (7718182081 / 1048576) * e ^ 4 * f ^ 4 +
      (174986593 / 32768) * e ^ 5 * f ^ 3 +
      (1309095757803 / 536870912) * e ^ 6 * f ^ 2 +
      (172473887561 / 268435456) * e ^ 7 * f +
      (165007288081655 / 2199023255552) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pp_box0 (x e : ℝ) (hx0 : (0 : ℝ) ≤ x) (hx1 : x ≤ (1 / 2 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ cr0 e + crp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (0 : ℝ)) * 2 := ⟨_, rfl⟩
  have key : cr0 e + crp e * x + cu e * x ^ 2 - Vf e x = ppB0 s (1 - s) e (1 - e) := by
    subst hs; simp only [ppB0, cr0, crp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [ppB0]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def ppB1 (s t e f : ℝ) : ℝ :=
    t ^ 8 * ((639 / 4) * f ^ 8 +
      (18401 / 16) * e * f ^ 7 +
      (57943 / 16) * e ^ 2 * f ^ 6 +
      (834879 / 128) * e ^ 3 * f ^ 5 +
      (7718182081 / 1048576) * e ^ 4 * f ^ 4 +
      (174986593 / 32768) * e ^ 5 * f ^ 3 +
      (1309095757803 / 536870912) * e ^ 6 * f ^ 2 +
      (172473887561 / 268435456) * e ^ 7 * f +
      (165007288081655 / 2199023255552) * e ^ 8) +
    s * t ^ 7 * (1061 * f ^ 8 +
      (481607 / 64) * e * f ^ 7 +
      (11941185 / 512) * e ^ 2 * f ^ 6 +
      (676948417 / 16384) * e ^ 3 * f ^ 5 +
      (24042835811 / 524288) * e ^ 4 * f ^ 4 +
      (549377535969 / 16777216) * e ^ 5 * f ^ 3 +
      (7915815594871 / 536870912) * e ^ 6 * f ^ 2 +
      (66045713907191 / 17179869184) * e ^ 7 * f +
      (245481744810327 / 549755813888) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((48799 / 16) * f ^ 8 +
      (2719141 / 128) * e * f ^ 7 +
      (132187313 / 2048) * e ^ 2 * f ^ 6 +
      (3667729963 / 32768) * e ^ 3 * f ^ 5 +
      (63702707897 / 524288) * e ^ 4 * f ^ 4 +
      (2848227506569 / 33554432) * e ^ 5 * f ^ 3 +
      (40239686351485 / 1073741824) * e ^ 6 * f ^ 2 +
      (330773688646273 / 34359738368) * e ^ 7 * f +
      (2441301640946177 / 2199023255552) * e ^ 8) +
    s ^ 3 * t ^ 5 * ((39717 / 8) * f ^ 8 +
      (2165437 / 64) * e * f ^ 7 +
      (205385839 / 2048) * e ^ 2 * f ^ 6 +
      (11085424353 / 65536) * e ^ 3 * f ^ 5 +
      (373633760929 / 2097152) * e ^ 4 * f ^ 4 +
      (8097687190627 / 67108864) * e ^ 5 * f ^ 3 +
      (111143629643295 / 2147483648) * e ^ 6 * f ^ 2 +
      (893592475027459 / 68719476736) * e ^ 7 * f +
      (3265777004008993 / 2199023255552) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((40181 / 8) * f ^ 8 +
      (266951 / 8) * e * f ^ 7 +
      (98248629 / 1024) * e ^ 2 * f ^ 6 +
      (20464281475 / 131072) * e ^ 3 * f ^ 5 +
      (1323656287141 / 8388608) * e ^ 4 * f ^ 4 +
      (13709334553035 / 134217728) * e ^ 5 * f ^ 3 +
      (44989246768891 / 1073741824) * e ^ 6 * f ^ 2 +
      (1396936154063813 / 137438953472) * e ^ 7 * f +
      (20148751972647237 / 17592186044416) * e ^ 8) +
    s ^ 5 * t ^ 3 * (3254 * f ^ 8 +
      (5380141 / 256) * e * f ^ 7 +
      (477771907 / 8192) * e ^ 2 * f ^ 6 +
      (23792266027 / 262144) * e ^ 3 * f ^ 5 +
      (727831231597 / 8388608) * e ^ 4 * f ^ 4 +
      (14105506571551 / 268435456) * e ^ 5 * f ^ 3 +
      (172313933615917 / 8589934592) * e ^ 6 * f ^ 2 +
      (1259909620507141 / 274877906944) * e ^ 7 * f +
      (4460561769710689 / 8796093022208) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((42585 / 32) * f ^ 8 +
      (4278217 / 512) * e * f ^ 7 +
      (366000109 / 16384) * e ^ 2 * f ^ 6 +
      (17330382633 / 524288) * e ^ 3 * f ^ 5 +
      (123712957651 / 4194304) * e ^ 4 * f ^ 4 +
      (8738100736135 / 536870912) * e ^ 5 * f ^ 3 +
      (95085706394955 / 17179869184) * e ^ 6 * f ^ 2 +
      (624631152764419 / 549755813888) * e ^ 7 * f +
      (4338703551727745 / 35184372088832) * e ^ 8) +
    s ^ 7 * t * ((5081 / 16) * f ^ 8 +
      (1995215 / 1024) * e * f ^ 7 +
      (165362271 / 32768) * e ^ 2 * f ^ 6 +
      (7483107763 / 1048576) * e ^ 3 * f ^ 5 +
      (199726880879 / 33554432) * e ^ 4 * f ^ 4 +
      (3179994206301 / 1073741824) * e ^ 5 * f ^ 3 +
      (29694847211773 / 34359738368) * e ^ 6 * f ^ 2 +
      (165804917347073 / 1099511627776) * e ^ 7 * f +
      (588342444117015 / 35184372088832) * e ^ 8) +
    s ^ 8 * ((17447 / 512) * f ^ 8 +
      (422779 / 2048) * e * f ^ 7 +
      (68893637 / 131072) * e ^ 2 * f ^ 6 +
      (1522034281 / 2097152) * e ^ 3 * f ^ 5 +
      (156905348989 / 268435456) * e ^ 4 * f ^ 4 +
      (592314480229 / 2147483648) * e ^ 5 * f ^ 3 +
      (10269898862381 / 137438953472) * e ^ 6 * f ^ 2 +
      (27524529883543 / 2199023255552) * e ^ 7 * f +
      (899570276615927 / 562949953421312) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pp_box1 (x e : ℝ) (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ (3 / 4 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ cr0 e + crp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (1 / 2 : ℝ)) * 4 := ⟨_, rfl⟩
  have key : cr0 e + crp e * x + cu e * x ^ 2 - Vf e x = ppB1 s (1 - s) e (1 - e) := by
    subst hs; simp only [ppB1, cr0, crp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [ppB1]; positivity

set_option maxHeartbeats 1000000 in
private noncomputable def ppB2 (s t e f : ℝ) : ℝ :=
    t ^ 8 * ((17447 / 512) * f ^ 8 +
      (422779 / 2048) * e * f ^ 7 +
      (68893637 / 131072) * e ^ 2 * f ^ 6 +
      (1522034281 / 2097152) * e ^ 3 * f ^ 5 +
      (156905348989 / 268435456) * e ^ 4 * f ^ 4 +
      (592314480229 / 2147483648) * e ^ 5 * f ^ 3 +
      (10269898862381 / 137438953472) * e ^ 6 * f ^ 2 +
      (27524529883543 / 2199023255552) * e ^ 7 * f +
      (899570276615927 / 562949953421312) * e ^ 8) +
    s * t ^ 7 * ((7285 / 32) * f ^ 8 +
      (1387017 / 1024) * e * f ^ 7 +
      (110212277 / 32768) * e ^ 2 * f ^ 6 +
      (4693166485 / 1048576) * e ^ 3 * f ^ 5 +
      (114083817099 / 33554432) * e ^ 4 * f ^ 4 +
      (1558521635531 / 1073741824) * e ^ 5 * f ^ 3 +
      (11384748237751 / 34359738368) * e ^ 6 * f ^ 2 +
      (54391321721271 / 1099511627776) * e ^ 7 * f +
      (9725869765591 / 1099511627776) * e ^ 8) +
    s ^ 2 * t ^ 6 * ((11223 / 16) * f ^ 8 +
      (537381 / 128) * e * f ^ 7 +
      (86487565 / 8192) * e ^ 2 * f ^ 6 +
      (118212315 / 8192) * e ^ 3 * f ^ 5 +
      (97550553687 / 8388608) * e ^ 4 * f ^ 4 +
      (382868342305 / 67108864) * e ^ 5 * f ^ 3 +
      (15500179992939 / 8589934592) * e ^ 6 * f ^ 2 +
      (1833465375579 / 4294967296) * e ^ 7 * f +
      (585669255469 / 8589934592) * e ^ 8) +
    s ^ 3 * t ^ 5 * ((5225 / 4) * f ^ 8 +
      (1032635 / 128) * e * f ^ 7 +
      (43660723 / 2048) * e ^ 2 * f ^ 6 +
      (2069671621 / 65536) * e ^ 3 * f ^ 5 +
      (121845069707 / 4194304) * e ^ 4 * f ^ 4 +
      (2356415202881 / 134217728) * e ^ 5 * f ^ 3 +
      (971338772707 / 134217728) * e ^ 6 * f ^ 2 +
      (534519243427 / 268435456) * e ^ 7 * f +
      (1219408933265 / 4294967296) * e ^ 8) +
    s ^ 4 * t ^ 4 * ((25237 / 16) * f ^ 8 +
      (1305771 / 128) * e * f ^ 7 +
      (58867213 / 2048) * e ^ 2 * f ^ 6 +
      (380769925 / 8192) * e ^ 3 * f ^ 5 +
      (50213055297 / 1048576) * e ^ 4 * f ^ 4 +
      (17248160675 / 524288) * e ^ 5 * f ^ 3 +
      (63280979191 / 4194304) * e ^ 6 * f ^ 2 +
      (1153125640029 / 268435456) * e ^ 7 * f +
      (311756611189 / 536870912) * e ^ 8) +
    s ^ 5 * t ^ 3 * ((9687 / 8) * f ^ 8 +
      (32841 / 4) * e * f ^ 7 +
      (25108843 / 1024) * e ^ 2 * f ^ 6 +
      (173865123 / 4096) * e ^ 3 * f ^ 5 +
      (24081339 / 512) * e ^ 4 * f ^ 4 +
      (18096982039 / 524288) * e ^ 5 * f ^ 3 +
      (69329347917 / 4194304) * e ^ 6 * f ^ 2 +
      (1272970928811 / 268435456) * e ^ 7 * f +
      (2674607775439 / 4294967296) * e ^ 8) +
    s ^ 6 * t ^ 2 * ((8563 / 16) * f ^ 8 +
      (483649 / 128) * e * f ^ 7 +
      (24178055 / 2048) * e ^ 2 * f ^ 6 +
      (21935057 / 1024) * e ^ 3 * f ^ 5 +
      (101605789 / 4096) * e ^ 4 * f ^ 4 +
      (9883526461 / 524288) * e ^ 5 * f ^ 3 +
      (38608485415 / 4194304) * e ^ 6 * f ^ 2 +
      (709123803065 / 268435456) * e ^ 7 * f +
      (1462544335807 / 4294967296) * e ^ 8) +
    s ^ 7 * t * ((413 / 4) * f ^ 8 +
      (48183 / 64) * e * f ^ 7 +
      (1246445 / 512) * e ^ 2 * f ^ 6 +
      (584765 / 128) * e ^ 3 * f ^ 5 +
      (22317537 / 4096) * e ^ 4 * f ^ 4 +
      (2218189819 / 524288) * e ^ 5 * f ^ 3 +
      (8756654201 / 4194304) * e ^ 6 * f ^ 2 +
      (160460722623 / 268435456) * e ^ 7 * f +
      (325904931115 / 4294967296) * e ^ 8) +
    s ^ 8 * ((3 / 8) * e * f ^ 7 +
      (493 / 128) * e ^ 2 * f ^ 6 +
      (891 / 64) * e ^ 3 * f ^ 5 +
      (102555 / 4096) * e ^ 4 * f ^ 4 +
      (1627651 / 65536) * e ^ 5 * f ^ 3 +
      (28523955 / 2097152) * e ^ 6 * f ^ 2 +
      (31213839 / 8388608) * e ^ 7 * f +
      (3119451217 / 8589934592) * e ^ 8)

set_option maxHeartbeats 1000000 in
private lemma pp_box2 (x e : ℝ) (hx0 : (3 / 4 : ℝ) ≤ x) (hx1 : x ≤ (1 : ℝ))
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : 0 ≤ cr0 e + crp e * x + cu e * x ^ 2 - Vf e x := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x - (3 / 4 : ℝ)) * 4 := ⟨_, rfl⟩
  have key : cr0 e + crp e * x + cu e * x ^ 2 - Vf e x = ppB2 s (1 - s) e (1 - e) := by
    subst hs; simp only [ppB2, cr0, crp, cu, Vf, F9, dF9]; ring
  rw [key]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : 0 ≤ 1 - s := by rw [hs]; linarith
  have hf : 0 ≤ 1 - e := by linarith
  simp only [ppB2]; positivity

/-! ## Flipping one coordinate -/

private def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma sg_true : sg true = 1 := rfl
@[simp] private lemma sg_false : sg false = -1 := rfl
@[simp] private lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
private lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

private def flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  Function.update x i (!x i)

@[simp] private lemma flipAt_self {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i x i = !x i := by simp [flipAt]

private lemma flipAt_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (x : Fin N → Bool) :
    flipAt i x j = x j := by simp [flipAt, Function.update_of_ne h]

private lemma flipAt_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [flipAt_ne hj, flipAt_ne hj]

@[simp] private lemma update_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) (b : Bool) :
    Function.update (flipAt i x) i b = Function.update x i b := by
  simp [flipAt]

private def flipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) :=
  ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩

private lemma sum_flip {N : ℕ} (i : Fin N) (F : (Fin N → Bool) → ℝ) :
    ∑ x, F (flipAt i x) = ∑ x, F x :=
  Equiv.sum_comp (flipEquiv i) F

private lemma sum_sg_mul_eq_zero {N : ℕ} (i : Fin N) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) :
    ∑ x, sg (x i) * h x = 0 := by
  have e := sum_flip i (fun x => sg (x i) * h x)
  simp only [flipAt_self, sg_not, hh, neg_mul, Finset.sum_neg_distrib] at e
  linarith

/-! ## The noise kernel and one flipped coordinate -/

private lemma kernel_split {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
      ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) :=
  (Finset.mul_prod_erase Finset.univ
    (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) (Finset.mem_univ i)).symm

private lemma kernel_flip {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y - noiseKernel ρ x (flipAt i y) =
      ρ * sg (x i) * sg (y i) * (noiseKernel ρ x y + noiseKernel ρ x (flipAt i y)) := by
  have hprod : ∏ j ∈ Finset.univ.erase i,
      (if x j = flipAt i y j then (1 + ρ) / 2 else (1 - ρ) / 2) =
      ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flipAt_ne (Finset.ne_of_mem_erase hj)]
  rw [kernel_split i ρ x y, kernel_split i ρ x (flipAt i y), hprod, flipAt_self]
  cases x i <;> cases y i <;> simp [sg] <;> ring

private lemma kernel_flip_both {N : ℕ} (i : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ (flipAt i x) (flipAt i y) = noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · rw [flipAt_ne hj, flipAt_ne hj]

private lemma noiseOp_flip {N : ℕ} (i : Fin N) (ρ : ℝ) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) (x : Fin N → Bool) :
    noiseOp ρ h (flipAt i x) = noiseOp ρ h x := by
  unfold noiseOp
  rw [← sum_flip i (fun y => noiseKernel ρ (flipAt i x) y * h y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [kernel_flip_both, hh]

private lemma noiseOp_sg_mul {N : ℕ} (i : Fin N) (ρ : ℝ) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) (x : Fin N → Bool) :
    noiseOp ρ (fun y => sg (y i) * h y) x = ρ * sg (x i) * noiseOp ρ h x := by
  unfold noiseOp
  have hpt : ∀ y, noiseKernel ρ x y * (sg (y i) * h y) +
      noiseKernel ρ x (flipAt i y) * (sg (flipAt i y i) * h (flipAt i y)) =
      ρ * sg (x i) * (noiseKernel ρ x y * h y + noiseKernel ρ x (flipAt i y) * h (flipAt i y)) := by
    intro y
    have kf := kernel_flip i ρ x y
    rw [hh, flipAt_self, sg_not]
    linear_combination (sg (y i) * h y) * kf +
      (ρ * sg (x i) * h y * (noiseKernel ρ x y + noiseKernel ρ x (flipAt i y))) * sg_sq (y i)
  have e1 := sum_flip i (fun y => noiseKernel ρ x y * (sg (y i) * h y))
  have e2 := sum_flip i (fun y => noiseKernel ρ x y * h y)
  have hsum := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hpt y)
  rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum, Finset.sum_add_distrib, e2] at hsum
  linarith

private lemma kernel_symm {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = noiseKernel ρ y x := by
  unfold noiseKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : x j = y j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private lemma expect_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (noiseOp ρ f) = expect f := by
  unfold expect noiseOp
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x, noiseKernel ρ x y = 1 := by
    simp_rw [kernel_symm ρ _ y]; exact sum_noiseKernel ρ y
  rw [this, one_mul]

private lemma noiseOp_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : Fin N → Bool) : 0 ≤ noiseOp ρ f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (hf y)

private lemma noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ y, f y ≤ 1) (x : Fin N → Bool) : noiseOp ρ f x ≤ 1 := by
  unfold noiseOp
  calc ∑ y, noiseKernel ρ x y * f y ≤ ∑ y, noiseKernel ρ x y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma noiseOp_add {N : ℕ} (ρ : ℝ) (f h : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => f y + h y) x = noiseOp ρ f x + noiseOp ρ h x := by
  unfold noiseOp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ## Expectation helpers -/

private lemma expect_add' {N : ℕ} (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + h x) = expect f + expect h := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

private lemma expect_cmul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

private lemma expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  unfold expect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast; field_simp

private lemma fc_empty {N : ℕ} (f : (Fin N → Bool) → ℝ) : fc f ∅ = expect f := by
  unfold fc chi; simp

/-- Level-by-level control: if `α + u r ≤ 0` on `[0, ρ]`, every nonconstant Walsh level
contributes nonpositively to `α E[f T_ρ f] + u E[(T_ρ f)²]`. -/
private lemma spectral_bound {N : ℕ} (f : (Fin N → Bool) → ℝ) {ρ α u : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu : 0 ≤ u) (hαu : α + u * ρ ≤ 0) :
    α * expect (fun x => f x * noiseOp ρ f x) + u * expect (fun x => noiseOp ρ f x ^ 2) ≤
      (α + u) * expect f ^ 2 := by
  have h1 : expect (fun x => f x * noiseOp ρ f x) =
      ∑ S : Finset (Fin N), 1 ^ S.card * ρ ^ S.card * fc f S ^ 2 := by
    rw [← expect_noiseOp_mul 1 ρ f]; simp_rw [noiseOp_one]
  rw [h1, expect_sq_noiseOp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← fc_empty]
  have h2 : (α + u) * fc f ∅ ^ 2 =
      ∑ S : Finset (Fin N), if S = ∅ then (α + u) * fc f S ^ 2 else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [h2]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with hS
  · subst hS
    exact le_of_eq (by simp only [Finset.card_empty, pow_zero, mul_zero, one_mul]; ring)
  · have hc : S.card ≠ 0 := by
      intro h; exact hS (Finset.card_eq_zero.mp h)
    have hr : ρ ^ S.card ≤ ρ := pow_le_of_le_one hρ0 hρ1 hc
    have hr0 : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
    have h3 : α + u * ρ ^ S.card ≤ 0 := by nlinarith
    have h4 : ρ ^ S.card * (α + u * ρ ^ S.card) * fc f S ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr0 h3) (sq_nonneg _)
    have h5 : α * (1 ^ S.card * ρ ^ S.card * fc f S ^ 2) + u * (ρ ^ (2 * S.card) * fc f S ^ 2) =
        ρ ^ S.card * (α + u * ρ ^ S.card) * fc f S ^ 2 := by ring
    rw [h5]; exact h4

/-! ## Taylor bound for `F₉` -/

private lemma F9_neg (t : ℝ) : F9 (-t) = F9 t := by unfold F9; ring

private lemma dF9_mono {y r : ℝ} (h : y ≤ r) : dF9 y ≤ dF9 r := by
  unfold dF9
  have h3 := (Odd.strictMono_pow (R := ℝ) (⟨1, rfl⟩ : Odd 3)).monotone h
  have h5 := (Odd.strictMono_pow (R := ℝ) (⟨2, rfl⟩ : Odd 5)).monotone h
  have h7 := (Odd.strictMono_pow (R := ℝ) (⟨3, rfl⟩ : Odd 7)).monotone h
  linarith

private lemma taylor_F9 {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    F9 z ≤ F9 y + (z - y) * dF9 y + 2304 * (z - y) ^ 2 := by
  have hm : ∀ a b : ℕ, y ^ a * z ^ b ≤ 1 := fun a b =>
    (le_abs_self _).trans (by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hy) (pow_nonneg (abs_nonneg _) _)
        (pow_le_one₀ (abs_nonneg _) hz))
  have key : F9 z - F9 y - (z - y) * dF9 y = (z - y) ^ 2 *
      (63 * y ^ 6 * z ^ 0 + 54 * y ^ 5 * z ^ 1 + 45 * y ^ 4 * z ^ 2 + 420 * y ^ 4 * z ^ 0 +
        36 * y ^ 3 * z ^ 3 + 336 * y ^ 3 * z ^ 1 + 27 * y ^ 2 * z ^ 4 + 252 * y ^ 2 * z ^ 2 +
        378 * y ^ 2 * z ^ 0 + 18 * y ^ 1 * z ^ 5 + 168 * y ^ 1 * z ^ 3 + 252 * y ^ 1 * z ^ 1 +
        9 * y ^ 0 * z ^ 6 + 84 * y ^ 0 * z ^ 4 + 126 * y ^ 0 * z ^ 2 + 36 * y ^ 0 * z ^ 0) := by
    unfold F9 dF9; ring
  have hR : 63 * y ^ 6 * z ^ 0 + 54 * y ^ 5 * z ^ 1 + 45 * y ^ 4 * z ^ 2 + 420 * y ^ 4 * z ^ 0 +
        36 * y ^ 3 * z ^ 3 + 336 * y ^ 3 * z ^ 1 + 27 * y ^ 2 * z ^ 4 + 252 * y ^ 2 * z ^ 2 +
        378 * y ^ 2 * z ^ 0 + 18 * y ^ 1 * z ^ 5 + 168 * y ^ 1 * z ^ 3 + 252 * y ^ 1 * z ^ 1 +
        9 * y ^ 0 * z ^ 6 + 84 * y ^ 0 * z ^ 4 + 126 * y ^ 0 * z ^ 2 + 36 * y ^ 0 * z ^ 0 ≤ 2304 := by
    have := hm 6 0; have := hm 5 1; have := hm 4 2; have := hm 4 0; have := hm 3 3
    have := hm 3 1; have := hm 2 4; have := hm 2 2; have := hm 2 0; have := hm 1 5
    have := hm 1 3; have := hm 1 1; have := hm 0 6; have := hm 0 4; have := hm 0 2
    have := hm 0 0
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hR (sq_nonneg (z - y))]

/-- The paired value `F₉(ρA + B) + F₉(-ρA + B)` (with `A = 1 - P - Q`, `B = P - Q`) is bounded
by the separable majorant `2 (V(P) + V(Q))`; here `ρ = 1 - e/16`. -/
private lemma pair_bound {e P Q : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : P + Q ≤ 1) :
    F9 ((1 - e / 16) * (1 - P - Q) + P - Q) + F9 (-((1 - e / 16) * (1 - P - Q)) + P - Q) -
      2 * F9 (1 - e / 16) ≤ 2 * (Vf e P + Vf e Q) := by
  set r := 1 - e / 16 with hr
  have hr1 : r ≤ 1 := by linarith
  have hr0 : 15 / 16 ≤ r := by linarith
  have habs : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |t| ≤ 1 := fun t h1 h2 => abs_le.mpr ⟨h1, h2⟩
  -- first term: around `y₁ = r - (1 + r) Q`
  have t1 := taylor_F9 (y := r - (1 + r) * Q) (z := r - (1 + r) * Q + e / 16 * P)
    (habs _ (by nlinarith) (by nlinarith)) (habs _ (by nlinarith) (by nlinarith))
  have t2 := taylor_F9 (y := r - (1 + r) * P) (z := r - (1 + r) * P + e / 16 * Q)
    (habs _ (by nlinarith) (by nlinarith)) (habs _ (by nlinarith) (by nlinarith))
  have d1 : dF9 (r - (1 + r) * Q) ≤ dF9 r := dF9_mono (by nlinarith)
  have d2 : dF9 (r - (1 + r) * P) ≤ dF9 r := dF9_mono (by nlinarith)
  have e1 : (1 - e / 16) * (1 - P - Q) + P - Q = r - (1 + r) * Q + e / 16 * P := by
    rw [hr]; ring
  have e2 : -((1 - e / 16) * (1 - P - Q)) + P - Q = -(r - (1 + r) * P + e / 16 * Q) := by
    rw [hr]; ring
  rw [e1, e2, F9_neg]
  have hV : 2 * (Vf e P + Vf e Q) = F9 (r - (1 + r) * P) - F9 r + e / 16 * dF9 r * P +
      9 * e ^ 2 * P ^ 2 + (F9 (r - (1 + r) * Q) - F9 r + e / 16 * dF9 r * Q + 9 * e ^ 2 * Q ^ 2) := by
    unfold Vf; rw [hr]; ring
  rw [hV]
  have m1 : e / 16 * P * dF9 (r - (1 + r) * Q) ≤ e / 16 * P * dF9 r :=
    mul_le_mul_of_nonneg_left d1 (by positivity)
  have m2 : e / 16 * Q * dF9 (r - (1 + r) * P) ≤ e / 16 * Q * dF9 r :=
    mul_le_mul_of_nonneg_left d2 (by positivity)
  have s1 : r - (1 + r) * Q + e / 16 * P - (r - (1 + r) * Q) = e / 16 * P := by ring
  have s2 : r - (1 + r) * P + e / 16 * Q - (r - (1 + r) * P) = e / 16 * Q := by ring
  rw [s1] at t1; rw [s2] at t2
  nlinarith

/-! ## The two certified one-variable inequalities -/

private lemma vf_le_zero_branch {e x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Vf e x ≤ csp e * x + cu e * x ^ 2 := by
  rcases le_total x (1 / 8) with h1 | h1
  · linarith [pz_box0 x e hx0 h1 he0 he1]
  rcases le_total x (1 / 4) with h2 | h2
  · linarith [pz_box1 x e h1 h2 he0 he1]
  rcases le_total x (1 / 2) with h3 | h3
  · linarith [pz_box2 x e h2 h3 he0 he1]
  · linarith [pz_box3 x e h3 hx1 he0 he1]

private lemma vf_le_one_branch {e x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Vf e x ≤ cr0 e + crp e * x + cu e * x ^ 2 := by
  rcases le_total x (1 / 2) with h1 | h1
  · linarith [pp_box0 x e hx0 h1 he0 he1]
  rcases le_total x (3 / 4) with h2 | h2
  · linarith [pp_box1 x e h1 h2 he0 he1]
  · linarith [pp_box2 x e h2 hx1 he0 he1]

/-! ## The two sections of `g` along a coordinate -/

/-- `Ap x = 1` iff `g` equals `+1` on the lower point of the `i`-edge through `x`. -/
private noncomputable def Ap {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i false) = 1 then 1 else 0

/-- `Am x = 1` iff `g` equals `-1` on the upper point of the `i`-edge through `x`. -/
private noncomputable def Am {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i true) = -1 then 1 else 0

private lemma Ap_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i (flipAt i x) = Ap g i x := by simp [Ap]

private lemma Am_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i (flipAt i x) = Am g i x := by simp [Am]

private lemma Ap_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i x = 0 ∨ Ap g i x = 1 := by unfold Ap; split_ifs <;> simp

private lemma Am_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i x = 0 ∨ Am g i x = 1 := by unfold Am; split_ifs <;> simp

private lemma Ap_Am_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hmono : IsMonotone g) (i : Fin N)
    (x : Fin N → Bool) : Ap g i x + Am g i x ≤ 1 := by
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) := by
    refine hmono _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  unfold Ap Am
  split_ifs with h1 h2
  · rw [h1, h2] at hle; norm_num at hle
  all_goals norm_num

private lemma decomp {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (i : Fin N)
    (x : Fin N → Bool) :
    g x = sg (x i) * (1 - Ap g i x - Am g i x) + Ap g i x - Am g i x := by
  cases hx : x i
  · have hu : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    have hA : Ap g i x = if g x = 1 then 1 else 0 := by simp [Ap, hu]
    rw [hA, sg_false]
    rcases hbool x with h | h
    · rw [if_pos h, h]; ring
    · rw [if_neg (by rw [h]; norm_num), h]; ring
  · have hu : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    have hB : Am g i x = if g x = -1 then 1 else 0 := by simp [Am, hu]
    rw [hB, sg_true]
    rcases hbool x with h | h
    · rw [if_neg (by rw [h]; norm_num), h]; ring
    · rw [if_pos h, h]; ring

private lemma noiseOp_decomp {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (i : Fin N)
    (ρ : ℝ) (x : Fin N → Bool) :
    noiseOp ρ g x = ρ * sg (x i) * (1 - noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x) +
      noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
  have hH : ∀ y, (fun y => 1 - Ap g i y - Am g i y) (flipAt i y) =
      (fun y => 1 - Ap g i y - Am g i y) y := fun y => by simp only [Ap_flip, Am_flip]
  have h1 : noiseOp ρ g x =
      noiseOp ρ (fun y => sg (y i) * (fun y => 1 - Ap g i y - Am g i y) y) x +
        noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
    unfold noiseOp
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [decomp hbool i y]; ring
  rw [h1, noiseOp_sg_mul i ρ _ hH]
  have h2 : noiseOp ρ (fun y => 1 - Ap g i y - Am g i y) x =
      1 - noiseOp ρ (Ap g i) x - noiseOp ρ (Am g i) x := by
    unfold noiseOp
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_noiseKernel]
  rw [h2]

private lemma expect_rhs {N : ℕ} (a b c d : ℝ) (A B P Q : (Fin N → Bool) → ℝ) :
    expect (fun x => a * (A x + B x) + b * (P x + Q x) + c * (A x * P x + B x * Q x) +
      d * (P x ^ 2 + Q x ^ 2)) =
    a * (expect A + expect B) + b * (expect P + expect Q) +
      c * (expect (fun x => A x * P x) + expect (fun x => B x * Q x)) +
      d * (expect (fun x => P x ^ 2) + expect (fun x => Q x ^ 2)) := by
  unfold expect
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBoolean g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  have hbdd : ∀ y, |g y| ≤ 1 := fun y => by rcases hg y with h | h <;> simp [h]
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hbdd y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma expect_affine {N : ℕ} (c₀ c₁ c₂ : ℝ) (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => c₀ + c₁ * f x + c₂ * h x) = c₀ + c₁ * expect f + c₂ * expect h := by
  unfold expect
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Parseval quadratic lower bound
`E[(1 - |T_ρ g|)(1 + |T_ρ g| - ρ²)] ≥ (1 - ρ)(1 + ρ - W₁(g) ρ²)`. -/
private lemma quad_lower {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) ≤
      expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
  set f : (Fin N → Bool) → ℝ := noiseOp ρ g with hf
  have hpt : ∀ x, (1 - ρ ^ 2) + (-1) * (f x * f x) + ρ ^ 2 * (f x * g x) ≤
      (1 - |f x|) * (1 + |f x| - ρ ^ 2) := by
    intro x
    have hfg : f x * g x ≤ |f x| := by
      rcases hbool x with h | h <;> rw [h]
      · simpa using le_abs_self (f x)
      · simpa using neg_le_abs (f x)
    have hsq : f x * f x = |f x| ^ 2 := by rw [sq_abs]; ring
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left hfg hρ2]
  have hE := expect_mono hpt
  rw [expect_affine] at hE
  have hff : expect (fun x => f x * f x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2 := expect_noiseOp_mul ρ ρ g
  have hfg : expect (fun x => f x * g x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [← expect_noiseOp_mul ρ 1 g]
    simp_rw [noiseOp_one]
    rfl
  rw [hff, hfg] at hE
  have hfc0 : fc g ∅ = 0 := by
    unfold fc expect chi IsBalanced at *
    simp [hbal]
  have hW1_eq : W1 g = ∑ S : Finset (Fin N), if S.card = 1 then fc g S ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    unfold W1
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i _ j _ h; simpa using h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  have hcomb : (ρ ^ 3 - ρ ^ 2) * W1 g ≤
      -(∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2) +
        ρ ^ 2 * ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [hW1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    simp only [one_pow, mul_one]
    by_cases h1 : S.card = 1
    · rw [if_pos h1, h1]; ring_nf; exact le_refl _
    · rw [if_neg h1, mul_zero]
      by_cases hS0 : S = ∅
      · subst hS0; simp [hfc0]
      · have hcard : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        have hpow : ρ ^ S.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 hcard
        have hk : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
        have := mul_le_mul_of_nonneg_left hpow hk
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (fc g S))]
  have hid : (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) = (1 - ρ ^ 2) + (ρ ^ 3 - ρ ^ 2) * W1 g := by ring
  rw [hid]
  linarith

/-- `255 - F₉(t) = (1 - |t|) Q(|t|)` with `Q` the positive-coefficient septic below. -/
private lemma F9_factor (t : ℝ) :
    255 - F9 t = (1 - |t|) * (9 * |t| ^ 7 + 9 * |t| ^ 6 + 93 * |t| ^ 5 + 93 * |t| ^ 4 +
      219 * |t| ^ 3 + 219 * |t| ^ 2 + 255 * |t| + 255) := by
  have ht : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hF : F9 t = 36 * t ^ 2 + 126 * (t ^ 2) ^ 2 + 84 * (t ^ 2) ^ 3 + 9 * (t ^ 2) ^ 4 := by
    unfold F9; ring
  rw [hF, ht]
  ring

private lemma pointwise_defect {ρ c a t : ℝ} (hc : 0 ≤ c) (ha : 1 - ρ ^ 2 ≤ a)
    (hQ : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * (u + a) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255)
    (ht : |t| ≤ 1) :
    c * ((1 - |t|) * (1 + |t| - ρ ^ 2)) ≤ 255 - F9 t := by
  rw [F9_factor]
  have hu0 : 0 ≤ |t| := abs_nonneg t
  have h1u : 0 ≤ 1 - |t| := by linarith
  have hq := hQ |t| hu0 ht
  have hle : 1 + |t| - ρ ^ 2 ≤ |t| + a := by linarith
  calc c * ((1 - |t|) * (1 + |t| - ρ ^ 2)) = (c * (1 - |t|)) * (1 + |t| - ρ ^ 2) := by ring
    _ ≤ (c * (1 - |t|)) * (|t| + a) := mul_le_mul_of_nonneg_left hle (mul_nonneg hc h1u)
    _ = (1 - |t|) * (c * (|t| + a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq h1u


private lemma core {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ c a : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 ≤ c) (ha : 1 - ρ ^ 2 ≤ a)
    (hQ : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * (u + a) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255)
    (hW : W1 g ≤ 2 / 3)
    (hnum : 9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 + 219 * ρ ^ 3 + 219 * ρ ^ 2 +
      255 * ρ + 255 < c * (1 + ρ - 2 / 3 * ρ ^ 2)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; linarith
  have hpt : ∀ x, 255 + (-1) * F9 (noiseOp ρ g x) + 0 * F9 (noiseOp ρ g x) ≥
      c * ((1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
    intro x
    have := pointwise_defect (t := noiseOp ρ g x) hc ha hQ (abs_noiseOp_le_one hρabs hbool x)
    linarith
  have hE := expect_mono hpt
  rw [expect_affine] at hE
  have hcm : expect (fun x => c * ((1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))) =
      c * expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
    have := expect_affine 0 c 0
      (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))
      (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))
    simpa using this
  rw [hcm] at hE
  have hq := quad_lower hbal hbool hρ0 hρ1.le
  have h1ρ : 0 < 1 - ρ := by linarith
  have hWρ : (1 - ρ) * (1 + ρ - 2 / 3 * ρ ^ 2) ≤ (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ h1ρ.le
    nlinarith [sq_nonneg ρ]
  have hcq : c * ((1 - ρ) * (1 + ρ - 2 / 3 * ρ ^ 2)) ≤
      c * expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hWρ.trans hq) hc
  have hF9ρ : F9 ρ = 255 - (1 - ρ) * (9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 +
      219 * ρ ^ 3 + 219 * ρ ^ 2 + 255 * ρ + 255) := by
    unfold F9; ring
  have hstrict := mul_lt_mul_of_pos_left hnum h1ρ
  rw [hF9ρ]
  nlinarith

/-- The section argument: if some level-one coefficient is at least `9/20`, the strict
inequality holds on `(15/16, 1)`. -/
private theorem large_coeff_case {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hmono : IsMonotone g) (hndict : ¬ IsDictator g)
    (i : Fin N) (hβ : 9 / 20 ≤ fc g {i}) (hlo : 15 / 16 < ρ) (hhi : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, ρ = 1 - e / 16 := ⟨16 * (1 - ρ), by ring⟩
  have he0 : 0 < e := by linarith
  have he1 : e < 1 := by linarith
  have hρabs : |1 - e / 16| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  set r := 1 - e / 16 with hr
  set p := noiseOp r (Ap g i) with hp
  set q := noiseOp r (Am g i) with hq
  have hA0 : ∀ y, 0 ≤ Ap g i y := fun y => by rcases Ap_cases g i y with h | h <;> rw [h] <;> norm_num
  have hB0 : ∀ y, 0 ≤ Am g i y := fun y => by rcases Am_cases g i y with h | h <;> rw [h] <;> norm_num
  have hp0 : ∀ x, 0 ≤ p x := noiseOp_nonneg hρabs hA0
  have hq0 : ∀ x, 0 ≤ q x := noiseOp_nonneg hρabs hB0
  have hpq : ∀ x, p x + q x ≤ 1 := fun x => by
    rw [hp, hq, ← noiseOp_add]
    exact noiseOp_le_one hρabs (Ap_Am_le hmono i) x
  have hpf : ∀ x, p (flipAt i x) = p x := noiseOp_flip i r _ (Ap_flip g i)
  have hqf : ∀ x, q (flipAt i x) = q x := noiseOp_flip i r _ (Am_flip g i)
  -- the sizes of the two sections
  set δ := expect (Ap g i) with hδ
  have hZ : (0 : ℝ) < 2 ^ N := by positivity
  have hsumg : ∑ x, g x = ∑ x, sg (x i) * (1 - Ap g i x - Am g i x) +
      ∑ x, Ap g i x - ∑ x, Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [decomp hbool i x]
  have hz1 : ∑ x, sg (x i) * (1 - Ap g i x - Am g i x) = 0 :=
    sum_sg_mul_eq_zero i _ fun y => by simp only [Ap_flip, Am_flip]
  have hbal' : ∑ x, g x = 0 := hbal
  have hAB : ∑ x, Am g i x = ∑ x, Ap g i x := by linarith
  have hBδ : expect (Am g i) = δ := by rw [hδ]; unfold expect; rw [hAB]
  have hchi : ∀ x : Fin N → Bool, chi {i} x = sg (x i) := fun x => by
    unfold chi; rw [Finset.prod_singleton]; rfl
  have hsumgc : ∑ x, g x * chi {i} x = ∑ x, (1 - Ap g i x - Am g i x) +
      ∑ x, sg (x i) * Ap g i x - ∑ x, sg (x i) * Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchi, decomp hbool i x]
    linear_combination (1 - Ap g i x - Am g i x) * sg_sq (x i)
  have hz2 : ∑ x, sg (x i) * Ap g i x = 0 := sum_sg_mul_eq_zero i _ (Ap_flip g i)
  have hz3 : ∑ x, sg (x i) * Am g i x = 0 := sum_sg_mul_eq_zero i _ (Am_flip g i)
  have hfc : fc g {i} = 1 - 2 * δ := by
    have h1 : fc g {i} = (∑ x, g x * chi {i} x) / 2 ^ N := rfl
    have h2 : ∑ x, (1 - Ap g i x - Am g i x) = 2 ^ N - ∑ x, Ap g i x - ∑ x, Am g i x := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [h1, hsumgc, hz2, hz3, h2, hAB, hδ]
    unfold expect
    field_simp
    ring
  have hδ4 : δ ≤ 11 / 40 := by linarith
  have hδpos : 0 < δ := by
    by_contra hneg
    push_neg at hneg
    have hsA : ∑ x, Ap g i x = 0 := by
      have h0 : 0 ≤ ∑ x, Ap g i x := Finset.sum_nonneg fun x _ => hA0 x
      have h1 : ∑ x, Ap g i x ≤ 0 := by
        have : δ = (∑ x, Ap g i x) / 2 ^ N := rfl
        rw [this, div_le_iff₀ hZ] at hneg; linarith
      linarith
    have hAz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hA0 x).mp hsA
    have hBz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hB0 x).mp (hAB.trans hsA)
    apply hndict
    refine ⟨i, Or.inl fun x => ?_⟩
    rw [decomp hbool i x, hAz x (Finset.mem_univ _), hBz x (Finset.mem_univ _)]
    simp [sg]
  -- pairing `x` with `flipAt i x`
  have hT : ∀ x, noiseOp r g x = r * sg (x i) * (1 - p x - q x) + p x - q x :=
    noiseOp_decomp hbool i r
  set Pair : (Fin N → Bool) → ℝ := fun x =>
    F9 (r * (1 - p x - q x) + p x - q x) + F9 (-(r * (1 - p x - q x)) + p x - q x) with hPair
  have hG : ∀ x, F9 (noiseOp r g x) + F9 (noiseOp r g (flipAt i x)) = Pair x := by
    intro x
    rw [hT x, hT (flipAt i x), hpf, hqf, flipAt_self, sg_not, hPair]
    cases x i <;> simp only [sg_true, sg_false] <;> ring_nf
  have hEpair : expect (fun x => F9 (noiseOp r g x)) = expect (fun x => Pair x / 2) := by
    unfold expect
    congr 1
    have e1 := sum_flip i (fun x => F9 (noiseOp r g x))
    have e2 : ∑ x, Pair x = ∑ x, F9 (noiseOp r g x) + ∑ x, F9 (noiseOp r g (flipAt i x)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (hG x).symm
    rw [← Finset.sum_div, e2, e1]; ring
  -- pointwise majorant
  set RHS : (Fin N → Bool) → ℝ := fun x =>
    cr0 e * (Ap g i x + Am g i x) + csp e * (p x + q x) +
      (crp e - csp e) * (Ap g i x * p x + Am g i x * q x) + cu e * (p x ^ 2 + q x ^ 2) with hRHS
  have hpt : ∀ x, Pair x / 2 ≤ F9 r + RHS x := by
    intro x
    have hb := pair_bound he0.le he1.le (hp0 x) (hq0 x) (hpq x)
    have hp1 : p x ≤ 1 := by linarith [hq0 x, hpq x]
    have hq1 : q x ≤ 1 := by linarith [hp0 x, hpq x]
    have z1 := vf_le_zero_branch he0.le he1.le (hp0 x) hp1
    have z2 := vf_le_zero_branch he0.le he1.le (hq0 x) hq1
    have o1 := vf_le_one_branch he0.le he1.le (hp0 x) hp1
    have o2 := vf_le_one_branch he0.le he1.le (hq0 x) hq1
    have hAB1 := Ap_Am_le hmono i x
    have hsplit : Vf e (p x) + Vf e (q x) ≤ RHS x := by
      simp only [hRHS]
      rcases Ap_cases g i x with ha | ha <;> rcases Am_cases g i x with hb' | hb' <;>
        rw [ha, hb'] <;> rw [ha, hb'] at hAB1
      · linarith
      · linarith
      · linarith
      · norm_num at hAB1
    simp only [hPair]
    linarith
  have hE1 : expect (fun x => F9 (noiseOp r g x)) ≤ F9 r + expect RHS := by
    rw [hEpair, ← expect_const (N := N) (F9 r), ← expect_add']
    exact expect_mono hpt
  -- spectral evaluation of `E[RHS]`
  have hErhs : expect RHS = cr0 e * (δ + δ) + csp e * (δ + δ) +
      (crp e - csp e) * (expect (fun x => Ap g i x * p x) + expect (fun x => Am g i x * q x)) +
      cu e * (expect (fun x => p x ^ 2) + expect (fun x => q x ^ 2)) := by
    rw [hRHS, expect_rhs, hp, hq, expect_noiseOp, expect_noiseOp, hBδ]
  have hcu : 0 ≤ cu e := by unfold cu; nlinarith
  have hC3 : (crp e - csp e) + cu e * r ≤ 0 := by
    have : (crp e - csp e) + cu e * r =
        e * (-1 / 4 - 379 / 32 * e + 24245 / 2048 * e ^ 2) := by
      rw [hr]; unfold crp csp cu; ring
    rw [this]
    apply mul_nonpos_of_nonneg_of_nonpos he0.le
    nlinarith [mul_nonneg he0.le (sub_nonneg.2 he1.le)]
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hs1 := spectral_bound (Ap g i) hr0 hr1 hcu hC3
  have hs2 := spectral_bound (Am g i) hr0 hr1 hcu hC3
  rw [← hp, ← hδ] at hs1
  rw [← hq, hBδ] at hs2
  have hC4a : cr0 e + csp e < 0 := by
    have : cr0 e + csp e = e * (-445 / 16 + 165 / 64 * e) := by unfold cr0 csp; ring
    rw [this]; exact mul_neg_of_pos_of_neg he0 (by linarith)
  have hC4b : cr0 e + csp e + 11 / 40 * (crp e - csp e + cu e) < 0 := by
    have : cr0 e + csp e + 11 / 40 * (crp e - csp e + cu e) = e * (-167 / 640 - 275 / 1024 * e) := by
      unfold cr0 crp csp cu; ring
    rw [this]; exact mul_neg_of_pos_of_neg he0 (by linarith)
  have hfin : cr0 e + csp e + δ * (crp e - csp e + cu e) < 0 := by
    have : cr0 e + csp e + δ * (crp e - csp e + cu e) =
        (1 - 40 / 11 * δ) * (cr0 e + csp e) +
          40 / 11 * δ * (cr0 e + csp e + 11 / 40 * (crp e - csp e + cu e)) := by
      ring
    rw [this]
    have h1 : (1 - 40 / 11 * δ) * (cr0 e + csp e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hC4a.le
    have h2 : 40 / 11 * δ * (cr0 e + csp e + 11 / 40 * (crp e - csp e + cu e)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hC4b
    linarith
  have hneg : expect RHS < 0 := by
    rw [hErhs]
    have : 0 < 2 * δ := by linarith
    nlinarith [mul_neg_of_pos_of_neg this hfin]
  linarith

private lemma specQ0 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (7599 / 10 : ℝ) * (u + (1211 / 10000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (4617 / 250) * u ^ 4 + (27484563 / 250000) * u ^ 3 + (3180396699 / 15625000) * u ^ 2 + (5033905914249 / 12500000000) * u + (9161521840144911 / 15625000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (7599 / 10 : ℝ) * (u + (1211 / 10000 : ℝ)) =
      (u - (263 / 500 : ℝ)) ^ 2 * (9 * u ^ 5 + (4617 / 250) * u ^ 4 + (27484563 / 250000) * u ^ 3 + (3180396699 / 15625000) * u ^ 2 + (5033905914249 / 12500000000) * u + (9161521840144911 / 15625000000000)) + ((7907284919000967 / 15625000000000000) * u + (2932125526516651041 / 3906250000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (263 / 500 : ℝ))) hS]

private lemma specQ1 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (7679 / 10 : ℝ) * (u + (573 / 5000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (927 / 50) * u ^ 4 + (1101243 / 10000) * u ^ 3 + (6391371 / 31250) * u ^ 2 + (8097227769 / 20000000) * u + (2953511580561 / 5000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (7679 / 10 : ℝ) * (u + (573 / 5000 : ℝ)) =
      (u - (53 / 100 : ℝ)) ^ 2 * (9 * u ^ 5 + (927 / 50) * u ^ 4 + (1101243 / 10000) * u ^ 3 + (6391371 / 31250) * u ^ 2 + (8097227769 / 20000000) * u + (2953511580561 / 5000000000)) + (-(481108936673 / 1000000000000) * u + (53518970204151 / 50000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (53 / 100 : ℝ))) hS]

private lemma specQ2 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1557 / 2 : ℝ) * (u + (1051 / 10000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (2331 / 125) * u ^ 4 + (1725078 / 15625) * u ^ 3 + (402337218 / 1953125) * u ^ 2 + (19927221789 / 48828125) * u + (18228496436403 / 30517578125) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (1557 / 2 : ℝ) * (u + (1051 / 10000 : ℝ)) =
      (u - (67 / 125 : ℝ)) ^ 2 * (9 * u ^ 5 + (2331 / 125) * u ^ 4 + (1725078 / 15625) * u ^ 3 + (402337218 / 1953125) * u ^ 2 + (19927221789 / 48828125) * u + (18228496436403 / 30517578125)) + (-(3283978261581 / 7629394531250) * u + (24024693171159981 / 15258789062500000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (67 / 125 : ℝ))) hS]

private lemma specQ3 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (3961 / 5 : ℝ) * (u + (937 / 10000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (2349 / 125) * u ^ 4 + (1730973 / 15625) * u ^ 3 + (406191177 / 1953125) * u ^ 2 + (20140955559 / 48828125) * u + (18500971387047 / 30517578125) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (3961 / 5 : ℝ) * (u + (937 / 10000 : ℝ)) =
      (u - (68 / 125 : ℝ)) ^ 2 * (9 * u ^ 5 + (2349 / 125) * u ^ 4 + (1730973 / 15625) * u ^ 3 + (406191177 / 1953125) * u ^ 2 + (20140955559 / 48828125) * u + (18500971387047 / 30517578125)) + ((1217845020562 / 3814697265625) * u + (10396343594074127 / 7629394531250000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (68 / 125 : ℝ))) hS]

private lemma specQ4 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1621 / 2 : ℝ) * (u + (49 / 625 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (4743 / 250) * u ^ 4 + (27814683 / 250000) * u ^ 3 + (1644155193 / 7812500) * u ^ 2 + (5225419763769 / 12500000000) * u + (9649846302390489 / 15625000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (1621 / 2 : ℝ) * (u + (49 / 625 : ℝ)) =
      (u - (277 / 500 : ℝ)) ^ 2 * (9 * u ^ 5 + (4743 / 250) * u ^ 4 + (27814683 / 250000) * u ^ 3 + (1644155193 / 7812500) * u ^ 2 + (5225419763769 / 12500000000) * u + (9649846302390489 / 15625000000000)) + ((7636037777503807 / 15625000000000000) * u + (7455068063880169519 / 3906250000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (277 / 500 : ℝ))) hS]

private lemma specQ5 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (4168 / 5 : ℝ) * (u + (591 / 10000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (4797 / 250) * u ^ 4 + (27959403 / 250000) * u ^ 3 + (3335206029 / 15625000) * u ^ 2 + (5310014454489 / 12500000000) * u + (9867092190475611 / 15625000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (4168 / 5 : ℝ) * (u + (591 / 10000 : ℝ)) =
      (u - (283 / 500 : ℝ)) ^ 2 * (9 * u ^ 5 + (4797 / 250) * u ^ 4 + (27959403 / 250000) * u ^ 3 + (3335206029 / 15625000) * u ^ 2 + (5310014454489 / 12500000000) * u + (9867092190475611 / 15625000000000)) + ((2554621390544047 / 15625000000000000) * u + (13403828556998790621 / 3906250000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (283 / 500 : ℝ))) hS]

private lemma specQ6 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (4294 / 5 : ℝ) * (u + (357 / 10000 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (9711 / 500) * u ^ 4 + (112473507 / 1000000) * u ^ 3 + (54183317601 / 250000000) * u ^ 2 + (86454279233529 / 200000000000) * u + (323456199229312773 / 500000000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (4294 / 5 : ℝ) * (u + (357 / 10000 : ℝ)) =
      (u - (579 / 1000 : ℝ)) ^ 2 * (9 * u ^ 5 + (9711 / 500) * u ^ 4 + (112473507 / 1000000) * u ^ 3 + (54183317601 / 250000000) * u ^ 2 + (86454279233529 / 200000000000) * u + (323456199229312773 / 500000000000000)) + ((409462292450904823 / 1000000000000000000) * u + (3734640314165956666707 / 500000000000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (579 / 1000 : ℝ))) hS]

private lemma specQ7 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (8793 / 10 : ℝ) * (u + (7 / 500 : ℝ)) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 := by
  have hS : 0 ≤ 9 * u ^ 5 + (9801 / 500) * u ^ 4 + (112968867 / 1000000) * u ^ 3 + (54819244971 / 250000000) * u ^ 2 + (87623401998969 / 200000000000) * u + (329515024317795123 / 500000000000000) := by positivity
  have key : 9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255 -
      (8793 / 10 : ℝ) * (u + (7 / 500 : ℝ)) =
      (u - (589 / 1000 : ℝ)) ^ 2 * (9 * u ^ 5 + (9801 / 500) * u ^ 4 + (112968867 / 1000000) * u ^ 3 + (54819244971 / 250000000) * u ^ 2 + (87623401998969 / 200000000000) * u + (329515024317795123 / 500000000000000)) + ((45406068303687543 / 1000000000000000000) * u + (7029218248646198133717 / 500000000000000000000)) := by ring
  nlinarith [mul_nonneg (sq_nonneg (u - (589 / 1000 : ℝ))) hS]

private lemma specBand0 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (15 / 16 : ℝ) ≤ ρ) (hhi : ρ ≤ (941 / 1000 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 7599 / 10) (a := 1211 / 10000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ0) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (941 / 1000 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (941 / 1000 : ℝ) - 2 / 3 * (941 / 1000 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (941 / 1000 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand1 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (941 / 1000 : ℝ) ≤ ρ) (hhi : ρ ≤ (473 / 500 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 7679 / 10) (a := 573 / 5000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ1) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (473 / 500 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (473 / 500 : ℝ) - 2 / 3 * (473 / 500 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (473 / 500 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand2 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (473 / 500 : ℝ) ≤ ρ) (hhi : ρ ≤ (119 / 125 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 1557 / 2) (a := 1051 / 10000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ2) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (119 / 125 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (119 / 125 : ℝ) - 2 / 3 * (119 / 125 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (119 / 125 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand3 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (119 / 125 : ℝ) ≤ ρ) (hhi : ρ ≤ (24 / 25 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 3961 / 5) (a := 937 / 10000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ3) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (24 / 25 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (24 / 25 : ℝ) - 2 / 3 * (24 / 25 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (24 / 25 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand4 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (24 / 25 : ℝ) ≤ ρ) (hhi : ρ ≤ (97 / 100 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 1621 / 2) (a := 49 / 625) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ4) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (97 / 100 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (97 / 100 : ℝ) - 2 / 3 * (97 / 100 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (97 / 100 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand5 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (97 / 100 : ℝ) ≤ ρ) (hhi : ρ ≤ (491 / 500 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 4168 / 5) (a := 591 / 10000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ5) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (491 / 500 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (491 / 500 : ℝ) - 2 / 3 * (491 / 500 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (491 / 500 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand6 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (491 / 500 : ℝ) ≤ ρ) (hhi : ρ ≤ (993 / 1000 : ℝ)) (hlt : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 4294 / 5) (a := 357 / 10000) hbal hbool hρ0 hlt (by norm_num) ?_ (specQ6) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ (993 / 1000 : ℝ) ^ k := fun k => pow_le_pow_left₀ hρ0 hhi k
    have hq : (1 + (993 / 1000 : ℝ) - 2 / 3 * (993 / 1000 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (993 / 1000 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

private lemma specBand7 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : (993 / 1000 : ℝ) ≤ ρ) (hhi : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρ0 : 0 ≤ ρ := by linarith
  refine core (c := 8793 / 10) (a := 7 / 500) hbal hbool hρ0 hhi (by norm_num) ?_ (specQ7) hW ?_
  · nlinarith
  · have hk : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0 hhi.le
    have hq : (1 + (1 : ℝ) - 2 / 3 * (1 : ℝ) ^ 2 : ℝ) ≤ 1 + ρ - 2 / 3 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhi.le) (by linarith : (0 : ℝ) ≤ 2 / 3 * (ρ + (1 : ℝ)) - 1)]
    have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
    have h6 := hk 6; have h7 := hk 7
    norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
    linarith

/-- For monotone `g`, every level-one coefficient is nonnegative:
`ĝ(i) = E[1 - A₊ - A₋] ≥ 0`. -/
private lemma fc_single_nonneg {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbool : IsBoolean g) (hmono : IsMonotone g) (i : Fin N) : 0 ≤ fc g {i} := by
  have hchi : ∀ x : Fin N → Bool, chi {i} x = sg (x i) := fun x => by
    unfold chi; rw [Finset.prod_singleton]; rfl
  have hsumgc : ∑ x, g x * chi {i} x = ∑ x, (1 - Ap g i x - Am g i x) +
      ∑ x, sg (x i) * Ap g i x - ∑ x, sg (x i) * Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchi, decomp hbool i x]
    linear_combination (1 - Ap g i x - Am g i x) * sg_sq (x i)
  have hz2 : ∑ x, sg (x i) * Ap g i x = 0 := sum_sg_mul_eq_zero i _ (Ap_flip g i)
  have hz3 : ∑ x, sg (x i) * Am g i x = 0 := sum_sg_mul_eq_zero i _ (Am_flip g i)
  have hnn : 0 ≤ ∑ x, (1 - Ap g i x - Am g i x) :=
    Finset.sum_nonneg fun x _ => by linarith [Ap_Am_le hmono i x]
  have h1 : fc g {i} = (∑ x, g x * chi {i} x) / 2 ^ N := rfl
  rw [h1, hsumgc, hz2, hz3]
  exact div_nonneg (by linarith) (by positivity)

/-- The spectral case `W₁(g) ≤ 2/3`, covered by eight `ρ`-bands. -/
private theorem spectral_case {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 2 / 3)
    (hlo : 15 / 16 < ρ) (hhi : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  rcases le_or_gt ρ (941 / 1000) with h1 | h1
  · exact specBand0 hbal hbool hW hlo.le h1 hhi
  rcases le_or_gt ρ (473 / 500) with h2 | h2
  · exact specBand1 hbal hbool hW h1.le h2 hhi
  rcases le_or_gt ρ (119 / 125) with h3 | h3
  · exact specBand2 hbal hbool hW h2.le h3 hhi
  rcases le_or_gt ρ (24 / 25) with h4 | h4
  · exact specBand3 hbal hbool hW h3.le h4 hhi
  rcases le_or_gt ρ (97 / 100) with h5 | h5
  · exact specBand4 hbal hbool hW h4.le h5 hhi
  rcases le_or_gt ρ (491 / 500) with h6 | h6
  · exact specBand5 hbal hbool hW h5.le h6 hhi
  rcases le_or_gt ρ (993 / 1000) with h7 | h7
  · exact specBand6 hbal hbool hW h6.le h7 hhi
  · exact specBand7 hbal hbool hW h7.le hhi

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → (∀ i : Fin N, fc g {i} < 1 / 2) → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict _hW _hsmall hlo hhi
  by_cases hW23 : W1 g ≤ 2 / 3
  · exact spectral_case hbal hbool hW23 hlo hhi
  push Not at hW23
  by_cases hbig : ∃ i : Fin N, 9 / 20 ≤ fc g {i}
  · obtain ⟨i, hi⟩ := hbig
    exact large_coeff_case hbal hbool hmono hndict i hi hlo hhi
  push Not at hbig
  have hex : ∃ i : Fin N, 1 / 10 < fc g {i} := by
    by_contra hcon
    push Not at hcon
    have hcap := SymQStab.Nine.levelOneCapSmallCoeff N g hbool fun i =>
      abs_le.mpr ⟨by linarith [fc_single_nonneg hbool hmono i], hcon i⟩
    linarith
  exact SymQStab.Nine.exteriorHighMidCoeffLargeW1 N g ρ hbal hbool hmono hndict hW23 hbig hex
    hlo hhi
