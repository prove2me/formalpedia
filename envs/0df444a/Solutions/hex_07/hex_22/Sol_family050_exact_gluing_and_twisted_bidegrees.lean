-- Prove2me | solution 1 for family050_exact_gluing_and_twisted_bidegrees
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T13:18:54.841448+00:00
-- url     : https://prove2.me/submissions/80019607-77dd-49ae-8f5e-dbeb3ef62617

import Mathlib
open Matrix

set_option autoImplicit false

namespace Family050

abbrev Bidegree := ℤ × ℤ

def leftLine (m : ℤ) : Bidegree := (24 * m, 0)
def rightLine (m : ℤ) : Bidegree := (0, 24 * m)
def divisor (m : ℤ) : Bidegree := (3 * m, 3 * m)
def leftKernel (m : ℤ) : Bidegree := leftLine m - divisor m
def rightKernel (m : ℤ) : Bidegree := rightLine m - divisor m
def kernelProduct (m : ℤ) : Bidegree := leftKernel m + rightKernel m

/-- Each step records both line quotients and adds the two kernel degrees. -/
def alternatingFactors (m : ℤ) : ℕ → Bidegree → List Bidegree
  | 0, twist => [twist]
  | r + 1, twist =>
      (twist + (2 * (r + 1) : ℕ) • rightLine m) ::
      (twist + leftKernel m + (2 * (r + 1) - 1 : ℕ) • leftLine m) ::
      alternatingFactors m r (twist + kernelProduct m)

def twistDegree (p : ℕ) : Bidegree := (2 * (p : ℤ) - 1, 2 * (p : ℤ) - 1)

def firstFactor (m : ℤ) (p j : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (18 * m * j + n - 1, 18 * m * j + 24 * m * (n - 2 * j) + n - 1)

def secondFactor (m : ℤ) (p j : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (18 * m * j + 24 * m * (n - 2 * j) - 3 * m + n - 1,
   18 * m * j - 3 * m + n - 1)

def terminalFactor (m : ℤ) (p : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (9 * m * n + n - 1, 9 * m * n + n - 1)

def printedFactors (m : ℤ) (p : ℕ) : List Bidegree :=
  ((List.range' 0 p).flatMap fun (j : ℕ) => [firstFactor m p j, secondFactor m p j]) ++
    [terminalFactor m p]

theorem kernel_bidegrees (m : ℤ) :
    leftKernel m = (21 * m, -3 * m) ∧ rightKernel m = (-3 * m, 21 * m) ∧
    kernelProduct m = (18 * m, 18 * m) := by
  constructor
  · simp [leftKernel, leftLine, divisor, Prod.sub_def]
    ring_nf
  constructor
  · simp [rightKernel, rightLine, divisor, Prod.sub_def]
    ring_nf
  · simp [kernelProduct, leftKernel, rightKernel, leftLine, rightLine, divisor,
      Prod.sub_def, Prod.add_def]
    ring_nf
    simp

private theorem shiftedFactors (m : ℤ) (p r j : ℕ) (hp : p = j + r) :
    alternatingFactors m r (twistDegree p + j • kernelProduct m) =
      ((List.range' j r).flatMap fun q => [firstFactor m p q, secondFactor m p q]) ++
        [terminalFactor m p] := by
  induction r generalizing j with
  | zero =>
      have h : p = j := by omega
      subst j
      simp [alternatingFactors, twistDegree, terminalFactor, (kernel_bidegrees m).2.2,
        Prod.add_def]
      ring_nf
  | succ r ih =>
      have hn : (((2 * (r + 1) - 1 : ℕ) : ℤ)) = 2 * (r : ℤ) + 1 := by omega
      have hnext : p = (j + 1) + r := by omega
      rw [List.range'_succ, List.flatMap_cons]
      simp only [alternatingFactors, List.cons_append, List.nil_append, List.cons.injEq]
      refine ⟨?_, ?_, ?_⟩
      · simp [firstFactor, rightLine, twistDegree, (kernel_bidegrees m).2.2,
          Prod.add_def]
        have hj : (p : ℤ) = (j : ℤ) + r + 1 := by omega
        rw [hj]
        ring_nf
        simp
      · simp [secondFactor, leftLine, twistDegree, (kernel_bidegrees m).1,
          (kernel_bidegrees m).2.2, Prod.add_def, hn]
        have hj : (p : ℤ) = (j : ℤ) + r + 1 := by omega
        rw [hj]
        ring_nf
        simp
      · rw [show twistDegree p + j • kernelProduct m + kernelProduct m =
            twistDegree p + (j + 1) • kernelProduct m by rw [succ_nsmul, add_assoc]]
        exact ih (j + 1) hnext

theorem alternating_eq_printed (m : ℤ) (p : ℕ) :
    alternatingFactors m p (twistDegree p) = printedFactors m p := by
  simpa [printedFactors] using shiftedFactors m p p 0 (by simp)

theorem alternating_length (m : ℤ) (p : ℕ) (twist : Bidegree) :
    (alternatingFactors m p twist).length = 2 * p + 1 := by
  induction p generalizing twist with
  | zero => simp [alternatingFactors]
  | succ r ih =>
      simp only [alternatingFactors, List.length_cons, ih]
      omega

/-- Summing the degrees gives the symmetric-power total plus the common twist. -/
theorem alternating_sum (m : ℤ) (p : ℕ) (twist : Bidegree) :
    (alternatingFactors m p twist).sum =
      (2 * p + 1 : ℕ) • twist +
      (21 * m * p * (2 * p + 1), 21 * m * p * (2 * p + 1)) := by
  induction p generalizing twist with
  | zero => simp [alternatingFactors]
  | succ r ih =>
      rcases twist with ⟨x, y⟩
      have h : (((2 * (r + 1) - 1 : ℕ) : ℤ)) = 2 * (r : ℤ) + 1 := by omega
      simp [alternatingFactors, ih, (kernel_bidegrees m).1,
        (kernel_bidegrees m).2.2, leftLine, rightLine, Prod.add_def, h]
      ring_nf
      simp

theorem printed_sum (m : ℤ) (p : ℕ) :
    (printedFactors m p).sum =
      (21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1),
       21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)) := by
  rw [← alternating_eq_printed, alternating_sum]
  simp [twistDegree, Prod.add_def]
  ring_nf

def nonnegative (x : Bidegree) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

/-- The range is sharp for the displayed line degrees. -/
theorem exact_bidegree_range (m : ℤ) (p : ℕ) (hm : 1 ≤ m) (hp : 0 < p) :
    (∀ d ∈ printedFactors m p, nonnegative d) ↔ 3 * m ≤ 2 * (p : ℤ) - 1 := by
  constructor
  · intro h
    have mem : secondFactor m p 0 ∈ printedFactors m p := by
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨0, by simpa using hp, by simp⟩
    have bound := (h _ mem).2
    simp [secondFactor] at bound
    omega
  · intro h d hd
    have hm0 : 0 ≤ m := by omega
    have hn : 0 ≤ 2 * (p : ℤ) - 1 := by omega
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
      have hjp : j < p := by simpa using hj
      have hj0 : (0 : ℤ) ≤ j := by omega
      have hjn : 0 ≤ 2 * (p : ℤ) - 2 * j := by omega
      have hbase : 0 ≤ 18 * m * (j : ℤ) := by positivity
      have hextra : 0 ≤ 24 * m * (2 * (p : ℤ) - 2 * j) := by positivity
      rcases List.mem_cons.mp hd with rfl | hd
      · unfold nonnegative firstFactor
        exact ⟨by linarith, by linarith⟩
      · obtain rfl : d = secondFactor m p j := by simpa using hd
        unfold nonnegative secondFactor
        exact ⟨by linarith, by linarith⟩
    · obtain rfl : d = terminalFactor m p := by simpa using hd
      unfold nonnegative terminalFactor
      have ht : 0 ≤ 9 * m * (2 * (p : ℤ)) := by positivity
      exact ⟨by linarith, by linarith⟩

end Family050

set_option autoImplicit false

namespace Family050

open Matrix

variable {F : Type*} [Field F] [CharZero F]

def eigenSix (i v : F) : F := (1 + i * v) / 2

def printedA (i v : F) : Matrix (Fin 2) (Fin 2) F :=
  let a := eigenSix i v
  !![a, 0; 0, a⁻¹]

def printedS (i u v : F) : F := 1 / 2 - i * (1 + 2 * u) / (2 * v)

def printedB (i u v : F) : Matrix (Fin 2) (Fin 2) F :=
  let s := printedS i u v
  !![s, 1; u / 3, 1 - s]

omit [CharZero F] in
private theorem square_by_trace (X : Matrix (Fin 2) (Fin 2) F) :
    X ^ 2 = X.trace • X - X.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

private theorem neg_identity_ne_identity : -(1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
  norm_num at h00

private theorem matrix_order_six (X : Matrix (Fin 2) (Fin 2) F)
    (h3 : X ^ 3 = -1) (h2 : X ^ 2 ≠ 1) : orderOf X = 6 := by
  have h6 : X ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h3]
    simp
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h6 ?_
  intro p hp hd
  have h : p ∣ 2 * 3 := hd
  rcases hp.dvd_mul.mp h with ht | ht
  · obtain rfl := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp ht
    simpa only [show (6 : ℕ) / 2 = 3 by decide, h3] using (neg_identity_ne_identity (F := F))
  · obtain rfl := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp ht
    simpa only [show (6 : ℕ) / 3 = 2 by decide] using h2

private theorem matrix_order_eight (X : Matrix (Fin 2) (Fin 2) F) (h4 : X ^ 4 = -1) :
    orderOf X = 8 := by
  have h8 : X ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4]
    simp
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h8 ?_
  intro p hp hd
  have h : p ∣ 2 ^ 3 := hd
  obtain rfl := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)
  simpa only [show (8 : ℕ) / 2 = 4 by decide, h4] using (neg_identity_ne_identity (F := F))

omit [CharZero F] in
private theorem cube_of_trace_det_one (X : Matrix (Fin 2) (Fin 2) F)
    (ht : X.trace = 1) (hd : X.det = 1) : X ^ 3 = -1 := by
  have h2 : X ^ 2 = X - 1 := by simpa [ht, hd] using square_by_trace X
  rw [pow_succ, h2, sub_mul, one_mul, ← pow_two, h2]
  abel

omit [CharZero F] in
private theorem fourth_of_trace_det (X : Matrix (Fin 2) (Fin 2) F) (u : F)
    (hu : u ^ 2 = 2) (ht : X.trace = -u) (hd : X.det = 1) : X ^ 4 = -1 := by
  have h2 : X ^ 2 = (-u) • X - 1 := by
    simpa [ht, hd] using square_by_trace X
  have hsquare : (X ^ 2) * (X ^ 2) =
      (u ^ 2) • (X ^ 2) + (2 : F) • (u • X) + 1 := by
    conv_lhs => rw [h2]
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two]
    simp only [mul_one, one_mul, ← pow_two, neg_smul, two_smul, neg_pow_two, one_pow]
    abel
  calc
    X ^ 4 = X ^ 2 * X ^ 2 := by rw [← pow_add]
    _ = (u ^ 2) • X ^ 2 + (2 : F) • (u • X) + 1 := hsquare
    _ = -1 := by rw [hu, h2, neg_smul, smul_sub, smul_neg]; simp only [two_smul]; abel

/-- The least common exponent for the three explicit relative linear lifts. -/
theorem printed_matrix_data (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let A := printedA i v
    let B := printedB i u v
    let C := A⁻¹ * B
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    ∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b := by
  let a := eigenSix i v
  let s := printedS i u v
  let A := printedA i v
  let B := printedB i u v
  let C := A⁻¹ * B
  have ha : a ^ 2 - a + 1 = 0 := by
    dsimp [a, eigenSix]
    linear_combination (v ^ 2 / 4) * hi - hv / 4
  have hainv : a⁻¹ = 1 - a := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination -ha
  have hv0 : v ≠ 0 := by
    intro hz
    norm_num [hz] at hv
  have hs : s = (1 / 2 - i * (1 + 2 * u) * v / 6) := by
    dsimp [s, printedS]
    field_simp [hv0]
    linear_combination 2 * i * (1 + 2 * u) * hv
  have hdetA : A.det = 1 := by
    simp [A, printedA, Matrix.det_fin_two_of, show eigenSix i v = a by rfl, hainv]
    linear_combination -ha
  have htraceA : A.trace = 1 := by
    simp [A, printedA, Matrix.trace_fin_two_of, show eigenSix i v = a by rfl, hainv]
  have hdetB : B.det = 1 := by
    change (!![s, 1; u / 3, 1 - s] : Matrix (Fin 2) (Fin 2) F).det = 1
    rw [Matrix.det_fin_two_of, hs]
    linear_combination
      -(v ^ 2 * (1 + 2 * u) ^ 2 / 36) * hi +
      ((1 + 2 * u) ^ 2 / 36) * hv + hu / 3
  have htraceB : B.trace = 1 := by
    change (!![s, 1; u / 3, 1 - s] : Matrix (Fin 2) (Fin 2) F).trace = 1
    rw [Matrix.trace_fin_two_of]
    ring
  have hC : C = (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) * B := by
    have hInv : A⁻¹ = (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.inv_def, hdetA]
      simp [A, printedA, Matrix.adjugate_fin_two_of, show eigenSix i v = a by rfl, hainv]
    simp only [C, hInv]
  have hdetC : C.det = 1 := by
    rw [hC, Matrix.det_mul, hdetB, mul_one, Matrix.det_fin_two_of]
    linear_combination -ha
  have htraceC : C.trace = -u := by
    rw [hC, Matrix.trace_fin_two]
    change ((!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) *
        !![s, 1; u / 3, 1 - s]) 0 0 +
      ((!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) *
        !![s, 1; u / 3, 1 - s]) 1 1 = -u
    simp [Matrix.mul_apply, Fin.sum_univ_two, hs, a, eigenSix]
    linear_combination (v ^ 2 * (1 + 2 * u) / 6) * hi - (1 + 2 * u) / 6 * hv
  have htraceAB : (A * B).trace = 1 + u := by
    have hSum : A + (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [A, printedA, show eigenSix i v = a by rfl, hainv]
    have h : A * B + C = B := by rw [hC, ← add_mul, hSum, one_mul]
    have ht := congrArg Matrix.trace h
    rw [Matrix.trace_add, htraceC, htraceB] at ht
    linear_combination ht
  have hA2 : A ^ 2 ≠ 1 := by
    intro h
    have he := square_by_trace A
    rw [h, htraceA, hdetA, one_smul, one_smul] at he
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) he
    simp [A, printedA, show eigenSix i v = a by rfl] at h00
    have ha2 : a = 2 := by linear_combination -h00
    rw [ha2] at ha
    norm_num at ha
  have hB2 : B ^ 2 ≠ 1 := by
    intro h
    have he := square_by_trace B
    rw [h, htraceB, hdetB, one_smul, one_smul] at he
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) he
    simp [B, printedB] at h01
  have oA := matrix_order_six A (cube_of_trace_det_one A htraceA hdetA) hA2
  have oB := matrix_order_six B (cube_of_trace_det_one B htraceB hdetB) hB2
  have oC := matrix_order_eight C (fourth_of_trace_det C u hu htraceC hdetC)
  refine ⟨hdetA, hdetB, hdetC, htraceA, htraceB, htraceC, htraceAB, oA, oB, oC, ?_⟩
  intro b
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    ← orderOf_dvd_iff_pow_eq_one, oA, oB, oC]
  constructor
  · rintro ⟨h6, _, h8⟩
    exact Nat.lcm_dvd h6 h8
  · intro h24
    exact ⟨dvd_trans (by decide : 6 ∣ 24) h24, dvd_trans (by decide : 6 ∣ 24) h24,
      dvd_trans (by decide : 8 ∣ 24) h24⟩

/-- The radical used in the exact calculation is the paper's stated exponential. -/
theorem radical_matches_printed_exponential :
    eigenSix Complex.I (Real.sqrt 3 : ℂ) = Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  simp [eigenSix]
  ring

end Family050

set_option autoImplicit false

namespace Family050

/-- Exact printed matrices and the full alternating bidegree calculation. -/
theorem exact_gluing_and_bidegrees {F : Type*} [Field F] [CharZero F]
    (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let A := printedA i v
    let B := printedB i u v
    let C := A⁻¹ * B
    (eigenSix Complex.I (Real.sqrt 3 : ℂ) = Complex.exp (Complex.I * (Real.pi / 3 : ℝ))) ∧
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    (∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b) ∧
    (∀ (m : ℤ) (p : ℕ),
      let factors := alternatingFactors m p (twistDegree p)
      let total : ℤ := 21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)
      factors = printedFactors m p ∧ factors.length = 2 * p + 1 ∧
      factors.sum = (total, total) ∧
      (1 ≤ m → 0 < p →
        ((∀ d ∈ factors, nonnegative d) ↔ 3 * m ≤ 2 * (p : ℤ) - 1))) := by
  obtain ⟨dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, h⟩ := printed_matrix_data i u v hi hu hv
  refine ⟨radical_matches_printed_exponential, dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, h, ?_⟩
  intro m p
  have he := alternating_eq_printed m p
  refine ⟨he, alternating_length m p _, ?_, ?_⟩
  · rw [he]
    exact printed_sum m p
  · intro hm hp
    rw [he]
    exact exact_bidegree_range m p hm hp

end Family050

private theorem family050_iterate_eq (m : ℤ) (p : ℕ) (t : ℤ × ℤ) :
    Nat.rec (motive := fun _ => (ℤ × ℤ) → List (ℤ × ℤ))
      (fun twist => [twist])
      (fun r rest twist =>
        (twist + (2 * (r + 1) : ℕ) • (0, 24 * m)) ::
        (twist + ((24 * m, 0) - (3 * m, 3 * m)) +
          (2 * (r + 1) - 1 : ℕ) • (24 * m, 0)) ::
        rest (twist + (((24 * m, 0) - (3 * m, 3 * m)) + ((0, 24 * m) - (3 * m, 3 * m)))))
      p t = Family050.alternatingFactors m p t := by
  induction p generalizing t with
  | zero => rfl
  | succ r ih =>
      simp [Family050.alternatingFactors, Family050.kernelProduct, Family050.leftKernel,
        Family050.rightKernel, Family050.leftLine, Family050.rightLine, Family050.divisor]
      simpa [Family050.kernelProduct, Family050.leftKernel, Family050.rightKernel,
        Family050.leftLine, Family050.rightLine, Family050.divisor] using
        ih (t + Family050.kernelProduct m)

theorem solution {F : Type} [Field F] [CharZero F]
    (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let a := (1 + i * v) / 2
    let s := 1 / 2 - i * (1 + 2 * u) / (2 * v)
    let A : Matrix (Fin 2) (Fin 2) F := !![a, 0; 0, a⁻¹]
    let B : Matrix (Fin 2) (Fin 2) F := !![s, 1; u / 3, 1 - s]
    let C := A⁻¹ * B
    ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 =
      Complex.exp (Complex.I * (Real.pi / 3 : ℝ))) ∧
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    (∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b) ∧
    (∀ (m : ℤ) (p : ℕ),
      let n : ℤ := 2 * (p : ℤ)
      let L₁ : ℤ × ℤ := (24 * m, 0)
      let L₂ : ℤ × ℤ := (0, 24 * m)
      let D : ℤ × ℤ := (3 * m, 3 * m)
      let K₁ := L₁ - D
      let K₂ := L₂ - D
      let iterate : ℕ → (ℤ × ℤ) → List (ℤ × ℤ) :=
        Nat.rec (fun twist => [twist]) (fun r rest twist =>
          (twist + (2 * (r + 1) : ℕ) • L₂) ::
          (twist + K₁ + (2 * (r + 1) - 1 : ℕ) • L₁) ::
          rest (twist + (K₁ + K₂)))
      let factors := iterate p (n - 1, n - 1)
      let raw := ((List.range' 0 p).flatMap fun (j : ℕ) => [
        (18 * m * j + n - 1, 18 * m * j + 24 * m * (n - 2 * j) + n - 1),
        (18 * m * j + 24 * m * (n - 2 * j) - 3 * m + n - 1,
         18 * m * j - 3 * m + n - 1)]) ++
        [(9 * m * n + n - 1, 9 * m * n + n - 1)]
      let total : ℤ := 21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)
      factors = raw ∧ factors.length = 2 * p + 1 ∧ factors.sum = (total, total) ∧
      (1 ≤ m → 0 < p →
        ((∀ d ∈ factors, 0 ≤ d.1 ∧ 0 ≤ d.2) ↔ 3 * m ≤ n - 1))) := by
  obtain ⟨e, dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, exponents, degrees⟩ :=
    Family050.exact_gluing_and_bidegrees i u v hi hu hv
  refine ⟨e, dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, exponents, ?_⟩
  intro m p
  dsimp only
  rw [family050_iterate_eq]
  exact degrees m p
