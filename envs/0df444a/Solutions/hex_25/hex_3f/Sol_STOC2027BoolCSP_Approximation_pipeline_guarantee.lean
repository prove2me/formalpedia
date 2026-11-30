-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.pipeline_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:35:21.739214+00:00
-- url     : https://prove2.me/submissions/09459ed7-a14c-42ac-a366-4498f0e46823

import Theorems.hex_a5.hex_c7.Thm_STOC2027BoolCSP_Approximation_lemma_6_1
import Theorems.hex_cf.hex_08.Thm_STOC2027BoolCSP_Approximation_sec2_expansion_value
import Theorems.hex_24.hex_23.Thm_STOC2027BoolCSP_Approximation_eq_4_conj_opt_lower
import Theorems.hex_33.hex_9d.Thm_STOC2027BoolCSP_Approximation_eq_6_val_le_sdp
import Theorems.hex_7a.hex_c7.Thm_STOC2027BoolCSP_Approximation_eq_28_rounding_law
import Theorems.hex_b5.hex_4d.Thm_STOC2027BoolCSP_Approximation_eq_38_sign_stability
import Theorems.hex_52.hex_a3.Thm_STOC2027BoolCSP_Approximation_tape_block_average

open MeasureTheory ProbabilityTheory Matrix STOC2027BoolCSP.Approximation


namespace PipeAux

theorem decode_ofFn (n : ℕ) (f : Fin n → Bool) : decodeAssignment n (List.ofFn f) = f := by
  funext i; simp [decodeAssignment, List.getD_eq_getElem?_getD]

theorem measurable_signB : Measurable ConjInstance.signB := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : ConjInstance.signB ⁻¹' {false} = Set.Iio 0 := by
      ext s; simp [ConjInstance.signB]
    rw [this]; exact measurableSet_Iio
  · have : ConjInstance.signB ⁻¹' {true} = Set.Ici 0 := by
      ext s; simp [ConjInstance.signB]
    rw [this]; exact measurableSet_Ici

theorem measurable_scoreAssignR (n : ℕ) {α : Type} [MeasurableSpace α] (S : α → Fin (n + 1) → ℝ)
    (hS : Measurable S) : Measurable fun a => scoreAssignR n (S a) := by
  rw [measurable_pi_iff]
  intro i
  have h1 : Measurable fun a => (ConjInstance.signB (S a i.succ), ConjInstance.signB (S a 0)) :=
    (measurable_signB.comp ((measurable_pi_apply _).comp hS)).prodMk
      (measurable_signB.comp ((measurable_pi_apply _).comp hS))
  exact (measurable_of_countable (fun p : Bool × Bool => p.1 == p.2)).comp h1

theorem val_nonneg {k : ℕ} (C : ConjInstance k) (hw : ∀ c, 0 ≤ C.w c) (x : Fin C.n → Bool) :
    0 ≤ C.val x := by
  unfold ConjInstance.val
  refine Finset.sum_nonneg fun c _ => mul_nonneg (by exact_mod_cast hw c) ?_
  split_ifs <;> norm_num

theorem val_le_total {k : ℕ} (C : ConjInstance k) (hw : ∀ c, 0 ≤ C.w c) (x : Fin C.n → Bool) :
    C.val x ≤ ((C.totalWeight : ℚ) : ℝ) := by
  unfold ConjInstance.val ConjInstance.totalWeight
  push_cast
  refine Finset.sum_le_sum fun c _ => ?_
  have := (show (0:ℝ) ≤ C.w c by exact_mod_cast hw c)
  split_ifs <;> simp [this]

theorem val_normalize {k : ℕ} (C : ConjInstance k) (hW : C.totalWeight ≠ 0) (x : Fin C.n → Bool) :
    (C.normalize).val x = C.val x / ((C.totalWeight : ℚ) : ℝ) := by
  unfold ConjInstance.val ConjInstance.normalize
  simp only [Rat.cast_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have : ({ C with w := fun c => C.w c / C.totalWeight } : ConjInstance k).sat x c = C.sat x c := rfl
  rw [this]; ring

theorem normalize_normalized {k : ℕ} (C : ConjInstance k) (hw : ∀ c, 0 ≤ C.w c)
    (hW : C.totalWeight ≠ 0) : (C.normalize).Normalized := by
  have hpos : 0 < C.totalWeight :=
    lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hw c) (Ne.symm hW)
  refine ⟨fun c => div_nonneg (hw c) hpos.le, ?_⟩
  show ∑ c, C.w c / C.totalWeight = 1
  rw [← Finset.sum_div]; exact div_self hW

/-- Values of a normalized instance lie in `[0, 1]`, so changing the assignment changes the value
by at most one. -/
theorem val_sub_le {k : ℕ} (C : ConjInstance k) (hC : C.Normalized) (x y : Fin C.n → Bool) :
    C.val y - (if x = y then 0 else 1) ≤ C.val x := by
  split_ifs with h
  · subst h; simp
  · have h1 := val_le_total C hC.1 y
    have h2 := val_nonneg C hC.1 x
    have : ((C.totalWeight : ℚ) : ℝ) = 1 := by
      unfold ConjInstance.totalWeight; rw [hC.2]; simp
    linarith

end PipeAux


namespace PipeAux

theorem nat_bits_bound (k N p : ℕ) (_hN : 1 ≤ N) :
    1280 * sampleBits k N p * N ^ 3 * 2 ^ (2 * (p + k + 1)) ≤ 2 ^ sampleBits k N p := by
  set s := Nat.size N
  have hNs : N ≤ 2 ^ s := (Nat.lt_size_self N).le
  have hN3 : N ^ 3 ≤ 2 ^ (3 * s) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hNs 3
  set T := s + p + k + 8 with hT
  have hb : sampleBits k N p = 8 * T := rfl
  have hT2 : T < 2 ^ T := Nat.lt_two_pow_self
  have hsplit : 2 ^ (8 * T) = 2 ^ (3 * s + 2 * (p + k + 1)) * 2 ^ (5 * s + 6 * p + 6 * k + 62) := by
    rw [← pow_add]; congr 1; omega
  have hbig : 10240 * T ≤ 2 ^ (5 * s + 6 * p + 6 * k + 62) := by
    have h1 : 10240 * T ≤ 2 ^ 14 * 2 ^ T := by nlinarith
    have h2 : 2 ^ 14 * 2 ^ T ≤ 2 ^ (5 * s + 6 * p + 6 * k + 62) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h1.trans h2
  rw [hb, hsplit]
  calc 1280 * (8 * T) * N ^ 3 * 2 ^ (2 * (p + k + 1))
      = (10240 * T) * (N ^ 3 * 2 ^ (2 * (p + k + 1))) := by ring
    _ ≤ 2 ^ (5 * s + 6 * p + 6 * k + 62) * (2 ^ (3 * s) * 2 ^ (2 * (p + k + 1))) := by
        gcongr
    _ = 2 ^ (3 * s + 2 * (p + k + 1)) * 2 ^ (5 * s + 6 * p + 6 * k + 62) := by
        rw [pow_add]; ring

theorem kappa_le_gen (b N q : ℕ) (hb1 : 1 ≤ b) (hN : 1 ≤ N)
    (hnat : 1280 * b * N ^ 3 * 2 ^ (2 * q) ≤ 2 ^ b) (ν : ℝ) (hν : 1 / 2 ^ q ≤ ν) :
    20 * Real.sqrt b * (2 : ℝ) ^ (-((b : ℕ) : ℤ)) ≤ ν ^ 2 / (64 * (N : ℝ) ^ 3) := by
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hsq : Real.sqrt b ≤ b := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hreal : (1280 : ℝ) * b * (N : ℝ) ^ 3 * 2 ^ (2 * q) ≤ 2 ^ b := by
    exact_mod_cast hnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hν2 : 1 / (2 : ℝ) ^ (2 * q) ≤ ν ^ 2 := by
    have : 1 / (2 : ℝ) ^ (2 * q) = (1 / 2 ^ q) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm]
    rw [this]; exact pow_le_pow_left₀ (by positivity) hν 2
  have hz : (2 : ℝ) ^ (-((b : ℕ) : ℤ)) = 1 / 2 ^ b := by
    rw [_root_.zpow_neg, zpow_natCast, one_div]
  rw [hz, le_div_iff₀ (by positivity)]
  have hpow : (0 : ℝ) < 2 ^ b := by positivity
  have hpow2 : (0 : ℝ) < 2 ^ (2 * q) := by positivity
  have hN3 : (0 : ℝ) ≤ 64 * (N : ℝ) ^ 3 := by positivity
  have h1 : 20 * Real.sqrt b * (1 / 2 ^ b) * (64 * (N : ℝ) ^ 3) ≤
      1280 * b * (N : ℝ) ^ 3 / 2 ^ b := by
    have e : 1280 * (b : ℝ) * (N : ℝ) ^ 3 / 2 ^ b = 20 * b * (1 / 2 ^ b) * (64 * (N : ℝ) ^ 3) := by
      ring
    rw [e]
    have : 0 ≤ 20 * (1 / (2 : ℝ) ^ b) := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq this) hN3
    linarith
  have h2 : 1280 * (b : ℝ) * (N : ℝ) ^ 3 / 2 ^ b ≤ 1 / (2 : ℝ) ^ (2 * q) := by
    rw [div_le_div_iff₀ hpow hpow2]; linarith
  linarith

theorem kappa_le (k N p : ℕ) (hN : 1 ≤ N) (ν : ℝ) (hν : 1 / 2 ^ (p + k + 1) ≤ ν) :
    20 * Real.sqrt (sampleBits k N p) * (2 : ℝ) ^ (-((sampleBits k N p : ℕ) : ℤ)) ≤
      ν ^ 2 / (64 * (N : ℝ) ^ 3) :=
  kappa_le_gen _ N (p + k + 1) (by show 1 ≤ 8 * _; omega) hN (nat_bits_bound k N p hN) ν hν

theorem nu_lower (k : ℕ) (ε : ℚ) (hε : 0 < ε) :
    (1 : ℝ) / 2 ^ (precBits ε + k + 1) ≤ ((nuOf k ε : ℚ) : ℝ) := by
  have hc : (1 / ε : ℚ) ≤ (2 : ℚ) ^ (Int.clog 2 (1 / ε)) := Int.self_le_zpow_clog (by norm_num) _
  have hp : (2 : ℚ) ^ (Int.clog 2 (1 / ε)) ≤ (2 : ℚ) ^ precBits ε := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (Int.self_le_toNat _)
  have hε' : (1 : ℚ) / 2 ^ precBits ε ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have := hc.trans hp
    rw [div_le_iff₀ hε] at this; linarith
  have hm : (1 : ℚ) / 2 ^ precBits ε ≤ min ε 1 := by
    refine le_min hε' ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have : (1 : ℚ) / 2 ^ (precBits ε + k + 1) ≤ nuOf k ε := by
    unfold nuOf
    rw [show precBits ε + k + 1 = precBits ε + (k + 1) by ring, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right hm (by positivity)
  have h := (Rat.cast_le (K := ℝ)).2 this
  push_cast at h
  exact h

theorem nu_pos (k : ℕ) (ε : ℚ) (hε : 0 < ε) : 0 < nuOf k ε := by
  unfold nuOf; exact div_pos (lt_min hε one_pos) (by positivity)

theorem nu_le (k : ℕ) (ε : ℚ) : nuOf k ε ≤ 1 / 2 := by
  unfold nuOf
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℚ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have := min_le_right ε 1
  nlinarith

end PipeAux


namespace PipeAux

theorem length_flatMap_ge {α : Type} (f : α → List Bool) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => by simp
  | x :: l => by
      have := length_flatMap_ge f hf l
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := hf x; omega

theorem request_length_ge (I : Instance) (ε : ℚ) :
    I.n + I.cons.length ≤ (requestCode I ε).length := by
  have h1 : I.cons.length ≤ (I.cons.flatMap constraintCode).length :=
    length_flatMap_ge _ (fun c => by simp [constraintCode, natCode, unaryCode]; omega) _
  simp only [requestCode, instanceCode, listCode, unaryCode, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem tape_length (k : ℕ) (I : Instance) (ε : ℚ) :
    ((expandInst k I).n + 1) * sampleBits k ((expandInst k I).n + 1) (precBits ε) ≤
      (randPoly k).eval (1 + (requestCode I ε).length + precBits ε) := by
  set L := (requestCode I ε).length
  set p := precBits ε
  set x := 1 + L + p with hx
  set c := 1 + k * 2 ^ k with hc
  set N := (expandInst k I).n + 1 with hN
  have hL := request_length_ge I ε
  have hNdef : N = I.n + I.cons.length * 2 ^ k * k + 1 := rfl
  have hNc : N ≤ c * x := by
    have : I.n + I.cons.length * 2 ^ k * k + 1 ≤ (1 + k * 2 ^ k) * (1 + I.n + I.cons.length) := by
      nlinarith [Nat.zero_le (k * 2 ^ k), Nat.zero_le I.n, Nat.zero_le I.cons.length]
    calc N ≤ (1 + k * 2 ^ k) * (1 + I.n + I.cons.length) := by rw [hNdef]; exact this
      _ ≤ c * x := by rw [hc, hx]; exact Nat.mul_le_mul_left _ (by omega)
  have hsize : Nat.size N ≤ N := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have hx1 : 1 ≤ x := by omega
  have hb : sampleBits k N p ≤ 8 * (c + k + 9) * x := by
    show 8 * (Nat.size N + p + k + 8) ≤ _
    have : Nat.size N + p + k + 8 ≤ (c + k + 9) * x := by
      have h1 : Nat.size N ≤ c * x := hsize.trans hNc
      have h2 : p ≤ x := by omega
      have h3 : k + 8 ≤ (k + 8) * x := by nlinarith
      nlinarith
    calc 8 * (Nat.size N + p + k + 8) ≤ 8 * ((c + k + 9) * x) := by omega
      _ = 8 * (c + k + 9) * x := by ring
  have heval : (randPoly k).eval x = 8 * c * (c + k + 9) * x ^ 2 := by
    simp [randPoly, hc]
  rw [heval]
  calc N * sampleBits k N p ≤ (c * x) * (8 * (c + k + 9) * x) := Nat.mul_le_mul hNc hb
    _ = 8 * c * (c + k + 9) * x ^ 2 := by ring

end PipeAux
open scoped MatrixOrder


namespace PipeAux

theorem psdSqrt_mul_self {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : H.PosSemidef) :
    psdSqrt H * psdSqrt H = H := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℝ) ≤ H := by rwa [Matrix.nonneg_iff_posSemidef]
  exact CFC.sqrt_mul_sqrt_self H h0

theorem psdSqrt_transpose {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (psdSqrt H)ᵀ = psdSqrt H := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℝ) ≤ psdSqrt H := CFC.sqrt_nonneg H
  rw [Matrix.nonneg_iff_posSemidef] at h0
  have := h0.isHermitian
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact this

theorem roundDelta_mem (k : ℕ) (hk : 3 ≤ k) :
    0 < ConjInstance.roundDelta k ∧ ConjInstance.roundDelta k ≤ 1 := by
  unfold ConjInstance.roundDelta
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨div_pos Real.pi_pos (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith [Real.pi_le_four]

theorem scoreCov_psd (k : ℕ) (hk : 3 ≤ k) {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (hB : B.PosSemidef) : (scoreCov k B).PosSemidef := by
  obtain ⟨h0, h1⟩ := roundDelta_mem k hk
  unfold scoreCov
  exact (hB.smul h0.le).add (Matrix.PosSemidef.one.smul (by linarith))

theorem psdSqrt_row_sq {N : ℕ} (k : ℕ) (hk : 3 ≤ k) (B : Matrix (Fin N) (Fin N) ℝ)
    (hB : B.PosSemidef) (hd : ∀ i, B i i = 1) (i : Fin N) :
    ∑ j, psdSqrt (scoreCov k B) i j ^ 2 = 1 := by
  have hH := scoreCov_psd k hk B hB
  have h1 := congrFun (congrFun (psdSqrt_mul_self _ hH) i) i
  have ht := psdSqrt_transpose (scoreCov k B)
  rw [Matrix.mul_apply] at h1
  have : ∀ j, psdSqrt (scoreCov k B) i j ^ 2 =
      psdSqrt (scoreCov k B) i j * psdSqrt (scoreCov k B) j i := by
    intro j
    have := congrFun (congrFun ht i) j
    rw [Matrix.transpose_apply] at this
    rw [sq, this]
  simp_rw [this, h1]
  simp [scoreCov, hd]

end PipeAux

namespace PipeAux

/-- A real positive semidefinite matrix is a Gram matrix of vectors (the columns of its square
root). -/
theorem psd_gram {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : G.PosSemidef) :
    ∃ v : ι → ι → ℝ, ∀ a b, v a ⬝ᵥ v b = G a b := by
  have h0 : (0 : Matrix ι ι ℝ) ≤ G := by rwa [Matrix.nonneg_iff_posSemidef]
  set S := CFC.sqrt G
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G h0
  have hS0 : (0 : Matrix ι ι ℝ) ≤ S := CFC.sqrt_nonneg G
  rw [Matrix.nonneg_iff_posSemidef] at hS0
  have hT : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS0.isHermitian
  refine ⟨fun a i => S i a, fun a b => ?_⟩
  rw [← hSS, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun hT a) i
  rw [Matrix.transpose_apply] at this
  show S i a * S i b = S a i * S i b
  rw [this]

end PipeAux

open scoped MatrixOrder

theorem solution (k : ℕ) (hk : 5 ≤ k)
    (solve : (C : ConjInstance k) → ℚ → Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ)
    (factor : (N : ℕ) → Matrix (Fin N) (Fin N) ℚ → ℚ → Matrix (Fin N) (Fin N) ℚ)
    (samp : (b : ℕ) → (Fin b → Bool) → ℚ)
    (hsolve : ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
      C.Feasible (ratToReal (solve C τ)) ∧
        C.sdpValue - τ ≤ C.objective (ratToReal (solve C τ)))
    (hfactor : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ), (ratToReal B).PosSemidef →
      (∀ i, B i i = 1) → ∀ μ : ℚ, 0 < μ → μ ≤ 1 →
        opNorm (ratToReal (factor N B μ) - psdSqrt (scoreCov k (ratToReal B))) ≤ μ)
    (hsamp : ∀ b : ℕ, 2 ≤ b →
      ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
        π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = seedLaw b (samp b) ∧
        Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) π ∧
        ∫ p, |p.1 - p.2| ∂π ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
        ∀ N : ℕ,
          (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).1) =
              Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
          (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).2) =
              Measure.pi (fun _ : Fin N => seedLaw b (samp b)) ∧
          ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => π) ≤
              20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)))
    (I : Instance) (ε : ℚ) (hI : I.IsMaxkCSP k) (hε : 0 < ε) :
    (∀ tape : List Bool, (pipelineOut k solve factor samp I ε tape).length = I.n) ∧
    (alpha k - ε) * I.opt ≤
      (∑ s : Fin ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) → Bool,
          I.val (decodeAssignment I.n (pipelineOut k solve factor samp I ε (List.ofFn s)))) /
        2 ^ ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) := by
  classical
  obtain ⟨hw0, hval0⟩ := sec2_expansion_value k I hI
  have hle := le_expandInst_n k I
  let ext : (Fin I.n → Bool) → Fin (expandInst k I).n → Bool :=
    fun x i => if h : i.val < I.n then x ⟨i.val, h⟩ else false
  have hext : ∀ x, (fun i => ext x (Fin.castLE hle i)) = x := by
    intro x; funext i; simp [ext, Fin.castLE]
  have hval_ext : ∀ x, I.val x = (expandInst k I).val (ext x) := by
    intro x; rw [hval0, hext]
  have hval_nonneg : ∀ x, 0 ≤ I.val x := fun x => by
    rw [hval_ext]; exact PipeAux.val_nonneg _ hw0 _
  obtain ⟨xopt, -, hxopt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty I.val
  have hopt : I.opt = I.val xopt := hxopt
  have hopt_ge : ∀ x, I.val x ≤ I.opt := fun x => Finset.le_sup' I.val (Finset.mem_univ x)
  have hopt_nonneg : 0 ≤ I.opt := by rw [hopt]; exact hval_nonneg _
  refine ⟨fun tape => by
    by_cases h0 : (expandInst k I).totalWeight = 0 <;> simp [pipelineOut, h0], ?_⟩
  set R := (randPoly k).eval (1 + (requestCode I ε).length + precBits ε) with hR
  have hRpos : (0 : ℝ) < 2 ^ R := by positivity
  by_cases hW : (expandInst k I).totalWeight = 0
  · have h1 : I.opt ≤ 0 := by
      rw [hopt, hval_ext]
      have := PipeAux.val_le_total _ hw0 (ext xopt)
      rw [hW] at this; simpa using this
    rw [le_antisymm h1 hopt_nonneg, mul_zero]
    exact div_nonneg (Finset.sum_nonneg fun s _ => hval_nonneg _) hRpos.le
  -- the main case: positive total weight
  have hWpos : 0 < (expandInst k I).totalWeight :=
    lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hw0 c) (Ne.symm hW)
  have hWr : (0 : ℝ) < (((expandInst k I).totalWeight : ℚ) : ℝ) := by exact_mod_cast hWpos
  set W : ℝ := (((expandInst k I).totalWeight : ℚ) : ℝ) with hWdef
  set C := (expandInst k I).normalize with hC
  have hCN : C.Normalized := PipeAux.normalize_normalized _ hw0 hW
  have hvalC : ∀ x, C.val x = (expandInst k I).val x / W := fun x =>
    PipeAux.val_normalize _ hW x
  -- the optimum of `C` and the bound `W ≤ 2^k OPT`
  have hCopt : I.opt / W ≤ C.sdpValue := by
    have h1 := eq_6_val_le_sdp k C (ext xopt)
    have h2 : C.val (ext xopt) = I.opt / W := by
      rw [hvalC (ext xopt), ← hval_ext, ← hopt]
    linarith
  have hW2k : W ≤ 2 ^ k * I.opt := by
    obtain ⟨x0, hx0⟩ := eq_4_conj_opt_lower k C hCN
    have h1 : C.val x0 = (expandInst k I).val x0 / W := hvalC x0
    have h3 : (expandInst k I).val x0 = I.val (fun i => x0 (Fin.castLE hle i)) := hval0 x0
    have h4 : (1 : ℝ) / 2 ^ k * W ≤ I.val (fun i => x0 (Fin.castLE hle i)) := by
      rw [← h3, ← le_div_iff₀ hWr, ← h1]; exact hx0
    have := hopt_ge (fun i => x0 (Fin.castLE hle i))
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h5 : W = 2 ^ k * ((1 : ℝ) / 2 ^ k * W) := by field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (h4.trans this) h2k.le
  -- the parameters
  set ν := nuOf k ε with hνdef
  have hν0 : 0 < ν := PipeAux.nu_pos k ε hε
  have hν1 : ν ≤ 1 := (PipeAux.nu_le k ε).trans (by norm_num)
  obtain ⟨hfeas, hsdp⟩ := hsolve C hCN ν hν0 hν1
  set G := solve C ν with hG
  set N := C.n + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hBpsd : (ratToReal (sharedBlock G)).PosSemidef := by
    have : ratToReal (sharedBlock G) = (ratToReal G).submatrix Sum.inl Sum.inl := rfl
    rw [this]; exact hfeas.2.submatrix _
  have hBdiag : ∀ i, sharedBlock G i i = 1 := by
    intro i
    have h' : ((G (Sum.inl i) (Sum.inl i) : ℚ) : ℝ) = 1 := hfeas.1.2.1 i
    exact_mod_cast h'
  set μ := muOf ν N with hμdef
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN1
  have hμ0 : 0 < μ := by rw [hμdef, muOf]; positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμdef, muOf, div_le_one (by positivity)]
    have hN3 : (1 : ℚ) ≤ (N : ℚ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN1)
    have : ν ^ 2 ≤ 1 := pow_le_one₀ hν0.le hν1
    nlinarith
  set At := factor N (sharedBlock G) μ with hAt
  set A := psdSqrt (scoreCov k (ratToReal (sharedBlock G))) with hA
  have hfac : opNorm (ratToReal At - A) ≤ μ := hfactor N (sharedBlock G) hBpsd hBdiag μ hμ0 hμ1
  have hArow : ∀ i, ∑ j, A i j ^ 2 = 1 := fun i =>
    PipeAux.psdSqrt_row_sq k (by omega) _ hBpsd
      (fun i => by have := hBdiag i; simp [ratToReal, this]) i
  set b := sampleBits k N (precBits ε) with hb
  have hb2 : 2 ≤ b := by rw [hb, sampleBits]; omega
  obtain ⟨π, hπprob, -, -, hπint, -, hπN⟩ := hsamp b hb2
  obtain ⟨hfst, hsnd, hκN⟩ := hπN N
  set κ : ℝ := 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) with hκdef
  -- the output on a tape
  let Zq : List Bool → Fin N → ℚ := fun tape j => samp b (tapeBlock tape b j)
  have hout : ∀ tape, pipelineOut k solve factor samp I ε tape =
      List.ofFn (fun i : Fin I.n => scoreAssign C.n (At *ᵥ Zq tape) (Fin.castLE hle i)) := by
    intro tape
    simp only [pipelineOut, if_neg hW]
    rfl
  set Atr := ratToReal At with hAtr
  let F : (Fin N → ℝ) → ℝ := fun z => C.val (scoreAssignR C.n (Atr *ᵥ z))
  have hmulVec : ∀ M : Matrix (Fin N) (Fin N) ℝ, Measurable fun z : Fin N → ℝ => M *ᵥ z :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional.measurable
  have hvalm : Measurable (fun x : Fin C.n → Bool => C.val x) := measurable_of_countable _
  have hFm : Measurable F :=
    hvalm.comp (PipeAux.measurable_scoreAssignR C.n _ (hmulVec Atr))
  have hcast : ∀ Z : Fin N → ℚ,
      scoreAssign C.n (At *ᵥ Z) = scoreAssignR C.n (Atr *ᵥ fun j => (Z j : ℝ)) := by
    intro Z; funext i
    have h : ∀ a, (((At *ᵥ Z) a : ℚ) : ℝ) = (Atr *ᵥ fun j => (Z j : ℝ)) a := by
      intro a; simp [Matrix.mulVec, dotProduct, hAtr, ratToReal]
    simp only [scoreAssign, scoreAssignR, signQ, ConjInstance.signB, ← h, Rat.cast_nonneg]
  have hper : ∀ tape : List Bool,
      I.val (decodeAssignment I.n (pipelineOut k solve factor samp I ε tape)) =
        W * F (fun j => ((Zq tape j : ℚ) : ℝ)) := by
    intro tape
    rw [hout, PipeAux.decode_ofFn]
    have h1 := hval0 (scoreAssign C.n (At *ᵥ Zq tape))
    have h2 := hvalC (scoreAssign C.n (At *ᵥ Zq tape))
    have h3 := hcast (Zq tape)
    show _ = W * C.val (scoreAssignR C.n (Atr *ᵥ fun j => ((Zq tape j : ℚ) : ℝ)))
    rw [← h3, h2, mul_div_cancel₀ _ hWr.ne']
    exact h1.symm
  have havg : (∑ s : Fin R → Bool,
      I.val (decodeAssignment I.n (pipelineOut k solve factor samp I ε (List.ofFn s)))) / 2 ^ R =
      W * ∫ z, F z ∂(Measure.pi fun _ : Fin N => seedLaw b (samp b)) := by
    simp_rw [hper]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    exact tape_block_average N b R (PipeAux.tape_length k I ε) (samp b) F hFm
  rw [havg]
  -- the coupling space
  set P : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ : Fin N => π with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  let Zf : (Fin N → ℝ × ℝ) → Fin N → ℝ := fun ω j => (ω j).1
  let Ztf : (Fin N → ℝ × ℝ) → Fin N → ℝ := fun ω j => (ω j).2
  have hZf : Measurable Zf := measurable_pi_iff.2 fun j => measurable_fst.comp (measurable_pi_apply j)
  have hZtf : Measurable Ztf :=
    measurable_pi_iff.2 fun j => measurable_snd.comp (measurable_pi_apply j)
  have hF2 : ∫ z, F z ∂(Measure.pi fun _ : Fin N => seedLaw b (samp b)) = ∫ ω, F (Ztf ω) ∂P := by
    rw [← hsnd, integral_map hZtf.aemeasurable hFm.aestronglyMeasurable]
  let F1 : (Fin N → ℝ) → ℝ := fun z => C.val (scoreAssignR C.n (A *ᵥ z))
  have hF1m : Measurable F1 :=
    hvalm.comp (PipeAux.measurable_scoreAssignR C.n _ (hmulVec A))
  have hF1 : ∫ ω, F1 (Zf ω) ∂P = ∫ z, F1 z ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
    rw [← hfst, integral_map hZf.aemeasurable hF1m.aestronglyMeasurable]
  have hbdd : ∀ x : Fin C.n → Bool, ‖C.val x‖ ≤ 1 := by
    intro x
    have h1 := PipeAux.val_nonneg C hCN.1 x
    have h2 := PipeAux.val_le_total C hCN.1 x
    have : ((C.totalWeight : ℚ) : ℝ) = 1 := by
      unfold ConjInstance.totalWeight; rw [hCN.2]; simp
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; linarith
  have hint1 : Integrable (fun ω => F1 (Zf ω)) P :=
    Integrable.of_bound (hF1m.comp hZf).aestronglyMeasurable 1 (ae_of_all _ fun ω => hbdd _)
  have hint2 : Integrable (fun ω => F (Ztf ω)) P :=
    Integrable.of_bound (hFm.comp hZtf).aestronglyMeasurable 1 (ae_of_all _ fun ω => hbdd _)
  -- the disagreement event
  set D := {ω : Fin N → ℝ × ℝ |
    ∃ i, ConjInstance.signB ((Atr *ᵥ Ztf ω) i) ≠ ConjInstance.signB ((A *ᵥ Zf ω) i)} with hD
  have hDm : MeasurableSet D := by
    let Φ : (Fin N → ℝ × ℝ) → Fin N → Bool × Bool := fun ω i =>
      (ConjInstance.signB ((Atr *ᵥ Ztf ω) i), ConjInstance.signB ((A *ᵥ Zf ω) i))
    have hΦ : Measurable Φ := by
      refine measurable_pi_iff.2 fun i => ?_
      exact (PipeAux.measurable_signB.comp ((measurable_pi_apply i).comp ((hmulVec Atr).comp hZtf))).prodMk
        (PipeAux.measurable_signB.comp ((measurable_pi_apply i).comp ((hmulVec A).comp hZf)))
    have : D = Φ ⁻¹' {g | ∃ i, (g i).1 ≠ (g i).2} := rfl
    rw [this]
    exact hΦ (Set.toFinite _).measurableSet
  have hpt : ∀ ω, F1 (Zf ω) - D.indicator (fun _ => (1 : ℝ)) ω ≤ F (Ztf ω) := by
    intro ω
    have h := PipeAux.val_sub_le C hCN (scoreAssignR C.n (Atr *ᵥ Ztf ω))
      (scoreAssignR C.n (A *ᵥ Zf ω))
    have hle1 : (if scoreAssignR C.n (Atr *ᵥ Ztf ω) = scoreAssignR C.n (A *ᵥ Zf ω) then (0 : ℝ)
        else 1) ≤ D.indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hω : ω ∈ D
      · rw [Set.indicator_of_mem hω]; split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem hω]
        have : scoreAssignR C.n (Atr *ᵥ Ztf ω) = scoreAssignR C.n (A *ᵥ Zf ω) := by
          simp only [hD, Set.mem_ofPred_eq, not_exists, not_not] at hω
          funext i; simp only [scoreAssignR, hω]
        rw [if_pos this]
    show C.val (scoreAssignR C.n (A *ᵥ Zf ω)) - _ ≤ C.val (scoreAssignR C.n (Atr *ᵥ Ztf ω))
    linarith
  have hcoup : ∫ ω, F1 (Zf ω) ∂P - P.real D ≤ ∫ ω, F (Ztf ω) ∂P := by
    have hI1 : ∫ ω, D.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real D := integral_indicator_one hDm
    have hsub := integral_sub hint1 ((integrable_const (1 : ℝ)).indicator hDm)
    have hmono := integral_mono (hint1.sub ((integrable_const (1 : ℝ)).indicator hDm)) hint2 hpt
    simp only [Pi.sub_apply] at hsub hmono
    linarith
  -- the sign-stability bound
  have hνr0 : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν0
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hκle : κ ≤ (ν : ℝ) ^ 2 / (64 * (N : ℝ) ^ 3) :=
    PipeAux.kappa_le k N (precBits ε) hN1 ν (PipeAux.nu_lower k ε hε)
  have hμr : ((μ : ℚ) : ℝ) = (ν : ℝ) ^ 2 / (32 * (N : ℝ) ^ 3) := by
    rw [hμdef, muOf]; push_cast; ring
  have hPD : P.real D ≤ (ν : ℝ) / 2 := by
    have h38 := eq_38_sign_stability P N Zf Ztf hZf hZtf hfst κ
      (fun j => (measurePreserving_eval (fun _ : Fin N => π) j).integrable_comp_of_integrable hπint)
      hκN A Atr hArow (μ : ℝ) hfac (by exact_mod_cast hμ1) ((ν : ℝ) / (4 * N)) (by positivity)
    have e : (N : ℝ) * ((ν : ℝ) / (4 * N) + N * ((μ : ℝ) + 2 * κ) / ((ν : ℝ) / (4 * N))) =
        (ν : ℝ) / 4 + 4 * (N : ℝ) ^ 3 * ((μ : ℝ) + 2 * κ) / ν := by
      field_simp
    have h2 : 4 * (N : ℝ) ^ 3 * ((μ : ℝ) + 2 * κ) ≤ (ν : ℝ) ^ 2 / 4 := by
      rw [hμr]
      have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      have h3 : 8 * (N : ℝ) ^ 3 * κ ≤ (ν : ℝ) ^ 2 / 8 := by
        have := mul_le_mul_of_nonneg_left hκle (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 3)
        calc 8 * (N : ℝ) ^ 3 * κ ≤ 8 * (N : ℝ) ^ 3 * ((ν : ℝ) ^ 2 / (64 * (N : ℝ) ^ 3)) := this
          _ = (ν : ℝ) ^ 2 / 8 := by field_simp; ring
      have h4 : 4 * (N : ℝ) ^ 3 * ((ν : ℝ) ^ 2 / (32 * (N : ℝ) ^ 3)) = (ν : ℝ) ^ 2 / 8 := by
        field_simp; ring
      nlinarith
    have h5 : 4 * (N : ℝ) ^ 3 * ((μ : ℝ) + 2 * κ) / ν ≤ (ν : ℝ) / 4 := by
      rw [div_le_iff₀ hνr0]; nlinarith
    rw [e] at h38; linarith
  -- the exact rounding: Lemma 6.1 through the law identification (28)
  set Gr := ratToReal G with hGr
  obtain ⟨v, hdot⟩ := PipeAux.psd_gram Gr hfeas.2
  have hgram : (Matrix.of fun a b => v a ⬝ᵥ v b) = Gr := by
    ext a b; simp [hdot]
  have hBv : psdSqrt (scoreCov k (sharedBlock (Matrix.of fun a b => v a ⬝ᵥ v b))) = A := by
    rw [hgram]; rfl
  have hsgn : ∀ s : Bool, sgnOf s * sgnOf s = 1 := by intro s; cases s <;> simp [sgnOf]
  have hv : C.VecFeasible v := by
    obtain ⟨-, hdiag, hez, hdz⟩ := hfeas.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdot]; exact hdiag 0
    · intro i; rw [hdot]; exact hdiag i.succ
    · intro c; rw [hdot, hdot]; exact (hez c).symm
    · intro c j; rw [hdot, hdot, hdz c j, ← mul_assoc, hsgn, one_mul]
  have hE1 : alpha k * C.objective Gr ≤
      ∫ z, F1 z ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
    have hF1sum : ∀ z, F1 z = ∑ c, (C.w c : ℝ) *
        {z : Fin N → ℝ | C.sat (scoreAssignR C.n (A *ᵥ z)) c = true}.indicator (fun _ => (1 : ℝ)) z := by
      intro z
      show C.val _ = _
      unfold ConjInstance.val
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : C.sat (scoreAssignR C.n (A *ᵥ z)) c = true
      · rw [if_pos h, Set.indicator_of_mem (show z ∈ _ from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show z ∉ _ from h)]
    have hsetm : ∀ c, MeasurableSet {z : Fin N → ℝ | C.sat (scoreAssignR C.n (A *ᵥ z)) c = true} :=
      fun c => (PipeAux.measurable_scoreAssignR C.n _ (hmulVec A))
        (Set.toFinite {x : Fin C.n → Bool | C.sat x c = true}).measurableSet
    simp_rw [hF1sum]
    rw [integral_finsetSum _ (fun c _ => ((integrable_const (1 : ℝ)).indicator (hsetm c)).const_mul _)]
    have hI : ∀ c, ∫ z, (C.w c : ℝ) * {z : Fin N → ℝ | C.sat (scoreAssignR C.n (A *ᵥ z)) c = true}.indicator
        (fun _ => (1 : ℝ)) z ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
        (C.w c : ℝ) * (Measure.pi fun _ : Fin N => gaussianReal 0 1).real
          {z : Fin N → ℝ | C.sat (scoreAssignR C.n (A *ᵥ z)) c = true} := by
      intro c; rw [integral_const_mul]; congr 1; exact integral_indicator_one (hsetm c)
    simp_rw [hI]
    unfold ConjInstance.objective
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h28 := eq_28_rounding_law k (by omega) C v c
    rw [hBv] at h28
    have h61 := lemma_6_1 k hk C (Idx C.n C.M) v hv c
    rw [hdot] at h61
    have hset : {z : Fin N → ℝ | C.sat (scoreAssignR C.n (A *ᵥ z)) c = true} =
        {z | ∀ j, scoreAssignR C.n (A *ᵥ z) ((C.clause c).vars j) = (C.clause c).sign j} := by
      ext z; simp [ConjInstance.sat]; rfl
    rw [hset, ← h28]
    have hwc : (0 : ℝ) ≤ C.w c := by exact_mod_cast hCN.1 c
    calc alpha k * ((C.w c : ℝ) * Gr (zIdx c) (zIdx c))
        = (C.w c : ℝ) * (alpha k * Gr (zIdx c) (zIdx c)) := by ring
      _ ≤ (C.w c : ℝ) * C.clauseProb v c := mul_le_mul_of_nonneg_left h61 hwc
  -- the final estimate
  have hα0 : 0 ≤ alpha k := by unfold alpha; positivity
  have hα1 : alpha k ≤ 1 := by
    unfold alpha
    rw [div_le_one (by positivity)]
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  set E := ∫ z, F z ∂(Measure.pi fun _ : Fin N => seedLaw b (samp b)) with hEdef
  have hfG : I.opt / W - ν ≤ C.objective Gr := by linarith
  have hE : alpha k * (I.opt / W - ν) - ν / 2 ≤ E := by
    have := mul_le_mul_of_nonneg_left hfG hα0
    linarith
  have hν2k : (2 : ℝ) ^ k * ν ≤ ε / 2 := by
    have : (ν : ℝ) = ((min ε 1 : ℚ) : ℝ) / 2 ^ (k + 1) := by
      rw [hνdef, nuOf]; push_cast; ring
    rw [this, pow_succ]
    have hm : ((min ε 1 : ℚ) : ℝ) ≤ ε := by exact_mod_cast min_le_left ε 1
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    field_simp
    linarith
  have hWE : alpha k * I.opt - W * ν * (alpha k + 1 / 2) ≤ W * E := by
    have := mul_le_mul_of_nonneg_left hE hWr.le
    have e : W * (alpha k * (I.opt / W - ν) - ν / 2) = alpha k * I.opt - W * ν * (alpha k + 1 / 2) := by
      field_simp; ring
    linarith
  have hloss : W * ν * (alpha k + 1 / 2) ≤ ε * I.opt := by
    have hWν : 0 ≤ W * ν := mul_nonneg hWr.le hνr0.le
    have h1a : W * ν * (alpha k + 1 / 2) ≤ W * ν * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hWν
    have h1b : W * ν * (3 / 2) ≤ (2 ^ k * I.opt) * ν * (3 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW2k hνr0.le) (by norm_num)
    have h2 : (2 ^ k * I.opt) * ν * (3 / 2) = I.opt * (2 ^ k * ν) * (3 / 2) := by ring
    have h3 : I.opt * (2 ^ k * ν) ≤ I.opt * (ε / 2) := mul_le_mul_of_nonneg_left hν2k hopt_nonneg
    have hε0 : (0 : ℝ) ≤ I.opt * ε := mul_nonneg hopt_nonneg (by exact_mod_cast hε.le)
    linarith
  have e2 : (alpha k - ε) * I.opt = alpha k * I.opt - ε * I.opt := by ring
  rw [e2]
  linarith
