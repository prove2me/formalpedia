-- Prove2me | solution 1 for SSLWithoutPairs.byol_gradient
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:06:09.499122+00:00
-- url     : https://prove2.me/submissions/e9d8beb8-4f6f-48c0-9d4d-2ec15e545af6

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {n₁ n₂ : ℕ} (μ : Measure (Fin n₁ → ℝ)) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n₁ → ℝ) (Fin n₁ → ℝ)) [IsMarkovKernel κ]
    (h2 : ∀ i, Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 i ^ 2) (μ ⊗ₘ κ))
    (Wp : Matrix (Fin n₂) (Fin n₂) ℝ) (W Wa : Matrix (Fin n₂) (Fin n₁) ℝ) :
    (∀ i j, HasDerivAt (fun s : ℝ => byolLoss μ κ (Wp + s • Matrix.single i j 1) W Wa)
      (-(byolFlowWp 1 0 (augMeanCorr μ κ) (augCov μ κ) Wp W Wa) i j) 0) ∧
    (∀ i j, HasDerivAt (fun s : ℝ => byolLoss μ κ Wp (W + s • Matrix.single i j 1) Wa)
      (-(byolFlowW 0 (augMeanCorr μ κ) (augCov μ κ) Wp W Wa) i j) 0) := by
  classical
  let ν := μ ⊗ₘ (κ ×ₖ κ)
  have pull (f : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (hf : Measurable f) (hk : (κ ×ₖ κ).map f = κ) (i : Fin n₁) :
      Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => f q.2 i ^ 2) ν := by
    have eqm : ν.map (Prod.map id f) = μ ⊗ₘ κ := by
      rw [← Measure.compProd_map hf, hk]
    have h := h2 i
    rw [← eqm] at h
    exact h.comp_aemeasurable (by fun_prop)
  have left := pull Prod.fst measurable_fst (by rw [← Kernel.fst_eq, Kernel.fst_prod])
  have right := pull Prod.snd measurable_snd (by rw [← Kernel.snd_eq, Kernel.snd_prod])
  have expand (u v : Fin n₂ → ℝ) (s : ℝ) : sqNorm (u + s • v) =
      sqNorm u + 2*s*(u ⬝ᵥ v) + s^2*sqNorm v := by
    simp only [sqNorm, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have line (u v : ((Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ)) → Fin n₂ → ℝ)
      (hu : Integrable (fun q => sqNorm (u q)) ν)
      (hv : Integrable (fun q => sqNorm (v q)) ν)
      (huv : Integrable (fun q => u q ⬝ᵥ v q) ν) :
      HasDerivAt (fun s : ℝ => (1/2 : ℝ) * ∫ q, sqNorm (u q + s • v q) ∂ν)
        (∫ q, u q ⬝ᵥ v q ∂ν) 0 := by
    simp_rw [expand]
    have integralEq (s : ℝ) : (∫ q, sqNorm (u q) + 2*s*(u q ⬝ᵥ v q) + s^2*sqNorm (v q) ∂ν) =
        (∫ q, sqNorm (u q) ∂ν) + 2*s*(∫ q, u q ⬝ᵥ v q ∂ν) + s^2*(∫ q, sqNorm (v q) ∂ν) := by
      have hsum : Integrable (fun q => sqNorm (u q) + 2*s*(u q ⬝ᵥ v q)) ν := hu.add (huv.const_mul (2*s))
      rw [integral_add hsum (hv.const_mul (s^2)), integral_add hu (huv.const_mul (2*s)),
        integral_const_mul, integral_const_mul]
    simp_rw [integralEq]
    apply ((((hasDerivAt_const 0 (∫ q, sqNorm (u q) ∂ν)).add
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (∫ q, u q ⬝ᵥ v q ∂ν))).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (∫ q, sqNorm (v q) ∂ν))).const_mul (1/2 : ℝ) ).congr_deriv
    norm_num <;> ring
  have mixed (i j : Fin n₁) : (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2.1 i * q.2.2 j ∂ν) = augMeanCorr μ κ i j := by
    have hi : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (left i)
    have hj : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.2 j) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (right j)
    have hh : Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i * q.2.2 j) ν :=
      memLp_one_iff_integrable.mp (hj.mul hi)
    rw [Measure.integral_compProd hh]
    simp only [augMeanCorr, augMean, Kernel.prod_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => integral_prod_mul (fun y : Fin n₁ → ℝ => y i) (fun y : Fin n₁ → ℝ => y j)
  have conditional (i j : Fin n₁) : ∀ᵐ x ∂μ,
      (∫ y, y i * y j ∂κ x) = augMean κ x i * augMean κ x j +
        ∫ y, (y i - augMean κ x i)*(y j-augMean κ x j) ∂κ x := by
    filter_upwards [(Measure.integrable_compProd_iff (h2 i).aestronglyMeasurable).mp (h2 i) |>.1,
      (Measure.integrable_compProd_iff (h2 j).aestronglyMeasurable).mp (h2 j) |>.1] with x hi hj
    have li : MemLp (fun y : Fin n₁ → ℝ => y i) 2 (κ x) := (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 hi
    have lj : MemLp (fun y : Fin n₁ → ℝ => y j) 2 (κ x) := (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2 hj
    have ai := li.integrable (by norm_num)
    have aj := lj.integrable (by norm_num)
    have aij : Integrable (fun y : Fin n₁ → ℝ => y i*y j) (κ x) := memLp_one_iff_integrable.mp (lj.mul li)
    let u := augMean κ x i
    let v := augMean κ x j
    have eq (y : Fin n₁ → ℝ) : (y i-u)*(y j-v) = (y i*y j-y i*v) - u*y j + u*v := by ring
    change _ = u*v + ∫ y, (y i-u)*(y j-v) ∂κ x
    simp_rw [eq]
    have ab : Integrable (fun y : Fin n₁ → ℝ => y i*y j-y i*v) (κ x) := aij.sub (ai.mul_const v)
    have abc : Integrable (fun y : Fin n₁ → ℝ => y i*y j-y i*v-u*y j) (κ x) := ab.sub (aj.const_mul u)
    rw [integral_add abc (integrable_const _), integral_sub ab (aj.const_mul u),
      integral_sub aij (ai.mul_const v), integral_const_mul, integral_mul_const]
    simp [u,v,augMean]
    <;> ring
  have innerInt {Y : Type} [MeasurableSpace Y] (k : Kernel (Fin n₁ → ℝ) Y) [IsMarkovKernel k]
      (g : Y → ℝ) (hg : Measurable g) (hi : Integrable (fun q : (Fin n₁ → ℝ) × Y => g q.2) (μ ⊗ₘ k)) :
      Integrable (fun x => ∫ y, g y ∂k x) μ := by
    apply Integrable.mono ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
        (hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    filter_upwards with x
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  have raw (i j : Fin n₁) : (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2 i*q.2 j ∂(μ ⊗ₘ κ)) =
      (augMeanCorr μ κ + augCov μ κ) i j := by
    have li (k : Fin n₁) : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 k) 2 (μ ⊗ₘ κ) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (h2 k)
    have hh : Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 i*q.2 j) (μ ⊗ₘ κ) :=
      memLp_one_iff_integrable.mp ((li j).mul (li i))
    have hi : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (left i)
    have hj : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.2 j) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (right j)
    have hu := innerInt (κ ×ₖ κ) (fun y => y.1 i*y.2 j) (by fun_prop) (memLp_one_iff_integrable.mp (hj.mul hi))
    have eqm (x : Fin n₁ → ℝ) : (∫ y, y.1 i*y.2 j ∂(κ ×ₖ κ) x) = augMean κ x i*augMean κ x j := by
      rw [Kernel.prod_apply]
      exact integral_prod_mul (fun y : Fin n₁ → ℝ => y i) (fun y : Fin n₁ → ℝ => y j)
    simp_rw [eqm] at hu
    have hh' := innerInt κ (fun y => y i*y j) (by fun_prop) hh
    have eq := conditional i j
    have hv : Integrable (fun x => ∫ y, (y i-augMean κ x i)*(y j-augMean κ x j) ∂κ x) μ := (hh'.sub hu).congr (eq.mono (fun x hx => by
      dsimp only [Pi.sub_apply]; linarith only [hx]))
    rw [Measure.integral_compProd hh, integral_congr_ae eq, integral_add hu hv]
    rfl
  have sameView (i j : Fin n₁) :
      (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2.1 i*q.2.1 j ∂ν) =
      (augMeanCorr μ κ + augCov μ κ) i j := by
    let π := Prod.map (id : (Fin n₁ → ℝ) → _) (Prod.fst : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) → _)
    have he : ν.map π = μ ⊗ₘ κ := by
      dsimp [ν,π]
      rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
    rw [← raw, ← he]
    symm
    exact integral_map (φ := π) (by dsimp [π]; fun_prop) (by fun_prop)
  let Q := (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ)
  let y := fun q : Q => q.2.1
  let z := fun q : Q => q.2.2
  let u := fun q : Q => Wp *ᵥ (W *ᵥ y q) - Wa *ᵥ z q
  let S := augMeanCorr μ κ + augCov μ κ
  let X := augMeanCorr μ κ
  let G := (Wp*W)*S - Wa*X
  have ly (j : Fin n₁) : MemLp (fun q => y q j) 2 ν :=
    (memLp_two_iff_integrable_sq (by dsimp [y,Q]; fun_prop)).2 (left j)
  have lz (j : Fin n₁) : MemLp (fun q => z q j) 2 ν :=
    (memLp_two_iff_integrable_sq (by dsimp [z,Q]; fun_prop)).2 (right j)
  have linear {n : ℕ} (v : Q → Fin n → ℝ) (hv : ∀ j, MemLp (fun q => v q j) 2 ν) (a : Fin n → ℝ) :
      MemLp (fun q => a ⬝ᵥ v q) 2 ν := memLp_finsetSum _ fun j _ => (hv j).const_mul _
  have lu (i : Fin n₂) : MemLp (fun q => u q i) 2 ν := (linear _ (fun j => linear _ ly (W j)) (Wp i)).sub
    (linear _ lz (Wa i))
  have pairInt {g h : Q → ℝ} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
      Integrable (fun q => g q*h q) ν := memLp_one_iff_integrable.mp (hh.mul hg)
  have sumPair {n : ℕ} (a : Fin n → ℝ) (v : Q → Fin n → ℝ) (h : Q → ℝ)
      (hv : ∀ j, MemLp (fun q => v q j) 2 ν) (hh : MemLp h 2 ν) :
      (∫ q, (a ⬝ᵥ v q) * h q ∂ν) = ∑ k, a k * ∫ q, v q k * h q ∂ν := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun j _ => (pairInt (hv j) hh).const_mul (a j))]
    simp_rw [integral_const_mul]
    rfl
  have cov (i : Fin n₂) (j : Fin n₁) : (∫ q, u q i * y q j ∂ν) = G i j := by
    have e (q : Q) : u q i * y q j =
        (((Wp*W) i ⬝ᵥ y q) * y q j) - ((Wa i ⬝ᵥ z q) * y q j) := by
      simp [u, Matrix.mulVec_mulVec, sub_mul, Matrix.mulVec]
    simp_rw [e]
    rw [integral_sub (pairInt (linear y ly ((Wp*W) i)) (ly j)) (pairInt (linear z lz (Wa i)) (ly j)),
      sumPair _ _ _ ly (ly j), sumPair _ _ _ lz (ly j)]
    have asym (k : Fin n₁) : (∫ q, z q k*y q j ∂ν) = X k j := by
      simp_rw [mul_comm (z _ k)]
      rw [mixed]
      simp [X,augMeanCorr,mul_comm]
    simp_rw [asym]
    change (∑ k, (Wp*W) i k * ∫ q, q.2.1 k*q.2.1 j ∂ν) - _ = _
    simp_rw [sameView]
    rfl
  have derivLine (v : Q → Fin n₂ → ℝ) (lv : ∀ i, MemLp (fun q => v q i) 2 ν) :
      HasDerivAt (fun s : ℝ => (1/2 : ℝ)* ∫ q, sqNorm (u q+s • v q) ∂ν)
        (∑ i, ∫ q, u q i*v q i ∂ν) 0 := by
    have normInt (a : Q → Fin n₂ → ℝ) (la : ∀ i, MemLp (fun q => a q i) 2 ν) :
        Integrable (fun q => sqNorm (a q)) ν :=
      integrable_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq (la i).aestronglyMeasurable).mp (la i))
    have h := line u v (normInt u lu) (normInt v lv)
      (integrable_finsetSum _ (fun i _ => pairInt (lu i) (lv i)))
    exact h.congr_deriv (integral_finsetSum _ (fun i _ => pairInt (lu i) (lv i)))
  have flowEq : -(Wp*W*S) + Wa*X = -G := by dsimp [G]; abel
  constructor
  · intro i j
    let v := fun q : Q => Matrix.single i j (1:ℝ) *ᵥ (W *ᵥ y q)
    have lv (k : Fin n₂) : MemLp (fun q => v q k) 2 ν :=
      linear _ (fun a => linear _ ly (W a)) ((Matrix.single i j 1) k)
    have eq : (fun s : ℝ => byolLoss μ κ (Wp+s • Matrix.single i j 1) W Wa) =
        (fun s : ℝ => (1/2 : ℝ)* ∫ q, sqNorm (u q+s • v q) ∂ν) := by
      funext s
      simp only [byolLoss,u,v,y,z,ν,Matrix.add_mulVec,Matrix.smul_mulVec]
      congr 1
      apply integral_congr_ae
      filter_upwards with q
      congr 1
      abel
    rw [eq]
    apply (derivLine v lv).congr_deriv
    have diag : (∑ k, ∫ q, u q k*v q k ∂ν) = ∫ q, u q i*((W j) ⬝ᵥ y q) ∂ν := by
      rw [Finset.sum_eq_single i]
      · simp [v, Matrix.single_mulVec, Matrix.mulVec]
      · intro k _ hki; simp only [v, Matrix.single_mulVec, Function.update_of_ne hki, Pi.zero_apply, mul_zero, integral_zero]
      · simp
    rw [diag]
    simp_rw [mul_comm (u _ i), sumPair _ _ _ ly (lu i)]
    have e (k : Fin n₁) : (∫ q, y q k*u q i ∂ν) = G i k := by simpa only [mul_comm] using cov i k
    simp_rw [e]
    change _ = -((1:ℝ) • ((-(Wp*W*S)+Wa*X)*Wᵀ) - (0:ℝ) • Wp) i j
    simp [flowEq,Matrix.mul_apply,mul_comm]
  · intro i j
    let v := fun q : Q => Wp *ᵥ (Matrix.single i j (1:ℝ) *ᵥ y q)
    have lv (k : Fin n₂) : MemLp (fun q => v q k) 2 ν :=
      linear _ (fun a => linear _ ly ((Matrix.single i j 1) a)) (Wp k)
    have eq : (fun s : ℝ => byolLoss μ κ Wp (W+s • Matrix.single i j 1) Wa) =
        (fun s : ℝ => (1/2 : ℝ)* ∫ q, sqNorm (u q+s • v q) ∂ν) := by
      funext s
      simp only [byolLoss,u,v,y,z,ν,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul]
      congr 1
      apply integral_congr_ae
      filter_upwards with q
      congr 1
      abel
    rw [eq]
    apply (derivLine v lv).congr_deriv
    have ev (q : Q) (k : Fin n₂) : v q k = Wp k i * y q j := by
      dsimp [v]
      rw [Matrix.single_mulVec, one_mul]
      change (Wp *ᵥ Pi.single i (y q j)) k = _
      rw [Matrix.mulVec_single]
      rfl
    have coeff (k : Fin n₂) : (∫ q, u q k*v q k ∂ν) = Wp k i*G k j := by
      simp_rw [ev, mul_left_comm (u _ k), integral_const_mul, cov]
    simp_rw [coeff]
    change _ = -(Wpᵀ * (-(Wp*W*S)+Wa*X) - (0:ℝ) • W) i j
    simp [flowEq, Matrix.mul_apply]

end SSLWithoutPairs
