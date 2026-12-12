-- Prove2me | solution 1 for VSPSqrt.corollary_6_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:12:44.911337+00:00
-- url     : https://prove2.me/submissions/16451cbb-293f-4c0e-a507-4105df08873f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
import Theorems.hex_3f.hex_4a.Thm_VSPSqrt_theorem_6_4
import Theorems.hex_08.hex_1a.Thm_VSPSqrt_lemma_6_5

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal RealInnerProductSpace

namespace VSPSqrt.Cor66Aux
open VSPSqrt

/-! ### Gaussian laws -/
instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma charFun_gaussVec (n : ℕ) (t : Vec n) :
    charFun (gaussVec n) t = Complex.exp (-‖t‖ ^ 2 / 2) := charFun_stdGaussian t

/-- `r^{-1/2} ∑_t X_t`. -/
noncomputable def avg (k N : ℕ) (X : Fin k → Vec N) : Vec N := (Real.sqrt k)⁻¹ • ∑ t, X t

lemma measurable_avg (k N : ℕ) : Measurable (avg k N) := by unfold avg; fun_prop

lemma map_avg {k : ℕ} (N : ℕ) (hk : 1 ≤ k) :
    (Measure.pi fun _ : Fin k => gaussVec N).map (avg k N) = gaussVec N := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin k => gaussVec N).map (avg k N)) :=
    Measure.isProbabilityMeasure_map (measurable_avg k N).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply, integral_map (measurable_avg k N).aemeasurable (by fun_prop)]
  have h : ∀ X : Fin k → Vec N, cexp (⟪avg k N X, u⟫ * I) =
      ∏ t, cexp (⟪X t, (Real.sqrt k)⁻¹ • u⟫ * I) := by
    intro X
    rw [← Complex.exp_sum]; congr 1
    simp only [avg, inner_smul_left, inner_smul_right, sum_inner, Finset.mul_sum, ofReal_sum,
      Finset.sum_mul, conj_trivial, ofReal_mul]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun _ x => cexp (⟪x, (Real.sqrt k)⁻¹ • u⟫ * I))]
  simp_rw [← charFun_apply, charFun_gaussVec]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hs : ((Real.sqrt k)⁻¹ * ‖u‖) ^ 2 = ‖u‖ ^ 2 / k := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp
  rw [← ofReal_pow, hs]
  have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  push_cast
  field_simp

/-- Concatenation `(y, z) ↦ (y, z) ∈ ℝ^{N+N}`. -/
noncomputable def concat (N : ℕ) (p : Vec N × Vec N) : Vec (N + N) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))

lemma concat_left (N : ℕ) (p : Vec N × Vec N) (j : Fin N) :
    concat N p (Fin.castAdd N j) = p.1 j := Fin.append_left _ _ _

lemma concat_right (N : ℕ) (p : Vec N × Vec N) (j : Fin N) :
    concat N p (Fin.natAdd N j) = p.2 j := Fin.append_right _ _ _

lemma measurable_concat (N : ℕ) : Measurable (concat N) := by
  have h1 : Measurable fun p : Vec N × Vec N => Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold concat
  fun_prop

lemma map_concat (N : ℕ) :
    ((gaussVec N).prod (gaussVec N)).map (concat N) = gaussVec (N + N) := by
  have : IsProbabilityMeasure (((gaussVec N).prod (gaussVec N)).map (concat N)) :=
    Measure.isProbabilityMeasure_map (measurable_concat N).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  set u1 : Vec N := WithLp.toLp 2 (fun j => u (Fin.castAdd N j))
  set u2 : Vec N := WithLp.toLp 2 (fun j => u (Fin.natAdd N j))
  rw [charFun_apply, integral_map (measurable_concat N).aemeasurable (by fun_prop)]
  have h : ∀ p : Vec N × Vec N, cexp (⟪concat N p, u⟫ * I) =
      cexp (⟪p.1, u1⟫ * I) * cexp (⟪p.2, u2⟫ * I) := by
    intro p
    rw [← Complex.exp_add]; congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_add, concat_left, concat_right, u1, u2]
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : Vec N => cexp (⟪x, u1⟫ * I)) (fun x : Vec N => cexp (⟪x, u2⟫ * I))]
  simp_rw [← charFun_apply, charFun_gaussVec]
  rw [← Complex.exp_add]
  congr 1
  have keyR : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have key : (‖u1‖ : ℂ) ^ 2 + (‖u2‖ : ℂ) ^ 2 = (‖u‖ : ℂ) ^ 2 := by exact_mod_cast keyR
  linear_combination (-1 / 2 : ℂ) * key


/-! ### Algebra of the real coordinates -/

/-- Factorization of a sum over all index functions along the blocks of a partition. -/
lemma sum_prod_parts {k : ℕ} {β R : Type*} [Fintype β] [CommSemiring R]
    (J : Finpartition (Finset.univ : Finset (Fin k)))
    (F : (g : Finset (Fin k)) → ((a : g) → β) → R) :
    ∑ x : Fin k → β, ∏ g ∈ J.parts, F g (fun a => x a) =
      ∏ g ∈ J.parts, ∑ j : (a : g) → β, F g j := by
  classical
  rw [← Finset.prod_coe_sort J.parts]
  simp_rw [← Finset.prod_coe_sort J.parts (fun g => F g _)]
  rw [Fintype.prod_sum (fun (g : J.parts) (j : (a : g.1) → β) => F g j)]
  let e : (Fin k → β) ≃ ((g : J.parts) → (a : g.1) → β) :=
    { toFun := fun x g a => x a
      invFun := fun φ a => φ ⟨J.part a, J.part_mem.2 (Finset.mem_univ a)⟩
        ⟨a, J.mem_part_self.2 (Finset.mem_univ a)⟩
      left_inv := fun x => rfl
      right_inv := by
        intro φ
        funext g a
        have key : ∀ (g1 g2 : J.parts) (_ : g1 = g2) (b : Fin k) (h1 : b ∈ g1.1) (h2 : b ∈ g2.1),
            φ g1 ⟨b, h1⟩ = φ g2 ⟨b, h2⟩ := by
          rintro g1 _ rfl b h1 h2; rfl
        exact key _ _ (Subtype.ext (J.part_eq_of_mem g.2 a.2)) _ _ _ }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

/-- Product over all slots = product over blocks. -/
lemma prod_parts {k : ℕ} {R : Type*} [CommMonoid R]
    (J : Finpartition (Finset.univ : Finset (Fin k))) (f : Fin k → R) :
    ∏ i, f i = ∏ g ∈ J.parts, ∏ a : g, f a := by
  classical
  conv_lhs => rw [← J.biUnion_parts]
  rw [Finset.prod_biUnion J.disjoint]
  refine Finset.prod_congr rfl fun g _ => ?_
  exact (Finset.prod_coe_sort g f).symm

/-- Schur test. -/
lemma schur {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℂ) (x : β → ℂ) (C1 C2 : ℝ)
    (h1 : ∀ a, ∑ b, ‖m a b‖ ≤ C1) (h2 : ∀ b, ∑ a, ‖m a b‖ ≤ C2) (hC1 : 0 ≤ C1) :
    ∑ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ C1 * C2 * ∑ b, ‖x b‖ ^ 2 := by
  have step : ∀ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 := by
    intro a
    have e1 : ‖∑ b, m a b * x b‖ ≤ ∑ b, ‖m a b‖ * ‖x b‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have e2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset β)
      (r := fun b => ‖m a b‖ * ‖x b‖) (f := fun b => ‖m a b‖) (g := fun b => ‖m a b‖ * ‖x b‖ ^ 2)
      (fun b _ => norm_nonneg _) (fun b _ => by positivity) (fun b _ => by ring_nf; rfl)
    calc ‖∑ b, m a b * x b‖ ^ 2 ≤ (∑ b, ‖m a b‖ * ‖x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ ≤ (∑ b, ‖m a b‖) * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 := e2
      _ ≤ C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h1 a) (Finset.sum_nonneg fun b _ => by positivity)
  calc ∑ a, ‖∑ b, m a b * x b‖ ^ 2 ≤ ∑ a, C1 * ∑ b, ‖m a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => step a
    _ = C1 * ∑ b, (∑ a, ‖m a b‖) * ‖x b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ C1 * ∑ b, C2 * ‖x b‖ ^ 2 := by
        gcongr with b
        exact h2 b
    _ = C1 * C2 * ∑ b, ‖x b‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- The matrix of `ι : ℝ^{N+N} → ℂ^N`, `ι(v)_j = v_j + i v_{N+j}`. -/
noncomputable def M (N : ℕ) (j : Fin N) (j' : Fin (N + N)) : ℂ :=
  Fin.append (fun a => if a = j then (1 : ℂ) else 0) (fun a => if a = j then I else 0) j'

lemma M_left (N : ℕ) (j a : Fin N) : M N j (Fin.castAdd N a) = if a = j then 1 else 0 :=
  Fin.append_left _ _ _

lemma M_right (N : ℕ) (j a : Fin N) : M N j (Fin.natAdd N a) = if a = j then I else 0 :=
  Fin.append_right _ _ _

lemma sum_M_mul (N : ℕ) (j : Fin N) (v : Fin (N + N) → ℂ) :
    ∑ j', M N j j' * v j' = v (Fin.castAdd N j) + I * v (Fin.natAdd N j) := by
  rw [Fin.sum_univ_add]
  simp only [M_left, M_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma sum_norm_M_right (N : ℕ) (j : Fin N) : ∑ j', ‖M N j j'‖ = 2 := by
  rw [Fin.sum_univ_add]
  simp only [M_left, M_right, apply_ite, norm_one, norm_zero, norm_I]
  simp; norm_num

lemma sum_norm_M_left (N : ℕ) (j' : Fin (N + N)) : ∑ j, ‖M N j j'‖ = 1 := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j'
  · simp only [M_left, apply_ite, norm_one, norm_zero]; simp
  · simp only [M_right, apply_ite, norm_I, norm_zero]; simp


variable {k N : ℕ}

/-- The real-coordinate tensor `T ∘ ι^{⊗k}` (complex valued). -/
noncomputable def Tp (T : Tensor ℂ k (fun _ => N)) : Tensor ℂ k (fun _ => N + N) :=
  fun idx' => ∑ idx : Fin k → Fin N, (∏ i, M N (idx i) (idx' i)) * T idx

lemma eval_identity (T : Tensor ℂ k (fun _ => N)) (V : Fin k → Vec (N + N)) :
    ∑ idx : Fin k → Fin N, T idx *
        ∏ i, ((V i (Fin.castAdd N (idx i)) : ℂ) + I * (V i (Fin.natAdd N (idx i)) : ℂ)) =
      ∑ idx' : Fin k → Fin (N + N), Tp T idx' * ∏ i, (V i (idx' i) : ℂ) := by
  calc _ = ∑ idx : Fin k → Fin N, T idx *
        ∏ i, ∑ j', M N (idx i) j' * (V i j' : ℂ) := by
          simp_rw [sum_M_mul]
    _ = ∑ idx : Fin k → Fin N, T idx *
        ∑ idx' : Fin k → Fin (N + N), ∏ i, (M N (idx i) (idx' i) * (V i (idx' i) : ℂ)) := by
          simp_rw [Fintype.prod_sum]
    _ = ∑ idx' : Fin k → Fin (N + N), ∑ idx : Fin k → Fin N,
        (∏ i, M N (idx i) (idx' i)) * T idx * ∏ i, (V i (idx' i) : ℂ) := by
          simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [Tp, Finset.sum_mul]

lemma L_mul_ofReal (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (r : ℝ) : L (z * r) = L z * r := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

lemma evalT_L (L : ℂ →ₗ[ℝ] ℝ) (T : Tensor ℂ k (fun _ => N)) (V : Fin k → Vec (N + N)) :
    evalT (fun idx' => L (Tp T idx')) V =
      L (∑ idx' : Fin k → Fin (N + N), Tp T idx' * ∏ i, (V i (idx' i) : ℂ)) := by
  unfold evalT
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  rw [← ofReal_prod, L_mul_ofReal]

lemma sqrt_two_pow_sq (m : ℕ) : (Real.sqrt 2 ^ m) ^ 2 = 2 ^ m := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma sum_norm_prod_M_left {ι : Type*} [Fintype ι] [DecidableEq ι] (j' : ι → Fin (N + N)) :
    ∑ j : ι → Fin N, ‖∏ i, M N (j i) (j' i)‖ = 1 := by
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun i a => ‖M N a (j' i)‖)]
  simp [sum_norm_M_left]

lemma sum_norm_prod_M_right {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι → Fin N) :
    ∑ j' : ι → Fin (N + N), ‖∏ i, M N (j i) (j' i)‖ = 2 ^ Fintype.card ι := by
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun i a => ‖M N (j i) a‖)]
  simp [sum_norm_M_right]

lemma hsNorm_L_le (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) (T : Tensor ℂ k (fun _ => N)) :
    hsNorm (fun idx' => L (Tp T idx')) ≤ Real.sqrt 2 ^ k * hsNorm T := by
  unfold hsNorm
  have h1 : ∑ idx' : Fin k → Fin (N + N), ‖L (Tp T idx')‖ ^ 2 ≤
      ∑ idx' : Fin k → Fin (N + N), ‖Tp T idx'‖ ^ 2 :=
    Finset.sum_le_sum fun idx' _ => pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
  have h2 : ∑ idx' : Fin k → Fin (N + N), ‖Tp T idx'‖ ^ 2 ≤
      1 * 2 ^ k * ∑ idx : Fin k → Fin N, ‖T idx‖ ^ 2 := by
    have := schur (fun (idx' : Fin k → Fin (N + N)) (idx : Fin k → Fin N) =>
      ∏ i, M N (idx i) (idx' i)) T 1 (2 ^ k)
      (fun idx' => (sum_norm_prod_M_left idx').le)
      (fun idx => by rw [sum_norm_prod_M_right, Fintype.card_fin]) zero_le_one
    exact this
  calc Real.sqrt (∑ idx' : Fin k → Fin (N + N), ‖L (Tp T idx')‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt 2 ^ k) ^ 2 * ∑ idx : Fin k → Fin N, ‖T idx‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [sqrt_two_pow_sq]; linarith
    _ = Real.sqrt 2 ^ k * Real.sqrt (∑ idx : Fin k → Fin N, ‖T idx‖ ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]


lemma norm_le_one_of_sum {α : Type*} [Fintype α] {𝕜 : Type} [RCLike 𝕜] (y : α → 𝕜)
    (h : ∑ i, ‖y i‖ ^ 2 ≤ 1) (i : α) : ‖y i‖ ≤ 1 := by
  have : ‖y i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

lemma partNorm_bdd {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    (J : Finset (Finset (Fin r))) :
    BddAbove {t : ℝ | ∃ y : (g : Finset (Fin r)) → ((a : g) → Fin (Nr a)) → 𝕜,
      (∀ g ∈ J, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
        t = ‖∑ idx, A idx * ∏ g ∈ J, y g (fun a => idx a)‖} := by
  refine ⟨∑ idx, ‖A idx‖, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, norm_prod]
  have : ∏ g ∈ J, ‖y g (fun a => idx a)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _)
      (fun g hg => norm_le_one_of_sum _ (hy g hg) _)
  exact mul_le_of_le_one_right (norm_nonneg _) this

lemma partNorm_nonneg {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    (J : Finset (Finset (Fin r))) : 0 ≤ partNorm A J := by
  unfold partNorm
  apply Real.sSup_nonneg
  rintro t ⟨y, -, rfl⟩
  exact norm_nonneg _

lemma partNorm_L_le (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) (T : Tensor ℂ k (fun _ => N))
    (J : Finpartition (Finset.univ : Finset (Fin k))) :
    partNorm (fun idx' => L (Tp T idx')) J.parts ≤ Real.sqrt 2 ^ k * partNorm T J.parts := by
  classical
  unfold partNorm
  refine csSup_le ⟨_, fun _ _ => 0, by simp, rfl⟩ ?_
  rintro t ⟨y, hy, rfl⟩
  -- the complex test tensors
  set w : (g : Finset (Fin k)) → ((a : g) → Fin N) → ℂ := fun g j =>
    ∑ j' : (a : g) → Fin (N + N), (∏ a : g, M N (j a) (j' a)) * (y g j' : ℂ) with hw_def
  set c : Finset (Fin k) → ℂ := fun g => ((Real.sqrt 2 ^ g.card : ℝ) : ℂ) with hc_def
  have hc0 : ∀ g, c g ≠ 0 := fun g => by
    simp only [hc_def, ne_eq, ofReal_eq_zero]; positivity
  set w' : (g : Finset (Fin k)) → ((a : g) → Fin N) → ℂ := fun g j => (c g)⁻¹ * w g j with hw'_def
  -- step 1: pass to the complex sum
  have h1 : ∑ idx' : Fin k → Fin (N + N), L (Tp T idx') * ∏ g ∈ J.parts, y g (fun a => idx' a) =
      L (∑ idx' : Fin k → Fin (N + N), Tp T idx' * ∏ g ∈ J.parts, (y g (fun a => idx' a) : ℂ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx' _ => ?_
    rw [← ofReal_prod, L_mul_ofReal]
  -- step 2: factor along the blocks
  have h2 : ∑ idx' : Fin k → Fin (N + N), Tp T idx' * ∏ g ∈ J.parts, (y g (fun a => idx' a) : ℂ) =
      ∑ idx : Fin k → Fin N, T idx * ∏ g ∈ J.parts, w g (fun a => idx a) := by
    calc _ = ∑ idx : Fin k → Fin N, T idx * ∑ idx' : Fin k → Fin (N + N),
          (∏ i, M N (idx i) (idx' i)) * ∏ g ∈ J.parts, (y g (fun a => idx' a) : ℂ) := by
          simp_rw [Tp, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          congr 1
          simp_rw [prod_parts J (fun i => M N (idx i) _), ← Finset.prod_mul_distrib]
          exact sum_prod_parts J (fun g j' => (∏ a : g, M N (idx a) (j' a)) * (y g j' : ℂ))
  -- step 3: normalize
  have h3 : ∀ idx : Fin k → Fin N, ∏ g ∈ J.parts, w g (fun a => idx a) =
      ((Real.sqrt 2 ^ k : ℝ) : ℂ) * ∏ g ∈ J.parts, w' g (fun a => idx a) := by
    intro idx
    have : ∀ g, w g (fun a => idx a) = c g * w' g (fun a => idx a) := fun g => by
      simp only [hw'_def]; rw [← mul_assoc, mul_inv_cancel₀ (hc0 g), one_mul]
    simp_rw [this, Finset.prod_mul_distrib]
    congr 1
    simp only [hc_def, ← ofReal_prod, Finset.prod_pow_eq_pow_sum, J.sum_card_parts,
      Finset.card_univ, Fintype.card_fin]
  -- step 4: the normalized tensors are admissible
  have h4 : ∀ g ∈ J.parts, ∑ j, ‖w' g j‖ ^ 2 ≤ 1 := by
    intro g hg
    have hs := schur (fun (j : (a : g) → Fin N) (j' : (a : g) → Fin (N + N)) =>
      ∏ a : g, M N (j a) (j' a)) (fun j' => (y g j' : ℂ)) (2 ^ g.card) 1
      (fun j => by rw [sum_norm_prod_M_right, Fintype.card_coe])
      (fun j' => (sum_norm_prod_M_left j').le) (by positivity)
    have hy' : ∑ j', ‖(y g j' : ℂ)‖ ^ 2 ≤ 1 := by simpa [Complex.norm_real] using hy g hg
    have hcn : ‖(c g)⁻¹‖ ^ 2 = (2 ^ g.card)⁻¹ := by
      rw [norm_inv, inv_pow, hc_def, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        sqrt_two_pow_sq]
    calc ∑ j, ‖w' g j‖ ^ 2 = (2 ^ g.card)⁻¹ * ∑ j, ‖w g j‖ ^ 2 := by
          simp_rw [hw'_def, norm_mul, mul_pow, hcn, Finset.mul_sum]
      _ ≤ (2 ^ g.card)⁻¹ * (2 ^ g.card * 1 * 1) := by
          gcongr
          exact hs.trans (mul_le_mul_of_nonneg_left hy' (by positivity))
      _ = 1 := by field_simp
  -- conclude
  have hmem : ‖∑ idx : Fin k → Fin N, T idx * ∏ g ∈ J.parts, w' g (fun a => idx a)‖ ∈
      {t : ℝ | ∃ y : (g : Finset (Fin k)) → ((a : g) → Fin N) → ℂ,
        (∀ g ∈ J.parts, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
          t = ‖∑ idx : Fin k → Fin N, T idx * ∏ g ∈ J.parts, y g (fun a => idx a)‖} :=
    ⟨w', h4, rfl⟩
  have hle := le_csSup (partNorm_bdd T J.parts) hmem
  rw [h1]
  refine (hL _).trans ?_
  rw [h2]
  simp_rw [h3]
  simp_rw [← mul_assoc, mul_comm (T _) ((Real.sqrt 2 ^ k : ℝ) : ℂ), mul_assoc]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

lemma maxPartTerm_nonneg {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ maxPartTerm A s := by
  unfold maxPartTerm
  exact Real.iSup_nonneg fun Q => mul_nonneg (Real.rpow_nonneg hs _) (partNorm_nonneg A _)

lemma maxPartTerm_L_le (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) (T : Tensor ℂ k (fun _ => N))
    {s : ℝ} (hs : 0 ≤ s) :
    maxPartTerm (fun idx' => L (Tp T idx')) s ≤ Real.sqrt 2 ^ k * maxPartTerm T s := by
  classical
  unfold maxPartTerm
  have : Nonempty (Finpartition (Finset.univ : Finset (Fin k))) := ⟨⊥⟩
  apply ciSup_le
  intro Q
  calc s ^ ((Q.parts.card : ℝ) / 2) * partNorm (fun idx' => L (Tp T idx')) Q.parts
      ≤ s ^ ((Q.parts.card : ℝ) / 2) * (Real.sqrt 2 ^ k * partNorm T Q.parts) :=
        mul_le_mul_of_nonneg_left (partNorm_L_le L hL T Q) (Real.rpow_nonneg hs _)
    _ = Real.sqrt 2 ^ k * (s ^ ((Q.parts.card : ℝ) / 2) * partNorm T Q.parts) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun Q : Finpartition (Finset.univ : Finset (Fin k)) =>
          s ^ ((Q.parts.card : ℝ) / 2) * partNorm T Q.parts) (Set.finite_range _).bddAbove Q)
        (by positivity)


/-! ### Assembly -/

lemma measurePreserving_avg2 (hk : 1 ≤ k) :
    MeasurePreserving (Prod.map (avg k N) (avg k N))
      ((Measure.pi fun _ : Fin k => gaussVec N).prod (Measure.pi fun _ : Fin k => gaussVec N))
      ((gaussVec N).prod (gaussVec N)) :=
  MeasurePreserving.prod ⟨measurable_avg k N, map_avg N hk⟩ ⟨measurable_avg k N, map_avg N hk⟩

/-- `(Y, Z) ↦ ((Y_i, Z_i))_i ∈ ∏_i ℝ^{N+N}`. -/
noncomputable def Phi (k N : ℕ) (YZ : (Fin k → Vec N) × (Fin k → Vec N)) : Fin k → Vec (N + N) :=
  fun i => concat N (YZ.1 i, YZ.2 i)

lemma measurePreserving_Phi :
    MeasurePreserving (Phi k N)
      ((Measure.pi fun _ : Fin k => gaussVec N).prod (Measure.pi fun _ : Fin k => gaussVec N))
      (slotLaw fun _ : Fin k => N + N) := by
  have h1 := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow (Vec N) (Vec N)
    (Fin k) (fun _ => gaussVec N) (fun _ => gaussVec N))
  have h2 := measurePreserving_pi (fun _ : Fin k => (gaussVec N).prod (gaussVec N))
    (fun _ => gaussVec (N + N)) (f := fun _ => concat N)
    (fun _ => ⟨measurable_concat N, map_concat N⟩)
  exact h2.comp h1

lemma continuous_evalT {r : ℕ} {Nr : Fin r → ℕ} (A : Tensor ℝ r Nr) : Continuous (evalT A) := by
  unfold evalT
  refine continuous_finsetSum _ fun idx _ => continuous_const.mul
    (continuous_finsetProd _ fun a _ => ?_)
  exact (PiLp.continuous_apply 2 _ (idx a)).comp (continuous_apply a)

lemma continuous_cTensorEval (T : Tensor ℂ k (fun _ => N)) :
    Continuous fun q : Vec N × Vec N => cTensorEval T q.1 q.2 := by
  unfold cTensorEval
  refine continuous_finsetSum _ fun idx _ => continuous_const.mul
    (continuous_finsetProd _ fun j _ => ?_)
  have h1 : Continuous fun q : Vec N × Vec N => q.1 (idx j) :=
    (PiLp.continuous_apply 2 _ (idx j)).comp continuous_fst
  have h2 : Continuous fun q : Vec N × Vec N => q.2 (idx j) :=
    (PiLp.continuous_apply 2 _ (idx j)).comp continuous_snd
  exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))

lemma eval_Phi (T : Tensor ℂ k (fun _ => N)) (YZ : (Fin k → Vec N) × (Fin k → Vec N)) :
    ∑ idx : Fin k → Fin N, T idx * ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ)) =
      (evalT (fun idx' => Complex.reLm (Tp T idx')) (Phi k N YZ) : ℂ) +
        I * (evalT (fun idx' => Complex.imLm (Tp T idx')) (Phi k N YZ) : ℂ) := by
  rw [evalT_L, evalT_L, ← eval_identity]
  simp only [Phi, concat_left, concat_right, Complex.reLm_coe, Complex.imLm_coe]
  rw [mul_comm I, Complex.re_add_im]

lemma real_bound {k : ℕ} (hk : 2 ≤ k) {s HA HB HT mA mB mT K : ℝ} (hs : 2 ≤ s)
    (hHA : HA ≤ Real.sqrt 2 ^ k * HT) (hHB : HB ≤ Real.sqrt 2 ^ k * HT)
    (hmA : mA ≤ Real.sqrt 2 ^ k * mT) (hmB : mB ≤ Real.sqrt 2 ^ k * mT)
    (hHA0 : 0 ≤ HA) (hHB0 : 0 ≤ HB) (hT0 : 0 ≤ HT) (hmT0 : 0 ≤ mT) (hK : 0 ≤ K) :
    4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * HA + K * mA) +
        4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * HB + K * mB) ≤
      8 ^ k * (s ^ ((k : ℝ) / 4) * HT + K * mT) := by
  set P := s ^ (((k / 2 : ℕ) : ℝ) / 2) with hP
  set Q := s ^ ((k : ℝ) / 4) with hQ
  set c := Real.sqrt 2 ^ k with hc
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have hPQ : P ≤ Q := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
    linarith
  have hc2 : 2 ≤ c := by
    have h1 : Real.sqrt 2 ^ 2 ≤ Real.sqrt 2 ^ k :=
      pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; norm_num) hk
    rw [Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hcc : c * c = 2 ^ k := by rw [hc, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  set Y := Q * HT + K * mT with hY
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ Q := hP0.trans hPQ
    positivity
  have bA : P * HA + K * mA ≤ c * Y := by
    have e1 : P * HA ≤ Q * HA := mul_le_mul_of_nonneg_right hPQ hHA0
    have e2 : Q * HA ≤ Q * (c * HT) := mul_le_mul_of_nonneg_left hHA (hP0.trans hPQ)
    have e3 : K * mA ≤ K * (c * mT) := mul_le_mul_of_nonneg_left hmA hK
    nlinarith
  have bB : P * HB + K * mB ≤ c * Y := by
    have e1 : P * HB ≤ Q * HB := mul_le_mul_of_nonneg_right hPQ hHB0
    have e2 : Q * HB ≤ Q * (c * HT) := mul_le_mul_of_nonneg_left hHB (hP0.trans hPQ)
    have e3 : K * mB ≤ K * (c * mT) := mul_le_mul_of_nonneg_left hmB hK
    nlinarith
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have h8 : (8 : ℝ) ^ k = 4 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h2c : 2 * c ≤ 2 ^ k := by rw [← hcc]; nlinarith
  calc 4 ^ k * (P * HA + K * mA) + 4 ^ k * (P * HB + K * mB)
      ≤ 4 ^ k * (c * Y) + 4 ^ k * (c * Y) :=
        add_le_add (mul_le_mul_of_nonneg_left bA h4) (mul_le_mul_of_nonneg_left bB h4)
    _ = 4 ^ k * ((2 * c) * Y) := by ring
    _ ≤ 4 ^ k * (2 ^ k * Y) := by gcongr
    _ = 8 ^ k * Y := by rw [h8]; ring

end VSPSqrt.Cor66Aux

open VSPSqrt VSPSqrt.Cor66Aux in
theorem solution (N k : ℕ) (hk : 2 ≤ k) (T : Tensor ℂ k (fun _ => N)) (s : ℝ)
    (hs : 2 ≤ s) :
    eLpNorm (fun q : Vec N × Vec N => cTensorEval T q.1 q.2) (ENNReal.ofReal s)
        ((gaussVec N).prod (gaussVec N)) ≤
      ENNReal.ofReal (8 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
        (s ^ ((k : ℝ) / 4) * hsNorm T + (k : ℝ) ^ (((k : ℝ) - 1) / 2) * maxPartTerm T s)) := by
  have hk1 : 1 ≤ k := by omega
  set S := ENNReal.ofReal s with hS
  set A : Tensor ℝ k (fun _ => N + N) := fun idx' => Complex.reLm (Tp T idx') with hA
  set B : Tensor ℝ k (fun _ => N + N) := fun idx' => Complex.imLm (Tp T idx') with hB
  set f : (Fin k → Vec (N + N)) → ℂ :=
    fun V => (evalT A V : ℂ) + I * (evalT B V : ℂ) with hf
  -- Step 1: the law of the averaged Gaussians
  have e1 : eLpNorm (fun q : Vec N × Vec N => cTensorEval T q.1 q.2) S
      ((gaussVec N).prod (gaussVec N)) =
      eLpNorm (fun YZ : (Fin k → Vec N) × (Fin k → Vec N) =>
          cTensorEval T ((Real.sqrt k)⁻¹ • ∑ t, YZ.1 t) ((Real.sqrt k)⁻¹ • ∑ t, YZ.2 t)) S
        ((Measure.pi fun _ : Fin k => gaussVec N).prod (Measure.pi fun _ : Fin k => gaussVec N)) :=
    (eLpNorm_comp_measurePreserving (continuous_cTensorEval T).aestronglyMeasurable
      (measurePreserving_avg2 (N := N) hk1)).symm
  -- Step 2: Hermite decoupling
  have e2 := (lemma_6_5 N k hk1).2.2.2 T s (by linarith)
  -- Step 3: pass to real slots of dimension N + N
  have hfc : Continuous f := by
    rw [hf]
    exact (continuous_ofReal.comp (continuous_evalT A)).add
      (continuous_const.mul (continuous_ofReal.comp (continuous_evalT B)))
  have e3 : eLpNorm (fun YZ : (Fin k → Vec N) × (Fin k → Vec N) =>
        ∑ idx : Fin k → Fin N, T idx * ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ))) S
        ((Measure.pi fun _ : Fin k => gaussVec N).prod (Measure.pi fun _ : Fin k => gaussVec N)) =
      eLpNorm f S (slotLaw fun _ : Fin k => N + N) := by
    have : (fun YZ : (Fin k → Vec N) × (Fin k → Vec N) =>
        ∑ idx : Fin k → Fin N, T idx * ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ))) =
        f ∘ Phi k N := funext fun YZ => eval_Phi T YZ
    rw [this]
    exact eLpNorm_comp_measurePreserving hfc.aestronglyMeasurable measurePreserving_Phi
  -- Step 4: real and imaginary parts
  have hS1 : (1 : ℝ≥0∞) ≤ S := by rw [hS]; exact ENNReal.one_le_ofReal.2 (by linarith)
  have e4 : eLpNorm f S (slotLaw fun _ : Fin k => N + N) ≤
      eLpNorm (evalT A) S (slotLaw fun _ : Fin k => N + N) +
        eLpNorm (evalT B) S (slotLaw fun _ : Fin k => N + N) := by
    refine (eLpNorm_add_le (continuous_ofReal.comp (continuous_evalT A)).aestronglyMeasurable
      (continuous_const.mul (continuous_ofReal.comp (continuous_evalT B))).aestronglyMeasurable
      hS1).trans (le_of_eq ?_)
    congr 1
    · exact eLpNorm_congr_norm_ae (ae_of_all _ fun V => by simp [Complex.norm_real])
    · exact eLpNorm_congr_norm_ae (ae_of_all _ fun V => by simp [Complex.norm_real])
  -- Step 5: the real split bound
  have hA6 := theorem_6_4 hk1 A s hs
  have hB6 := theorem_6_4 hk1 B s hs
  -- Step 6: compare norms
  have hHA := hsNorm_L_le Complex.reLm (fun z => by simpa using Complex.abs_re_le_norm z) T
  have hHB := hsNorm_L_le Complex.imLm (fun z => by simpa using Complex.abs_im_le_norm z) T
  have hmA := maxPartTerm_L_le Complex.reLm (fun z => by simpa using Complex.abs_re_le_norm z) T
    (s := s) (by linarith)
  have hmB := maxPartTerm_L_le Complex.imLm (fun z => by simpa using Complex.abs_im_le_norm z) T
    (s := s) (by linarith)
  set K : ℝ := (k : ℝ) ^ (((k : ℝ) - 1) / 2) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hkk0 : 0 ≤ (k : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hXA0 : 0 ≤ 4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm A + K * maxPartTerm A s) := by
    have := maxPartTerm_nonneg A (s := s) (by linarith)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ s by linarith) (((k / 2 : ℕ) : ℝ) / 2)
    have : 0 ≤ hsNorm A := Real.sqrt_nonneg _
    positivity
  have hXB0 : 0 ≤ 4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm B + K * maxPartTerm B s) := by
    have := maxPartTerm_nonneg B (s := s) (by linarith)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ s by linarith) (((k / 2 : ℕ) : ℝ) / 2)
    have : 0 ≤ hsNorm B := Real.sqrt_nonneg _
    positivity
  have hreal := real_bound hk hs hHA hHB hmA hmB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (maxPartTerm_nonneg T (by linarith)) hK0
  rw [e1]
  refine e2.trans ?_
  rw [e3]
  calc ENNReal.ofReal ((k : ℝ) ^ ((k : ℝ) / 2)) * eLpNorm f S (slotLaw fun _ : Fin k => N + N)
      ≤ ENNReal.ofReal ((k : ℝ) ^ ((k : ℝ) / 2)) *
          (ENNReal.ofReal (4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm A + K * maxPartTerm A s)) +
           ENNReal.ofReal (4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm B + K * maxPartTerm B s))) := by
        gcongr
        exact e4.trans (add_le_add hA6 hB6)
    _ = ENNReal.ofReal ((k : ℝ) ^ ((k : ℝ) / 2) *
          (4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm A + K * maxPartTerm A s) +
           4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm B + K * maxPartTerm B s))) := by
        rw [ENNReal.ofReal_mul hkk0, ENNReal.ofReal_add hXA0 hXB0]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc (k : ℝ) ^ ((k : ℝ) / 2) *
              (4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm A + K * maxPartTerm A s) +
               4 ^ k * (s ^ (((k / 2 : ℕ) : ℝ) / 2) * hsNorm B + K * maxPartTerm B s))
            ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (8 ^ k * (s ^ ((k : ℝ) / 4) * hsNorm T + K * maxPartTerm T s)) :=
              mul_le_mul_of_nonneg_left hreal hkk0
          _ = _ := by ring
