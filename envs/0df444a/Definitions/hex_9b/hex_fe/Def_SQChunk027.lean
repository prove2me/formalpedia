-- Prove2me | Definitions.hex_9b.hex_fe.Def_SQChunk027
-- name    : SQChunk027
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:00:19.677825+00:00
-- url     : https://prove2.me/theorems/9bfeebae-a86b-5d30-acc9-88096124f7ab
-- title:
--   Squareexp chunk 27
-- statement:
--   Chunk 27 of squareexp definition chain after SQChunk026. Predecessor SQChunk026 job d906e1aa PUBLISHED theorem ef5f13ff-dd91-5c6e-92c1-5c10a7aeecff this run (harvest-run100-job-d906e1aa.json asserted; run99 COMPILING); chunk_27.metadata STAGED-READY local_validation passed sha==gate FULL64; L1 import Definitions.Def_SQChunk023 (L2/L3 ..024/..026); 0 bans incl comments; stripped name SQChunk027.
-- source:
--   Local v4.33.1 port; see squareexp/chunk_27.lean (gate run100).

import Definitions.hex_ec.hex_9d.Def_SQChunk023
import Definitions.hex_68.hex_d7.Def_SQChunk024
import Definitions.hex_ef.hex_5f.Def_SQChunk026
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.SpectralBooks.FormalRecursion -/
/-! # Formal circuit cost of powering a square rank decomposition -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation
noncomputable section

variable {F : Type*} [Field F]

private theorem formalCorrect_scalar : FormalCorrect (scalarAlgorithm F) := by
  intro i k
  fin_cases i
  fin_cases k
  change MvPolynomial.X (Sum.inl (0,0)) * MvPolynomial.X (Sum.inr (0,0)) = _
  simp

/-- Pad a program at each power to cover every positive size, retaining formal correctness. -/
private theorem squareAdmissible_of_power_costs {a : ℕ} (ha : 2 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∃ P : MatrixAlgorithm F (a ^ t) (a ^ t) (a ^ t),
        FormalCorrect P ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  intro ε hε
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * (a : ℝ) ^ (τ + ε), by positivity, ?_⟩
  intro N hN
  have hd : wireDimension N 1 = N := by simp [wireDimension]
  rw [hd]
  obtain ⟨t, hlow, hhigh⟩ := Foundation.Arithmetic.exists_power_cover ha hN
  obtain ⟨P, hP, hcost⟩ := hbound t
  refine ⟨P.pad hlow hlow hlow, hP.pad hlow hlow hlow, ?_⟩
  rw [MatrixAlgorithm.pad_cost_eq]
  apply hcost.trans
  calc
    _ = C * ((a ^ t : ℕ) : ℝ) ^ (τ + ε) := by rw [Nat.cast_pow, Real.rpow_pow_comm ha'.le]
    _ ≤ C * ((a : ℝ) * N) ^ (τ + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by linarith)) hC.le
    _ = _ := by rw [Real.mul_rpow ha'.le (Nat.cast_nonneg _)]; ring

private theorem rpow_formalOmega_le_of_block_step {n R : ℕ} (hn : 2 ≤ n)
    (hR : n * n ≤ R)
    (hstep : ∀ (m : ℕ) (P : MatrixAlgorithm F m m m), FormalCorrect P →
      ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m), FormalCorrect Q ∧
        Q.cost ≤ R * P.cost + 6 * R * n ^ 2 * m ^ 2) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ R := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hR' : (0 : ℝ) < R := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)).trans_le hR
  let τ := Real.logb (n : ℝ) R
  have hrate : (n : ℝ) ^ τ = R := Real.rpow_logb (by linarith) hn'.ne' hR'
  have hτ : 0 ≤ τ := Real.logb_nonneg hn' (by exact_mod_cast (show 1 ≤ R by nlinarith))
  let K := 6 * R * n ^ 2
  have powers (t : ℕ) :
      ∃ P : MatrixAlgorithm F (n ^ t) (n ^ t) (n ^ t),
        FormalCorrect P ∧ P.cost ≤ rectangularBlockCost n n R K t := by
    induction t with
    | zero =>
      simpa using (show ∃ P : MatrixAlgorithm F 1 1 1, FormalCorrect P ∧ P.cost ≤ 1 from
        ⟨scalarAlgorithm F, formalCorrect_scalar, (scalarAlgorithm_cost F).le⟩)
    | succ t ih =>
      obtain ⟨P, hP, hcost⟩ := ih
      obtain ⟨Q, hQ, hrec⟩ := hstep (n^t) P hP
      rw [pow_succ']
      refine ⟨Q, hQ, hrec.trans ?_⟩
      apply Nat.add_le_add (Nat.mul_le_mul_left R hcost)
      change K * (n ^ t) ^ 2 ≤ K * ((n*n)^t + (n^2)^t)
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    apply squareAdmissible_of_power_costs hn hτ
    intro ε hε
    have hsize : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ τ := by rw [hrate]; exact_mod_cast hR
    obtain ⟨C, hC, hCbound⟩ := rectangularBlockCost_bound (b := n) (R := R) (K := K) hn hε
      hrate.ge hsize (by simpa [pow_two] using hsize)
    refine ⟨C, hC, fun t => ?_⟩
    obtain ⟨P, hP, hc⟩ := powers t
    exact ⟨P, hP, (Nat.cast_le.mpr hc).trans (hCbound t)⟩
  rw [← hrate]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  exact csInf_le (s := {σ : ℝ | FormalAdmissibleExponent F 1 1 1 σ})
    ⟨loads 1 1 1 0, fun _ h => h.load_le 0⟩ hadm

/-- A fixed square rank decomposition bounds the formal arithmetic exponent
over an arbitrary field, including finite fields. -/
theorem rpow_formalOmega_le_tensorRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ tensorRank (matrixTensor F n n n) := by
  apply rpow_formalOmega_le_of_block_step hn
  · exact (le_max_left _ _).trans (matrix_flattening_le_tensorRank F (by omega) (by omega) (by omega))
  · exact fun _ P hP => square_formal_block_step (rankAtMost_tensorRank _) P hP

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 1: OAI.LinearAlgebra.SpectralBooks.MatrixPower -/
/-! # Tensor powers of rectangular matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

private theorem matrixCoefficients_rankAtMost_reindex {F A B C A' B' C' : Type*}
    [Field F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A' ≃ A) (g : B' ≃ B) (j : C' ≃ C) {r : ℕ}
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A' B' C') r := by
  have h' := h.pullback (Prod.map f g) (Prod.map g j) (Prod.map j f)
  convert h' using 1
  funext x y z
  simp [Tensor.pullback, Tensor.matrixCoefficients]

/-- The `k`-fold tensor power of a matrix multiplication tensor has the same rank
as the matrix multiplication tensor with each wire dimension raised to `k`. -/
theorem tensorRank_matrixTensor_power (F : Type*) [Field F] (a b c k : ℕ) :
    tensorRank (Tensor.power (matrixTensor F a b c) k) =
      tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  let e (n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  apply le_antisymm <;> apply tensorRank_le_of_rankAtMost
  · have h := matrixCoefficients_rankAtMost_reindex (e c) (e a) (e b)
      (rankAtMost_tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)))
    have h' := h.pullback
      (fun x : Fin k → Fin c × Fin a => (fun i => (x i).1, fun i => (x i).2))
      (fun y : Fin k → Fin a × Fin b => (fun i => (y i).1, fun i => (y i).2))
      (fun z : Fin k → Fin b × Fin c => (fun i => (z i).1, fun i => (z i).2))
    convert h' using 1
    funext x y z
    exact Tensor.matrixCoefficients_power k
      (fun i => (x i).1, fun i => (x i).2)
      (fun i => (y i).1, fun i => (y i).2)
      (fun i => (z i).1, fun i => (z i).2)
  · exact matrixCoefficients_rankAtMost_reindex (e c).symm (e a).symm (e b).symm
      (matrix_power_rankAtMost F k)

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 2: OAI.LinearAlgebra.SpectralBooks.RankCoefficients -/
/-! # Finite fields of definition for rank decompositions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- A rank decomposition of a finite tensor over an algebraic extension is
already defined over a finite-dimensional intermediate field. -/
theorem exists_finiteDimensional_rankAtMost {F K X Y Z : Type*}
    [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    ∃ S : IntermediateField F K, FiniteDimensional F S ∧
      Tensor.RankAtMost (fun x y z => algebraMap F S (T x y z)) r := by
  rcases h with ⟨a, b, c, h⟩
  let coeff : Fin r × (X ⊕ Y ⊕ Z) → K :=
    fun p => p.2.elim (a p.1) (Sum.elim (b p.1) (c p.1))
  let S := IntermediateField.adjoin F (Set.range coeff)
  have hmem (i : Fin r) (j : X ⊕ Y ⊕ Z) : coeff (i, j) ∈ S :=
    IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral), ?_⟩
  refine ⟨fun i x => ⟨a i x, hmem i (.inl x)⟩,
    fun i y => ⟨b i y, hmem i (.inr (.inl y))⟩,
    fun i z => ⟨c i z, hmem i (.inr (.inr z))⟩, ?_⟩
  funext x y z
  apply Subtype.ext
  simpa [Tensor.rankOne, IntermediateField.coe_sum] using congrFun (congrFun (congrFun h x) y) z

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 3: OAI.LinearAlgebra.SpectralBooks.RankLimit -/
/-! # The limit defining asymptotic tensor rank

Splitting Kronecker powers gives a submultiplicative sequence of natural
ranks. Applying Fekete's lemma to their logarithms identifies the manuscript's
limit with the infimum of the positive-index rank roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

/-- The positive-index root infimum is the limit for a natural-valued
submultiplicative sequence, including sequences with a zero term. -/
theorem tendsto_root_of_submultiplicative (r : ℕ → ℕ)
    (hmul : ∀ m n, r (m + n) ≤ r m * r n) :
    Tendsto (fun n : ℕ => (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) atTop
      (𝓝 (⨅ n : ℕ, (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹))) := by
  let root (n : ℕ) := (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)
  change Tendsto root atTop (𝓝 (⨅ n, root n))
  have hnonneg n : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdd : BddBelow (Set.range root) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnonneg n
  by_cases hz : ∃ k, r k = 0
  · obtain ⟨k, hk⟩ := hz
    have heq (n : ℕ) (hn : k ≤ n) : root n = 0 := by
      have h := hmul k (n + 1 - k)
      rw [show k + (n + 1 - k) = n + 1 by omega, hk, zero_mul, Nat.le_zero] at h
      simp [root, h, Real.zero_rpow (by positivity : ((n + 1 : ℝ)⁻¹) ≠ 0)]
    have hinf : (⨅ n, root n) = 0 :=
      le_antisymm ((ciInf_le hbdd k).trans_eq (heq k le_rfl)) (le_ciInf hnonneg)
    rw [hinf]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn => (heq n hn).symm⟩)
  · push Not at hz
    have hpos (n : ℕ) : (0 : ℝ) < r n := by exact_mod_cast Nat.pos_of_ne_zero (hz n)
    let u (n : ℕ) := Real.log (r n)
    have hsub : Subadditive u := by
      intro m n
      dsimp [u]
      rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
      apply Real.log_le_log (hpos _)
      exact_mod_cast hmul m n
    have hu : BddBelow (Set.range fun n : ℕ => u n / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (hz n))) (Nat.cast_nonneg _)
    have hroot n : root n = Real.exp (u (n + 1) / (n + 1)) := by
      dsimp only [root]
      rw [Real.rpow_def_of_pos (hpos _)]
      rfl
    have hlim : Tendsto root atTop (𝓝 (Real.exp hsub.lim)) := by
      have h := (Real.continuous_exp.continuousAt.tendsto.comp
        ((hsub.tendsto_lim hu).comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ← hroot] using h
    have hinf : (⨅ n, root n) = Real.exp hsub.lim := by
      refine le_antisymm (ge_of_tendsto' hlim (ciInf_le hbdd)) (le_ciInf fun n => ?_)
      rw [hroot, Real.exp_le_exp]
      simpa only [Nat.cast_succ] using
        hsub.lim_le_div hu (Nat.succ_ne_zero n)
    rwa [hinf]

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def splitPowerWord {A : Type*} (m n : ℕ) (x : Fin (m + n) → A) :
    (Fin m → A) × (Fin n → A) :=
  (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)

/-- Splitting each site's words into a prefix and suffix shows that the
rank of Kronecker powers is submultiplicative. -/
theorem tensorRank_power_add_le (T : Tensor F X Y Z) (m n : ℕ) :
    tensorRank (Tensor.power T (m + n)) ≤
      tensorRank (Tensor.power T m) * tensorRank (Tensor.power T n) := by
  have h := ((rankAtMost_tensorRank (Tensor.power T m)).product
    (rankAtMost_tensorRank (Tensor.power T n))).pullback
    (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
  apply tensorRank_le_of_rankAtMost
  have heq : Tensor.power T (m + n) = Tensor.pullback
      (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
      (Tensor.product (Tensor.power T m) (Tensor.power T n)) := by
    funext x y z
    exact Fin.prod_univ_add (fun i => T (x i) (y i) (z i))
  rw [heq]
  exact h

/-- The tensor-power rank roots converge to asymptotic rank. -/
theorem tendsto_tensorRank_power_root (T : Tensor F X Y Z) :
    Tendsto (fun n : ℕ => (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (asymptoticRank T)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, asymptoticRank] using
    tendsto_root_of_submultiplicative (fun n => tensorRank (Tensor.power T n))
      (tensorRank_power_add_le T)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 4: OAI.LinearAlgebra.SpectralBooks.FiniteExtensionRank -/
/-! # Tensor rank under finite scalar extension

Expand two sites of a decomposition in a fixed basis of the extension.
A linear retraction of the field inclusion contracts the third site.
The dimension cost is constant across tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation Filter
open scoped Topology

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

/-- Kronecker powers commute with entrywise scalar extension. -/
theorem power_scalarExtension (T : Tensor F X Y Z) (n : ℕ) :
    Tensor.power (fun x y z => algebraMap F K (T x y z)) n =
      fun x y z => algebraMap F K (Tensor.power T n x y z) := by
  funext x y z
  simp [Tensor.power]

/-- A finite extension of degree `d` saves at most a factor of `d²` in tensor rank. -/
theorem rankAtMost_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    Tensor.RankAtMost T (r * (Module.finrank F K) ^ 2) := by
  classical
  let d := Module.finrank F K
  let b := Module.finBasis F K
  obtain ⟨P, hP⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  obtain ⟨A, B, C, hABC⟩ := h
  let a (j : Fin r × Fin d × Fin d) (x : X) := b.repr (A j.1 x) j.2.1
  let a' (j : Fin r × Fin d × Fin d) (y : Y) := b.repr (B j.1 y) j.2.2
  let c (j : Fin r × Fin d × Fin d) (z : Z) := P (b j.2.1 * b j.2.2 * C j.1 z)
  have hterm (i : Fin r) (x : X) (y : Y) (z : Z) :
      P (Tensor.rankOne (A i) (B i) (C i) x y z) =
      ∑ j : Fin d, ∑ k : Fin d, Tensor.rankOne (a (i,j,k)) (a' (i,j,k)) (c (i,j,k)) x y z := by
    unfold Tensor.rankOne
    conv_lhs => rw [← b.sum_repr (A i x), ← b.sum_repr (B i y)]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, a, a', c,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    rfl
  have heq : T = fun x y z => ∑ j, Tensor.rankOne (a j) (a' j) (c j) x y z := by
    funext x y z
    have he := LinearMap.congr_fun hP (T x y z)
    change P (algebraMap F K (T x y z)) = T x y z at he
    rw [← he, congrFun (congrFun (congrFun hABC x) y) z, map_sum]
    simp only [Fintype.sum_prod_type, hterm]
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin, sq, d] using
    Tensor.rankAtMost_sum_rankOne a a' c

variable [Fintype X] [Fintype Y]

/-- A constant factor in a tensor-power rank bound disappears under roots. -/
theorem asymptoticRank_le_of_power_bound (T : Tensor F X Y Z) {C r : ℕ}
    (hC : 0 < C) (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ C * r ^ n) :
    asymptoticRank T ≤ r := by
  have hc : Tendsto (fun n : ℕ => (C : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont := Real.continuousAt_const_rpow (a := (C : ℝ)) (b := 0) (by positivity)
    simpa only [Real.rpow_zero, Function.comp_def] using
      hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := hc.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  calc
    (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹) ≤
        ((C : ℝ) * (r : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h n) (by positivity)
    _ = (C : ℝ) ^ ((n : ℝ)⁻¹) * r := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn]

/-- Any exact decomposition over a finite extension bounds the asymptotic rank
over the original field. -/
theorem asymptoticRank_le_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    asymptoticRank T ≤ r := by
  apply asymptoticRank_le_of_power_bound T (C := (Module.finrank F K) ^ 2)
    (pow_pos Module.finrank_pos 2)
  intro n
  have hpow := h.power n
  rw [power_scalarExtension] at hpow
  simpa only [mul_comm] using tensorRank_le_of_rankAtMost (rankAtMost_of_finiteExtension hpow)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 5: OAI.LinearAlgebra.SpectralBooks.PowerRank -/
/-! # Powers of asymptotic tensor rank

Flattening a rectangular array of indices identifies iterated powers with a
single Kronecker power. The rank-root limit along the multiples of a positive
integer then gives the corresponding power of asymptotic rank.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def flattenWord {A : Type*} (k n : ℕ) :
    (Fin k → Fin n → A) ≃ (Fin (k * n) → A) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)

/-- Iterated tensor powers have the rank of the power at the product of their indices. -/
theorem tensorRank_power_power (T : Tensor F X Y Z) (n k : ℕ) :
    tensorRank (Tensor.power (Tensor.power T n) k) = tensorRank (Tensor.power T (k * n)) := by
  have heq : Tensor.power (Tensor.power T n) k = Tensor.pullback
      (flattenWord k n) (flattenWord k n) (flattenWord k n) (Tensor.power T (k * n)) := by
    funext x y z
    simp only [Tensor.power, Tensor.pullback]
    rw [← Fintype.prod_prod_type']
    exact finProdFinEquiv.symm.prod_comp
      (fun i : Fin k × Fin n => T (x i.1 i.2) (y i.1 i.2) (z i.1 i.2)) |>.symm
  apply le_antisymm
  · rw [heq]
    exact tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank _).pullback _ _ _)
  · apply tensorRank_le_of_rankAtMost
    have h := (rankAtMost_tensorRank (Tensor.power (Tensor.power T n) k)).pullback
      (flattenWord k n).symm (flattenWord k n).symm (flattenWord k n).symm
    convert h using 1
    funext x y z
    simp [heq, Tensor.pullback]

private theorem tensorRank_power_zero (T : Tensor F X Y Z) :
    tensorRank (Tensor.power T 0) = 1 := by
  apply le_antisymm
  · apply tensorRank_le_of_rankAtMost
    convert Tensor.rankOne_rankAtMost (fun _ => (1 : F)) (fun _ => (1 : F)) (fun _ => (1 : F))
      using 1
    funext x y z
    simp [Tensor.rankOne, Tensor.power]
  · by_contra! h
    have hz := rankAtMost_tensorRank (Tensor.power T 0)
    rw [show tensorRank (Tensor.power T 0) = 0 by omega] at hz
    obtain ⟨_, _, _, hzero⟩ := hz
    have he := congrFun (congrFun (congrFun hzero Fin.elim0) Fin.elim0) Fin.elim0
    simp [Tensor.power] at he

/-- Asymptotic rank is multiplicative on powers, including the zeroth power. -/
theorem asymptoticRank_power (T : Tensor F X Y Z) (n : ℕ) :
    asymptoticRank (Tensor.power T n) = asymptoticRank T ^ n := by
  apply tendsto_nhds_unique (tendsto_tensorRank_power_root _)
  by_cases hn : n = 0
  · subst n
    simp [tensorRank_power_power, tensorRank_power_zero]
  · have hseq : Tendsto (fun k : ℕ => k * n) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro k
      exact Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
    apply (((tendsto_tensorRank_power_root T).comp hseq).pow n).congr
    intro k
    simp only [Function.comp_apply, tensorRank_power_power, Nat.cast_mul]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    rw [mul_inv_rev]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI


