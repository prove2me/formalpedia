-- Prove2me | solution 1 for GlobalTheory.cmPoint_lowerBound_free
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:45.08004+00:00
-- url     : https://prove2.me/submissions/c739a0d2-c9a4-41d6-936e-4683c67c68b0

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBoundStatement
import Definitions.hex_ad.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDegreeAndHeightLowerBoundStatement
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundFree
import Theorems.hex_9d.hex_af.Thm_Formalism_L2_LamCM_coeff_integral_local
import Theorems.hex_c8.hex_f8.Thm_Formalism_L2_LamCM_coeff_mem_of_local
import Theorems.hex_37.hex_36.Thm_Formalism_L2_LamCM_degree_algebraic
import Theorems.hex_77.hex_01.Thm_GlobalTheory_T_thetaLine_degree_and_heightLowerBound
import Theorems.hex_53.hex_01.Thm_ReciprocityTheory_MultiplicativeHeights_lemmaH_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem colE_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : colE (M + N) i = colE M i + colE N i := by
  first
  | (ext k; simp [colE])
  | (simp only [colE, ← WithLp.toLp_add]; rfl)
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem colE_mul {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ) (W : Fin n → Fin n → ℂ) (i : Fin n) :
    colE (S * Matrix.of fun k i' => ∑ j, U j k * W i' j) i =
      ∑ j, W i j • (WithLp.toLp 2 (S *ᵥ U j) : EuclideanSpace ℂ (Fin n)) := by
  ext k
  simp [colE, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem colNormSq_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ReciprocityTheory.MultiplicativeHeights.colNormSq M i = ‖colE M i‖ ^ 2 := by
  unfold ReciprocityTheory.MultiplicativeHeights.colNormSq colE
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem eval_bind₁' {σ τ : Type} (f : σ → MvPolynomial τ ℂ) (x : τ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f P) = MvPolynomial.eval (fun v => MvPolynomial.eval x (f v)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem exists_conjTranspose_mul_self {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.PosDef) :
    ∃ S : Matrix n n ℂ, H = Sᴴ * S := by
  have hA := hH.posSemidef
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℂ := fun i => (RCLike.ofReal (Real.sqrt (hA.1.eigenvalues i)) : ℂ)
  have hd : ∀ i, star (d i) * d i = (RCLike.ofReal (hA.1.eigenvalues i) : ℂ) := by
    intro i
    simp only [d, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  refine ⟨Matrix.diagonal d * star U, ?_⟩
  have h1 : (Matrix.diagonal d * star U)ᴴ * (Matrix.diagonal d * star U) =
      U * Matrix.diagonal (fun i => star (d i) * d i) * star U := by
    simp only [Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (Matrix.diagonal d)), Matrix.star_eq_conjTranspose (Matrix.diagonal d),
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rfl
  have hdiag : (fun i => star (d i) * d i) = RCLike.ofReal ∘ hA.1.eigenvalues := funext fun i => hd i
  have hs := hA.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  rw [h1, hdiag]
  exact hs
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem finite_det_add_smul_one_eq_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) :
    ({t : ℂ | (Y + t • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0}).Finite := by
  refine (Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic (-Y)).ne_zero).subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  have hm : Matrix.scalar (Fin n) t - -Y = Y + t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [sub_neg_eq_add, add_comm]
    congr 1
    simp [Matrix.smul_one_eq_diagonal]
  rw [hm]
  exact ht
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem norm_colE_smul_one {n : ℕ} (t : ℂ) (i : Fin n) : ‖colE (t • (1 : Matrix (Fin n) (Fin n) ℂ)) i‖ = ‖t‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (colE _ i)), ← colNormSq_eq]
  unfold ReciprocityTheory.MultiplicativeHeights.colNormSq
  rw [Finset.sum_eq_single i]
  · simp [Real.sqrt_sq (norm_nonneg t)]
  · intro k _ hk
    simp [Matrix.one_apply_ne hk]
  · simp
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem hq_eq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ReciprocityTheory.MultiplicativeHeights.hq (Sᴴ * S) u = ∑ k, ‖(S *ᵥ u) k‖ ^ 2 := by
  unfold ReciprocityTheory.MultiplicativeHeights.hq
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.star_def]
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem norm_toLp_mulVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (S *ᵥ u) : EuclideanSpace ℂ (Fin n))‖ = Real.sqrt (ReciprocityTheory.MultiplicativeHeights.hq (Sᴴ * S) u) := by
  rw [hq_eq, EuclideanSpace.norm_eq]
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
open Filter Topology
theorem ArchTie_of (hH : ReciprocityTheory.MultiplicativeHeights.LemmaHStatement) : ArchTie := by
  intro B _ _ m a P Hm U nn C La r hpd heq hC hnn hLa hr hU z hz
  choose S hS using fun b => exists_conjTranspose_mul_self (Hm b) (hpd b)
  have hSdet : ∀ b, IsUnit (S b).det := by
    intro b
    have := (hpd b).det_pos
    rw [hS b, det_mul, det_conjTranspose] at this
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  let P' : (∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ) → ℂ := fun Y => evalFr P (fun b => (S b)⁻¹ * Y b)
  let X : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ := fun b => Matrix.of fun k i => ∑ j, U b j k * z ⟨b, (i, j)⟩
  have h0 : MvPolynomial.eval z (substFr U P) = evalFr P X := by
    unfold substFr evalFr
    rw [eval_bind₁']
    refine congrArg (fun f => MvPolynomial.eval f P) (funext fun v => ?_)
    simp [X, mul_comm]
  let Y : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ := fun b => S b * X b
  have hequiv : ∀ (x : ∀ s, Matrix (Fin (m s)) (Fin (m s)) ℂ) (s : B) (bb : Matrix (Fin (m s)) (Fin (m s)) ℂ),
      (∀ t, (x t).det ≠ 0) → bb.det ≠ 0 → bb.BlockTriangular id →
      P' (Function.update x s (x s * bb)) = ReciprocityTheory.MultiplicativeHeights.triChar (a s) bb * P' x := by
    intro x s bb hx hb htri
    have e : (fun t => (S t)⁻¹ * Function.update x s (x s * bb) t) =
        Function.update (fun t => (S t)⁻¹ * x t) s ((S s)⁻¹ * x s * bb) := by
      funext t
      rw [Function.apply_update (fun t (M : Matrix (Fin (m t)) (Fin (m t)) ℂ) => (S t)⁻¹ * M) x s (x s * bb) t,
        Matrix.mul_assoc]
    show evalFr P _ = _ * evalFr P _
    rw [e]
    refine heq (fun t => (S t)⁻¹ * x t) s bb (fun t => ?_) hb htri
    rw [det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (hSdet t)).ne_zero (hx t)
  have hunit : ∀ k : ∀ s, Matrix (Fin (m s)) (Fin (m s)) ℂ,
      (∀ s, k s ∈ Matrix.unitaryGroup (Fin (m s)) ℂ) → ‖P' k‖ ≤ C := by
    intro k hk
    refine hC _ fun b => ?_
    have e1 : S b * (S b)⁻¹ = 1 := mul_nonsing_inv _ (hSdet b)
    have e2 : ((S b)⁻¹)ᴴ * (S b)ᴴ = 1 := by rw [← conjTranspose_mul, e1, conjTranspose_one]
    have e3 : (k b)ᴴ * k b = 1 := by
      have := (mem_unitaryGroup_iff').mp (hk b)
      rwa [star_eq_conjTranspose] at this
    rw [hS b, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S b) (S b)⁻¹ (k b), e1, Matrix.one_mul, ← Matrix.mul_assoc ((S b)⁻¹)ᴴ, e2,
      Matrix.one_mul, e3]
  have hcolY : ∀ b i, ‖colE (Y b) i‖ ≤ r * La := by
    intro b i
    have e : Y b = S b * Matrix.of fun k i' => ∑ j, U b j k * (fun i' j => z ⟨b, (i', j)⟩) i' j := rfl
    rw [e, colE_mul]
    calc _ ≤ ∑ j, ‖z ⟨b, (i, j)⟩ • (WithLp.toLp 2 (S b *ᵥ U b j) : EuclideanSpace ℂ (Fin (m b)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin (m b), La := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, norm_toLp_mulVec, ← hS b]
          have h1 : Real.sqrt (ReciprocityTheory.MultiplicativeHeights.hq (Hm b) (U b j)) ≤ La * nn b j := by
            calc _ ≤ Real.sqrt ((La * nn b j) ^ 2) := Real.sqrt_le_sqrt (hU b j)
              _ = La * nn b j := Real.sqrt_sq (mul_nonneg hLa (hnn b j).le)
          calc _ ≤ ‖z ⟨b, (i, j)⟩‖ * (La * nn b j) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = La * (‖z ⟨b, (i, j)⟩‖ * nn b j) := by ring
            _ ≤ La * 1 := mul_le_mul_of_nonneg_left (hz ⟨b, (i, j)⟩) hLa
            _ = La := mul_one La
      _ = (m b : ℝ) * La := by simp
      _ ≤ r * La := mul_le_mul_of_nonneg_right (by exact_mod_cast hr b) hLa
  have hbound : ∀ t : ℂ, (∀ b, (Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)).det ≠ 0) →
      ‖P' (fun b => Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ))‖ ≤
        C * ((r : ℝ) * La + ‖t‖) ^ (∑ b, ∑ i, a b i) := by
    intro t ht
    refine hH B m a P' C ((r : ℝ) * La + ‖t‖) hequiv hunit
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLa) (norm_nonneg _)) _ ht fun b j => ?_
    rw [colNormSq_eq, colE_add]
    have : ‖colE (Y b) j + colE (t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)) j‖ ≤ r * La + ‖t‖ :=
      (norm_add_le _ _).trans (add_le_add (hcolY b j) (norm_colE_smul_one t j).le)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hev : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ b, (Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)).det ≠ 0 := by
    rw [Filter.eventually_all]
    intro b
    have hF := finite_det_add_smul_one_eq_zero (Y b)
    have hc : IsClosed ({t : ℂ | (Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)).det = 0} \ {0}) :=
      (hF.subset Set.sdiff_subset).isClosed
    have h1 : ({t : ℂ | (Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)).det = 0} \ {0})ᶜ ∈ 𝓝 (0:ℂ) :=
      hc.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht1 ht2
    intro hdet
    exact ht1 ⟨hdet, ht2⟩
  have hcont : Continuous fun t : ℂ => P' (fun b => Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)) := by
    show Continuous fun t : ℂ => MvPolynomial.eval
      (fun v : FrVar m => ((S v.1)⁻¹ * (Y v.1 + t • (1 : Matrix (Fin (m v.1)) (Fin (m v.1)) ℂ))) v.2.2 v.2.1) P
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun v => ?_)
    exact (continuous_const.matrix_mul (continuous_const.add (continuous_id.smul continuous_const))).matrix_elem _ _
  have hf : Tendsto (fun t : ℂ => ‖P' (fun b => Y b + t • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ))‖) (𝓝[≠] (0:ℂ))
      (𝓝 ‖P' (fun b => Y b + (0:ℂ) • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ))‖) :=
    ((continuous_norm.comp hcont).tendsto 0).mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun t : ℂ => C * ((r : ℝ) * La + ‖t‖) ^ (∑ b, ∑ i, a b i)) (𝓝[≠] (0:ℂ))
      (𝓝 (C * ((r : ℝ) * La + ‖(0:ℂ)‖) ^ (∑ b, ∑ i, a b i))) :=
    ((((continuous_const.add continuous_norm).pow _).const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto hf hg (hev.mono fun t ht => hbound t ht)
  have hP0 : P' (fun b => Y b + (0:ℂ) • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)) = evalFr P X := by
    show evalFr P _ = _
    congr 1
    funext b
    show (S b)⁻¹ * (S b * X b + (0:ℂ) • (1 : Matrix (Fin (m b)) (Fin (m b)) ℂ)) = X b
    rw [zero_smul, add_zero, ← Matrix.mul_assoc, nonsing_inv_mul _ (hSdet b), Matrix.one_mul]
  rw [hP0, norm_zero, add_zero] at hlim
  rw [h0]
  exact hlim
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open NumberField IsDedekindDomain IsLocalRing Matrix
open scoped nonZeroDivisors ComplexOrder
section Gram
variable {K : Type} [Field K] [NumberField K] {B : Type} {m : B → ℕ} {g : ℕ}
theorem gramBlock_eq (e : (Σ b, Fin (m b)) ≃ Fin g) (U : Matrix (Fin g) (Fin g) K) (H : Matrix (Fin g) (Fin g) ℂ)
    (σ : K →+* ℂ) (b : B) :
    gramBlock e U H σ b = (((U.map σ).submatrix (fun j => e ⟨b, j⟩) id)ᵀ)ᴴ * H *
      ((U.map σ).submatrix (fun j => e ⟨b, j⟩) id)ᵀ := by
  rw [Matrix.mul_assoc]
  ext j j'
  simp [gramBlock, Matrix.mul_apply, dotProduct, mulVec, ReciprocityTheory.MultiplicativeHeights.embVec]
end Gram
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open NumberField IsDedekindDomain IsLocalRing Matrix
open scoped nonZeroDivisors ComplexOrder
section Gram
variable {K : Type} [Field K] [NumberField K] {B : Type} {m : B → ℕ} {g : ℕ}
theorem gramBlock_posDef (e : (Σ b, Fin (m b)) ≃ Fin g) (U : Matrix (Fin g) (Fin g) K)
    (H : Matrix (Fin g) (Fin g) ℂ) (σ : K →+* ℂ) (b : B) (hH : H.PosDef) (hU : U.det ≠ 0) :
    (gramBlock e U H σ b).PosDef := by
  classical
  rw [gramBlock_eq]
  refine hH.conjTranspose_mul_mul_same ?_
  rw [Matrix.mulVec_injective_iff]
  have hdet : (U.map σ).det ≠ 0 := by
    rw [show U.map σ = σ.mapMatrix U from rfl, ← RingHom.map_det]
    exact (map_ne_zero σ).mpr hU
  have hli : LinearIndependent ℂ (U.map σ).row :=
    Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hinj : Function.Injective (fun j : Fin (m b) => e ⟨b, j⟩) := fun j j' h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
  exact hli.comp _ hinj
end Gram
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open NumberField IsDedekindDomain IsLocalRing Matrix
open scoped nonZeroDivisors ComplexOrder
theorem dot_basis_vector_diag {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (j : Fin k) :
    star ((1 : Matrix (Fin k) (Fin k) ℂ) j) ⬝ᵥ (M *ᵥ (1 : Matrix (Fin k) (Fin k) ℂ) j) = M j j := by
  simp [dotProduct, mulVec, Matrix.one_apply]
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open NumberField IsDedekindDomain IsLocalRing Matrix
open scoped nonZeroDivisors ComplexOrder
section Gram
variable {K : Type} [Field K] [NumberField K] {B : Type} {m : B → ℕ} {g : ℕ}
theorem hermitian_form_gramBlock_basis (e : (Σ b, Fin (m b)) ≃ Fin g) (U : Matrix (Fin g) (Fin g) K) (H : Matrix (Fin g) (Fin g) ℂ)
    (σ : K →+* ℂ) (b : B) (j : Fin (m b)) :
    ReciprocityTheory.MultiplicativeHeights.hq (gramBlock e U H σ b) ((1 : Matrix (Fin (m b)) (Fin (m b)) ℂ) j) =
      ReciprocityTheory.MultiplicativeHeights.hq H (ReciprocityTheory.MultiplicativeHeights.embVec σ (U (e ⟨b, j⟩))) := by
  simp only [ReciprocityTheory.MultiplicativeHeights.hq, dot_basis_vector_diag]
  rfl
end Gram
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open MvPolynomial IsLocalRing
section Subst
variable {B : Type} {m : B → ℕ}
theorem bind₁_eq_self_of {σ R : Type} [CommSemiring R] (f : σ → MvPolynomial σ R) (hf : ∀ v, f v = X v)
    (P : MvPolynomial σ R) : bind₁ f P = P := by
  rw [show f = X from funext hf, bind₁_X_left]
  rfl
end Subst
end Formalism.L2.LamCM
end
end
section
noncomputable section
namespace Formalism.L2.LamCM
open MvPolynomial IsLocalRing
section Subst
variable {B : Type} {m : B → ℕ}
theorem substFr_one {R : Type} [CommRing R] (P : MvPolynomial (FrVar m) R) :
    substFr (fun b => (1 : Matrix (Fin (m b)) (Fin (m b)) R)) P = P := by
  unfold substFr
  apply bind₁_eq_self_of
  rintro ⟨b, i, k⟩
  simp [Matrix.one_apply]
end Subst
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem coeff_bind_scale {σ : Type} [Fintype σ] (c : ℂ) (P : MvPolynomial σ ℂ) (μ : σ →₀ ℕ) :
    MvPolynomial.coeff μ (MvPolynomial.bind₁ (fun v => MvPolynomial.C c * MvPolynomial.X v) P) =
      c ^ (∑ v, μ v) * MvPolynomial.coeff μ P := by
  classical
  refine MvPolynomial.induction_on' P (fun ν b => ?_) (fun p q hp hq => ?_)
  · rw [MvPolynomial.bind₁_monomial]
    have hprod : ∏ i ∈ ν.support, (MvPolynomial.C c * MvPolynomial.X i) ^ ν i =
        MvPolynomial.C (c ^ (∑ v, ν v)) * MvPolynomial.monomial ν (1 : ℂ) := by
      rw [← MvPolynomial.prod_X_pow_eq_monomial]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
      congr 3
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
    rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · simp
  · simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem degree_of_scale {σ : Type} [Fintype σ] (P Δ : MvPolynomial σ ℂ) (n : ℕ) (x0 : σ → ℂ)
    (hx0 : MvPolynomial.eval x0 Δ ≠ 0)
    (h : ∀ x, MvPolynomial.eval x Δ ≠ 0 → MvPolynomial.eval (fun v => 2 * x v) P = 2 ^ n * MvPolynomial.eval x P) :
    ∀ μ : σ →₀ ℕ, MvPolynomial.coeff μ P ≠ 0 → ∑ v, μ v = n := by
  intro μ hμ
  set Q := MvPolynomial.bind₁ (fun v => MvPolynomial.C (2 : ℂ) * MvPolynomial.X v) P -
    MvPolynomial.C ((2 : ℂ) ^ n) * P with hQ
  have hevQ : ∀ x, MvPolynomial.eval x (Δ * Q) = 0 := by
    intro x
    rw [map_mul]
    by_cases hx : MvPolynomial.eval x Δ = 0
    · rw [hx, zero_mul]
    · rw [hQ, map_sub, eval_bind₁']
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [h x hx, sub_self, mul_zero]
  have hΔQ : Δ * Q = 0 := MvPolynomial.funext fun x => by rw [hevQ x, map_zero]
  have hΔ : Δ ≠ 0 := by
    intro h0
    apply hx0
    rw [h0, map_zero]
  have hQ0 : Q = 0 := (mul_eq_zero.mp hΔQ).resolve_left hΔ
  have hc := congrArg (MvPolynomial.coeff μ) hQ0
  rw [hQ, MvPolynomial.coeff_sub, coeff_bind_scale, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero,
    sub_eq_zero] at hc
  have h2 : (2 : ℂ) ^ (∑ v, μ v) = 2 ^ n := mul_right_cancel₀ hμ hc
  have h3 : ((2 ^ (∑ v, μ v) : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
    push_cast
    exact h2
  exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h3)
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem evalFr_matOf {B : Type} {m : B → ℕ} (P : MvPolynomial (FrVar m) ℂ) (x : FrVar m → ℂ) :
    evalFr P (matOf x) = MvPolynomial.eval x P := rfl
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem smul_one_blockTriangular {n : ℕ} (c : ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ)).BlockTriangular id := by
  intro i j hij
  have h : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  simp [Matrix.one_apply_ne h]
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem evalFr_two_smul {B : Type} [Fintype B] [DecidableEq B] {m : B → ℕ} (a : ∀ b, Fin (m b) → ℕ)
    (P : MvPolynomial (FrVar m) ℂ) (heq : IsEquiv a P) (X : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (hX : ∀ b, (X b).det ≠ 0) :
    evalFr P (fun b => (2 : ℂ) • X b) = 2 ^ (∑ b, ∑ i, a b i) * evalFr P X := by
  classical
  have key : ∀ s : Finset B, evalFr P (fun b => if b ∈ s then (2 : ℂ) • X b else X b) =
      2 ^ (∑ b ∈ s, ∑ i, a b i) * evalFr P X := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro b0 s hb0 ih
      have hupd : (fun b => if b ∈ insert b0 s then (2 : ℂ) • X b else X b) =
          Function.update (fun b => if b ∈ s then (2 : ℂ) • X b else X b) b0
            ((if b0 ∈ s then (2 : ℂ) • X b0 else X b0) * ((2 : ℂ) • (1 : Matrix (Fin (m b0)) (Fin (m b0)) ℂ))) := by
        funext b
        by_cases h : b = b0
        · subst h
          simp [hb0]
        · simp [h]
      have hdet : ∀ b', (if b' ∈ s then (2 : ℂ) • X b' else X b').det ≠ 0 := by
        intro b'
        by_cases h : b' ∈ s
        · simp only [h, if_true, Matrix.det_smul]
          exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (hX b')
        · simp only [h, if_false]
          exact hX b'
      have h2 : ((2 : ℂ) • (1 : Matrix (Fin (m b0)) (Fin (m b0)) ℂ)).det ≠ 0 := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact pow_ne_zero _ two_ne_zero
      have htri : ReciprocityTheory.MultiplicativeHeights.triChar (a b0) ((2 : ℂ) • (1 : Matrix (Fin (m b0)) (Fin (m b0)) ℂ)) =
          2 ^ (∑ i, a b0 i) := by
        unfold ReciprocityTheory.MultiplicativeHeights.triChar
        simp [Finset.prod_pow_eq_pow_sum]
      rw [hupd, heq _ b0 _ hdet h2 (smul_one_blockTriangular 2), ih, Finset.sum_insert hb0, pow_add, htri]
      ring
  simpa using key Finset.univ
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
private theorem eval_scale_of_degree {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (n : ℕ)
    (h : ∀ μ : σ →₀ ℕ, MvPolynomial.coeff μ P ≠ 0 → ∑ v, μ v = n) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (fun v => c * x v) P = c ^ n * MvPolynomial.eval x P := by
  have hb : MvPolynomial.bind₁ (fun v => MvPolynomial.C c * MvPolynomial.X v) P = MvPolynomial.C (c ^ n) * P := by
    ext μ
    rw [coeff_bind_scale, MvPolynomial.coeff_C_mul]
    by_cases hμ : MvPolynomial.coeff μ P = 0
    · simp [hμ]
    · rw [h μ hμ]
  have h1 := eval_bind₁' (fun v => MvPolynomial.C c * MvPolynomial.X v) x P
  rw [hb] at h1
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
  exact h1.symm
end Formalism.L2.LamCM
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Formalism.L2.LamCM
theorem subst_homogeneous : SubstHomog := by
  unfold SubstHomog
  intro B _ _ m a P U heq μ hμ
  classical
  set N := ∑ b, ∑ i, a b i with hN
  set Δ : MvPolynomial (FrVar m) ℂ :=
    ∏ b, (Matrix.of fun k i => (MvPolynomial.X (⟨b, (i, k)⟩ : FrVar m) : MvPolynomial (FrVar m) ℂ)).det with hΔ
  have hevΔ : ∀ x : FrVar m → ℂ, MvPolynomial.eval x Δ = ∏ b, (matOf x b).det := by
    intro x
    rw [hΔ, map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [RingHom.map_det]
    congr 1
    ext k i
    simp [matOf]
  have hP : ∀ ν : FrVar m →₀ ℕ, MvPolynomial.coeff ν P ≠ 0 → ∑ v, ν v = N := by
    refine degree_of_scale P Δ N (fun v => if v.2.1 = v.2.2 then 1 else 0) ?_ ?_
    · rw [hevΔ]
      refine Finset.prod_ne_zero_iff.mpr fun b _ => ?_
      have h1 : matOf (fun v : FrVar m => if v.2.1 = v.2.2 then (1 : ℂ) else 0) b = 1 := by
        ext k i
        by_cases h : k = i
        · subst h
          simp [matOf]
        · simp [matOf, Matrix.one_apply_ne h, Ne.symm h]
      rw [h1, Matrix.det_one]
      exact one_ne_zero
    · intro x hx
      rw [hevΔ] at hx
      have hXd : ∀ b, (matOf x b).det ≠ 0 := fun b => Finset.prod_ne_zero_iff.mp hx b (Finset.mem_univ _)
      rw [← evalFr_matOf, ← evalFr_matOf]
      have h1 : matOf (fun v => 2 * x v) = fun b => (2 : ℂ) • matOf x b := by
        funext b
        ext k i
        simp [matOf]
      rw [h1]
      exact evalFr_two_smul a P heq (matOf x) hXd
  refine degree_of_scale (substFr U P) 1 N (fun _ => 0) (by simp) ?_ μ hμ
  intro x _
  unfold substFr
  rw [eval_bind₁', eval_bind₁']
  have hlin : ∀ v : FrVar m, MvPolynomial.eval (fun w => 2 * x w)
      (∑ j, MvPolynomial.C (U v.1 j v.2.2) * MvPolynomial.X (⟨v.1, (v.2.1, j)⟩ : FrVar m)) =
      2 * MvPolynomial.eval x (∑ j, MvPolynomial.C (U v.1 j v.2.2) * MvPolynomial.X (⟨v.1, (v.2.1, j)⟩ : FrVar m)) := by
    intro v
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hlin]
  exact eval_scale_of_degree P N hP 2 _
end Formalism.L2.LamCM
end
end
section
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
namespace GlobalTheory
theorem cmLowerBound_of_coeffBound :
    (∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (ℓ : Fin x.P.g → MLine K) (U : Matrix (Fin x.P.g) (Fin x.P.g) K) (H : (K →+* ℂ) → Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (La logOm : ℝ) (V : Type) [Fintype V] (c : V → Fin x.P.g) (G : MvPolynomial V K) (μ : V →₀ ℕ) (n : ℕ) (S : (K →+* ℂ) → ℝ) (Rr : ℝ), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → (∀ j, (ℓ j).Good) → U.det ≠ 0 → 1 ≤ La → (∀ σ, (H σ).PosDef) → (∀ σ, abelian₂.n σ = Real.sqrt (H σ).det.re) → (∀ p : HeightOneSpectrum (𝓞 K), ∃ (cd : K) (cl : Fin x.P.g → K), IsLocGen p cd abelian₂.I ∧ (∀ j, IsLocGen p (cl j) (ℓ j).I) ∧ p.valuation K ((∏ j, cl j) * U.det) ≤ p.valuation K cd) → (∀ σ j, ReciprocityTheory.MultiplicativeHeights.hq (H σ) (ReciprocityTheory.MultiplicativeHeights.embVec σ (U j)) ≤ (La * (ℓ j).n σ) ^ 2) → (∀ j, (ℓ j).ndeg = logOm / 2) → MvPolynomial.coeff μ G ≠ 0 → MvPolynomial.coeff μ G ∈ (lineNN T.dual ℓ c μ n).I → (∀ σ, 0 < S σ) → 0 < Rr → (∀ (σ : K →+* ℂ) (z : V → ℂ), (∀ v, ‖z v‖ * (ℓ (c v)).n σ ≤ 1) → ‖MvPolynomial.eval z (MvPolynomial.map σ G)‖ * T.dual.n σ ^ n ≤ S σ * Rr ^ (∑ v, μ v)) → - ((pDeg logOm + (1 / 2) * Real.log La) * ((∑ v, (μ v : ℝ)) + (x.P.g : ℝ) * n)) - (∑ v, (μ v : ℝ)) * Real.log Rr ≤ (∑ σ : K →+* ℂ, Real.log (S σ)) / (Module.finrank ℚ K : ℝ)) → ReciprocityTheory.MultiplicativeHeights.LemmaHStatement → ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (B : Type) [Fintype B] [DecidableEq B] (m : B → ℕ) (e : (Σ b, Fin (m b)) ≃ Fin x.P.g) (ℓ : Fin x.P.g → MLine K) (U : Matrix (Fin x.P.g) (Fin x.P.g) K) (G : MvPolynomial (FrVar m) K) (a : ∀ b, Fin (m b) → ℕ) (n r : ℕ) (La logOm : ℝ) (S : (K →+* ℂ) → ℝ), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → (∀ j, (ℓ j).Good) → (∀ j, (ℓ j).ndeg = logOm / 2) → U.det ≠ 0 → G ≠ 0 → 1 ≤ La → 1 ≤ r → (∀ b, m b ≤ r) → (∀ σ, 0 < S σ) → (∀ p, Step5Loc e T.dual abelian₂ ℓ U G n p) → (∀ σ, Step5Arch e T.dual abelian₂ ℓ U G a n La (S σ) σ) → - ((pDeg logOm + (1 / 2) * Real.log La) * (((∑ b, ∑ i, a b i : ℕ) : ℝ) + (x.P.g : ℝ) * n)) - ((∑ b, ∑ i, a b i : ℕ) : ℝ) * Real.log ((r : ℝ) * La) ≤ (∑ σ : K →+* ℂ, Real.log (S σ)) / (Module.finrank ℚ K : ℝ) := by
  intro hLK hH K _ _ x T abelian₂ B _ _ m e ℓ U G a n r La logOm S hT hLam hloc harch hℓ hℓdeg hU hG hLa hr hmr hS hS5L hS5A
  classical
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hG
  have hTd : T.dual.Good := (degree_algebraic K T T hT hT).2.2.1
  obtain ⟨σ₀⟩ : Nonempty (K →+* ℂ) := inferInstance

  have hsum : ∑ v, μ v = ∑ b, ∑ i, a b i := by
    obtain ⟨H₀, -, -, -, heq, -⟩ := hS5A σ₀
    refine subst_homogeneous B m a (MvPolynomial.map σ₀ G) (fun _ => 1) heq μ ?_
    rw [substFr_one, MvPolynomial.coeff_map]
    exact (map_ne_zero σ₀).mpr hμ
  unfold Step5Arch at hS5A
  choose Hs hHs using hS5A
  have hRr : (0 : ℝ) < (r : ℝ) * La := mul_pos (Nat.cast_pos.mpr hr) (by linarith)

  have hmem : MvPolynomial.coeff μ G ∈ (lineNN T.dual ℓ (fun v : FrVar m => e ⟨v.1, v.2.2⟩) μ n).I := by
    refine coeff_mem_of_local K x.P.g ℓ T.dual (FrVar m) _ μ n _ hTd hℓ fun p => ?_
    obtain ⟨t, cd, cl, ht, hcd, hcl, hv, V, K', _, _, _, _, _, _, f, Ub, hVc, hfin, hind, hUb, hclUb, hW⟩ := hS5L p
    refine ⟨t, cl, ht, hcl, ?_⟩
    have htn : t ^ n ≠ 0 := pow_ne_zero _ ht.1
    have hftn : f (t ^ n) ≠ 0 := (map_ne_zero f).mpr htn
    obtain ⟨w, hw⟩ := coeff_integral_local V K' B m (MvPolynomial.map f G) Ub (fun b j => f (cl (e ⟨b, j⟩)))
      (f (t ^ n)) hVc hfin hftn hUb hclUb hW μ
    have hrange : f (MvPolynomial.coeff μ G * (∏ v : FrVar m, cl (e ⟨v.1, v.2.2⟩) ^ μ v) / t ^ n) ∈
        Set.range (algebraMap V K') := by
      refine ⟨w, ?_⟩
      rw [map_div₀, map_mul, map_prod]
      simp only [map_pow]
      rw [← map_pow f t n, ← MvPolynomial.coeff_map, hw, mul_div_cancel_left₀ _ hftn]
    have h1 := (hind _).mp hrange
    calc p.valuation K (MvPolynomial.coeff μ G * ∏ v : FrVar m, cl (e ⟨v.1, v.2.2⟩) ^ μ v)
        = p.valuation K (MvPolynomial.coeff μ G * (∏ v : FrVar m, cl (e ⟨v.1, v.2.2⟩) ^ μ v) / t ^ n) *
            p.valuation K (t ^ n) := by
          rw [← map_mul, div_mul_cancel₀ _ htn]
      _ ≤ p.valuation K (t ^ n) := mul_le_of_le_one_left' h1

  have harch' : ∀ (σ : K →+* ℂ) (z : FrVar m → ℂ),
      (∀ v, ‖z v‖ * (ℓ ((fun v : FrVar m => e ⟨v.1, v.2.2⟩) v)).n σ ≤ 1) →
      ‖MvPolynomial.eval z (MvPolynomial.map σ G)‖ * T.dual.n σ ^ n ≤ S σ * ((r : ℝ) * La) ^ (∑ v, μ v) := by
    intro σ z hz
    obtain ⟨hpd, -, hbd, heq, hY⟩ := hHs σ
    have hTn : 0 < T.dual.n σ ^ n := pow_pos (hTd.2 σ) n
    have hA := ArchTie_of hH B m a (MvPolynomial.map σ G) (fun b => gramBlock e U (Hs σ) σ b) (fun _ => 1)
      (fun b j => (ℓ (e ⟨b, j⟩)).n σ) (S σ / T.dual.n σ ^ n) La r
      (fun b => gramBlock_posDef e U (Hs σ) σ b hpd hU) heq
      (fun X hX => by rw [le_div_iff₀ hTn]; exact hY X hX)
      (fun b j => (hℓ _).2 σ) (by linarith) hmr
      (fun b j => (hermitian_form_gramBlock_basis e U (Hs σ) σ b j).le.trans (hbd _)) z hz
    rw [substFr_one] at hA
    rw [hsum]
    calc ‖MvPolynomial.eval z (MvPolynomial.map σ G)‖ * T.dual.n σ ^ n
        ≤ S σ / T.dual.n σ ^ n * ((r : ℝ) * La) ^ (∑ b, ∑ i, a b i) * T.dual.n σ ^ n :=
          mul_le_mul_of_nonneg_right hA hTn.le
      _ = S σ * ((r : ℝ) * La) ^ (∑ b, ∑ i, a b i) := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTn.ne']
  unfold Step5Loc at hS5L
  have key := hLK K x T abelian₂ ℓ U Hs La logOm (FrVar m) (fun v => e ⟨v.1, v.2.2⟩) G μ n S ((r : ℝ) * La)
    hT hLam hloc harch hℓ hU hLa (fun σ => (hHs σ).1) (fun σ => (hHs σ).2.1)
    (fun p => by
      obtain ⟨t, cd, cl, ht, hcd, hcl, hv, -⟩ := hS5L p
      exact ⟨cd, cl, hcd, hcl, hv⟩)
    (fun σ j => (hHs σ).2.2.1 j) hℓdeg hμ hmem hS hRr harch'
  have hc : (∑ v, (μ v : ℝ)) = ((∑ b, ∑ i, a b i : ℕ) : ℝ) := by
    rw [← hsum, Nat.cast_sum]
  rw [hc] at key
  exact key
end GlobalTheory
end
section
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cmPoint_lower_bound_of_coefficient_bound : (∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (ℓ : Fin x.P.g → MLine K) (U : Matrix (Fin x.P.g) (Fin x.P.g) K) (H : (K →+* ℂ) → Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (La logOm : ℝ) (V : Type) [Fintype V] (c : V → Fin x.P.g) (G : MvPolynomial V K) (μ : V →₀ ℕ) (n : ℕ) (S : (K →+* ℂ) → ℝ) (Rr : ℝ), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → (∀ j, (ℓ j).Good) → U.det ≠ 0 → 1 ≤ La → (∀ σ, (H σ).PosDef) → (∀ σ, abelian₂.n σ = Real.sqrt (H σ).det.re) → (∀ p : HeightOneSpectrum (𝓞 K), ∃ (cd : K) (cl : Fin x.P.g → K), IsLocGen p cd abelian₂.I ∧ (∀ j, IsLocGen p (cl j) (ℓ j).I) ∧ p.valuation K ((∏ j, cl j) * U.det) ≤ p.valuation K cd) → (∀ σ j, ReciprocityTheory.MultiplicativeHeights.hq (H σ) (ReciprocityTheory.MultiplicativeHeights.embVec σ (U j)) ≤ (La * (ℓ j).n σ) ^ 2) → (∀ j, (ℓ j).ndeg = logOm / 2) → MvPolynomial.coeff μ G ≠ 0 → MvPolynomial.coeff μ G ∈ (lineNN T.dual ℓ c μ n).I → (∀ σ, 0 < S σ) → 0 < Rr → (∀ (σ : K →+* ℂ) (z : V → ℂ), (∀ v, ‖z v‖ * (ℓ (c v)).n σ ≤ 1) → ‖MvPolynomial.eval z (MvPolynomial.map σ G)‖ * T.dual.n σ ^ n ≤ S σ * Rr ^ (∑ v, μ v)) → - ((pDeg logOm + (1 / 2) * Real.log La) * ((∑ v, (μ v : ℝ)) + (x.P.g : ℝ) * n)) - (∑ v, (μ v : ℝ)) * Real.log Rr ≤ (∑ σ : K →+* ℂ, Real.log (S σ)) / (Module.finrank ℚ K : ℝ)) → ReciprocityTheory.MultiplicativeHeights.LemmaHStatement → ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (B : Type) [Fintype B] [DecidableEq B] (m : B → ℕ) (e : (Σ b, Fin (m b)) ≃ Fin x.P.g) (ℓ : Fin x.P.g → MLine K) (U : Matrix (Fin x.P.g) (Fin x.P.g) K) (G : MvPolynomial (FrVar m) K) (a : ∀ b, Fin (m b) → ℕ) (n r : ℕ) (La logOm : ℝ) (S : (K →+* ℂ) → ℝ), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → (∀ j, (ℓ j).Good) → (∀ j, (ℓ j).ndeg = logOm / 2) → U.det ≠ 0 → G ≠ 0 → 1 ≤ La → 1 ≤ r → (∀ b, m b ≤ r) → (∀ σ, 0 < S σ) → (∀ p, Step5Loc e T.dual abelian₂ ℓ U G n p) → (∀ σ, Step5Arch e T.dual abelian₂ ℓ U G a n La (S σ) σ) → - ((pDeg logOm + (1 / 2) * Real.log La) * (((∑ b, ∑ i, a b i : ℕ) : ℝ) + (x.P.g : ℝ) * n)) - ((∑ b, ∑ i, a b i : ℕ) : ℝ) * Real.log ((r : ℝ) * La) ≤ (∑ σ : K →+* ℂ, Real.log (S σ)) / (Module.finrank ℚ K : ℝ) := by
  first | exact @GlobalTheory.cmLowerBound_of_coeffBound | exact GlobalTheory.cmLowerBound_of_coeffBound | (intros; apply GlobalTheory.cmLowerBound_of_coeffBound <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
theorem solution :
    ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K) (B : Type) [Fintype B] [DecidableEq B] (m : B → ℕ) (e : (Σ b, Fin (m b)) ≃ Fin x.P.g) (ℓ : Fin x.P.g → MLine K) (U : Matrix (Fin x.P.g) (Fin x.P.g) K) (G : MvPolynomial (FrVar m) K) (a : ∀ b, Fin (m b) → ℕ) (n r : ℕ) (La logOm : ℝ) (S : (K →+* ℂ) → ℝ), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → (∀ j, (ℓ j).Good) → (∀ j, (ℓ j).ndeg = logOm / 2) → U.det ≠ 0 → G ≠ 0 → 1 ≤ La → 1 ≤ r → (∀ b, m b ≤ r) → (∀ σ, 0 < S σ) → (∀ p, Step5Loc e T.dual abelian₂ ℓ U G n p) → (∀ σ, Step5Arch e T.dual abelian₂ ℓ U G a n La (S σ) σ) → - ((pDeg logOm + (1 / 2) * Real.log La) * (((∑ b, ∑ i, a b i : ℕ) : ℝ) + (x.P.g : ℝ) * n)) - ((∑ b, ∑ i, a b i : ℕ) : ℝ) * Real.log ((r : ℝ) * La) ≤ (∑ σ : K →+* ℂ, Real.log (S σ)) / (Module.finrank ℚ K : ℝ) := by
  exact GlobalTheory.T.cmPoint_lower_bound_of_coefficient_bound GlobalTheory.T.thetaLine_degree_and_heightLowerBound.2 ReciprocityTheory.MultiplicativeHeights.lemmaH_holds
