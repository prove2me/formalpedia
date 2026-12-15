-- Prove2me | Definitions.hex_87.hex_cb.Def_NCEntropy15
-- name    : NCEntropy15
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:38:19.917037+00:00
-- url     : https://prove2.me/theorems/87cb49b6-f050-5dd9-8d0e-97a38039561b
-- title:
--   A purity estimate with an arbitrary reference
-- statement:
--   A Schmidt expansion bounds the overlap of a pure vector with a retained tensor factor and a reference. The resulting purity estimate on repeated copies gives an entropy bound after smoothing. It controls the mutual information between the chosen factor and its commutant even when the state is entangled across the ports.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PowerResponse, Noncomputability.BlockMask, Noncomputability.PortEntropy, Noncomputability.OverlapCut.

import Definitions.hex_4a.hex_93.Def_NCEntropy14
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/- Noncomputability.PowerResponse -/
section
/-! # Matrix-unit identities for a full string of ordinary masks

Factoring the adjoint action only involves tensor products of observables
and of Kraus operators. The identity therefore holds on every matrix unit
of the input space, including those connecting different strings.
-/
noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels Entropy Smoothing Sharing Finset
open scoped Matrix

variable {I J B K : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq B] {n : ℕ}

def grouped (A : Fin n → KrausChannel ((I × J) × B) (I × B) K) :=
  (branchPower A).reindex (Equiv.refl _) (Equiv.arrowProdEquivProdArrow _ _ _)

set_option maxHeartbeats 700000 in
theorem grouped_entropy (A : Fin n → KrausChannel ((I × J) × B) (I × B) K)
    (ρ : DensityMatrix (((Fin n → I) × (Fin n → J)) × (Fin n → B))) :
    ((grouped A).output ρ).vonNeumann = ((branchPower A).output ρ).vonNeumann := by
  let e : (Fin n → I × B) ≃ (Fin n → I) × (Fin n → B) := Equiv.arrowProdEquivProdArrow _ _ _
  have h : (grouped A).output ρ = ((branchPower A).output ρ).reindex e :=
    densityMatrix_ext _ _ ((branchPower A).reindex_map (Equiv.refl _) e ρ.matrix)
  rw [h, DensityMatrix.reindex_entropy]

theorem response_prod (A : Fin n → KrausChannel ((I × J) × B) (I × B) K)
    (P : Fin n → Matrix B B ℂ) (Q : Matrix (Fin n → B) (Fin n → B) ℂ)
    (eq : ∀ x y, Q x y = ∏ j, P j (x j) (y j))
    (x y : ((Fin n → I) × (Fin n → J)) × (Fin n → B)) (i k : Fin n → I) :
    response (grouped A) Q x y i k = ∏ j, response (A j) (P j)
      ((x.1.1 j,x.1.2 j),x.2 j) ((y.1.1 j,y.1.2 j),y.2 j) (i j) (k j) := by
  simp only [response, grouped, KrausChannel.reindex, Matrix.submatrix_apply,
    branchPower_kraus, eq, star_prod, ← prod_mul_distrib, Fintype.prod_sum]
  rfl

variable {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)

theorem power_response
    (A : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K)
    (act : Implements d e A) (g : Fin n → Flag d) (z : Label (portWidths d n))
    (x y : ((Fin n → I) × (Fin n → J)) × Survival.Rows b n) (i k : Fin n → I) :
    response (grouped (A ∘ g)) (RealPauli.W (portEquiv d e n z)) x y i k =
      if keep (portWidths d n) (flagEquiv d n g) z then
        target (RealPauli.W (portEquiv d e n z)) x y i k else 0 := by
  rw [response_prod _ (fun j => singleW d e (fun t => z (j,t))) _ (port_w d e n z)]
  trans ∏ j, if keep d (g j) (fun t => z (j,t)) then
    target (singleW d e (fun t => z (j,t))) ((x.1.1 j,x.1.2 j),x.2 j)
      ((y.1.1 j,y.1.2 j),y.2 j) (i j) (k j) else 0
  · exact prod_congr rfl fun j _ => act (g j) (fun t => z (j,t)) _ _ _ _
  simp only [Fintype.prod_ite_zero, port_keep, target, port_w,
    funext_iff, forall_and]

end Noncomputability.Mask
end
end

/- Noncomputability.BlockMask -/
section
/-!
# The entropy of independent copies of the flagged mask

Regroup flags and coordinates before computing entropy. The tensor
factorization in this file is used only for the original, unprojected
vector, which is a product over auxiliary copies of the entire block.
-/
noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels Entropy Sharing Smoothing Finset

variable {I J B K : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype K]

def flattenKet (ψ : I × J → EuclideanSpace ℂ B) (z : (I × J) × B) : ℂ := ψ z.1 z.2

theorem flatten_mass (ψ : I × J → EuclideanSpace ℂ B) :
    ∑ z, Complex.normSq (flattenKet ψ z) = mass ψ := by
  simp [mass, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2, Complex.normSq_eq_norm_sq, flattenKet]

theorem flatten_dist (ψ χ : I × J → EuclideanSpace ℂ B) :
    ∑ z, Complex.normSq (flattenKet ψ z - flattenKet χ z) = ∑ z, ‖ψ z - χ z‖ ^ 2 :=
  flatten_mass (ψ - χ)

variable [DecidableEq I] [DecidableEq J]
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (A : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K)

def many (n : ℕ) (g : Flag (portWidths d n)) :=
  grouped (A ∘ (flagEquiv d n).symm g)

set_option maxHeartbeats 700000 in
theorem many_entropy (ψ : I × J → EuclideanSpace ℂ (Word b))
    (hu : ∑ z, Complex.normSq (flattenKet ψ z) = 1) (n : ℕ)
    (hv : ∑ z, Complex.normSq (flattenKet (tensorKet ψ n) z) = 1) :
    (∑ g, weight (portWidths d n) g *
      ((many d A n g).output (pureState (flattenKet (tensorKet ψ n)) hv)).vonNeumann) =
    n * ∑ g, weight d g * ((A g).output (pureState (flattenKet ψ) hu)).vonNeumann := by
  rw [← (flagEquiv d n).sum_comp, ← mean_sum _ (weight_sum d)
    (fun f => ((A f).output (pureState (flattenKet ψ) hu)).vonNeumann)]
  refine sum_congr rfl fun g _ => ?_
  rw [port_weight, many, Equiv.symm_apply_apply, grouped_entropy]
  exact congrArg (_ * ·) (block_entropy (fun j => (A (g j)).output (pureState (flattenKet ψ) hu))
    _ (branchPower_output (A ∘ g) _ _ hu hv (fun _ => rfl)))

end Noncomputability.Mask
end
end

/- Noncomputability.PortEntropy -/
section
/-! # The ordinary mask on an arbitrary number of ports -/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival
set_option synthInstance.maxSize 4096

theorem all_ports {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Mask.Label d ≃+ Survival.Label b 1)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity d e S ≤ 240) (n : ℕ) :
    ∃ U : Dual (portWidths d n) → unitary (Matrix (Rows b n) (Rows b n) ℂ),
      ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b n)),
      let σ := fun g => twirlState U (erase (portWidths d n) g) ρ
      MaskAction (fun x => W (portEquiv d e n x)) ρ σ (keep (portWidths d n)) ∧
      ((b*n : ℕ) : ℝ) - 180*n ≤ ∑ g, weight (portWidths d n) g * (σ g).vonNeumann := by
  exact ordinary_entropy (portWidths d n) (portEquiv d e n) n
    (by rw [Fintype.card_prod,Fintype.card_fin,hc,Nat.mul_comm]) (port_nullity d e small n)

end Noncomputability.Mask
end

/- Noncomputability.OverlapCut -/
section
/-! # The marginal on the left side of the overlap estimate -/
noncomputable section
namespace Noncomputability.Overlap

open scoped Matrix
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

/-- Coefficient matrix across the split IU : JV. -/
def cut (ψ : I × J → EuclideanSpace ℂ (U × V)) : Matrix (I × U) (J × V) ℂ :=
  Matrix.of fun x y => ψ (x.1, y.1) (x.2, y.2)

/-- The IU marginal of the given pure vector. -/
def cutMarginal (ψ : I × J → EuclideanSpace ℂ (U × V)) : Matrix (I × U) (I × U) ℂ :=
  cut ψ * (cut ψ)ᴴ

end Noncomputability.Overlap
end
end

/- Noncomputability.Overlap -/
section
/-! # The finite overlap estimate preceding (3)

The scalar lemma keeps all three Cauchy–Schwarz estimates separate.
For pure vectors the support projection supplies the second array, and
the marginal matrices supply the row, column and rank bounds.
-/
noncomputable section
namespace Noncomputability.Overlap

open Finset
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J]

private theorem cs {Z : Type} [Fintype Z] (f g : Z → ℝ)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) :
    ∑ z, Real.sqrt (f z * g z) ≤ Real.sqrt ((∑ z, f z) * ∑ z, g z) := by
  rw [Real.sqrt_mul (sum_nonneg (fun z _ => hf z))]
  simp_rw [fun z => Real.sqrt_mul (hf z)]
  exact Real.sum_sqrt_mul_sqrt_le _ hf hg

/-- Rectangular coefficient estimate. The two Schmidt distributions can
be subnormalized, and their index sets need not have the same size. -/
theorem scalar (p : I → ℝ) (q : J → ℝ) (a c : I × J → ℝ) {M N R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i ≤ 1) (hq1 : ∑ j, q j ≤ 1)
    (ha : ∀ z, 0 ≤ a z) (hc : ∀ z, 0 ≤ c z) (hc1 : ∀ z, c z ≤ 1)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hrow : ∀ i, ∑ j, a (i,j) ≤ M) (hcol : ∀ j, ∑ i, a (i,j) ≤ N)
    (hR : ∑ z, c z ≤ R) :
    (∑ z : I × J, Real.sqrt (p z.1 * q z.2 * a z * c z)) ^ 2 ≤
      Real.sqrt (M * N * R) := by
  let w (z : I × J) := Real.sqrt (p z.1 * q z.2)
  have hpq (z : I × J) := mul_nonneg (hp z.1) (hq z.2)
  have wa (z : I × J) : 0 ≤ w z * a z := mul_nonneg (Real.sqrt_nonneg _) (ha z)
  have wc (z : I × J) : 0 ≤ w z * c z := mul_nonneg (Real.sqrt_nonneg _) (hc z)
  have rows : ∑ z : I × J, p z.1 * a z ≤ M := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i)).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left hM hp1
  have cols : ∑ z : I × J, q z.2 * a z ≤ N := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (hq j)).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left hN hq1
  have first : ∑ z, w z * a z ≤ Real.sqrt (M * N) := by
    have h := cs (fun z => p z.1 * a z) (fun z => q z.2 * a z)
      (fun z => mul_nonneg (hp z.1) (ha z)) (fun z => mul_nonneg (hq z.2) (ha z))
    refine le_trans ?_ (h.trans (Real.sqrt_le_sqrt (mul_le_mul rows cols
      (sum_nonneg fun z _ => mul_nonneg (hq z.2) (ha z)) hM)))
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    rw [show p z.1 * a z * (q z.2 * a z) = (p z.1 * q z.2) * (a z)^2 by ring,
      Real.sqrt_mul (hpq z), Real.sqrt_sq (ha z)]
  have second : ∑ z, w z * c z ≤ Real.sqrt R := by
    have h := cs (fun z : I × J => p z.1 * q z.2) (fun z => (c z)^2) hpq
      (fun z => sq_nonneg _)
    have hc2 : ∑ z, (c z)^2 ≤ R := (sum_le_sum fun z _ =>
      show c z ^ 2 ≤ c z by rw [sq]; exact mul_le_of_le_one_right (hc z) (hc1 z)).trans hR
    have hw : ∑ z : I × J, p z.1 * q z.2 ≤ 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, ← sum_mul]
      exact (mul_le_of_le_one_right (sum_nonneg fun i _ => hp i) hq1).trans hp1
    refine le_trans ?_ (h.trans (Real.sqrt_le_sqrt
      ((mul_le_of_le_one_left (sum_nonneg fun z _ => sq_nonneg _) hw).trans hc2)))
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    rw [Real.sqrt_mul (hpq z), Real.sqrt_sq (hc z)]
  have pair (z : I × J) : p z.1 * q z.2 * a z * c z = w z * a z * (w z * c z) := by
    rw [show w z * a z * (w z * c z) = (w z)^2 * a z * c z by ring,
      show (w z)^2 = _ from Real.sq_sqrt (hpq z)]
  simp_rw [pair]
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (cs (fun z => w z * a z) (fun z => w z * c z) wa wc) 2).trans ?_
  rw [Real.sq_sqrt (mul_nonneg (sum_nonneg fun z _ => wa z) (sum_nonneg fun z _ => wc z)),
    Real.sqrt_mul (mul_nonneg hM hN)]
  exact mul_le_mul first second (sum_nonneg fun z _ => wc z) (Real.sqrt_nonneg _)

section Projection
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The sum of the diagonal entries of a support projection along any
orthonormal family is bounded by the dimension of the support. -/
theorem projection_sum (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (e : I → E) (he : Orthonormal ℂ e) :
    ∑ i, ‖S.orthogonalProjection (e i)‖^2 ≤ (Module.finrank ℂ S : ℝ) := by
  let b := stdOrthonormalBasis ℂ S
  simp_rw [← b.sum_sq_norm_inner_left]
  rw [sum_comm]
  have each (r : Fin (Module.finrank ℂ S)) :
      ∑ i, ‖⟪S.orthogonalProjection (e i), b r⟫_ℂ‖ ^ 2 ≤ 1 := by
    simp only [Submodule.inner_orthogonalProjection_eq_of_mem_right]
    have h := he.sum_inner_products_le (s := univ) (b r : E)
    rw [show ‖(b r : E)‖ = 1 from b.orthonormal.norm_eq_one r, one_pow] at h
    exact h
  exact (sum_le_sum fun r _ => each r).trans (by simp)

/-- The scalar estimate applied to actual slices of a vector supported
in S. The diagonal array of the projector is computed from S. -/
theorem supported_overlap (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (ψ e : I × J → E) (hs : ∀ z, ψ z ∈ S) (he : Orthonormal ℂ e)
    (p : I → ℝ) (q : J → ℝ) {M N : ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i ≤ 1) (hq1 : ∑ j, q j ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hrow : ∀ i, ∑ j, ‖ψ (i,j)‖ ^ 2 ≤ M)
    (hcol : ∀ j, ∑ i, ‖ψ (i,j)‖ ^ 2 ≤ N) :
    ‖∑ z : I × J, ⟪(Real.sqrt (p z.1 * q z.2) : ℂ) • e z, ψ z⟫_ℂ‖ ^ 2 ≤
      Real.sqrt (M * N * (Module.finrank ℂ S : ℝ)) := by
  let a (z : I × J) := ‖ψ z‖ ^ 2
  let c (z : I × J) := ‖S.orthogonalProjection (e z)‖ ^ 2
  have hc1 (z : I × J) : c z ≤ 1 := by
    have h := S.norm_orthogonalProjection_apply_le (e z)
    rw [he.norm_eq_one] at h
    exact pow_le_one₀ (norm_nonneg _) h
  have bound := scalar p q a c hp hq hp1 hq1 (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) hc1 hM hN hrow hcol (projection_sum S e he)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) bound
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun z _ => ?_)
  have h : ‖⟪e z, ψ z⟫_ℂ‖ ≤ ‖ψ z‖ * ‖S.orthogonalProjection (e z)‖ := by
    have h' := norm_inner_le_norm (𝕜 := ℂ) (S.orthogonalProjection (e z)) (⟨ψ z,hs z⟩ : S)
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right, mul_comm] at h'
    exact h'
  have hpq := mul_nonneg (hp z.1) (hq z.2)
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc _ (a z),
    Real.sqrt_mul hpq, Real.sqrt_mul (show 0 ≤ a z from sq_nonneg _)]
  unfold a c
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Projection

section Marginals
variable {B : Type} [Fintype B]

private theorem diag_le {K : Type} [Fintype K] [DecidableEq K] (A : Matrix K K ℂ) (i : K) :
    ‖A i i‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ K := WithLp.toLp 2 (Pi.single i 1)
  have h := (PiLp.norm_apply_le _ i).trans (Matrix.l2_opNorm_mulVec A x)
  have hx : ‖x‖ = 1 := by simp [x]
  rw [hx, mul_one, show x.ofLp = Pi.single i (1:ℂ) from rfl, Matrix.mulVec_single_one] at h
  exact h

theorem row_bound [DecidableEq I] (ψ : I × J → EuclideanSpace ℂ B) (i : I) :
    ∑ j, ‖ψ (i,j)‖ ^ 2 ≤ ‖leftMarginal ψ‖ := by
  have eq : leftMarginal ψ i i = ((∑ j, ‖ψ (i,j)‖ ^ 2 : ℝ) : ℂ) := by
    simp [leftMarginal, inner_self_eq_norm_sq_to_K]
  have h := diag_le (leftMarginal ψ) i
  rw [eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h

theorem col_bound [DecidableEq J] (ψ : I × J → EuclideanSpace ℂ B) (j : J) :
    ∑ i, ‖ψ (i,j)‖ ^ 2 ≤ ‖rightMarginal ψ‖ := by
  have eq : rightMarginal ψ j j = ((∑ i, ‖ψ (i,j)‖ ^ 2 : ℝ) : ℂ) := by
    simp [rightMarginal, inner_self_eq_norm_sq_to_K]
  have h := diag_le (rightMarginal ψ) j
  rw [eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h

/-- The span of the slices has exactly the rank of the B marginal. -/
theorem rank_support (ψ : I × J → EuclideanSpace ℂ B) :
    (restMarginal ψ).rank = Module.finrank ℂ (Submodule.span ℂ (Set.range ψ)) := by
  classical
  let e := (EuclideanSpace.equiv B ℂ).toLinearEquiv
  rw [restMarginal, Matrix.rank_self_mul_conjTranspose, Matrix.rank_eq_finrank_span_cols,
    ← e.finrank_map_eq (Submodule.span ℂ (Set.range ψ)), Submodule.map_span, ← Set.range_comp]
  rfl

end Marginals

section Schmidt
variable {U V : Type} [Fintype U] [Fintype V]

theorem product_inner (u u' : EuclideanSpace ℂ U) (v v' : EuclideanSpace ℂ V) :
    ⟪productKet u v, productKet u' v'⟫_ℂ = ⟪u,u'⟫_ℂ * ⟪v,v'⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, productKet,
    Pi.star_apply, star_mul, Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype I] [Fintype J] in
theorem product_orthonormal (u : I → EuclideanSpace ℂ U) (v : J → EuclideanSpace ℂ V)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun z : I × J => productKet (u z.1) (v z.2)) := by
  classical
  rw [orthonormal_iff_ite] at hu hv ⊢
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [product_inner, hu, hv]
  by_cases h : i = k <;> by_cases e : j = l <;> simp [h,e]

variable [DecidableEq I] [DecidableEq J]

attribute [local instance 2000] NormedField.toNormedCommRing
  NormedCommRing.toNonUnitalNormedCommRing

/-- Product-vector overlap in Schmidt coordinates, with the actual
operator norms of the two marginal matrices and the rank of the third.
Neither the tested pure vector nor its slices need to be normalized. -/
theorem matrix_overlap (ψ : I × J → EuclideanSpace ℂ (U × V))
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i ≤ 1) (hq1 : ∑ j, q j ≤ 1)
    (u : I → EuclideanSpace ℂ U) (v : J → EuclideanSpace ℂ V)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖∑ z, ⟪schmidtTest p q u v z, ψ z⟫_ℂ‖ ^ 2 ≤
      Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)) := by
  rw [rank_support]
  exact supported_overlap _ ψ _ (fun z => Submodule.subset_span (Set.mem_range_self z))
    (product_orthonormal u v hu hv) p q hp hq hp1 hq1 (norm_nonneg _) (norm_nonneg _)
    (row_bound ψ) (col_bound ψ)

end Schmidt
end Noncomputability.Overlap
end
end

/- Noncomputability.OverlapContraction -/
section
/-! # Contractions against arbitrary orthonormal Schmidt families

The Schmidt families on I and J may be incomplete. Bessel's inequality
and the quadratic form of the marginal control the selected slices.
-/
noncomputable section
namespace Noncomputability.Overlap

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {I J B K H : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype K] [Fintype H]

def contract (a : I → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ B := ∑ i, star (x i) • a i

omit [Fintype B] in
theorem contract_apply (a : I → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I) (b : B) :
    contract a x b = ⟪x, WithLp.toLp 2 (fun i => a i b)⟫_ℂ := by
  simp [contract, WithLp.ofLp_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

theorem contract_bessel (a : I → EuclideanSpace ℂ B)
    (l : K → EuclideanSpace ℂ I) (hl : Orthonormal ℂ l) :
    ∑ k, ‖contract a (l k)‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2, contract_apply]
  rw [sum_comm, sum_comm (f := fun i b => ‖a i b‖ ^ 2)]
  apply sum_le_sum
  intro b _
  have h := hl.sum_inner_products_le (s := univ) (WithLp.toLp 2 (fun i => a i b))
  rw [PiLp.norm_sq_eq_of_L2] at h
  exact h

def coeff (ψ : I × J → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I)
    (y : EuclideanSpace ℂ J) : EuclideanSpace ℂ B :=
  contract (fun j => contract (fun i => ψ (i,j)) x) y

omit [Fintype B] in
theorem coeff_flip (ψ : I × J → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I)
    (y : EuclideanSpace ℂ J) : coeff ψ x y = coeff (ψ ∘ Prod.swap) y x := by
  simp only [coeff, contract, smul_sum, Function.comp_apply, Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

omit [Fintype B] in
theorem coeff_mem (ψ : I × J → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I)
    (y : EuclideanSpace ℂ J) : coeff ψ x y ∈ Submodule.span ℂ (Set.range ψ) := by
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (i,j))))

theorem contract_quadratic (ψ : I × J → EuclideanSpace ℂ B) (x : EuclideanSpace ℂ I) :
    ((∑ j, ‖contract (fun i => ψ (i,j)) x‖ ^ 2 : ℝ) : ℂ) =
      ⟪x, (EuclideanSpace.equiv I ℂ).symm ((leftMarginal ψ).mulVec x)⟫_ℂ := by
  rw [Complex.ofReal_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change _ = ∑ i, (∑ k, (∑ j, ⟪ψ (k,j), ψ (i,j)⟫_ℂ) * x k) * star (x i)
  have cast_norm (v : EuclideanSpace ℂ B) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v,v⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [cast_norm, contract,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  simp [mul_comm, mul_left_comm]

theorem coeff_row [DecidableEq I] (ψ : I × J → EuclideanSpace ℂ B)
    (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1)
    (r : H → EuclideanSpace ℂ J) (hr : Orthonormal ℂ r) :
    ∑ h, ‖coeff ψ x (r h)‖ ^ 2 ≤ ‖leftMarginal ψ‖ := by
  refine (contract_bessel _ r hr).trans ?_
  have h := (norm_inner_le_norm (𝕜 := ℂ) x _).trans
    (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (leftMarginal ψ) x) (norm_nonneg _))
  rw [← contract_quadratic, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), hx, mul_one, one_mul] at h
  exact h

theorem coeff_col [DecidableEq J] (ψ : I × J → EuclideanSpace ℂ B)
    (l : K → EuclideanSpace ℂ I) (hl : Orthonormal ℂ l)
    (y : EuclideanSpace ℂ J) (hy : ‖y‖ = 1) :
    ∑ k, ‖coeff ψ (l k) y‖ ^ 2 ≤ ‖rightMarginal ψ‖ := by
  simp_rw [coeff_flip ψ]
  exact coeff_row _ y hy l hl

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 600000 in
theorem contracted_overlap (ψ : I × J → EuclideanSpace ℂ (U × V))
    (l : K → EuclideanSpace ℂ I) (r : H → EuclideanSpace ℂ J)
    (hl : Orthonormal ℂ l) (hr : Orthonormal ℂ r)
    (p : K → ℝ) (q : H → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i ≤ 1) (hq1 : ∑ j, q j ≤ 1)
    (u : K → EuclideanSpace ℂ U) (v : H → EuclideanSpace ℂ V)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖∑ z, ⟪schmidtTest p q u v z, coeff ψ (l z.1) (r z.2)⟫_ℂ‖ ^ 2 ≤
      Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)) := by
  rw [rank_support]
  exact supported_overlap (Submodule.span ℂ (Set.range ψ))
    (fun z : K × H => coeff ψ (l z.1) (r z.2))
    (fun z => productKet (u z.1) (v z.2))
    (fun z => coeff_mem ψ (l z.1) (r z.2)) (product_orthonormal u v hu hv) p q hp hq hp1 hq1
    (norm_nonneg _) (norm_nonneg _) (fun k => coeff_row ψ (l k) (hl.norm_eq_one k) r hr)
    (fun h => coeff_col ψ l hl (r h) (hr.norm_eq_one h))

end Noncomputability.Overlap
end
end

/- Noncomputability.OverlapSchmidt -/
section
/-! # Schmidt expansion over the nonzero rows of a rotated coefficient matrix -/
noncomputable section
namespace Noncomputability.Overlap

open Finset
open scoped InnerProductSpace Matrix

variable {I U : Type} [Fintype I] [Fintype U]

private theorem contract_gram (A : Matrix I U ℂ) (x y : EuclideanSpace ℂ I) :
    ⟪contract (fun i => WithLp.toLp 2 (A i)) x,
      contract (fun i => WithLp.toLp 2 (A i)) y⟫_ℂ =
      ⟪y, (EuclideanSpace.equiv I ℂ).symm ((A * Aᴴ).mulVec x)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct y, dotProduct]
  change _ = ∑ i, (∑ k, (∑ j, A i j * star (A k j)) * x k) * star (y i)
  simp_rw [contract, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp [mul_left_comm, mul_comm, mul_sum]

private theorem rotate_orthogonal [DecidableEq I] (A : Matrix I U ℂ) (i j : I) (h : i ≠ j) :
    let l := (Matrix.isHermitian_mul_conjTranspose_self A).eigenvectorBasis
    let a := fun t => WithLp.toLp 2 (A t)
    ⟪contract a (l i), contract a (l j)⟫_ℂ = 0 := by
  let g := Matrix.isHermitian_mul_conjTranspose_self A
  dsimp only
  rw [contract_gram, g.mulVec_eigenvectorBasis]
  change ⟪g.eigenvectorBasis j, (g.eigenvalues i) • g.eigenvectorBasis i⟫_ℂ = 0
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    g.eigenvectorBasis.orthonormal.2 h.symm, mul_zero]

set_option maxHeartbeats 550000 in
/-- Schmidt decomposition for any rectangular coefficient table.
No nonzero vector, dimension or full-rank hypothesis is imposed. -/
theorem schmidt (x : EuclideanSpace ℂ (I × U)) (hx : ‖x‖ ≤ 1) :
    ∃ (s : Finset I) (l : s → EuclideanSpace ℂ I) (u : s → EuclideanSpace ℂ U)
      (p : s → ℝ), Orthonormal ℂ l ∧ Orthonormal ℂ u ∧
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i ≤ 1) ∧
        x = ∑ i, (Real.sqrt (p i) : ℂ) • productKet (l i) (u i) := by
  classical
  let A : Matrix I U ℂ := Matrix.of (fun i b => x (i,b))
  let l := (Matrix.isHermitian_mul_conjTranspose_self A).eigenvectorBasis
  let a (i : I) : EuclideanSpace ℂ U := WithLp.toLp 2 (A i)
  let w (i : I) := contract a (l i)
  let s := univ.filter (fun i => w i ≠ 0)
  have hw (i : s) : w i ≠ 0 := (mem_filter.mp i.property).2
  let u (i : s) := ((‖w i‖ : ℂ)⁻¹) • w i
  let p (i : s) := ‖w i‖ ^ 2
  refine ⟨s, fun i => l i, u, p, l.orthonormal.comp _ Subtype.val_injective,
    ⟨fun i => ?_, fun {i j} h => ?_⟩, fun i => sq_nonneg _, ?_, ?_⟩
  · simp [u, norm_smul, hw i]
  · have h' : ⟪w i, w j⟫_ℂ = 0 :=
      rotate_orthogonal A i j (fun e => h (Subtype.ext e))
    simp only [u, inner_smul_left, inner_smul_right, h', mul_zero]
  · have h := contract_bessel a l l.orthonormal
    change ∑ i : s, ‖w i‖ ^ 2 ≤ 1
    refine (sum_attach s (fun i => ‖w i‖ ^ 2)).le.trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans
      (h.trans ?_)
    have hsq : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type] at hsq
    simp_rw [PiLp.norm_sq_eq_of_L2]
    exact hsq
  · have scale (i : s) : (Real.sqrt (p i) : ℂ) • u i = w i := by
      rw [show p i = ‖w i‖ ^ 2 from rfl, Real.sqrt_sq (norm_nonneg _)]
      exact smul_inv_smul₀ (by simp [hw i]) (w i)
    ext z
    rcases z with ⟨i,b⟩
    have h := congrArg (fun t : EuclideanSpace ℂ I => t i)
      (l.sum_repr' (WithLp.toLp 2 (fun k => a k b)))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h
    change ∑ k, ⟪l k, WithLp.toLp 2 (fun k => a k b)⟫_ℂ * l k i = x (i,b) at h
    rw [← h]
    rw [← sum_subset (subset_univ s) (fun k _ hk => by
      have zero : w k = 0 := by simpa [s] using hk
      rw [← contract_apply, show contract a (l k) = 0 from zero]
      simp)]
    rw [← sum_attach s, WithLp.ofLp_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro k _
    rw [← contract_apply]
    change w k b * l k i = (Real.sqrt (p k) : ℂ) * (l k i * u k b)
    have hs := congrArg (fun t : EuclideanSpace ℂ U => t b) (scale k)
    change (Real.sqrt (p k) : ℂ) * u k b = w k b at hs
    rw [← hs]
    ring

end Noncomputability.Overlap
end
end

/- Noncomputability.OverlapFull -/
section
/-! # Operator-norm overlap estimate for any pure vector

The two factors of a product test can be arbitrary bipartite vectors.
Their Schmidt decompositions reduce the estimate to the contracted
slices. Finally, duality and the C*-identity give the marginal bound.
-/
noncomputable section
namespace Noncomputability.Overlap

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

private def conjugate (x : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => star (x i))

private theorem conjugate_norm (x : EuclideanSpace ℂ I) : ‖conjugate x‖ = ‖x‖ := by
  simp [conjugate, PiLp.norm_eq_of_L2]

omit [Fintype I] in
private theorem conjugate_expansion {K : Type} [Fintype K] (p : K → ℝ)
    (x : K → EuclideanSpace ℂ I) :
    conjugate (∑ k, (Real.sqrt (p k) : ℂ) • x k) =
      ∑ k, (Real.sqrt (p k) : ℂ) • conjugate (x k) := by
  ext i
  simp [conjugate, WithLp.ofLp_sum]

section Tests
variable [DecidableEq J] [DecidableEq V]

/-- Overlap with an arbitrary product vector on IU : JV. -/
def amplitude (ψ : I × J → EuclideanSpace ℂ (U × V))
    (x : EuclideanSpace ℂ (I × U)) (y : EuclideanSpace ℂ (J × V)) : ℂ :=
  ⟪x, (cut ψ).toEuclideanLin (conjugate y)⟫_ℂ

private theorem amplitude_term (ψ : I × J → EuclideanSpace ℂ (U × V))
    (l : EuclideanSpace ℂ I) (r : EuclideanSpace ℂ J)
    (u : EuclideanSpace ℂ U) (v : EuclideanSpace ℂ V) :
    amplitude ψ (productKet l u) (productKet r v) = ⟪productKet u v, coeff ψ l r⟫_ℂ := by
  rw [amplitude, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ a : I × U, (∑ b : J × V, ψ (a.1,b.1) (a.2,b.2) *
    star (r b.1 * v b.2)) * star (l a.1 * u a.2)) = _
  simp only [coeff, contract, inner_sum, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, productKet, Pi.star_apply, star_mul,
    Fintype.sum_prod_type, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem amplitude_expansion {K H : Type} [Fintype K] [Fintype H]
    (ψ : I × J → EuclideanSpace ℂ (U × V))
    (l : K → EuclideanSpace ℂ I) (r : H → EuclideanSpace ℂ J)
    (u : K → EuclideanSpace ℂ U) (v : H → EuclideanSpace ℂ V)
    (p : K → ℝ) (q : H → ℝ) (hp : ∀ i, 0 ≤ p i) :
    amplitude ψ (∑ k, (Real.sqrt (p k) : ℂ) • productKet (l k) (u k))
      (∑ h, (Real.sqrt (q h) : ℂ) • productKet (r h) (v h)) =
      ∑ z, ⟪schmidtTest p q u v z, coeff ψ (l z.1) (r z.2)⟫_ℂ := by
  unfold amplitude
  rw [conjugate_expansion, map_sum, Fintype.sum_prod_type]
  simp_rw [sum_inner, inner_sum, map_smul, inner_smul_left, inner_smul_right]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro h _
  rw [schmidtTest, inner_smul_left, ← amplitude_term]
  simp [Real.sqrt_mul (hp k), mul_assoc, amplitude]

variable [DecidableEq I]

/-- Product overlap in arbitrary coordinates, including arbitrary relative
dimensions of the four registers. -/
theorem amplitude_bound (ψ : I × J → EuclideanSpace ℂ (U × V))
    (x : EuclideanSpace ℂ (I × U)) (y : EuclideanSpace ℂ (J × V))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖amplitude ψ x y‖ ^ 2 ≤
      Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)) := by
  obtain ⟨s,l,u,p,hl,hu,hp,hp1,ex⟩ := schmidt x hx
  obtain ⟨t,r,v,q,hr,hv,hq,hq1,ey⟩ := schmidt y hy
  rw [ex, ey, amplitude_expansion ψ l r u v p q hp]
  exact contracted_overlap ψ l r hl hr p q hp hq hp1 hq1 u v hu hv

end Tests

private theorem norm_of_tests (z : EuclideanSpace ℂ I) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : EuclideanSpace ℂ I, ‖x‖ ≤ 1 → ‖⟪x,z⟫_ℂ‖ ^ 2 ≤ M) :
    ‖z‖ ≤ Real.sqrt M := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have e : ‖(‖z‖ : ℂ)⁻¹ • z‖ = 1 := by simp [norm_smul, hp]
  have f := h _ e.le
  have g : ‖⟪(‖z‖ : ℂ)⁻¹ • z, z⟫_ℂ‖ = ‖z‖ := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
      norm_inv, norm_pow]
    change ‖(‖z‖ : ℂ)‖⁻¹ * ‖(‖z‖ : ℂ)‖ ^ 2 = ‖z‖
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  rw [g] at f
  exact (Real.le_sqrt (norm_nonneg _) hM).mpr f

variable [DecidableEq I] [DecidableEq J] [DecidableEq U]

/-- For every pure vector on I,J,U,V, the top eigenvalue of the IU
marginal is bounded by those of I,J and the rank on UV. -/
theorem opNorm_bound (ψ : I × J → EuclideanSpace ℂ (U × V)) :
    ‖cutMarginal ψ‖ ≤
      Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)) := by
  classical
  let M := Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ))
  have h : ‖cut ψ‖ ≤ Real.sqrt M := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro y hy
    apply norm_of_tests _ (Real.sqrt_nonneg _)
    intro x hx
    have hc : conjugate (conjugate y) = y := by ext i; simp [conjugate]
    have f := amplitude_bound ψ x (conjugate y) hx (by rw [conjugate_norm, hy])
    rw [amplitude, hc] at f
    exact f
  have e : ‖cutMarginal ψ‖ = ‖cut ψ‖ ^ 2 := by
    have e' := Matrix.l2_opNorm_conjTranspose_mul_self (cut ψ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at e'
    exact e'.trans (sq _).symm
  rw [e]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (Real.sqrt_nonneg _))

end Noncomputability.Overlap
end
end

/- Noncomputability.IsometricCut -/
section
/-! # Local isometries before the cut in the overlap estimate

The Gram matrix of the slices determines the two untouched marginals
and the rank of the remaining one. All three are unchanged by a local
isometry, even when the output register is larger.
-/

noncomputable section
namespace Noncomputability.Overlap

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {I J B D A C : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq B]

omit [Fintype I] [Fintype J] in
private theorem inner_columns {K : Type} [Fintype K]
    (ψ : I × J → EuclideanSpace ℂ K) (z w : I × J) :
    ⟪ψ z, ψ w⟫_ℂ = ((columns ψ)ᴴ * columns ψ) z w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem isometric_marginals [Fintype D]
    (ψ : I × J → EuclideanSpace ℂ B) (L : Matrix D B ℂ) (hL : Lᴴ * L = 1) :
    let φ := fun z => WithLp.toLp 2 (L *ᵥ (ψ z).ofLp)
    leftMarginal φ = leftMarginal ψ ∧ rightMarginal φ = rightMarginal ψ ∧
      (restMarginal φ).rank = (restMarginal ψ).rank := by
  intro φ
  have col : columns φ = L * columns ψ := by
    ext d z
    rfl
  have gram : (columns φ)ᴴ * columns φ = (columns ψ)ᴴ * columns ψ := by
    rw [col, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL,
      Matrix.one_mul]
  have inner (z w : I × J) : ⟪φ z, φ w⟫_ℂ = ⟪ψ z, ψ w⟫_ℂ := by
    rw [inner_columns, inner_columns ψ, gram]
  refine ⟨?_, ?_, ?_⟩
  · ext i k
    simp only [leftMarginal, Matrix.of_apply, inner]
  · ext j k
    simp only [rightMarginal, Matrix.of_apply, inner]
  · simp only [restMarginal, Matrix.rank_self_mul_conjTranspose]
    rw [← Matrix.rank_conjTranspose_mul_self, gram, Matrix.rank_conjTranspose_mul_self]

variable [Fintype A] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq A]

/-- Apply the overlap bound after any local isometry into a bipartite
register. The right side depends only on the original vector. -/
theorem isometric_bound (ψ : I × J → EuclideanSpace ℂ B)
    (L : Matrix (A × C) B ℂ) (hL : Lᴴ * L = 1) :
    ‖cutMarginal (fun z => WithLp.toLp 2 (L *ᵥ (ψ z).ofLp))‖ ≤
      Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)) := by
  obtain ⟨hl, hr, hk⟩ := isometric_marginals ψ L hL
  rw [← hl, ← hr, ← hk]
  exact opNorm_bound _

end Noncomputability.Overlap
end
end

/- Noncomputability.ReferenceCut -/
section
/-!
# Reference purity across a cut of the purifying vector

The isometry acts on the remaining register B. Tracing its spectator C
and the purifying register J gives the marginal on I × A. Its purity
is at most the operator norm used in the overlap estimate.
-/
noncomputable section
namespace Noncomputability.ReferencePurity
open Finset Purity Overlap
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J B A C : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- Spectral purity is the mean eigenvalue with the eigenvalues as weights. -/
theorem purity_le_norm (ρ : QIT.State B) : (density ρ).purity ≤ ‖ρ.matrix‖ := by
  let τ := density ρ
  have bound (i : B) : τ.weights i ≤ ‖ρ.matrix‖ := by
    have h := ρ.matrix.l2_opNorm_mulVec (ρ.pos.isHermitian.eigenvectorBasis i)
    rw [ρ.pos.isHermitian.mulVec_eigenvectorBasis] at h
    change ‖τ.weights i • ρ.pos.isHermitian.eigenvectorBasis i‖ ≤ _ at h
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (τ.weights_nonneg i),
      ρ.pos.isHermitian.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at h
  calc
    _ = ∑ i, τ.weights i ^ 2 := rfl
    _ ≤ ∑ i, τ.weights i * ‖ρ.matrix‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (bound i) (τ.weights_nonneg i)
    _ = _ := by rw [← sum_mul, τ.weights_sum, one_mul]

/-- The two partial traces agree entrywise for an arbitrary input and
an arbitrary purification in the stated coordinates. -/
theorem factor_matrix (ψ : I × J → EuclideanSpace ℂ B) (ρ : QIT.State (I × B))
    (hρ : ∀ i k u v, ρ.matrix (i,u) (k,v) = ∑ j, ψ (i,j) u * star (ψ (k,j) v))
    (L : Matrix (A × C) B ℂ) (hL : Lᴴ * L = 1) :
    (factorState ρ L hL).matrix = cutMarginal (fun z => WithLp.toLp 2 (L *ᵥ (ψ z).ofLp)) := by
  let X (i : I) : Matrix B J ℂ := fun u j => ψ (i,j) u
  have gram (i k : I) : block ρ.matrix i k = X i * (X k)ᴴ := by
    ext u v : 1
    exact hρ i k u v
  ext ⟨i,a⟩ ⟨k,b⟩ : 1
  change block (factorState ρ L hL).matrix i k a b = _
  rw [factor_block, gram, ← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
  conv_rhs => rw [cutMarginal, Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The overlap bound for the cut marginal controls the purity of
the reference together with the extracted factor. -/
theorem factor_purity (ψ : I × J → EuclideanSpace ℂ B) (ρ : QIT.State (I × B))
    (hρ : ∀ i k u v, ρ.matrix (i,u) (k,v) = ∑ j, ψ (i,j) u * star (ψ (k,j) v))
    (L : Matrix (A × C) B ℂ) (hL : Lᴴ * L = 1) :
    (density (factorState ρ L hL)).purity ≤
      ‖cutMarginal (fun z => WithLp.toLp 2 (L *ᵥ (ψ z).ofLp))‖ := by
  rw [← factor_matrix ψ ρ hρ L hL]
  exact purity_le_norm _

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.JointEntropy -/
section
/-!
# Mask entropy from three input marginals

The same operator norm and rank estimate works for every enclosing
isometry. It bounds the purity before averaging the masks. Taking the
logarithm after the average gives the entropy gain in bits.
-/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Overlap
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

private theorem entropy_gain {F D : Type} [Fintype F] [Fintype D] [DecidableEq D]
    (σ : F → QIT.State D) (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (d n : ℕ) (t : ℝ)
    (h : (2 : ℝ)^d * ∑ f, p f * (Purity.density (σ f)).purity ≤
      2^(180*n) * Real.exp (-t * Real.log 2)) :
    (d : ℝ) - 180*n + t ≤ ∑ f, p f * (σ f).vonNeumann := by
  rw [mul_comm] at h
  have he := Purity.entropy_of_mean_purity p hp hp1 σ
    (show 0 < 2^(180*n) * Real.exp (-t * Real.log 2) / (2 : ℝ)^d by positivity)
    ((le_div_iff₀ (by positivity)).mpr h)
  refine le_trans (le_of_eq ?_) he
  rw [QIT.log2, Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem joint_entropy {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Mask.Label d ≃+ Survival.Label b 1)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity d e S ≤ 240) (n : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ψ : I × J → EuclideanSpace ℂ (Rows b n)) (ρ : QIT.State (I × Rows b n))
    (hρ : ∀ i k u v, ρ.matrix (i,u) (k,v) = ∑ j, ψ (i,j) u * star (ψ (k,j) v))
    (σ : Flag (portWidths d n) → QIT.State (I × Rows b n))
    (act : MaskAction (fun x => W (portEquiv d e n x)) ρ σ (keep (portWidths d n)))
    (t : ℝ) (norm : ‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)
      ≤ Real.exp (-2*t*Real.log 2)) :
    ((b*n : ℕ) : ℝ) - 180*n + t ≤
      ∑ g, weight (portWidths d n) g * (σ g).vonNeumann := by
  let w := portWidths d n
  let a := portEquiv d e n
  let M := Real.exp (-t * Real.log 2)
  have root : Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ *
      ((restMarginal ψ).rank : ℝ)) ≤ M := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le,norm.trans (le_of_eq ?_)⟩
    rw [show M = Real.exp (-t * Real.log 2) from rfl, sq,← Real.exp_add]
    congr 1
    ring
  have capped (S : Finset (Fin n × Ω)) :
      ∃ R : Enclosure (fun x => W (a x)) ρ (fibre (support w) S),
        R.dim ≤ 2^(width w S + 120*n) ∧ R.purity ≤ M := by
    obtain ⟨R,hR,hM⟩ := enclose_with_purity w a S ρ M (fun _ L hL =>
      (factor_purity ψ ρ hρ L hL).trans ((isometric_bound ψ L hL).trans root))
    refine ⟨R,?_,hM⟩
    rw [hR]
    have hn : nullity w a S ≤ 240*n := port_nullity d e small n S
    exact Nat.pow_le_pow_right (by decide) (by omega)
  choose R hR hM using capped
  have hd : Fintype.card (Rows b n) = 2^(b*n) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have count : Fintype.card (Fin n × Ω) = 60*n := by
    rw [Fintype.card_prod,Fintype.card_fin,hc,Nat.mul_comm]
  exact entropy_gain σ (weight w) (weight_nonneg w) (weight_sum w) (b*n) n t
    (reference_bound n (b*n) M _ (pauli_basis w a) ρ σ (weight w) (keep w)
      (support w) (width w) hd count act (survive_le w) R hR hM)

end Noncomputability.Mask
end

/- Noncomputability.PowerPurity -/
section
/-!
# Purity with a reference at arbitrary block length

The block decomposition has 60N components per copy. Their nullities add
over n copies, even if a different subset is selected on each copy. The
overlap estimate holds for every enclosure of the joint input.
-/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Overlap
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

private theorem purity_exponent (b N n : ℕ) (a r : ℝ)
    (h : (2 : ℝ)^(b*n) * r ≤ 2^(180*(N*n)) * Real.exp (-(n : ℝ)*a/2)) :
    r ≤ Real.exp (-(n : ℝ)*(((b : ℝ)-180*N)*Real.log 2 + a/2)) := by
  have two (k : ℕ) : (2 : ℝ)^k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^(b*n) by positivity)
  refine h.trans_eq ?_
  rw [two, two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- The exponent is in nats. The reference and the input can be entangled
across all n copies of the mask. -/
theorem power_purity {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Mask.Label d ≃+ Survival.Label b 1)
    (N : ℕ) (hc : Fintype.card Ω = 60*N) (small : ∀ S, nullity d e S ≤ 240*N) (n : ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ψ : I × J → EuclideanSpace ℂ (Rows b n)) (ρ : QIT.State (I × Rows b n))
    (hρ : ∀ i k u v, ρ.matrix (i,u) (k,v) = ∑ j, ψ (i,j) u * star (ψ (k,j) v))
    (σ : Flag (portWidths d n) → QIT.State (I × Rows b n))
    (act : MaskAction (fun x => W (portEquiv d e n x)) ρ σ (keep (portWidths d n)))
    (a : ℝ) (norm : ‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ * ((restMarginal ψ).rank : ℝ)
      ≤ Real.exp (-(n : ℝ)*a)) :
    ∑ g, weight (portWidths d n) g * (Purity.density (σ g)).purity ≤
      Real.exp (-(n : ℝ)*(((b : ℝ)-180*N)*Real.log 2 + a/2)) := by
  let w := portWidths d n
  let E := portEquiv d e n
  let M := Real.exp (-(n : ℝ)*a/2)
  have root : Real.sqrt (‖leftMarginal ψ‖ * ‖rightMarginal ψ‖ *
      ((restMarginal ψ).rank : ℝ)) ≤ M := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, norm.trans_eq ?_⟩
    unfold M
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have capped (S : Finset (Fin n × Ω)) :
      ∃ R : Enclosure (fun x => W (E x)) ρ (fibre (support w) S),
        R.dim ≤ 2^(width w S + 120*(N*n)) ∧ R.purity ≤ M := by
    obtain ⟨R,hR,hM⟩ := enclose_with_purity w E S ρ M (fun _ L hL =>
      (factor_purity ψ ρ hρ L hL).trans ((isometric_bound ψ L hL).trans root))
    have hn : nullity w E S ≤ 240*(N*n) := by
      rw [port_nullity_eq d e n S]
      refine (Finset.sum_le_sum fun k _ => small (portSet S k)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    refine ⟨R,?_,hM⟩
    rw [hR]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  choose R hR hM using capped
  have hd : Fintype.card (Rows b n) = 2^(b*n) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have count : Fintype.card (Fin n × Ω) = 60*(N*n) := by
    rw [Fintype.card_prod, Fintype.card_fin, hc]
    ring
  exact purity_exponent b N n a _ (reference_bound (N*n) (b*n) M _ (pauli_basis w E)
    ρ σ (weight w) (keep w) (support w) (width w) hd count act (survive_le w) R hR hM)

end Noncomputability.Mask
end

/- Noncomputability.MeasurementStability -/
section
/-!
# Stability of a measurement after a channel

Replace a projection P by its reflection 2P − 1. The reflected Kraus
array has the norm of the input vector. Bounding the two terms of the
difference of expectations by Cauchy–Schwarz gives Lipschitz constant one
for the original probability.
-/
noncomputable section
namespace Noncomputability.Smoothing

open Nonadditivity Channels Entropy
open scoped Matrix InnerProductSpace

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]

/-- Regard the system and Kraus indices as coordinates of one vector. -/
private def stack (X : Matrix O K ℂ) : EuclideanSpace ℂ (O × K) :=
  WithLp.toLp 2 fun z => X z.1 z.2

private theorem inner_stack (X Y : Matrix O K ℂ) :
    ⟪stack X, stack Y⟫_ℂ = (Y * Xᴴ).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rfl

private theorem stack_norm (X : Matrix O K ℂ) :
    ‖stack X‖ ^ 2 = (X * Xᴴ).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, inner_stack]
  rfl

private theorem coeff_norm (N : KrausChannel I O K) (u : I → ℂ) :
    ‖stack (N.pureCoefficients u)‖ = Real.sqrt (∑ i, Complex.normSq (u i)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), stack_norm, ← N.map_rankOne_eq_gram, N.trace_map]
  simp [Matrix.trace, Matrix.vecMulVec_apply, Complex.mul_conj]

private theorem coeff_sub (N : KrausChannel I O K) (u v : I → ℂ) :
    N.pureCoefficients (u - v) = N.pureCoefficients u - N.pureCoefficients v := by
  ext i j
  simp [KrausChannel.pureCoefficients, Matrix.mulVec_sub]

private theorem isometry_norm (R : Matrix O O ℂ) [DecidableEq O] (hR : Rᴴ * R = 1)
    (X : Matrix O K ℂ) : ‖stack (R * X)‖ = ‖stack X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [stack_norm, stack_norm, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul]

variable [DecidableEq O]

private theorem reflection (P : Matrix O O ℂ) (h : P.IsHermitian) (h₂ : P * P = P) :
    (P + P - 1)ᴴ * (P + P - 1) = 1 := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    h.eq, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h₂]
  abel

private theorem reflected (N : KrausChannel I O K) (u : I → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (P : Matrix O O ℂ) :
    (⟪stack (N.pureCoefficients u), stack ((P + P - 1) * N.pureCoefficients u)⟫_ℂ).re =
      2 * (P * (N.output (pureState u hu)).matrix).trace.re - 1 := by
  rw [inner_stack, Matrix.mul_assoc, ← N.map_rankOne_eq_gram]
  change ((P + P - 1) * (N.output (pureState u hu)).matrix).trace.re = _
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_add,
    (N.output (pureState u hu)).normalized, Complex.sub_re, Complex.add_re, Complex.one_re,
    two_mul]

omit [DecidableEq O] in
private theorem inner_bound (x y : EuclideanSpace ℂ (O × K)) :
    (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

/-- The change in any one projected outcome probability is at most
the Euclidean distance of the pure input vectors. -/
theorem measurement_close_one (N : KrausChannel I O K) (u v : I → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ i, Complex.normSq (v i) = 1)
    (P : Matrix O O ℂ) (h : P.IsHermitian) (h₂ : P * P = P) :
    (P * (N.output (pureState u hu)).matrix).trace.re ≤
      (P * (N.output (pureState v hv)).matrix).trace.re +
        Real.sqrt (∑ i, Complex.normSq (u i - v i)) := by
  let R := P + P - 1
  let X (x : I → ℂ) := stack (N.pureCoefficients x)
  let Y (x : I → ℂ) := stack (R * N.pureCoefficients x)
  have hY (x) : ‖Y x‖ = ‖X x‖ := isometry_norm _ (reflection P h h₂) _
  have dx : X u - X v = X (u - v) := by
    unfold X
    rw [coeff_sub]
    rfl
  have dy : Y u - Y v = Y (u - v) := by
    unfold Y
    rw [coeff_sub, Matrix.mul_sub]
    rfl
  have xu : ‖X u‖ = 1 := by unfold X; rw [coeff_norm, hu, Real.sqrt_one]
  have xv : ‖X v‖ = 1 := by unfold X; rw [coeff_norm, hv, Real.sqrt_one]
  have dist : ‖X (u - v)‖ = Real.sqrt (∑ i, Complex.normSq (u i - v i)) :=
    coeff_norm N (u - v)
  have a := inner_bound (X u - X v) (Y u)
  have b := inner_bound (X v) (Y u - Y v)
  rw [inner_sub_left, Complex.sub_re, dx, dist, hY, xu, mul_one] at a
  rw [inner_sub_right, Complex.sub_re, dy, hY, dist, xv, one_mul] at b
  unfold X Y R at a b
  rw [reflected N u hu P] at a
  rw [reflected N v hv P] at b
  linarith only [a, b]

/-- The version with factor two used in the entropy transfer. -/
theorem measurement_close (N : KrausChannel I O K) (u v : I → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ i, Complex.normSq (v i) = 1)
    (P : Matrix O O ℂ) (h : P.IsHermitian) (h₂ : P * P = P) :
    (P * (N.output (pureState u hu)).matrix).trace.re ≤
      (P * (N.output (pureState v hv)).matrix).trace.re +
        2 * Real.sqrt (∑ i, Complex.normSq (u i - v i)) :=
  (measurement_close_one N u v hu hv P h h₂).trans
    (add_le_add le_rfl (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two))

end Noncomputability.Smoothing
end
end

/- Noncomputability.SpectralTail -/
section
/-!
# Entropy from a nearby state of small purity

Keep the eigenvectors of ρ whose weights are at least exp(-t).
This subspace has dimension at most exp(t), so its probability in σ
is controlled by the purity of σ. Outside this subspace every unit
of probability in ρ contributes at least t nats to its entropy.
-/
noncomputable section
namespace Noncomputability.Smoothing
open Nonadditivity.Entropy Finset
open scoped Matrix ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Hilbert–Schmidt Cauchy–Schwarz for a projection and a state, obtained
by expanding the squared length after subtracting a multiple of the state. -/
theorem projection_bound (σ : DensityMatrix D) (P : Matrix D D ℂ)
    (hP : P.IsHermitian) (h₂ : P * P = P) :
    (P * σ.matrix).trace.re ≤ Real.sqrt (P.trace.re * σ.purity) := by
  let a := (P * σ.matrix).trace.re
  let M := (σ.purity : ℂ) • P - (a : ℂ) • σ.matrix
  have hm : M.IsHermitian := by
    simp [Matrix.IsHermitian, M, hP.eq, σ.positive.isHermitian.eq]
  have h := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).1
  rw [hm.eq] at h
  simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, h₂, σ.trace_square_eq_purity,
    Matrix.trace_mul_comm σ.matrix P, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re] at h
  have hs : 0 ≤ σ.purity * (P.trace.re * σ.purity - a^2) := by
    unfold a at *
    convert h using 1
    ring
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp (nonneg_of_mul_nonneg_right hs σ.purity_pos))

private def heavy (ρ : DensityMatrix D) (t : ℝ) (i : D) : ℝ :=
  if Real.exp (-t) ≤ ρ.weights i then 1 else 0

private theorem heavy_count (ρ : DensityMatrix D) (t : ℝ) :
    ∑ i, heavy ρ t i ≤ Real.exp t := by
  calc
    _ ≤ ∑ i, Real.exp t * ρ.weights i := by
      refine sum_le_sum fun i _ => ?_
      unfold heavy
      split
      · rename_i h
        rwa [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)] at h
      · exact mul_nonneg (Real.exp_pos _).le (ρ.weights_nonneg i)
    _ = _ := by rw [← mul_sum, ρ.weights_sum, mul_one]

private theorem entropy_tail (ρ : DensityMatrix D) (t : ℝ) :
    t * (1 - ∑ i, heavy ρ t i * ρ.weights i) ≤ ρ.vonNeumann := by
  rw [← ρ.weights_sum, ← sum_sub_distrib, mul_sum, DensityMatrix.vonNeumann,
    shannon, ← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := ρ.weights_nonneg i
  unfold heavy
  split
  · have hle : ρ.weights i ≤ 1 :=
      (single_le_sum (fun j _ => ρ.weights_nonneg j) (mem_univ i)).trans_eq ρ.weights_sum
    rw [one_mul, sub_self, mul_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hi (Real.log_nonpos hi hle))
  · rename_i h
    rw [zero_mul, sub_zero]
    by_cases hz : ρ.weights i = 0
    · simp [hz]
    have hl := (Real.log_le_iff_le_exp (lt_of_le_of_ne hi (Ne.symm hz))).mpr (lt_of_not_ge h).le
    rw [mul_comm t, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hi

private theorem trace_conj (U : unitary (Matrix D D ℂ)) (A : Matrix D D ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- An explicit spectral test captures all eigenvalues at or above exp(-t). -/
theorem spectral_test (ρ : DensityMatrix D) (t : ℝ) :
    ∃ P : Matrix D D ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace.re ≤ Real.exp t ∧
      t * (1 - (P * ρ.matrix).trace.re) ≤ ρ.vonNeumann := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let A := Matrix.diagonal (fun i => (heavy ρ t i : ℂ))
  let B := Matrix.diagonal (fun i => (ρ.weights i : ℂ))
  have hρ : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U B := ρ.positive.isHermitian.spectral_theorem
  have hA : star A = A := by
    exact (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint (fun i => (heavy ρ t i : ℂ)) from funext fun i => by simp)).eq
  have h₂ : A * A = A := by
    unfold A
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    unfold heavy
    split <;> simp
  refine ⟨Unitary.conjStarAlgAut ℂ _ U A, ?_, ?_, ?_, ?_⟩
  · change star (Unitary.conjStarAlgAut ℂ _ U A) = _
    rw [← map_star, hA]
  · rw [← map_mul, h₂]
  · rw [trace_conj]
    simpa only [A, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re] using heavy_count ρ t
  · rw [hρ, ← map_mul, trace_conj]
    simpa only [A, B, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re] using entropy_tail ρ t

/-- A one-sided error bound on all projective tests suffices. The estimate
does not involve the dimension of the ambient space. -/
theorem entropy_lower (ρ σ : DensityMatrix D) (δ t : ℝ) (ht : 0 ≤ t)
    (close : ∀ P : Matrix D D ℂ, P.IsHermitian → P * P = P →
      (P * ρ.matrix).trace.re ≤ (P * σ.matrix).trace.re + δ) :
    t * (1 - δ - Real.sqrt (Real.exp t * σ.purity)) ≤ ρ.vonNeumann := by
  obtain ⟨P,hP,h₂,hsize,htail⟩ := spectral_test ρ t
  have mass := (projection_bound σ P hP h₂).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsize σ.purity_pos.le))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht) htail
  linarith only [mass, close P hP h₂]

end Noncomputability.Smoothing
end
end

/- Noncomputability.Smoothing -/
section
/-!
# Returning from a nearby input without a dimension penalty

A single spectral test on each original output bounds the entropy below.
Averaging the square-root error costs only the square root of the average
purity. In the rate statement, the original and the nearby input may
depend on the length. Only the original entropy is used on the left.
-/
namespace Noncomputability.Smoothing
open Nonadditivity Entropy Channels Filter Finset

private theorem mean_sqrt {F : Type} [Fintype F] (p x : F → ℝ)
    (hp : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1) (hx : ∀ f, 0 ≤ x f) :
    ∑ f, p f * Real.sqrt (x f) ≤ Real.sqrt (∑ f, p f * x f) := by
  let z := ∑ f, p f * Real.sqrt (x f)
  have var : 0 ≤ ∑ f, p f * (Real.sqrt (x f) - z)^2 :=
    sum_nonneg fun f _ => mul_nonneg (hp f) (sq_nonneg _)
  have expand (f) : p f * (Real.sqrt (x f) - z)^2 =
      p f * x f - 2*z*(p f * Real.sqrt (x f)) + p f * z^2 := by
    rw [sub_sq,Real.sq_sqrt (hx f)]
    ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,one,one_mul] at var
  apply Real.le_sqrt_of_sq_le
  change 0 ≤ _ - 2*z*z + z^2 at var
  change z^2 ≤ _
  linarith

/-- Finite estimate in nats. The same rate threshold applies to every flag. -/
theorem finite_bound {I O K F : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype F]
    (N : F → KrausChannel I O K) (p : F → ℝ) (u v : I → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ i, Complex.normSq (v i) = 1)
    (hp : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1) (t : ℝ) (ht : 0 ≤ t) :
    t * (1 - 2 * Real.sqrt (∑ i, Complex.normSq (u i - v i)) -
      Real.sqrt (Real.exp t * ∑ f, p f * ((N f).output (pureState v hv)).purity)) ≤
      ∑ f, p f * ((N f).output (pureState u hu)).vonNeumann := by
  let x := fun f => Real.exp t * ((N f).output (pureState v hv)).purity
  let δ := 2 * Real.sqrt (∑ i, Complex.normSq (u i - v i))
  have hs := mean_sqrt p x hp one
    (fun f => (mul_pos (Real.exp_pos _) ((N f).output (pureState v hv)).purity_pos).le)
  have eq : ∑ f, p f * x f = Real.exp t * ∑ f, p f * ((N f).output (pureState v hv)).purity := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq] at hs
  have step (f) := mul_le_mul_of_nonneg_left
    (entropy_lower ((N f).output (pureState u hu)) ((N f).output (pureState v hv)) δ t ht
      (measurement_close (N f) u v hu hv)) (hp f)
  refine le_trans ?_ (sum_le_sum (s := univ) fun f _ => step f)
  calc
    _ ≤ t * (1 - δ - ∑ f, p f * Real.sqrt (x f)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) ht
    _ = ∑ f, p f * (t * (1 - δ - Real.sqrt (x f))) := by
      simp_rw [mul_left_comm (p _) t]
      rw [← mul_sum]
      simp only [mul_sub,sum_sub_distrib,mul_one,← sum_mul,one,one_mul]

/-- Only arbitrarily large lengths are needed at a given precision. -/
theorem rate_bound (h a : ℝ) (hh : 0 ≤ h)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, Witness n h a ε) : a ≤ h := by
  by_contra! ha
  have pos : 0 < a := hh.trans_lt ha
  let ε := (a-h)/(3*a+3)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have eq : ε * (3*a+3) = a-h := div_mul_cancel₀ _ (by positivity)
  have h₁ : 0 < a-2*ε := by nlinarith [mul_nonneg pos.le hε.le]
  have gap : h < (a-2*ε) * (1-3*ε) := by nlinarith [sq_nonneg ε]
  obtain ⟨m,hm⟩ := exists_nat_gt (-Real.log (ε^2) / ε)
  obtain ⟨n,⟨I,O,K,F,fi,di,fo,do',fk,ff,N,p,u,v,hu,hv,hp,one,ent,dist,pur⟩,hn,hn'⟩ :=
    ((approx ε hε).and_eventually
      ((eventually_ge_atTop m).and (eventually_gt_atTop 0))).exists
  have np : 0 < (n : ℝ) := by exact_mod_cast hn'
  let t := (n : ℝ) * (a-2*ε)
  have ht : 0 < t := mul_pos np h₁
  have small : Real.exp t * (∑ f, p f * ((N f).output (pureState v hv)).purity) ≤ ε^2 := by
    refine (mul_le_mul_of_nonneg_left pur (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.le_log_iff_exp_le (by positivity)]
    have high : -Real.log (ε^2) ≤ (n : ℝ)*ε :=
      (div_le_iff₀ hε).mp (hm.le.trans (by exact_mod_cast hn))
    unfold t
    linarith
  have orig := (finite_bound N p u v hu hv hp one t ht.le).trans ent
  have hi : t * (1-3*ε) ≤ (n : ℝ)*h := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) orig
    linarith only [(Real.sqrt_le_iff.mpr ⟨hε.le,dist⟩), (Real.sqrt_le_iff.mpr ⟨hε.le,small⟩)]
  unfold t at hi
  rw [mul_assoc] at hi
  exact gap.not_ge (le_of_mul_le_mul_left hi np)

end Noncomputability.Smoothing
end

/- Noncomputability.Decoupling -/
section
/-!
# Decoupling from the commutant

Fix one block, with unrestricted entanglement inside it. The number n
of independent copies is auxiliary. The mean entropy on the original
copies is additive. For the projected vector we only use the matrix-unit
identity of the mask, so this vector may be entangled across all copies.
All entropies and exponents in this file use natural logarithms.
-/
namespace Noncomputability.Mask
open Nonadditivity Channels Entropy Sharing Smoothing Overlap ReferencePurity Filter
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

set_option maxHeartbeats 1000000 in
private theorem many_purity {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Label d ≃+ Survival.Label b 1) (m : ℕ)
    (hc : Fintype.card Ω = 60*m) (small : ∀ S, nullity d e S ≤ 240*m)
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (A : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K) (act : Implements d e A)
    (n : ℕ) (χ : (Fin n → I) × (Fin n → J) → EuclideanSpace ℂ (Survival.Rows b n))
    (hχ : mass χ = 1) (hv : ∑ z, Complex.normSq (flattenKet χ z) = 1)
    (a : ℝ) (bound : ‖leftMarginal χ‖ * ‖rightMarginal χ‖ * ((restMarginal χ).rank : ℝ)
      ≤ Real.exp (-(n : ℝ)*a)) :
    ∑ g, weight (portWidths d n) g *
      ((many d A n g).output (pureState (flattenKet χ) hv)).purity ≤
      Real.exp (-(n : ℝ)*(((b : ℝ)-180*m)*Real.log 2 + a/2)) := by
  let σ (g : Flag (portWidths d n)) : QIT.State ((Fin n → I) × Survival.Rows b n) :=
    let τ := (many d A n g).output (pureState (flattenKet χ) hv)
    ⟨τ.matrix,τ.positive,τ.normalized⟩
  have h : MaskAction (fun x => RealPauli.W (portEquiv d e n x)) (reducedInput χ hχ)
      σ (keep (portWidths d n)) := by
    intro f z
    obtain ⟨g,rfl⟩ := (flagEquiv d n).surjective f
    change coeff ((many d A n _).output (pureState (flattenKet χ) hv)).matrix _ = _
    rw [many,Equiv.symm_apply_apply]
    exact response_state _ χ hχ hv _ _ (power_response d e A act g z)
  exact power_purity d e m hc small n χ _ (reducedInput_matrix χ hχ) σ h a bound

set_option maxHeartbeats 1000000 in
theorem decoupling {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Label d ≃+ Survival.Label b 1) (m : ℕ)
    (hc : Fintype.card Ω = 60*m) (small : ∀ S, nullity d e S ≤ 240*m)
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (A : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K) (act : Implements d e A)
    (ψ : I × J → EuclideanSpace ℂ (Word b))
    (hu : ∑ z : (I × J) × Word b, Complex.normSq (ψ z.1 z.2) = 1)
    (ρ : DensityMatrix I) (σ : DensityMatrix J) (τ : DensityMatrix (Word b))
    (hρ : ρ.matrix = leftMarginal ψ) (hσ : σ.matrix = rightMarginal ψ)
    (hτ : τ.matrix = restMarginal ψ) :
    let u := pureState (fun z : (I × J) × Word b => ψ z.1 z.2) hu
    ρ.vonNeumann + σ.vonNeumann - τ.vonNeumann ≤
      2 * ((∑ g, weight d g * ((A g).output u).vonNeumann) - b * Real.log 2) +
        360 * m * Real.log 2 := by
  let H := ∑ g, weight d g * ((A g).output (pureState (flattenKet ψ) hu)).vonNeumann
  let a := ρ.vonNeumann + σ.vonNeumann - τ.vonNeumann
  have hψ : mass ψ = 1 := (flatten_mass ψ).symm.trans hu
  have hH : 0 ≤ H := Finset.sum_nonneg fun g _ =>
    mul_nonneg (weight_nonneg d g) (DensityMatrix.vonNeumann_nonneg _)
  have main : ((b : ℝ)-180*m)*Real.log 2 + a/2 ≤ H := by
    apply rate_bound _ _ hH
    intro ε hε
    apply Eventually.frequently
    filter_upwards [smooth_power ψ hψ ρ σ τ hρ hσ hτ ε hε] with n s
    obtain ⟨χ,hχ,close,bound⟩ := s
    have ht : ∑ z, Complex.normSq (flattenKet (tensorKet ψ n) z) = 1 := by
      rw [flatten_mass,tensor_mass,hψ,one_pow]
    have hv := (flatten_mass χ).trans hχ
    refine ⟨_,_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,many d A n,weight (portWidths d n),_,_,ht,hv,
      weight_nonneg _,weight_sum _,(many_entropy d A ψ hu n ht).le,
      (flatten_dist _ _).le.trans close,?_⟩
    refine (many_purity d e m hc small A act n χ hχ hv (a-ε) bound).trans
      (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]
  change a ≤ 2 * (H - b * Real.log 2) + 360 * m * Real.log 2
  linarith

end Noncomputability.Mask
end

/- Noncomputability.InputMutual -/
section
/-! # Mutual information of the two reference registers

The pure coefficient matrix has the word register on its rows and the
two reference registers on its columns. Its physical right reduction is
the transpose of the right Gram matrix. Schmidt entropy equality and
the conversion from bits to nats identify the exponent in (3).
-/
noncomputable section
namespace Noncomputability.Mask

open Nonadditivity Entropy FlagEntropy Overlap Smoothing
open scoped Matrix

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  (ψ : I × J → EuclideanSpace ℂ B) (hψ : mass ψ = 1)

private def jointDensity : DensityMatrix (I × J) :=
  (bipartiteRight (columns ψ) (restState ψ hψ).normalized).conjugate

private theorem joint_entry (i k : I × J) :
    (jointDensity ψ hψ).matrix i k = ∑ u, ψ i u * star (ψ k u) := by
  change ((columns ψ)ᴴ * columns ψ) k i = _
  simp [Matrix.mul_apply, columns, mul_comm]

include hψ in
/-- The reduced density matrix on the two reference registers exists for
every normalized coefficient vector. -/
theorem exists_joint :
    ∃ ρ : QIT.State (I × J), ∀ i k, ρ.matrix i k = ∑ u, ψ i u * star (ψ k u) :=
  ⟨toState (jointDensity ψ hψ), joint_entry ψ hψ⟩

/-- Input mutual information in nats, expressed in the three one-register
entropies used by the projection argument. -/
theorem input_mutual (ρ : QIT.State (I × J))
    (hρ : ∀ i k, ρ.matrix i k = ∑ u, ψ i u * star (ψ k u)) :
    QIT.mutualInformation ρ * Real.log 2 =
      (leftState ψ hψ).vonNeumann + (rightState ψ hψ).vonNeumann -
        (restState ψ hψ).vonNeumann := by
  have left : ρ.marginalA = toState (leftState ψ hψ) := by
    apply QIT.State.ext
    ext i k : 1
    simp only [QIT.State.marginalA_matrix, QIT.partialTraceB, hρ]
    rfl
  have right : ρ.marginalB = toState (rightState ψ hψ) := by
    apply QIT.State.ext
    ext i k : 1
    simp only [QIT.State.marginalB_matrix, QIT.partialTraceA, hρ]
    rfl
  have joint : ρ = toState (jointDensity ψ hψ) := by
    apply QIT.State.ext
    exact Matrix.ext fun i k => (hρ i k).trans (joint_entry ψ hψ i k).symm
  have entropy : (restState ψ hψ).vonNeumann = (jointDensity ψ hψ).vonNeumann :=
    bipartite_physical_reductions_entropy_eq (columns ψ) (restState ψ hψ).normalized
  rw [QIT.mutualInformation, left, right, joint, sub_mul, add_mul,
    toState_entropy, toState_entropy, toState_entropy, entropy]

end Noncomputability.Mask
end
end

/- Noncomputability.MeanCut -/
section
/-!
# From mean conditional entropy to mutual information across a cut

The mask acts on the word in an arbitrary pure state. The other register
is split by an equivalence, with no independence assumption on either side.
-/

namespace Noncomputability.Control
open Nonadditivity Channels Entropy FlagEntropy Sharing Smoothing Finset

/-- The word output contributes at most its bit width to the joint entropy. -/
private theorem conditional_bound {F I : Type} [Fintype F] [Fintype I] [DecidableEq I]
    {b : ℕ} (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    (σ : F → DensityMatrix (I × Word b)) (Γ : ℝ)
    (h : ∑ f, p f * (toState (σ f)).conditionalEntropy ≤ Γ) :
    (∑ f, p f * (σ f).vonNeumann) - b * Real.log 2 ≤ Γ * Real.log 2 := by
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have width (f) : (toState (σ f)).marginalB.vonNeumann ≤ (b : ℝ) := by
    refine (toState (σ f)).marginalB.vonNeumann_le_log_card.trans_eq ?_
    simp only [QIT.log2, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_div_cancel_right₀ _ hlog.ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hlog.le)
  have split : (∑ f, p f * (σ f).vonNeumann) - b * Real.log 2 =
      ∑ f, p f * ((σ f).vonNeumann - b * Real.log 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  rw [split, sum_mul]
  refine sum_le_sum fun f _ => ?_
  rw [mul_assoc, QIT.State.conditionalEntropy_eq, sub_mul, toState_entropy]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (width f) hlog.le) _) (hp f)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000 in
theorem mean_cut {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1)
    {T I J : Type} [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (s : T ≃ I × J) (Γ : ℝ)
    (n : ℕ) (hc : Fintype.card Ω = 60*n) (small : ∀ S, Mask.nullity d e S ≤ 240*n)
    (h : MeanCut d e x s Γ) : CutBound x s (2*Γ + 360*n) := by
  obtain ⟨K, fk, A, act, hu, hΓ⟩ := h
  have unit : ∑ t, weight x t = 1 := by
    rw [← s.symm.sum_comp (weight x)]
    have hmass := hu
    rw [Fintype.sum_prod_type] at hmass
    exact hmass
  let ψ : I × J → EuclideanSpace ℂ (Word b) := fun z =>
    WithLp.toLp 2 fun u => x u (s.symm z)
  have hψ : mass ψ = 1 := (Mask.flatten_mass ψ).symm.trans hu
  let u := pureState (Mask.flattenKet ψ) hu
  have dec := Mask.decoupling d e n hc small A act ψ hu
    (leftState ψ hψ) (rightState ψ hψ) (restState ψ hψ) rfl rfl rfl
  have avg := conditional_bound (Mask.weight d) (Mask.weight_nonneg d) (Mask.weight_sum d)
    (fun g => (A g).output u) Γ hΓ
  refine ⟨unit, ?_⟩
  apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
  rw [Mask.input_mutual ψ hψ (reduced x unit s) (reduced_matrix x unit s)]
  refine dec.trans ?_
  rw [add_mul, mul_assoc (2 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left avg (by norm_num)) le_rfl

end Noncomputability.Control
end

/- Noncomputability.Realized -/
section
/-! # Conditional entropy from a retained-set profile

The flag-by-flag change in joint entropy equals conditional entropy
minus the width of the retained subsystem. The fair mean then controls
every such decomposition by the same number.
-/
namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy Sharing RealPauli ReferencePurity Finset

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1) (U V : Mask.Dual d → unitary (Register b 1))
    (ρ : QIT.State (Mask.PairRows b 1)) {T I J : Type}
    [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (s : T ≃ I × J)

theorem realized_mean (n : ℕ) (hc : Fintype.card Ω = 60*n)
    (small : ∀ S, Mask.nullity d e S ≤ 240*n)
    (hU : Mask.ActsBySigns d e U) (hV : Mask.ActsBySigns d e V)
    (realized : Realized d e U V ρ x s) :
    MeanCut d e x s (4 * Mask.pairedExcess d U V ρ + 1200*n) := by
  obtain ⟨S,size,K,fK,A,act,hu,spec⟩ := realized
  let u := pureState (fun z : (I × J) × Word b => x z.2 (s.symm z.1)) hu
  refine ⟨K,fK,A,act,hu,?_⟩
  have fixed := (Mask.paired_bounds d e n hc small U V hU hV ρ).2 S
  refine le_trans (le_of_eq ?_) fixed
  rw [Mask.pairedProfile, Mask.pairedProfile, Mask.profile, Mask.profile, Mask.paired_mean,
    Mask.paired_mean, show Mask.width d ∅ = 0 by simp [Mask.width], Nat.cast_zero]
  let ω (X : Finset Ω) (g) := twirlState U (Mask.forget d X) (Mask.afterSecond d V ρ g)
  have branch (g) : (toState ((A g).output u)).conditionalEntropy =
      (ω S g).vonNeumann - (ω ∅ g).vonNeumann + Mask.width d S :=
    (spectator_gap _ _ _ _ size (spec g).1 (spec g).2).symm
  change (∑ g, Mask.weight d g * (toState ((A g).output u)).conditionalEntropy) = _
  simp only [branch, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    Mask.weight_sum, one_mul, ω]
  ring

end Noncomputability.Control
end

/- Noncomputability.SiteGain -/
section
/-! # Each realized factor costs at most eight times the shifted excess

The tensor coordinates are chosen on the first side. The proof computes
its marginal in those coordinates from the entire input vector, before
applying the masks.
-/
namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy RealPauli Survival Masks Sharing
open scoped Matrix
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem site_gain {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1)
    (n : ℕ) (hc : Fintype.card Ω = 60*n) (small : ∀ S, Mask.nullity d e S ≤ 240*n)
    (U : Mask.Dual d → unitary (Register b 1)) (hU : Mask.ActsBySigns d e U)
    (v : Mask.PairRows b 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1)
    (S : Finset Ω) (split : FactorSites d e S) :
    let ρ := toState (pureState v hv)
    let f := gain U (Purity.density ρ.marginalA)
    f (Mask.moves d e S) + f (Mask.forget d S) - f ⊤ ≤
      8 * (Mask.pairedExcess d U U ρ + 345*n) := by
  intro ρ f
  obtain ⟨I,J,fI,fJ,dI,dJ,size,p,M,hM,inside⟩ := split
  let x : Word b → I × J → ℂ := fun z y => ∑ a, M y a * v (a, (rowWord b).symm z)
  let s := Equiv.refl (I × J)
  have realized := basis_realized d e U U hU hU v hv x (split_unit v hv M hM) s
    ⟨S,size,p,M,hM,inside,fun _ _ => rfl⟩
  have mean := realized_mean d e U U ρ x s n hc small hU hU realized
  obtain ⟨unit,estimate⟩ := mean_cut d e x s _ n hc small mean
  have out := reduced_link v hv x unit s M (fun _ _ => rfl)
  refine (gain_cut d e S U hU ρ.marginalA p M hM (factor_span d e S M hM size inside)
    (reduced x unit s) out).trans (estimate.trans_eq ?_)
  ring

end Noncomputability.Control
end

/- Noncomputability.PayloadProduct -/
section
/-! # The physical payload as a tensor factor

Each port stores the payload in its last b bits. Splitting those bits off
at every port factors both the Pauli shift and the phase. The control and
helper corrections remain in the other factor.
-/

noncomputable section
namespace Noncomputability.Control
open Graph RealPauli Survival
open scoped Matrix Kronecker

private def mergeRows (b k n : ℕ) : Rows b n × Rows k n ≃+ Rows (k+b) n where
  toFun x i := concat k b (x.2 i, x.1 i)
  invFun y := (fun i => ((concat k b).symm (y i)).2, fun i => ((concat k b).symm (y i)).1)
  left_inv x := by simp
  right_inv y := by funext i; simp
  map_add' x y := by
    funext i
    exact map_add (concat k b) (x.2 i, x.1 i) (y.2 i, y.1 i)

private theorem merge_phase {b k n : ℕ} (u v : Rows b n × Rows k n) :
    parity (mergeRows b k n u, mergeRows b k n v) =
      parity (u.1, v.1) + parity (u.2, v.2) := by
  change (∑ i, dot (concat k b (u.2 i, u.1 i)) (concat k b (v.2 i, v.1 i))) = _
  rw [add_comm (parity (u.1,v.1))]
  simp only [concat_dot, Finset.sum_add_distrib, parity]

private theorem merge_pauli {b k n : ℕ} (a : Label b n) (c : Label k n)
    (x y : Rows b n × Rows k n) :
    W (mergeRows b k n (a.1,c.1), mergeRows b k n (a.2,c.2))
        (mergeRows b k n x) (mergeRows b k n y) =
      W a x.1 y.1 * W c x.2 y.2 := by
  simp only [W_apply, ← map_add, (mergeRows b k n).injective.eq_iff, merge_phase,
    sign_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  split_ifs <;> simp_all

private abbrev extraWidth (b : ℕ) := 3*(b+b) + 56*(b+b)

private theorem payload_axis {b : ℕ} (z : Axis b) :
    ((concat (extraWidth b) b).symm (flattenAxis b z)).2 = z.2 :=
  congrArg Prod.snd ((concat (extraWidth b) b).symm_apply_apply
    (concat _ _ (flattenWords 3 (b+b) z.1.1, flattenWords 56 (b+b) z.1.2), z.2))

set_option maxRecDepth 4096 in
/-- The same basis permutation splits every physical payload Pauli. -/
theorem payload_product {b : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (p : Rows b n × J ≃ Rows (Graph.total b*n) 1) (B : Survival.Label b n → Matrix J J ℂ),
      ∀ a, (W (payloadMap L w n a)).submatrix p p = W a ⊗ₖ B a := by
  let q := mergeRows b (extraWidth b) n
  let p := q.toEquiv.trans (Mask.flatRows (Graph.total b) n).toEquiv
  let r (a : Label b n) := Mask.portEquiv (widths b) (physical L w) n (payloadArray b n a)
  let c (a : Label b n) : Label (extraWidth b) n :=
    ((q.symm (r a).1).2, (q.symm (r a).2).2)
  refine ⟨Rows (extraWidth b) n, inferInstance, inferInstance, p, fun a => W (c a), ?_⟩
  intro a
  let f (i : Fin n) := shear (signs L) kind w (pack b (fun t => payloadArray b n a (i,t)))
  have payload (i : Fin n) : (join b).symm (f i).1.2 = (a.1 i, a.2 i) :=
    (join b).symm_apply_apply (a.1 i, a.2 i)
  have split : r a = (q (a.1,(c a).1), q (a.2,(c a).2)) := by
    apply Prod.ext
    · apply q.symm.injective
      rw [AddEquiv.symm_apply_apply]
      refine Prod.ext ?_ rfl
      funext i
      exact (payload_axis (axes b (f i)).1).trans (congrArg Prod.fst (payload i))
    · apply q.symm.injective
      rw [AddEquiv.symm_apply_apply]
      refine Prod.ext ?_ rfl
      funext i
      exact (payload_axis (axes b (f i)).2).trans (congrArg Prod.snd (payload i))
  ext x y : 1
  change W (Mask.flatEquiv (widths b) (physical L w) n (payloadArray b n a))
      (Mask.flatRows (Graph.total b) n (q x)) (Mask.flatRows (Graph.total b) n (q y)) =
    W a x.1 y.1 * W (c a) x.2 y.2
  erw [Mask.flat_W (widths b) (physical L w) n (payloadArray b n a) (q x) (q y)]
  change W (r a) (q x) (q y) = _
  rw [split]
  exact merge_pauli a (c a) x y

end Noncomputability.Control
end
end


