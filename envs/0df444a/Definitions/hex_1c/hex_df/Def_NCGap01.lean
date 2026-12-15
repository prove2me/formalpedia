-- Prove2me | Definitions.hex_1c.hex_df.Def_NCGap01
-- name    : NCGap01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:09:08.970836+00:00
-- url     : https://prove2.me/theorems/1cdf57aa-9a41-5bb5-883c-8214a6e28ee2
-- title:
--   Two-copy moments and unitary error bases
-- statement:
--   Let $W_v$ be a finite family of square complex matrices of the same size, with real weights $w_v$. Assume that $B=\sum_v w_v W_v\otimes W_v^*$ is Hermitian. For any density matrix $\rho$ on $n$ copies of the underlying register,
--   $$
--   \sum_{v_1,\ldots,v_n} \left(\prod_j w_{v_j}\right)
--   \left|\operatorname{tr}\left(\rho\bigotimes_j W_{v_j}\right)\right|^2
--   \le \|B\|_{\mathrm{op}}^n .
--   $$
--   The state may be entangled across all copies. This estimate controls output purity. The accompanying identities describe the uniform average over a unitary error basis, tensor products of such bases, conjugation under a projective representation and partial traces of product channels.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, proof of Proposition 2 and Section VIII. Selected Lean results from Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, CapacityGap/Moment.lean (product_moment_le), BellTensor.lean, BellColumns.lean, Collision.lean, DeterministicExceptional.lean and NonadditiveEntropyOrbit.lean (ErrorBasis.orbit_average).

import Definitions.hex_ab.hex_3d.Def_NCOperators
import Definitions.hex_c0.hex_22.Def_NCQit01
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basis

/- CapacityGap.Moment -/
section
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.Moment
variable {V d : Type*} [Fintype V] [Fintype d]

/-- In the order with the two complete copies first, the entrywise formula
for a tensor power on paired local factors. -/
def pairedPower {ι α : Type*} [Fintype ι] (B : Matrix (α × α) (α × α) ℂ) :
    Matrix ((ι → α) × (ι → α)) ((ι → α) × (ι → α)) ℂ :=
  Matrix.of fun x y => ∏ j, B (x.1 j, x.2 j) (y.1 j, y.2 j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype d] in
/-- The doubled operator sum is a tensor power up to the regrouping of factors. -/
theorem regroup_twoCopies (w : V → ℝ) (W : V → Matrix d d ℂ) :
    (∑ v : ι → V, (((∏ j, w (v j)) : ℝ) : ℂ) •
      ((blockTensor (fun j => W (v j))) ⊗ₖ (blockTensor (fun j => W (v j)))ᴴ)) =
    pairedPower (ι := ι) (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)) := by
  classical
  ext x y : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, blockTensor, pairedPower, Matrix.of_apply,
    Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- For any finite block set, a single doubled block operator controls the moment
of any Hermitian matrix on the full tensor product. -/
theorem product_moment (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.IsHermitian) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * blockTensor (fun j => W (v j))).trace) =
    ((ρ ⊗ₖ ρ) * pairedPower (ι := ι) (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ))).trace.re := by
  rw [← regroup_twoCopies]
  exact twoCopy_identity _ _ ρ hρ

section Norm
open scoped Matrix.Norms.L2Operator ComplexOrder
variable [DecidableEq d]

omit [DecidableEq d] in
private theorem pairedPower_mul (A B : Matrix (d × d) (d × d) ℂ) :
    pairedPower (ι := ι) (A * B) = pairedPower (ι := ι) A * pairedPower (ι := ι) B := by
  classical
  ext x y : 1
  simp only [pairedPower, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]
  exact (Equiv.arrowProdEquivProdArrow ι (fun _ => d) (fun _ => d)).sum_comp
    (fun z => ∏ j, A (x.1 j, x.2 j) (z.1 j, z.2 j) * B (z.1 j, z.2 j) (y.1 j, y.2 j))

omit [Fintype d] [DecidableEq ι] in
private theorem pairedPower_diagonal (f : d × d → ℂ) :
    pairedPower (ι := ι) (Matrix.diagonal f) =
      Matrix.diagonal (fun x => ∏ j, f (x.1 j, x.2 j)) := by
  classical
  ext x y : 1
  simp only [pairedPower, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero]
  have heq : (∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j)) ↔ x = y := by
    constructor
    · intro h
      exact Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))
    · rintro rfl j
      rfl
  simp only [heq]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedPower_one :
    pairedPower (ι := ι) (1 : Matrix (d × d) (d × d) ℂ) = 1 := by
  simp only [← Matrix.diagonal_one, pairedPower_diagonal, Finset.prod_const_one]

omit [Fintype d] [DecidableEq ι] [DecidableEq d] in
private theorem pairedPower_star (A : Matrix (d × d) (d × d) ℂ) :
    pairedPower (ι := ι) (star A) = star (pairedPower (ι := ι) A) := by
  ext x y : 1
  simp [pairedPower, star_prod]

private theorem pairedPower_unitary {U : Matrix (d × d) (d × d) ℂ}
    (hU : U ∈ unitary _) : pairedPower (ι := ι) U ∈ unitary _ := by
  rw [Unitary.mem_iff] at hU ⊢
  simp only [← pairedPower_star, ← pairedPower_mul, hU.1, hU.2, pairedPower_one, and_self]

/-- A Hermitian one-block operator of norm at most C gives the corresponding
C^n bound after regrouping all tensor factors. The matrix norm is the
Euclidean operator norm. -/
theorem pairedPower_opNorm_le (B : Matrix (d × d) (d × d) ℂ) (hB : B.IsHermitian) :
    ‖pairedPower (ι := ι) B‖ ≤ ‖B‖ ^ Fintype.card ι := by
  classical
  let U := (hB.eigenvectorUnitary : Matrix (d × d) (d × d) ℂ)
  let f : d × d → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have hU : U ∈ unitary _ := hB.eigenvectorUnitary.property
  have hS : B = U * Matrix.diagonal f * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hnorm : ‖B‖ = ‖f‖ := by
    rw [hS, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
  have hV := pairedPower_unitary (ι := ι) hU
  rw [hnorm, hS, pairedPower_mul, pairedPower_mul, pairedPower_star,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
    CStarRing.norm_mem_unitary_mul _ hV, pairedPower_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) _)).2
  intro x
  calc
    ‖∏ j, f (x.1 j, x.2 j)‖ ≤ ∏ _j : ι, ‖f‖ :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _))
    _ = _ := by simp

/-- For an arbitrary entangled state on a finite set of blocks, the entire
weighted second moment is bounded by the one-block operator norm raised to the
number of blocks. -/
theorem product_moment_le (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hB : (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)).IsHermitian)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * blockTensor (fun j => W (v j))).trace) ≤
    ‖∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)‖ ^ Fintype.card ι := by
  let B := ∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)
  let state : Entropy.DensityMatrix (ι → d) := ⟨ρ, hρ, htr⟩
  rw [product_moment w W ρ hρ.isHermitian]
  refine le_trans ?_ (pairedPower_opNorm_le B hB)
  apply AdjointPurity.state_expectation_re_le_opNorm (state.tensor state)
  change star (pairedPower (ι := ι) B) = pairedPower (ι := ι) B
  rw [← pairedPower_star, show star B = B from hB.eq]

end Norm
end Nonadditivity.Moment
end
end

/- CapacityGap.BellTensor -/
section
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker
variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]

def tensorUnitary (U : unitary (Matrix d d ℂ)) (V : unitary (Matrix e e ℂ)) : unitary (Matrix (d×e) (d×e) ℂ) :=
  ⟨(U : Matrix d d ℂ) ⊗ₖ (V : Matrix e e ℂ),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
    change ((star U : Matrix d d ℂ)*(U : Matrix d d ℂ)) ⊗ₖ ((star V : Matrix e e ℂ)*(V : Matrix e e ℂ))=1
    rw [Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,Matrix.one_kronecker_one]⟩

end Nonadditivity.BellTensor
end
end

/- CapacityGap.BellColumns -/
section
noncomputable section
namespace Nonadditivity.BellColumns
open Finset Entropy Channels
open scoped Classical Matrix Kronecker ComplexOrder
variable {d G F : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F]
variable (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G)

/-- The output index G represents the physical two-register basis through e.
Its Bell columns are labeled by the original displacement labels. -/
def decoder : unitary (Matrix G G ℂ) :=
  ⟨Matrix.of (fun x a => amplitude W a (e.symm x)),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b : 1
    change (∑ x,star (amplitude W a (e.symm x))*amplitude W b (e.symm x))=_
    rw [e.symm.sum_comp (fun x => star (amplitude W a x)*amplitude W b x)]
    let r : ℝ := Real.sqrt (1 / (Fintype.card d : ℝ))
    have rr : r*r=1/(Fintype.card d:ℝ) := Real.mul_self_sqrt (by positivity)
    have term (x) : star (amplitude W a x)*amplitude W b x = ((r*r:ℝ):ℂ)*
        (star (Flagged.bellAmplitude (W a) x)*Flagged.bellAmplitude (W b) x) := by
      simp [amplitude,r,mul_left_comm,mul_comm,mul_assoc]
    simp_rw [term]
    rw [←Finset.mul_sum,Flagged.bell_overlap,orth,rr,Matrix.one_apply]
    split <;> simp [Fintype.card_ne_zero]⟩

end Nonadditivity.BellColumns
end
end

/- CapacityGap.Collision -/
section
noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

def translate {G : Type*} (U : G → unitary (Matrix d d ℂ)) (y : G) (X : Matrix d d ℂ) :=
  (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ

/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]

end Nonadditivity.Collision
end
end

/- CapacityGap.DeterministicExceptional -/
section
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators
open Channels Entropy StateEnsembles
open scoped Kronecker
variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

private theorem partialTraceA_zero (a b : Type*) [Fintype a] :
    QIT.partialTraceA (a := a) (b := b) 0 = 0 := by
  ext i j
  simp [QIT.partialTraceA]

omit [DecidableEq E] [DecidableEq G] in
/-- On arbitrary inputs, tracing out the first output of a product channel
is exactly the good channel applied to the second input marginal. -/
theorem partialTraceA_tensor_map (T : KrausChannel A E K) (S : KrausChannel B G H)
    (X : Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceA ((T.tensor S).map X) = S.map (QIT.partialTraceA X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, partialTraceA_zero E G, partialTraceA_zero A B, KrausChannel.map_zero]
  | h_add X Y hX hY => simp only [KrausChannel.map_add, QIT.partialTraceA_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceA (Matrix.kronecker (T.map U) (S.map V)) =
      S.map (QIT.partialTraceA (Matrix.kronecker U V))
    rw [QIT.partialTraceA_kronecker (T.map U) (S.map V),
      QIT.partialTraceA_kronecker U V, KrausChannel.trace_map]
    exact (S.map_smul _ _).symm

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.NonadditiveEntropyOrbit -/
section
noncomputable section
namespace Nonadditivity.NonadditiveEntropy
open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate
variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]

/-- A unitary error basis indexed by a finite label set, including its
dimension and unnormalized trace inner products. -/
structure ErrorBasis (d G : Type*) [Fintype d] [DecidableEq d] [DecidableEq G] where
  U : G → unitary (Matrix d d ℂ)
  index : d × d ≃ G
  orth : ∀ a b, ((U a : Matrix d d ℂ)ᴴ * (U b : Matrix d d ℂ)).trace =
    if a = b then (Fintype.card d : ℂ) else 0

namespace ErrorBasis

omit [Nonempty G] in
private theorem rows (B : ErrorBasis d G) (i j k l : d) :
    ∑ a, (B.U a : Matrix d d ℂ) i k * star ((B.U a : Matrix d d ℂ) j l) =
      if i = j ∧ k = l then (Fintype.card d : ℂ) else 0 := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  let D := BellColumns.decoder W B.orth B.index
  let c := Real.sqrt (1 / (Fintype.card d : ℝ))
  have scalar : (c : ℂ) * (c : ℂ) = ((Fintype.card d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have eq := congrArg (fun X : Matrix G G ℂ => X (B.index (i,k)) (B.index (j,l)))
    (Unitary.coe_mul_star_self D)
  change (∑ a, (D : Matrix G G ℂ) (B.index (i,k)) a *
    star ((D : Matrix G G ℂ) (B.index (j,l)) a)) = _ at eq
  simp only [D, BellColumns.decoder, Matrix.of_apply, Equiv.symm_apply_apply, BellColumns.amplitude,
    Pi.smul_apply, Flagged.bellAmplitude, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at eq
  have term (a : G) : ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ)) =
      ((Fintype.card d : ℂ))⁻¹ * (W a i k * conj (W a j l)) := by rw [← scalar]; ring
  change (∑ a, ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ))) = _ at eq
  simp_rw [term] at eq
  rw [← Finset.mul_sum] at eq
  have nonzero : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [← mul_assoc, nonzero, mul_ite] using congrArg ((Fintype.card d : ℂ) * ·) eq

/-- Twirling any input over the error basis produces the maximally mixed state. -/
theorem orbit_average (B : ErrorBasis d G) (ρ : DensityMatrix d) :
    DensityMatrix.mixture (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (fun a => ρ.unitaryConjugate (B.U a)) = maximallyMixed d := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  have sum (i j : d) :
      (∑ a, (W a * ρ.matrix * (W a)ᴴ) i j) =
        if i = j then (Fintype.card d : ℂ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    calc
      _ = ∑ l, ∑ k, ρ.matrix k l * (∑ a, W a i k * star (W a j l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp_rw [show ∀ i j k l, (∑ a, W a i k * star (W a j l)) = _ from B.rows]
        by_cases h : i = j
        · simp only [h, true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ← Finset.sum_mul]
          rw [show (∑ i, ρ.matrix i i) = 1 from ρ.normalized, one_mul]
        · simp [h]
  have card : (Fintype.card G : ℂ) = (Fintype.card d : ℂ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod, pow_two] using (Fintype.card_congr B.index).symm :
      Fintype.card G = Fintype.card d ^ 2)
  apply DensityMatrix.ext
  ext i j : 1
  change (∑ a, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      (W a * ρ.matrix * (W a)ᴴ)) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum, maximallyMixed,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Matrix.one_apply, card]
  split_ifs <;> simp [Fintype.card_ne_zero, pow_two]

def tensor (B : ErrorBasis d G) (C : ErrorBasis e H) : ErrorBasis (d × e) (G × H) where
  U a := BellTensor.tensorUnitary (B.U a.1) (C.U a.2)
  index := (Equiv.prodProdProdComm d e d e).trans (B.index.prodCongr C.index)
  orth := by
    rintro ⟨a,b⟩ ⟨c,f⟩
    change (((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ))ᴴ *
      ((B.U c : Matrix d d ℂ) ⊗ₖ (C.U f : Matrix e e ℂ))).trace = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      B.orth, C.orth]
    by_cases h : a = c <;> by_cases h' : b = f <;> simp [h, h']

end ErrorBasis
end Nonadditivity.NonadditiveEntropy
end
end


