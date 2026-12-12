-- Prove2me | Definitions.hex_c2.hex_7a.Def_ECBase03
-- name    : ECBase03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:52.682574+00:00
-- url     : https://prove2.me/theorems/c27abc63-2aef-5995-9142-024c0acfffbf
-- title:
--   Flagged channels and tensor product estimates
-- statement:
--   Given unitaries $U_k$ on a finite quantum system, probabilities $p_k$, and a report $f(k)$, the channel outputs
--   $$
--   \sum_k p_k |f(k)\rangle\langle f(k)|\otimes U_k\rho U_k^\dagger.
--   $$
--   Its tensor powers agree, after regrouping the registers, with independent sampling of the labels and application of the tensor product of the sampled unitaries. This identity holds for arbitrary joint input states. The accompanying estimates include the purity identity
--   $$
--   \sum_i|\operatorname{tr}(\rho W_i)|^2=d\operatorname{tr}(\rho^2)
--   $$
--   for a state $\rho$ of dimension $d$ and $d^2$ matrices satisfying $\operatorname{tr}(W_i^\dagger W_j)=d\delta_{ij}$. A two-copy operator bound controls weighted sums of such squared coefficients on tensor products.
-- source:
--   Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, Lean sources at https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap. Adapted for Lean 4.33.1 from Flagged, BellReadout, BellColumns, Affinity, Moment, BlockWeyl, DeterministicChannelsDilation, DeterministicEntropyMoment, MaskedPurity, NonadditiveSeparation, MaskLipschitz, SubsetCapacity, PhysicalWeyl, TensorFlags.

import Definitions.hex_ca.hex_a2.Def_ECBase02
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

section

/- CapacityGap.Flagged -/
noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

/-- Attach an orthogonal classical label to each Kraus amplitude. -/
def attach (T : KrausChannel d d K) (flag : K → F) : KrausChannel d (F × d) K where
  kraus k := (selector (ι := d) (flag k))ᴴ * T.kraus k
  complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ∑ k, (T.kraus k)ᴴ * selector (ι := d) (flag k) * ((selector (ι := d) (flag k))ᴴ * T.kraus k) =
          ∑ k, (T.kraus k)ᴴ * (selector (ι := d) (flag k) * (selector (ι := d) (flag k))ᴴ) * T.kraus k := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by simpa [selector_mul_adjoint] using T.complete

omit [Fintype F] in
private theorem attach_entry (A : Matrix d d ℂ) (z a b : F) (i j : d) :
    ((selector (ι := d) z)ᴴ * A * selector (ι := d) z) (a, i) (b, j) =
      if z = a ∧ z = b then A i j else 0 := by
  classical
  by_cases ha : z = a <;> by_cases hb : z = b <;> subst_vars <;>
    simp_all [Matrix.mul_apply, Matrix.conjTranspose_apply, selector, Prod.mk.injEq,
      eq_comm]

/-- The random-unitary channel with its classical outcome flag. -/
def channel (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) : KrausChannel d (F × d) K :=
  attach (KrausChannel.randomUnitary p hp hs U) flag

/-- Diagonal flag blocks contain their weighted conjugates. Off-diagonal flag
blocks vanish. -/
theorem channel_entry (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F)
    (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((channel p hp hs U flag).map X) (a,i) (b,j) =
      if a = b then ∑ k, if flag k = a then
        (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) i j else 0 else 0 := by
  let T := KrausChannel.randomUnitary p hp hs U
  have hmap : (channel p hp hs U flag).map X =
      ∑ k, (selector (ι := d) (flag k))ᴴ * (T.kraus k * X * (T.kraus k)ᴴ) * selector (ι := d) (flag k) := by
    simp only [channel, attach, KrausChannel.map, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, T]
  have hterm (k : K) : T.kraus k * X * (T.kraus k)ᴴ =
      (p k : ℂ) • ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) := by
    simp only [T, KrausChannel.randomUnitary, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  rw [hmap, Matrix.sum_apply]
  simp_rw [attach_entry, hterm, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun hz => h (hz.1.symm.trans hz.2))
/-- The entries of a matrix, read as amplitudes of a vector on two copies.
Applying this map to `U` gives `(U ⊗ I) Φ` for unnormalized `Φ`. -/
def bellAmplitude (A : Matrix d d ℂ) : d × d → ℂ := fun ij => A ij.1 ij.2
omit [DecidableEq d] in
/-- Bell amplitudes have exactly the trace inner products of their matrix
labels. Weyl trace orthogonality thus gives orthogonal Bell outputs. -/
theorem bell_overlap (A B : Matrix d d ℂ) :
    (∑ x, star (bellAmplitude A x) * bellAmplitude B x) = (Aᴴ * B).trace := by
  simp only [Fintype.sum_prod_type, bellAmplitude, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent coordinate sampling, followed by the unitary specified by the
sampled word. Only the reported coordinate labels enter the classical output. -/
def independentChannel {A : Type*} (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) (report : K → F) (displacement : K → A)
    (U : (ι → A) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → F) × d) (ι → K) :=
  channel (fun x => ∏ i, p (x i))
    (fun x => Finset.prod_nonneg (fun i _ => hp (x i)))
    (by rw [← Fintype.prod_sum]; simp [hs])
    (fun x => U (displacement ∘ x)) (fun x => report ∘ x)
end Manuscript

end Nonadditivity.Flagged
end
end

section

/- CapacityGap.BellReadout -/
noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles

/-- The normalized Bell amplitudes of a trace-orthogonal error basis are the
columns of a unitary matrix. The indexing identifies the error labels with
the product basis. -/
theorem bell_columns_unitary {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    (W : d × d → Matrix d d ℂ)
    (horth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0) :
    (Matrix.of fun (x a : d × d) =>
      (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) * Flagged.bellAmplitude (W a) x) ∈
      unitary (Matrix (d × d) (d × d) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.2
  ext a b : 1
  let r : ℝ := Real.sqrt (1 / (Fintype.card d : ℝ))
  have hr : r * r = 1 / (Fintype.card d : ℝ) := Real.mul_self_sqrt (by positivity)
  change (∑ x, star ((r : ℂ) * Flagged.bellAmplitude (W a) x) *
    ((r : ℂ) * Flagged.bellAmplitude (W b) x)) = _
  have ht (x) : star ((r : ℂ) * Flagged.bellAmplitude (W a) x) *
      ((r : ℂ) * Flagged.bellAmplitude (W b) x) =
      ((r*r : ℝ) : ℂ) * (star (Flagged.bellAmplitude (W a) x) * Flagged.bellAmplitude (W b) x) := by
    simp [mul_comm, mul_left_comm, mul_assoc]
  simp_rw [ht]
  rw [← Finset.mul_sum, Flagged.bell_overlap, horth, hr, Matrix.one_apply]
  split <;> simp [Fintype.card_ne_zero]
end Nonadditivity.BellReadout
end
end

section

/- CapacityGap.BellColumns -/
noncomputable section
namespace Nonadditivity.BellColumns
open Finset Entropy Channels
open scoped Classical Matrix Kronecker ComplexOrder
variable {d G F : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F]
variable (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G)

def amplitude (a : G) := (Real.sqrt (1 / (Fintype.card d:ℝ)):ℂ) • Flagged.bellAmplitude (W a)
def projector (a : G) := Matrix.vecMulVec (amplitude W a) (star (amplitude W a))

/-- The normalized Bell input for displacement label a is a positive, trace-one matrix. -/
def input (a : G) : DensityMatrix (d×d) where
  matrix := projector W a
  positive := Matrix.posSemidef_vecMulVec_self_star _
  normalized := by
    let r : ℝ := Real.sqrt (1/(Fintype.card d:ℝ))
    have rr : r*r=1/(Fintype.card d:ℝ) := Real.mul_self_sqrt (by positivity)
    calc
      _ = ((r*r:ℝ):ℂ)*(∑ x,star (Flagged.bellAmplitude (W a) x)*Flagged.bellAmplitude (W a) x) := by
        rw [projector,Matrix.trace_vecMulVec,Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        simp [amplitude,r,Pi.star_apply,mul_comm,mul_assoc,mul_left_comm]
      _ = _ := by rw [Flagged.bell_overlap,orth,if_pos rfl,rr]; simp [Fintype.card_ne_zero]
end Nonadditivity.BellColumns
end
end

section

/- CapacityGap.Affinity -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

abbrev basis (a : DensityMatrix d) := a.positive.isHermitian.eigenvectorUnitary

/-- A real-valued spectral multiplier in the physical eigenbasis. -/
def spectral (U : unitary (Mat d)) (f : d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (f i : ℂ))

def root (a : DensityMatrix d) : Mat d := spectral (basis a) (fun i => Real.sqrt (a.weights i))
theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
end Nonadditivity.Affinity
end
end

section

/- CapacityGap.Moment -/
noncomputable section

open scoped Matrix Kronecker BigOperators ComplexConjugate

namespace Nonadditivity.Moment

variable {V d : Type*} [Fintype V] [Fintype d]

/-- The weighted squared Weyl coefficients are a two-copy expectation. -/
theorem twoCopy_identity (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsHermitian) :
    (∑ v, w v * Complex.normSq (ρ * W v).trace) =
      ((ρ ⊗ₖ ρ) * (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))).trace.re := by
  have adj (A : Matrix d d ℂ) : (ρ * Aᴴ).trace = conj (ρ * A).trace := by
    change (ρ * Aᴴ).trace = star (ρ * A).trace
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hρ.eq]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.trace_sum,
    Matrix.trace_smul, Matrix.trace_kronecker, adj, Complex.mul_conj, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
/-- The tensor product of one finite matrix for each block, in the function basis. -/
def blockTensor {ι α : Type*} [Fintype ι] (A : ι → Matrix α α ℂ) :
    Matrix (ι → α) (ι → α) ℂ := Matrix.of fun x y => ∏ j, A j (x j) (y j)
end Nonadditivity.Moment
end
end

section

/- CapacityGap.BlockWeyl -/
noncomputable section
namespace Nonadditivity.BlockWeyl
open Finset
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E d : Type*} [AddCommGroup E] [Module (ZMod p) E]
  [DecidableEq E] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem tensor_mul {n : ℕ} (A C : Fin n → Matrix d d ℂ) :
    Moment.blockTensor A * Moment.blockTensor C = Moment.blockTensor (fun i => A i*C i) := by
  ext a b
  simp only [Moment.blockTensor,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,←Finset.prod_mul_distrib]
end Nonadditivity.BlockWeyl
end
end

section

/- CapacityGap.DeterministicChannelsDilation -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
theorem tensor_one : Moment.blockTensor (fun _ : Fin n => (1 : Matrix d d ℂ)) = 1 := by
  classical
  ext a b
  simp only [Moment.blockTensor, Matrix.of_apply, Matrix.one_apply, prod_ite_zero]
  by_cases e : a = b
  · simp [e]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using e
    simpa [e] using (show ∃ x, ¬a x = b x from ⟨j,hj⟩)

omit [DecidableEq d] [Fintype d] in
theorem tensor_adjoint (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A)ᴴ = Moment.blockTensor (fun i => (A i)ᴴ) := by
  ext i j
  simp [Moment.blockTensor, Matrix.conjTranspose_apply]

omit [DecidableEq d] [Fintype d] in
theorem tensor_scaled (c : Fin n → ℂ) (A : Fin n → Matrix d d ℂ) :
    Moment.blockTensor (fun i => c i • A i) = (∏ i, c i) • Moment.blockTensor A := by
  ext x y
  simp [Moment.blockTensor, Finset.prod_mul_distrib]

omit [DecidableEq d] in
theorem tensor_trace (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A).trace = ∏ i, (A i).trace := by
  simp only [Moment.blockTensor, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.prod_sum]
end Nonadditivity.DeterministicCatalogue
end
end

section

/- CapacityGap.DeterministicEntropyMoment -/
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]

/-- Tensor product of local doubled operators, reordered by the two copies. -/
def pairedTensor (A : ι → Matrix (d × d) (d × d) ℂ) :
    Matrix ((ι → d) × (ι → d)) ((ι → d) × (ι → d)) ℂ :=
  Matrix.of fun x y => ∏ j, A j (x.1 j, x.2 j) (y.1 j, y.2 j)

omit [Fintype d] in
theorem regroup_local_operators (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ) :
    (∑ v : ι → V, (((∏ j, w j (v j)) : ℝ) : ℂ) •
      ((Moment.blockTensor (fun j => W j (v j))) ⊗ₖ (Moment.blockTensor (fun j => W j (v j)))ᴴ)) =
    pairedTensor (fun j => ∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)) := by
  classical
  ext x y : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Moment.blockTensor, pairedTensor, Matrix.of_apply,
    Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

private theorem pairedTensor_mul (A B : ι → Matrix (d × d) (d × d) ℂ) :
    pairedTensor (fun j => A j * B j) = pairedTensor A * pairedTensor B := by
  classical
  ext x y : 1
  simp only [pairedTensor, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]
  exact (Equiv.arrowProdEquivProdArrow ι (fun _ => d) (fun _ => d)).sum_comp
    (fun z => ∏ j, A j (x.1 j, x.2 j) (z.1 j, z.2 j) * B j (z.1 j, z.2 j) (y.1 j, y.2 j))

variable [DecidableEq d]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedTensor_diagonal (f : ι → d × d → ℂ) :
    pairedTensor (fun j => Matrix.diagonal (f j)) =
      Matrix.diagonal (fun x => ∏ j, f j (x.1 j, x.2 j)) := by
  classical
  ext x y : 1
  simp only [pairedTensor, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero]
  have heq : (∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j)) ↔ x = y := by
    constructor
    · intro h
      exact Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))
    · rintro rfl j
      rfl
  simp only [heq]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedTensor_one :
    pairedTensor (fun _ : ι => (1 : Matrix (d × d) (d × d) ℂ)) = 1 := by
  simp only [← Matrix.diagonal_one, pairedTensor_diagonal, Finset.prod_const_one]

omit [Fintype d] [DecidableEq ι] [DecidableEq d] in
private theorem pairedTensor_star (A : ι → Matrix (d × d) (d × d) ℂ) :
    pairedTensor (fun j => star (A j)) = star (pairedTensor A) := by
  ext x y : 1
  simp [pairedTensor, star_prod]

private theorem pairedTensor_unitary (U : ι → Matrix (d × d) (d × d) ℂ)
    (hU : ∀ j, U j ∈ unitary _) : pairedTensor U ∈ unitary _ := by
  rw [Unitary.mem_iff]
  have eqs j := Unitary.mem_iff.mp (hU j)
  rw [← pairedTensor_star, ← pairedTensor_mul, ← pairedTensor_mul]
  simp only [fun j => (eqs j).1, fun j => (eqs j).2, pairedTensor_one, and_self]

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The Euclidean operator norm is bounded by the product of local norms,
even when the local doubled operators have different eigenbases. -/
theorem pairedTensor_norm_le (A : ι → Matrix (d × d) (d × d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) : ‖pairedTensor A‖ ≤ ∏ j, ‖A j‖ := by
  classical
  let U (j : ι) := ((hA j).eigenvectorUnitary : Matrix (d × d) (d × d) ℂ)
  let f (j : ι) : d × d → ℂ := RCLike.ofReal ∘ (hA j).eigenvalues
  have hU j : U j ∈ unitary _ := (hA j).eigenvectorUnitary.property
  have spec j : A j = U j * Matrix.diagonal (f j) * star (U j) := by
    simpa only [Unitary.conjStarAlgAut_apply] using (hA j).spectral_theorem
  have hnorm j : ‖A j‖ = ‖f j‖ := by
    rw [spec j, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hU j)),
      CStarRing.norm_mem_unitary_mul _ (hU j), Matrix.l2_opNorm_diagonal]
  have hV := pairedTensor_unitary U hU
  have diag : pairedTensor A = pairedTensor U *
      pairedTensor (fun j => Matrix.diagonal (f j)) * star (pairedTensor U) := by
    rw [← pairedTensor_star, ← pairedTensor_mul, ← pairedTensor_mul]
    exact congrArg pairedTensor (funext spec)
  simp only [hnorm, diag, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
    CStarRing.norm_mem_unitary_mul _ hV, pairedTensor_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)).2
  intro x
  exact (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _))

/-- The weighted Weyl moment of an arbitrary joint state is bounded by the
product of the actual local doubled norms. Repeated and distinct forms may
occur in any order. -/
theorem heterogeneous_moment (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ)
    (hB : ∀ j, (∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)).IsHermitian)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, w j (v j)) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W j (v j))).trace) ≤
    ∏ j, ‖∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)‖ := by
  let B j := ∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)
  rw [Moment.twoCopy_identity _ _ _ ρ.positive.isHermitian, regroup_local_operators]
  refine le_trans ?_ (pairedTensor_norm_le B hB)
  apply AdjointPurity.state_expectation_re_le_opNorm (ρ.tensor ρ)
  change star (pairedTensor B) = pairedTensor B
  rw [← pairedTensor_star]
  exact congrArg pairedTensor (funext fun j => (hB j).eq)
end Nonadditivity.DeterministicEntropy
end
end

section

/- CapacityGap.MaskedPurity -/
noncomputable section
namespace Nonadditivity.MaskedPurity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- Parseval for a full trace-orthogonal unitary error basis. It suffices to
assume the Gram identity and the cardinality. -/
theorem parseval (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) :
    (Fintype.card d : ℝ) * ρ.purity = ∑ i, Complex.normSq (ρ.matrix * W i).trace := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul,
      horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun i => (W i)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have h := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c := fun i => B.repr ρ.matrix i
  have hsum : ∑ i, c i • (W i)ᴴ = ρ.matrix := by simpa [hB, c] using B.sum_repr ρ.matrix
  have hc (i : V) : D * c i = (ρ.matrix * W i).trace := by rw [← coordinate, hsum]
  have adj (i : V) : (ρ.matrix * (W i)ᴴ).trace = conj (ρ.matrix * W i).trace := by
    change _ = star _
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq]
  have hs : (ρ.matrix * ρ.matrix).trace = ∑ i, c i * (ρ.matrix * (W i)ᴴ).trace := by
    conv_lhs => arg 1; rhs; rw [← hsum]
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have heq : D * (ρ.purity : ℂ) = ∑ i, (Complex.normSq (ρ.matrix * W i).trace : ℂ) := by
    rw [← ρ.trace_square_eq_purity, hs, Finset.mul_sum]
    simp [← mul_assoc, hc, adj, Complex.mul_conj]
  dsimp [D] at heq
  exact_mod_cast heq
end Nonadditivity.MaskedPurity
end
end

section

/- CapacityGap.NonadditiveSeparation -/
noncomputable section
namespace Nonadditivity.Dilation
open ActualConsequences Channels RegularizedHolevo
/-- A uniform bound in nats passes to the model's regularized capacity in bits. -/
theorem cap_of_block_bounds (T : FiniteQuantumChannel) (B : ℝ)
    (blocks : ∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ B) :
    T.regularizedHolevo * Real.log 2 ≤ B := by
  apply (le_div_iff₀ Scalar.log_two_pos).mp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact (le_div_iff₀ Scalar.log_two_pos).mpr (blocks n)

end Nonadditivity.Dilation
end
end

section

/- CapacityGap.MaskLipschitz -/
noncomputable section
namespace Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Nonempty d] in
theorem uniform_cost {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    ρ.vonNeumann ≤ b.vonNeumann ∧ b.vonNeumann ≤ ρ.vonNeumann + Real.log (Fintype.card G) := by
  let w (_ : G) : ℝ := 1/(Fintype.card G:ℝ)
  have pos (x) : 0 ≤ w x := by dsimp [w]; positivity
  have hs : ∑ x, w x=1 := by simp [w,Fintype.card_ne_zero]
  let a (i : G) := ρ.unitaryConjugate (U i)
  have eq : (KrausChannel.uniformUnitary U).output ρ = DensityMatrix.mixture w pos hs a := by
    apply DensityMatrix.ext
    change (KrausChannel.randomUnitary _ _ _ U).map ρ.matrix=_
    rw [KrausChannel.randomUnitary_map]
    simp only [DensityMatrix.mixture_matrix,a,DensityMatrix.unitaryConjugate,Matrix.star_eq_conjTranspose,w]
  have same : ∑ x, w x*(a x).vonNeumann = ρ.vonNeumann := by
    simp only [a,DensityMatrix.unitaryConjugate_entropy,← Finset.sum_mul,hs,one_mul]
  have lo := EntropyMixtures.densityMatrix_mixture_entropy_concave w pos hs a
  have hi := EntropyMixtures.densityMatrix_mixture_entropy_upper w pos hs a
  dsimp only
  rw [eq, same] at *
  exact ⟨lo,by linarith only [hi,shannon_le_log_card w pos hs]⟩
end Nonadditivity.MaskLipschitz
end
end

section

/- CapacityGap.SubsetCapacity -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical
def prob (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G:ℝ)⁻¹

theorem prob_sum (G : Type*) [Fintype G] [Nonempty G] : ∑ k : G, prob G k = 1 := by
  simp [prob,Fintype.card_ne_zero]
end Nonadditivity.SubsetCapacity
end
end

section

/- CapacityGap.PhysicalWeyl -/
noncomputable section
namespace Nonadditivity.PhysicalWeyl

open Finset Submodule
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The subspace equals its orthogonal complement. In a nondegenerate
alternating form its dimension is exactly half the ambient dimension. -/
theorem lagrangian [Finite V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) :
    ∃ L R : Submodule K V, L = B.orthogonal L ∧ IsCompl L R ∧
      Module.finrank K R + Module.finrank K R = Module.finrank K V := by
  classical
  let _ : Finite (Submodule K V) := Finite.of_injective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule K V)
  let iso := univ.filter fun W : Submodule K V => W ≤ B.orthogonal W
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image iso (fun W => Module.finrank K W)
    (show iso.Nonempty from ⟨⊥, mem_filter.mpr ⟨mem_univ _,bot_le⟩⟩)
  have hi := (mem_filter.mp hL).2
  have eq : L = B.orthogonal L := le_antisymm hi (by
    intro x hx
    by_contra hnot
    let T := L ⊔ K ∙ x
    have hlt : L < T := lt_of_le_of_ne le_sup_left (fun h => hnot
      (h.symm ▸ ((le_sup_right : K ∙ x ≤ T) (mem_span_singleton_self x))))
    have hnew : T ≤ B.orthogonal T := by
      intro v hv w hw
      obtain ⟨l,hl,u,hu,rfl⟩ := mem_sup.mp hv
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
      obtain ⟨l',hl',u',hu',rfl⟩ := mem_sup.mp hw
      obtain ⟨b,rfl⟩ := mem_span_singleton.mp hu'
      have hll : B l' l = 0 := hi hl l' hl'
      have hxl : B x l = 0 := ha.isRefl l x (hx l hl)
      have hlx : B l' x = 0 := hx l' hl'
      change B (l'+b • x) (l+a • x) = 0
      simp [hll,hxl,hlx,ha x]
    exact (not_lt_of_ge (hmax T (mem_filter.mpr ⟨mem_univ _,hnew⟩))) (finrank_lt_finrank_of_lt hlt))
  obtain ⟨R,hR⟩ := L.exists_isCompl
  refine ⟨L,R,eq,hR,?_⟩
  have d := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) L
  have hker : LinearMap.ker B = ⊥ := LinearMap.ker_eq_bot'.mpr (fun x hx => hn.1 x (by simp [hx]))
  rw [←eq,hker,inf_bot_eq,finrank_bot,add_zero] at d
  have d' := Submodule.finrank_add_eq_of_isCompl hR
  omega
end Nonadditivity.PhysicalWeyl
end
end

section

/- CapacityGap.TensorFlags -/
/-! The Kraus matrices of actual positive tensor powers, expressed in
the coordinate-function ordering used by the physical mask estimates. -/
noncomputable section
namespace Nonadditivity.TensorFlags
open Channels Entropy RegularizedHolevo
open scoped Matrix Kronecker
universe u

def tuple (α : Type u) : (n : ℕ) → PositiveTensorIndex α n ≃ (Fin (n+1) → α)
  | 0 => ⟨fun x _ => x, fun v => v 0, fun _ => rfl, fun v => funext (fun i => congrArg v ((Fin.eq_zero i).symm))⟩
  | n+1 => ((tuple α n).prodCongr (Equiv.refl α)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1+1) => α)))

theorem tuple_castSucc {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) (i : Fin (n+1)) :
    tuple α (n+1) (x,z) i.castSucc = tuple α n x i := Fin.snoc_castSucc (α:=fun _ => α) z (tuple α n x) i

theorem tuple_last {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) :
    tuple α (n+1) (x,z) (Fin.last (n+1)) = z := Fin.snoc_last (α:=fun _ => α) z (tuple α n x)

theorem tensor_kraus {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    (T : KrausChannel a b c) (n : ℕ) (k : PositiveTensorIndex c n) (i : PositiveTensorIndex b n)
    (j : PositiveTensorIndex a n) :
    (positiveTensorPower T n).kraus k i j =
      ∏ x, T.kraus (tuple c n k x) (tuple b n i x) (tuple a n j x) := by
  induction n with
  | zero => simp [tuple]; rfl
  | succ n ih =>
    rcases k with ⟨k,t⟩
    rcases i with ⟨i,r⟩
    rcases j with ⟨j,s⟩
    change (positiveTensorPower T n).kraus k i j*T.kraus t r s = _
    rw [Fin.prod_univ_castSucc]
    simp_rw [tuple_castSucc,tuple_last,ih]

/-- Regroup the flag string and quantum coordinates of the physical output. -/
def regroup (a b : Type*) (n : ℕ) : PositiveTensorIndex (a×b) n ≃ (Fin (n+1) → a) × (Fin (n+1) → b) :=
  (tuple (a×b) n).trans (Equiv.arrowProdEquivProdArrow (Fin (n+1)) (fun _ => a) (fun _ => b))

theorem flagged_kraus {F d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]
    [Fintype F] [DecidableEq F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (k : K) (f : F) (x y : d) :
    (Flagged.channel w hw hs U flag).kraus k (f,x) y =
      if flag k=f then (Real.sqrt (w k):ℂ)*(U k : Matrix d d ℂ) x y else 0 := by
  simp [Flagged.channel, Flagged.attach, Channels.KrausChannel.randomUnitary, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Channels.selector, Prod.mk.injEq, eq_comm, Matrix.smul_apply]
  all_goals split <;> simp_all

/-- The actual n+1 use flagged channel is a single flagged channel with
product sampling and tensor-product unitaries, up to basis and environment
permutations. All map equalities apply to arbitrary joint input matrices. -/
theorem power_map {F d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]
    [Fintype F] [DecidableEq F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (n : ℕ)
    (A : (Fin (n+1) → K) → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ (k : Fin (n+1) → K) (x y : Fin (n+1) → d), (A k : Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ) x y = ∏ j,(U (k j) : Matrix d d ℂ) (x j) (y j)) :
    let T := (positiveTensorPower (Flagged.channel w hw hs U flag) n).reindex (tuple d n) (regroup F d n)
    let S := Flagged.independentChannel w hw hs flag id A
    ∀ X, T.map X = S.map X := by
  intro T S X
  apply (KrausChannel.map_eq_of_kraus_equiv T S (tuple K n) _ X).symm
  intro k
  ext ⟨b,x⟩ y : 1
  let t := (tuple K n).symm k
  let i := (regroup F d n).symm (b,x)
  let a := (tuple d n).symm y
  have qt (j : Fin (n+1)) : tuple K n t j = k j := by simp [t]
  have qa (j : Fin (n+1)) : tuple d n a j = y j := by simp [a]
  have qi (j : Fin (n+1)) : tuple (F×d) n i j = (b j,x j) := by
    change tuple (F×d) n ((tuple (F×d) n).symm (fun j => (b j,x j))) j = _
    simp
  change (Flagged.channel _ _ _ _ _).kraus k (b,x) y =
    (positiveTensorPower (Flagged.channel w hw hs U flag) n).kraus t i a
  rw [flagged_kraus,tensor_kraus]
  simp_rw [qi,qt,qa,flagged_kraus]
  change (if (fun j => flag (k j))=b then ((Real.sqrt (∏ j,w (k j)):ℝ):ℂ)*
    (A (fun j => k j) : Matrix _ _ ℂ) x y else 0) = _
  rw [Real.sqrt_prod _ (fun j _ => hw (k j)),Complex.ofReal_prod,tensor]
  simp only [Fintype.prod_ite_zero,Finset.prod_mul_distrib,funext_iff]

theorem power_holevo {F d K : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype K]
    [Fintype F] [DecidableEq F] [Nonempty F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (n : ℕ)
    (A : (Fin (n+1) → K) → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ (k : Fin (n+1) → K) (x y : Fin (n+1) → d), (A k : Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ) x y = ∏ j,(U (k j) : Matrix d d ℂ) (x j) (y j)) :
    (positiveTensorPower (Flagged.channel w hw hs U flag) n).holevo =
      (Flagged.independentChannel w hw hs flag id A).holevo := by
  rw [← KrausChannel.holevo_reindex _ (tuple d n) (regroup F d n)]
  exact KrausChannel.holevo_eq_of_map_eq _ _ (power_map w hw hs U flag n A tensor)

end Nonadditivity.TensorFlags
end
end


