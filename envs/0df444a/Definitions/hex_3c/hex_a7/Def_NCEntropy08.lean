-- Prove2me | Definitions.hex_3c.hex_a7.Def_NCEntropy08
-- name    : NCEntropy08
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:13.434484+00:00
-- url     : https://prove2.me/theorems/3ca7e39f-69be-5f1a-b317-079ec29646e3
-- title:
--   Entropy gains under displacement averages
-- statement:
--   For a fixed state, the entropy increase from averaging over a displacement subgroup is monotone and submodular in the subgroup. Enlarging the subgroup by an index of at most $2^r$ costs at most $r$ bits. Applying these estimates to the two ordinary masks and to a switched mask controls entropy in the presence of a reference system.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.EmptyMask, Noncomputability.FactorSwap, Noncomputability.PairedPurity, Noncomputability.Spectator.

import Definitions.hex_6e.hex_b8.Def_NCEntropy07
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.FieldTheory.Finiteness

/- Noncomputability.EmptyMask -/
section
/-! # The state of a register when no blocks are retained

The identity coefficient is the untouched reference marginal.
When the mask erases every other coefficient, the masked register
is maximally mixed and independent of the entire reference.
-/

namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Finset
open scoped Matrix
set_option synthInstance.maxSize 4096

section Coefficients

variable {E B V : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]

theorem coeff_identity (ρ : QIT.State (E × B)) :
    coeff ρ.matrix (1 : Matrix B B ℂ) = ρ.marginalA.matrix := by
  ext i j : 1
  rw [coeff, Matrix.mul_one]
  rfl

/-- Each matrix unit expands in the trace basis, including those used
to recover off-diagonal entries of an arbitrary joint state. -/
theorem coeff_ext [Nonempty B] [Fintype V] [DecidableEq V]
    (P : V → Matrix B B ℂ) (hP : Purity.TraceBasis P)
    (ρ σ : QIT.State (E × B)) (h : ∀ v, coeff ρ.matrix (P v) = coeff σ.matrix (P v)) :
    ρ = σ := by
  apply QIT.State.ext
  ext ⟨i,a⟩ ⟨j,c⟩ : 1
  have entry (X : Matrix (E × B) (E × B) ℂ) :
      (Fintype.card B : ℂ) * X (i,a) (j,c) =
        ∑ v, star (P v c a) • coeff X (P v) i j := by
    calc
      _ = (((Fintype.card B : ℂ) • Matrix.single c a (1 : ℂ)) * block X i j).trace := by
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_single_mul, one_smul]
        rfl
      _ = _ := by
        rw [single_expansion P hP, Matrix.sum_mul, Matrix.trace_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm]
        rfl
  have hc : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  simp only [entry, h]

/-- A maximally mixed spectator gives zero coefficient on every
traceless observable of the spectator. -/
theorem mixed_coeff_zero [Nonempty B] (ρ : QIT.State E) (M : Matrix B B ℂ)
    (hM : M.trace = 0) :
    coeff (ρ.prod (QIT.State.maximallyMixed B)).matrix M = 0 := by
  ext i j : 1
  have blk : block (ρ.prod (QIT.State.maximallyMixed B)).matrix i j =
      ρ.matrix i j • (QIT.State.maximallyMixed B).matrix := rfl
  rw [coeff, blk, QIT.State.maximallyMixed_matrix, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, hM, smul_zero, smul_zero]
  rfl

end Coefficients

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
  (U : Dual d → unitary (Register b m)) (hU : ActsBySigns d e U)
  {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m))

include hU

theorem retain_marginal :
    (twirlState U (forget d S) ρ).marginalA = ρ.marginalA := by
  apply QIT.State.ext
  have ok : support d 0 ⊆ S := by simp [support]
  have h := retain_coeff d e S U hU ρ 0
  rw [if_pos ok, map_zero, W_zero, coeff_identity, coeff_identity] at h
  exact h

/-- Erasing every block gives an independent maximally mixed register. -/
theorem empty_twirl :
    twirlState U (forget d ∅) ρ = ρ.marginalA.prod (QIT.State.maximallyMixed (Rows b m)) := by
  apply coeff_ext (fun x => W (e x)) (pauli_basis d e)
  intro x
  rw [retain_coeff d e ∅ U hU ρ x]
  split
  · rename_i hx
    have zero : x = 0 := by
      funext i
      by_contra hi
      exact notMem_empty i (hx (mem_filter.mpr ⟨mem_univ i, hi⟩))
    rw [zero, map_zero, W_zero, coeff_identity, coeff_identity]
    exact (QIT.State.partialTraceB_prod _ _).symm
  · rename_i hx
    have ne : e x ≠ 0 := by
      intro h
      have z : x = 0 := e.injective (h.trans (map_zero e).symm)
      exact hx (by simp [z, support])
    exact (mixed_coeff_zero _ _ (W_trace_zero _ ne)).symm

end Noncomputability.Mask
end

/- Noncomputability.FactorSwap -/
section
/-!
# Extracting a factor and averaging on the opposite register

After the swap, each block of the extracted state is a fixed linear
combination of the original reference blocks. Consequently any local
unitary average can be applied before or after extracting the factor.
-/

noncomputable section
namespace Noncomputability.ReferencePurity
open Finset
open scoped Matrix Classical

variable {E B A C G : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [AddGroup G] [Fintype G]

theorem purity_swap (ρ : QIT.State (E × B)) :
    (Purity.density (ρ.reindex (Equiv.prodComm E B))).purity = (Purity.density ρ).purity := by
  rw [← hsSq_density, ← hsSq_density]
  unfold hsSq
  refine Fintype.sum_equiv (Equiv.prodComm B E) _ _ fun x => ?_
  exact Fintype.sum_equiv (Equiv.prodComm B E) _ _ fun y => rfl

private theorem swapped_block (ρ : QIT.State (E × B))
    (J : Matrix (A × C) E ℂ) (hJ : Jᴴ * J = 1) (a a' : A) :
    block ((factorState (ρ.reindex (Equiv.prodComm E B)) J hJ).reindex
      (Equiv.prodComm B A)).matrix a a' =
      ∑ c, ∑ j, ∑ i, (J (a,c) i * Jᴴ j (a',c)) • block ρ.matrix i j := by
  ext x y : 1
  change block (factorState (ρ.reindex (Equiv.prodComm E B)) J hJ).matrix x y a a' = _
  rw [factor_block]
  simp only [QIT.partialTraceB, Matrix.mul_apply, sum_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  change J (a,c) i * ρ.matrix (i,x) (j,y) * Jᴴ j (a',c) =
    J (a,c) i * Jᴴ j (a',c) * ρ.matrix (i,x) (j,y)
  exact mul_right_comm _ _ _

private def averageMap (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G) :
    Matrix B B ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := (Fintype.card H : ℂ)⁻¹ • ∑ g : H, (U g.val).val * X * (U g.val).valᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, sum_add_distrib, smul_add]
  map_smul' a X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    exact smul_comm _ _ _

private theorem twirl_average (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G)
    (ρ : QIT.State (E × B)) (i j : E) :
    block (twirlState U H ρ).matrix i j = averageMap U H (block ρ.matrix i j) :=
  twirl_block U H ρ i j

/-- Factor extraction on E commutes with a subgroup twirl on B, including
for entangled inputs and for isometries with a discarded register. -/
theorem factor_swap (ρ : QIT.State (E × B)) (J : Matrix (A × C) E ℂ) (hJ : Jᴴ * J = 1)
    (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G) :
    factorState ((twirlState U H ρ).reindex (Equiv.prodComm E B)) J hJ =
      (twirlState U H ((factorState (ρ.reindex (Equiv.prodComm E B)) J hJ).reindex
        (Equiv.prodComm B A))).reindex (Equiv.prodComm A B) := by
  apply QIT.State.ext
  ext ⟨x,a⟩ ⟨y,a'⟩ : 1
  change block ((factorState ((twirlState U H ρ).reindex (Equiv.prodComm E B)) J hJ).reindex
      (Equiv.prodComm B A)).matrix a a' x y =
    block (twirlState U H ((factorState (ρ.reindex (Equiv.prodComm E B)) J hJ).reindex
      (Equiv.prodComm B A))).matrix a a' x y
  simp only [swapped_block, twirl_average, map_sum, map_smul]

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.PairedPurity -/
section
/-!
# A purity bound for the two ordinary masks

Project onto one enclosing factor of the first register. It depends
only on the retained set, so the same projection can be made before
the second mask. The reference estimate then applies to the projected
input, including its correlations across the ports.
-/
namespace Noncomputability.Mask
open ReferencePurity Purity RealPauli Survival Finset
open scoped Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (n : ℕ) (hc : Fintype.card Ω = 60*n)
    (small : ∀ S, nullity d e S ≤ 240*n)
include hc small

/-- A fixed choice of the implementing unitaries suffices. -/
theorem ordinary_purity (V : Dual d → unitary (Register b m)) (hV : ActsBySigns d e V)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)) :
    (2 : ℝ)^(b*m) * ∑ g, weight d g * (density (twirlState V (erase d g) ρ)).purity ≤
      2^(180*n) := by
  let P := fun x => W (e x)
  let σ := fun g => twirlState V (erase d g) ρ
  have act : MaskAction P ρ σ (keep d) :=
    twirl_action P ρ V (erase d) (keep d) (fun φ x => sign (φ x))
      (fun g h x => sign_add (g x) (h x)) hV (keep_iff d)
  choose R dim using fun S => enclose d e S ρ
  have size (S) : (R S).dim ≤ 2^(width d S + 120*n) := by
    rw [dim]
    exact Nat.pow_le_pow_right (by decide) (by have := small S; omega)
  have hd : Fintype.card (Rows b m) = 2^(b*m) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have bound (S) : (R S).purity ≤ 1 := by
    letI := (R S).finite
    letI := (R S).decidable
    exact purity_le_one (R S).reduced
  exact (reference_bound n (b*m) 1 P (pauli_basis d e) ρ σ (weight d)
    (keep d) (support d) (width d) hd hc act (survive_le d) R size bound).trans_eq (mul_one _)

set_option maxHeartbeats 1400000 in
theorem paired_purity (U V : Dual d → unitary (Register b m))
    (hU : ActsBySigns d e U) (hV : ActsBySigns d e V)
    (ρ : QIT.State (PairRows b m)) (S : Finset Ω) :
    (2 : ℝ)^(2*(b*m)) * ∑ g, weight d g *
      (density (twirlState U (forget d S) (afterSecond d V ρ g))).purity ≤
      2^(width d S + 300*n) := by
  obtain ⟨a,J,hJ,ha,proj⟩ := retain_purity d e S U hU
  let τ := (factorState (ρ.reindex (Equiv.prodComm _ _)) J hJ).reindex (Equiv.prodComm _ _)
  let p (g) := (density (twirlState U (forget d S) (afterSecond d V ρ g))).purity
  let q (g) := (density (twirlState V (erase d g) τ)).purity
  have point (g) : (2 : ℝ)^(b*m) * p g ≤ 2^a * q g := by
    have h := proj (afterSecond d V ρ g)
    rw [afterSecond, factor_swap, purity_swap] at h
    exact h
  have mean : (2 : ℝ)^(b*m) * (∑ g, weight d g * p g) ≤
      2^a * (∑ g, weight d g * q g) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_left_comm, mul_left_comm ((2 : ℝ)^a)]
    exact mul_le_mul_of_nonneg_left (point g) (weight_nonneg d g)
  rw [two_mul, pow_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left mean (by positivity : (0 : ℝ) ≤ 2^(b*m))).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (ordinary_purity d e n hc small V hV τ)
    (by positivity : (0 : ℝ) ≤ 2^a)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := small S; omega)

end Noncomputability.Mask
end

/- Noncomputability.Spectator -/
section
/-! # Removing a mixed spectator from the entropy difference -/

namespace Noncomputability.Control
open Finset

private theorem mixed_entropy (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (QIT.State.maximallyMixed J).vonNeumann = QIT.log2 (Fintype.card J) := by
  let n := (Fintype.card J : ℝ)
  have hn : n ≠ 0 := by unfold n; positivity
  have diag : (QIT.State.maximallyMixed J).matrix =
      Matrix.diagonal (fun _ : J => Complex.ofReal (n⁻¹)) := by
    ext i j
    by_cases h : i = j <;> simp [h, n]
  rw [QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ (fun _ => n⁻¹) diag,
    sum_const, card_univ, nsmul_eq_mul]
  change -(n * QIT.xlog2 n⁻¹) = QIT.log2 n
  rw [QIT.xlog2, if_neg (inv_ne_zero hn), ← mul_assoc, mul_inv_cancel₀ hn, one_mul,
    QIT.log2, QIT.log2, Real.log_inv, neg_div, neg_neg]

theorem spectator_entropy {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] (ω : QIT.State A) (σ : QIT.State I)
    (J : Type) [Fintype J] [DecidableEq J] (h : WithSpectator ω σ J) :
    ω.vonNeumann = σ.vonNeumann + QIT.log2 (Fintype.card J) := by
  obtain ⟨hJ, f, M, hM, eq⟩ := h
  rw [← QIT.State.vonNeumann_reindex ω f,
    Sharing.entropy_conjugation (σ.prod (QIT.State.maximallyMixed J)) (ω.reindex f) M hM eq,
    QIT.State.vonNeumann_prod, mixed_entropy]

/-- Replacing the retained register by a uniform spectator leaves the
conditional entropy, after adding back the retained width. -/
theorem spectator_gap {A I B J : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    (ω η : QIT.State A) (σ : QIT.State (I × B)) (k : ℕ) (hk : Fintype.card I = 2^k)
    (hω : WithSpectator ω σ J) (hη : WithSpectator η σ.marginalB (I × J)) :
    ω.vonNeumann - η.vonNeumann + k = σ.conditionalEntropy := by
  haveI : Nonempty J := by
    obtain ⟨hJ, _⟩ := hω
    exact hJ
  have add : QIT.log2 (Fintype.card (I × J)) = k + QIT.log2 (Fintype.card J) := by
    rw [Fintype.card_prod, hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      QIT.log2, QIT.log2, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      add_div, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rw [spectator_entropy ω σ J hω, spectator_entropy η σ.marginalB (I × J) hη, add,
    QIT.State.conditionalEntropy_eq]
  ring

end Noncomputability.Control
end

/- Noncomputability.SpectatorBasis -/
section
/-! # Adjoining a maximally mixed spectator after a basis change -/

namespace Noncomputability.Control
open scoped Matrix Kronecker

variable {A I B J : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] [Nonempty B]

private theorem reindex_uniform [Nonempty J] (g : B ≃ J) :
    ((QIT.State.maximallyMixed B).reindex g).matrix = (QIT.State.maximallyMixed J).matrix := by
  ext i j
  simp [Fintype.card_congr g, Matrix.one_apply]

/-- Extend the change of basis by the identity on the spectator. -/
theorem spectator_conjugate (ρ : QIT.State A) (σ : QIT.State I) (f : A ≃ I) (g : B ≃ J)
    (M : Matrix I I ℂ) (hM : Mᴴ * M = 1)
    (h : (ρ.reindex f).matrix = M * σ.matrix * Mᴴ) :
    WithSpectator (ρ.prod (QIT.State.maximallyMixed B)) σ J := by
  haveI : Nonempty J := Nonempty.map g inferInstance
  refine ⟨inferInstance, Equiv.prodCongr f g, M ⊗ₖ (1 : Matrix J J ℂ), ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hM, Matrix.one_mul, Matrix.one_kronecker_one]
  · change (ρ.reindex f).matrix ⊗ₖ ((QIT.State.maximallyMixed B).reindex g).matrix =
      (M ⊗ₖ (1 : Matrix J J ℂ)) * (σ.matrix ⊗ₖ (QIT.State.maximallyMixed J).matrix) *
        (M ⊗ₖ (1 : Matrix J J ℂ))ᴴ
    rw [h, reindex_uniform g, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem spectator_reindex (ρ : QIT.State A) (σ : QIT.State I) (f : A ≃ I) (g : B ≃ J)
    (h : ρ.reindex f = σ) :
    WithSpectator (ρ.prod (QIT.State.maximallyMixed B)) σ J := by
  exact spectator_conjugate ρ σ f g 1 (by simp) (by simp [h])

end Noncomputability.Control
end

/- Noncomputability.ReferenceEnds -/
section
/-! # The two endpoint entropies and the ordinary mask with a reference -/
namespace Noncomputability.Mask
open ReferencePurity Purity RealPauli Survival Finset

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (RealPauli.Register b m))
    (act : ActsBySigns d e U) {E : Type} [Fintype E] [DecidableEq E]
    (ρ : QIT.State (E × Survival.Rows b m))

include act

/-- The trivial group preserves the joint state. Averaging over the whole
dual leaves the reference and an independent maximally mixed register. -/
theorem reference_ends :
    (twirlState U ⊥ ρ).vonNeumann = ρ.vonNeumann ∧
    (twirlState U ⊤ ρ).vonNeumann = ρ.marginalA.vonNeumann + ((b*m : ℕ) : ℝ) := by
  constructor
  · have all : forget d univ = ⊥ := by
      apply eq_bot_iff.mpr
      intro φ h
      exact AddSubgroup.mem_bot.mpr (AddMonoidHom.ext fun x => h x (subset_univ _))
    rw [← all]
    apply congrArg QIT.State.vonNeumann
    apply coeff_ext (fun x => W (e x)) (pauli_basis d e)
    intro x
    rw [retain_coeff d e univ U act ρ x, if_pos (subset_univ _)]
  · have none : forget d ∅ = ⊤ := by
      apply eq_top_iff.mpr
      intro φ _ x hx
      have zero : x = 0 := by
        funext i
        by_contra hi
        exact notMem_empty i (hx (mem_filter.mpr ⟨mem_univ i,hi⟩))
      rw [zero, map_zero]
    have dim : (Fintype.card (Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
      simp [Rows, Sharing.Word, ZMod.card, pow_mul]
    have view := Control.spectator_reindex ρ.marginalA ρ.marginalA (Equiv.refl E)
      (Equiv.refl (Rows b m)) (QIT.State.ext rfl)
    rw [← none, empty_twirl d e U act ρ, Control.spectator_entropy _ _ _ view,
      QIT.log2, dim, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- The purity estimate for the fixed action gives a uniform lower bound
in bits, independent of the dimension of the reference. -/
theorem reference_ordinary (n : ℕ) (count : Fintype.card Ω = 60*n)
    (small : ∀ S, nullity d e S ≤ 240*n) :
    ((b*m : ℕ) : ℝ) - 180*n ≤ ∑ g, weight d g * (twirlState U (erase d g) ρ).vonNeumann := by
  have h := ordinary_purity d e n count small U act ρ
  rw [mul_comm] at h
  have bound := entropy_of_mean_purity (weight d) (weight_nonneg d) (weight_sum d)
    (fun g => twirlState U (erase d g) ρ)
    (show 0 < (2 : ℝ)^(180*n) / 2^(b*m) by positivity)
    ((le_div_iff₀ (by positivity)).mpr h)
  rw [QIT.log2, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', neg_sub] at bound
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using bound

end Noncomputability.Mask
end

/- Noncomputability.SignProduct -/
section
/-!
# The multiplication law follows from the signs

A choice of phases for the implementing unitaries need not be consistent
across labels. Two unitaries giving the same signs differ by a scalar
of modulus one, which suffices for the subgroup entropy inequality.
-/

namespace Noncomputability.Mask
open Nonadditivity BellTensor Purity RealPauli Survival
open scoped Matrix Kronecker

private theorem same_action {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [DecidableEq X] {P : X → Matrix A A ℂ} (basis : TraceBasis P)
    (U V : unitary (Matrix A A ℂ))
    (h : ∀ x, U.valᴴ * P x * U.val = V.valᴴ * P x * V.val) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ U.val = c • V.val := by
  have uu : U.val * U.valᴴ = 1 := U.property.2
  have vv : V.val * V.valᴴ = 1 := V.property.2
  have vh : V.valᴴ * V.val = 1 := V.property.1
  have comm (x) : P x * (U.val * V.valᴴ) = (U.val * V.valᴴ) * P x := by
    have eq := congrArg (fun M => U.val * M * V.valᴴ) (h x)
    simpa only [← Matrix.mul_assoc, uu, Matrix.one_mul,
      Matrix.mul_assoc _ V.val V.valᴴ, vv, Matrix.mul_one] using eq
  obtain ⟨c,hc⟩ := basis.commutant _ comm
  have he : U.val = c • V.val := by
    have e := congrArg (fun M => M * V.val) hc
    simpa only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_assoc, vh, Matrix.mul_one] using e.symm
  refine ⟨c, ?_, he⟩
  rw [he, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, vv, smul_smul] at uu
  obtain ⟨i⟩ := ‹Nonempty A›
  have v := congrArg (fun M : Matrix A A ℂ => (M i i).re) uu
  simpa [Matrix.smul_apply, Complex.mul_conj] using v

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))

theorem signs_projective (hU : ActsBySigns d e U) (y z : Dual d) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ (U y).val * (U z).val = c • (U (y+z)).val := by
  apply same_action (pauli_basis d e) (U y * U z) (U (y+z))
  intro x
  change ((U y).val * (U z).val)ᴴ * W (e x) * ((U y).val * (U z).val) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (U z).valᴴ (U y).valᴴ (W (e x)),
    ← Matrix.mul_assoc _ (U y).val (U z).val, Matrix.mul_assoc (U z).valᴴ _ (U y).val,
    hU y x, Matrix.mul_smul, Matrix.smul_mul, hU z x, hU (y+z) x,
    smul_smul, AddMonoidHom.add_apply, sign_add]

theorem first_projective (hU : ActsBySigns d e U) (y z : Dual d) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      (onFirst d U y).val * (onFirst d U z).val = c • (onFirst d U (y+z)).val := by
  obtain ⟨c,hc,eq⟩ := signs_projective d e U hU y z
  refine ⟨c,hc,?_⟩
  change ((1 : Register b m) ⊗ₖ (U y).val) * (1 ⊗ₖ (U z).val) = c • (1 ⊗ₖ (U (y+z)).val)
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, eq, Matrix.kronecker_smul]

end Noncomputability.Mask
end

/- Noncomputability.TwirlGainModel -/
section
/-! # Entropy gain from averaging over one displacement subgroup -/
noncomputable section
namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl
open scoped Classical Matrix

variable {G A : Type} [AddCommGroup G] [Fintype G] [Fintype A] [DecidableEq A]

/-- Entropy increase in bits on the original state. -/
def gain (U : G → unitary (Matrix A A ℂ)) (ρ : DensityMatrix A) (H : AddSubgroup G) : ℝ :=
  ((twirl (fun i : H => U i) ρ).vonNeumann - ρ.vonNeumann) / Real.log 2

end Noncomputability.Masks
end
end

/- Noncomputability.TwirlCost -/
section
/-! # Entropy cost of enlarging a displacement subgroup

Average first over the smaller subgroup and then over one representative of each
coset in the larger subgroup. The second average increases entropy by at most
the logarithm of the index.
-/
noncomputable section
namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl Channels Collision
open scoped Classical Matrix

variable {G A : Type} [AddCommGroup G] [Fintype G] [Fintype A] [DecidableEq A]

private theorem cosets (H K : AddSubgroup G) (le : H ≤ K) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (v : Q → G) (e : Q × H ≃ K),
      ∀ q h, (e (q,h)).val = v q + h.val := by
  let proj := QuotientAddGroup.mk' H
  let Q := Set.range (fun k : K => proj k.val)
  let rep (q : Q) : K := Classical.choose q.property
  have section_eq (q : Q) : proj (rep q).val = q.val := Classical.choose_spec q.property
  let join (p : Q × H) : K :=
    ⟨(rep p.1).val + p.2.val, K.add_mem (rep p.1).property (le p.2.property)⟩
  have key (q : Q) (h : H) : proj (join (q,h)).val = q.val := by
    change proj ((rep q).val + h.val) = _
    rw [map_add, section_eq, show proj h.val = 0 from
      (QuotientAddGroup.eq_zero_iff h.val).mpr h.property, add_zero]
  have bij : Function.Bijective join := by
    constructor
    · rintro ⟨q,h⟩ ⟨q',h'⟩ eq
      have hq : q = q' := Subtype.ext (by rw [← key q h, ← key q' h', eq])
      subst q'
      have hh : h = h' := Subtype.ext (add_left_cancel
        (show (rep q).val + h.val = (rep q).val + h'.val from congrArg Subtype.val eq))
      rw [hh]
    · intro k
      let q : Q := ⟨proj k.val, k, rfl⟩
      have mem : k.val - (rep q).val ∈ H :=
        QuotientAddGroup.eq_iff_sub_mem.mp (section_eq q).symm
      refine ⟨(q, ⟨_,mem⟩), Subtype.ext ?_⟩
      exact add_sub_cancel _ _
  exact ⟨Q, (Set.finite_range _).fintype, ⟨⟨proj (0 : K).val, 0, rfl⟩⟩,
    fun q => (rep q).val, Equiv.ofBijective join bij, fun _ _ => rfl⟩

private theorem twirl_matrix {I : Type} [Fintype I] [Nonempty I]
    (U : I → unitary (Matrix A A ℂ)) (ρ : DensityMatrix A) :
    (twirl U ρ).matrix = (Fintype.card I : ℂ)⁻¹ • ∑ i, translate U i ρ.matrix := by
  change (KrausChannel.uniformUnitary U).map ρ.matrix = _
  simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, translate, Finset.smul_sum]

private theorem twirl_cosets (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) (H K : AddSubgroup G) {Q : Type} [Fintype Q] [Nonempty Q]
    (v : Q → G) (e : Q × H ≃ K) (he : ∀ q h, (e (q,h)).val = v q + h.val) :
    twirl (fun q => U (v q)) (twirl (fun h : H => U h) ρ) =
      twirl (fun k : K => U k) ρ := by
  apply DensityMatrix.ext
  rw [twirl_matrix, twirl_matrix, twirl_matrix]
  have term (q : Q) :
      translate U (v q) ((Fintype.card H : ℂ)⁻¹ • ∑ h : H, translate U h ρ.matrix) =
        (Fintype.card H : ℂ)⁻¹ • ∑ h : H, translate U (v q + h.val) ρ.matrix := by
    simp only [← translate_add U mul]
    simp only [translate, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  change (Fintype.card Q : ℂ)⁻¹ •
      (∑ q : Q, translate U (v q) ((Fintype.card H : ℂ)⁻¹ • ∑ h : H, translate U h ρ.matrix)) =
    (Fintype.card K : ℂ)⁻¹ • ∑ k : K, translate U k ρ.matrix
  rw [← Fintype.card_congr e, Fintype.card_prod,
    ← e.sum_comp (fun k : K => translate U k ρ.matrix), Fintype.sum_prod_type]
  simp only [term, he, ← Finset.smul_sum, smul_smul, Nat.cast_mul, mul_inv]

/-- Enlarging a displacement subgroup by an index at most `2^r` costs at most
`r` bits of entropy, for every input state. -/
theorem gain_cost (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) (H K : AddSubgroup G) (le : H ≤ K)
    (r : ℕ) (hc : Nat.card K ≤ Nat.card H * 2^r) :
    gain U ρ K ≤ gain U ρ H + (r : ℝ) := by
  obtain ⟨Q,instQ,neQ,v,e,he⟩ := cosets H K le
  have bound : Fintype.card Q ≤ 2^r := by
    rw [← Nat.card_congr e, Nat.card_prod, mul_comm (Nat.card Q)] at hc
    rw [← Nat.card_eq_fintype_card]
    exact Nat.le_of_mul_le_mul_left hc Nat.card_pos
  have log_bound : Real.log (Fintype.card Q) ≤ (r : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast bound)
  have cost : (twirl (fun k : K => U k) ρ).vonNeumann ≤
      (twirl (fun h : H => U h) ρ).vonNeumann + Real.log (Fintype.card Q) := by
    rw [← twirl_cosets U mul ρ H K v e he]
    exact (MaskLipschitz.uniform_cost (fun q => U (v q)) (twirl (fun h : H => U h) ρ)).2
  unfold gain
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith only [cost, log_bound]

end Noncomputability.Masks
end
end

/- Noncomputability.SubgroupTwirl -/
section
/-!
# Submodularity for displacement twirls

Convolving the uniform laws of two finite subgroups gives the uniform
law of their sum. Starting at their intersection, the two twirls therefore
form the four corners of the submodularity inequality.
-/
noncomputable section
namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl Channels Finset Collision
open scoped Classical Matrix

variable {G A : Type} [AddCommGroup G] [Fintype G] [Fintype A] [DecidableEq A]

private theorem average_sum (H K : AddSubgroup G) (f : G → ℂ) :
    (Fintype.card H : ℂ)⁻¹ * (Fintype.card K : ℂ)⁻¹ *
      (∑ x : H, ∑ y : K, f (x.val + y.val)) =
    (Fintype.card ↥(H ⊔ K) : ℂ)⁻¹ * ∑ z : ↥(H ⊔ K), f z := by
  have outer (z : ↥(H ⊔ K)) :
      (∑ x : H, ∑ y : K, f (x.val + y.val + z.val)) =
        ∑ x : H, ∑ y : K, f (x.val + y.val) := by
    obtain ⟨a,b,h⟩ := AddSubgroup.mem_sup'.mp z.property
    rw [← h, ← Equiv.sum_comp (Equiv.addRight a) (fun x : H => ∑ y : K, f (x.val + y.val))]
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight b) (fun y : K => f ((x+a).val + y.val)))
    exact sum_congr rfl fun y _ => congrArg f (add_add_add_comm _ _ _ _)
  have inner (x : H) (y : K) :
      (∑ z : ↥(H ⊔ K), f (x.val + y.val + z.val)) = ∑ z : ↥(H ⊔ K), f z :=
    Equiv.sum_comp (Equiv.addLeft (⟨_,AddSubgroup.add_mem_sup x.property y.property⟩ : ↥(H ⊔ K)))
      (fun z : ↥(H ⊔ K) => f z)
  have joint :
      (Fintype.card ↥(H ⊔ K) : ℂ) * (∑ x : H, ∑ y : K, f (x.val + y.val)) =
      (Fintype.card H : ℂ) * ((Fintype.card K : ℂ) * ∑ z : ↥(H ⊔ K), f z) := by
    calc
      _ = ∑ z : ↥(H ⊔ K), ∑ x : H, ∑ y : K, f (x.val + y.val + z.val) := by
        simp only [outer,sum_const,card_univ,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        simp_rw [show ∀ x : H, (∑ z : ↥(H ⊔ K), ∑ y : K, f (x.val + y.val + z.val)) =
            (∑ y : K, ∑ z : ↥(H ⊔ K), f (x.val + y.val + z.val)) from fun _ => sum_comm]
        simp only [inner,sum_const,card_univ,nsmul_eq_mul]
  have a : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have b : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c : (Fintype.card ↥(H ⊔ K) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linear_combination joint

private theorem twirl_eq {I : Type} [Fintype I] [Nonempty I]
    (U : I → unitary (Matrix A A ℂ)) (ρ : DensityMatrix A) :
    (twirl U ρ).matrix = (Fintype.card I : ℂ)⁻¹ • ∑ i, translate U i ρ.matrix := by
  change (KrausChannel.uniformUnitary U).map ρ.matrix = _
  simp [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum]

theorem compose (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) (H K : AddSubgroup G) :
    twirl (fun x : H => U x) (twirl (fun y : K => U y) ρ) =
      twirl (fun z : ↥(H ⊔ K) => U z) ρ := by
  apply DensityMatrix.ext
  rw [twirl_eq,twirl_eq,twirl_eq]
  have term (x : H) :
      translate U x ((Fintype.card K : ℂ)⁻¹ • ∑ y : K, translate U y ρ.matrix) =
        (Fintype.card K : ℂ)⁻¹ • ∑ y : K, translate U (x.val+y.val) ρ.matrix := by
    simp only [← translate_add U mul]
    simp only [translate,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,
      Matrix.sum_mul]
  change (Fintype.card H : ℂ)⁻¹ •
      (∑ x : H, translate U x ((Fintype.card K : ℂ)⁻¹ • ∑ y : K, translate U y ρ.matrix)) =
    (Fintype.card ↥(H ⊔ K) : ℂ)⁻¹ • ∑ z : ↥(H ⊔ K), translate U z ρ.matrix
  ext i j
  simp only [term,← Finset.smul_sum,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  rw [← mul_assoc]
  exact average_sum H K (fun z => translate U z ρ.matrix i j)

theorem submodular (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) (H K : AddSubgroup G) :
    let f := fun L : AddSubgroup G => (twirl (fun i : L => U i) ρ).vonNeumann
    f (H ⊓ K) + f (H ⊔ K) ≤ f H + f K := by
  have commute (x : H) (y : K) (τ : DensityMatrix A) :
      (τ.unitaryConjugate (U x)).unitaryConjugate (U y) =
        (τ.unitaryConjugate (U y)).unitaryConjugate (U x) := by
    apply DensityMatrix.ext
    exact (translate_add U mul y x τ.matrix).trans
      ((congrArg (fun z => translate U z τ.matrix) (add_comm _ _)).trans
        (translate_add U mul x y τ.matrix).symm)
  have h := commutingTwirlEntropy (fun i : H => U i) (fun j : K => U j) commute
    (twirl (fun z : ↥(H ⊓ K) => U z) ρ)
  rw [compose U mul ρ K, sup_eq_left.mpr inf_le_right,
    compose U mul ρ H K, compose U mul ρ H, sup_eq_left.mpr (show H ⊓ K ≤ H from inf_le_left)] at h
  exact h

end Noncomputability.Masks
end
end

/- Noncomputability.TwirlGain -/
section
/-! # Monotonicity and submodularity of entropy gain in bits -/

namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl
open scoped Classical Matrix

variable {G A : Type} [AddCommGroup G] [Fintype G] [Fintype A] [DecidableEq A]

theorem gain_laws (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) :
    (∀ H, 0 ≤ gain U ρ H) ∧ Monotone (gain U ρ) ∧
      ∀ H K, gain U ρ (H ⊓ K) + gain U ρ (H ⊔ K) ≤ gain U ρ H + gain U ρ K := by
  have inc (τ : DensityMatrix A) (H : AddSubgroup G) :
      τ.vonNeumann ≤ (twirl (fun i : H => U i) τ).vonNeumann := by
    have commute (x y : H) (σ : DensityMatrix A) :
        (σ.unitaryConjugate (U x)).unitaryConjugate (U y) =
          (σ.unitaryConjugate (U y)).unitaryConjugate (U x) := by
      apply DensityMatrix.ext
      exact (Collision.translate_add U mul y x σ.matrix).trans
        ((congrArg (fun z => Collision.translate U z σ.matrix) (add_comm _ _)).trans
          (Collision.translate_add U mul x y σ.matrix).symm)
    have h := commutingTwirlEntropy (fun i : H => U i) (fun j : H => U j) commute τ
    rw [compose U mul τ H H, sup_idem] at h
    exact le_of_add_le_add_right h
  have log : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  refine ⟨fun H => div_nonneg (sub_nonneg.mpr (inc ρ H)) log, ?_, ?_⟩
  · intro H K h
    have bound := inc (twirl (fun i : H => U i) ρ) K
    rw [compose U mul ρ K H, sup_eq_left.mpr h] at bound
    exact div_le_div_of_nonneg_right (sub_le_sub bound le_rfl) log
  · intro H K
    unfold gain
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ log
    have h := submodular U mul ρ H K
    dsimp only at h
    linarith only [h]

end Noncomputability.Masks
end

/- Noncomputability.ReferenceLaws -/
section
/-! # Subgroup entropy laws with an arbitrary reference -/
namespace Noncomputability.Mask
open Nonadditivity BellTensor FlagEntropy ReferencePurity Purity RealPauli Masks
open scoped Classical Matrix Kronecker

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (RealPauli.Register b m))
    (act : ActsBySigns d e U) {E : Type} [Fintype E] [DecidableEq E]
    (ρ : QIT.State (E × Survival.Rows b m))

include act

/-- Tensoring the displacements with the identity preserves their projective
multiplication law. Thus the entropy bounds apply to the entire joint state. -/
theorem reference_laws :
    let F := fun H => (twirlState U H ρ).vonNeumann
    Monotone F ∧
    (∀ H K, F (H ⊓ K) + F (H ⊔ K) ≤ F H + F K) ∧
    ∀ H K : AddSubgroup (Dual d), H ≤ K → ∀ r : ℕ, Nat.card K ≤ Nat.card H * 2^r →
      F K ≤ F H + (r : ℝ) := by
  let V (φ : Dual d) := tensorUnitary (1 : unitary (Matrix E E ℂ)) (U φ)
  have mul (y z : Dual d) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (V y).val * (V z).val = c • (V (y+z)).val := by
    obtain ⟨c,hc,h⟩ := signs_projective d e U act y z
    refine ⟨c,hc,?_⟩
    change ((1 : Matrix E E ℂ) ⊗ₖ (U y).val) * (1 ⊗ₖ (U z).val) =
      c • (1 ⊗ₖ (U (y+z)).val)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.kronecker_smul]
  have eq (H) : (twirlState U H ρ).vonNeumann = gain V (density ρ) H + ρ.vonNeumann := by
    have h : ρ.vonNeumann * Real.log 2 = (density ρ).vonNeumann := toState_entropy (density ρ)
    rw [gain, ← h, ← toState_entropy, ← sub_mul, mul_div_cancel_right₀ _
      (Real.log_pos one_lt_two).ne', sub_add_cancel]
    rfl
  obtain ⟨_,mono,sub⟩ := gain_laws V mul (density ρ)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro H K h
    simp only [eq]
    exact add_le_add_left (mono h) _
  · intro H K
    simp only [eq]
    linarith only [sub H K]
  · intro H K h r hc
    rw [eq, eq, add_right_comm _ ρ.vonNeumann]
    exact add_le_add_left (gain_cost V mul (density ρ) H K h r hc) _

end Noncomputability.Mask
end

/- Noncomputability.MaskIntersection -/
section
/-! # The cost of completing one ordinary and one switched mask

A binary space of dimension k contains at least k nonzero vectors.
Counting these vectors before averaging avoids any distributional
assumption on the switched mask other than its independence.
-/

namespace Noncomputability.Mask
open Finset
open scoped Classical

variable {b : ℕ} (U : Submodule (ZMod 2) (Block b))

private theorem rank_le_nonzero (g : Change b) :
    (Module.finrank (ZMod 2) ↥(U ⊓ retained g) : ℝ) ≤
      ∑ x ∈ (univ : Finset U).erase 0, if (g x.val).2 = 0 then (1 : ℝ) else 0 := by
  let e : ↥(U ⊓ retained g) ≃ {x : U // (g x.val).2 = 0} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum_erase_eq_sub (mem_univ _), le_sub_iff_add_le]
  simp only [Submodule.coe_zero, map_zero, Prod.snd_zero, if_true]
  rw [sum_boole, ← Fintype.card_subtype, ← Fintype.card_congr e,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have count (k : ℕ) : k + 1 ≤ 2 ^ k := k.lt_two_pow_self.succ_le
  exact_mod_cast count (Module.finrank (ZMod 2) ↥(U ⊓ retained g))

/-- Every nonzero vector of the fixed half survives the ordinary mask
with probability 1/(2^b + 1). -/
theorem intersection_le (hU : Module.finrank (ZMod 2) U = b) :
    (∑ g : Change b, (Module.finrank (ZMod 2) ↥(U ⊓ retained g) : ℝ)) /
      Fintype.card (Change b) ≤ ((2 : ℝ)^b - 1) / (2^b + 1) := by
  calc
    _ ≤ (∑ g : Change b, ∑ x ∈ (univ : Finset U).erase 0,
        if (g x.val).2 = 0 then (1 : ℝ) else 0) / Fintype.card (Change b) :=
      div_le_div_of_nonneg_right (sum_le_sum fun g _ => rank_le_nonzero U g) (by positivity)
    _ = ∑ _ ∈ (univ : Finset U).erase 0, (1 : ℝ) / (2^b + 1) := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun x hx => ?_
      exact (one_block x.val).trans (if_pos fun h => (mem_erase.mp hx).1 (Subtype.ext h))
    _ = _ := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Module.card_eq_pow_finrank (K := ZMod 2),
        ZMod.card, hU]
      push_cast
      ring

theorem intersection_bound (hU : Module.finrank (ZMod 2) U = b) :
    (∑ g : Change b, (Module.finrank (ZMod 2) ↥(U ⊓ retained g) : ℝ)) /
      Fintype.card (Change b) < 1 := by
  refine (intersection_le U hU).trans_lt ?_
  exact (div_lt_one (by positivity)).mpr (by linarith)


section Flags
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

/-- Each coordinate of the uniform flag is itself uniform. -/
theorem flag_coord_mean (i : Ω) (f : Change (d i) → ℝ) :
    ∑ g : Flag d, weight d g * f (g i) =
      (∑ m, f m) / Fintype.card (Change (d i)) := by
  let rest := ∀ j : {j // j ≠ i}, Change (d j)
  let e : Flag d ≃ Change (d i) × rest := Equiv.piSplitAt i fun j => Change (d j)
  have raw : ∑ g : Flag d, f (g i) = (Fintype.card rest : ℝ) * ∑ m, f m := by
    have h := e.sum_comp fun z => f z.1
    rw [Fintype.sum_prod_type] at h
    simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using! h
  simp only [weight, ← mul_sum, raw, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hrest : (Fintype.card rest : ℝ) ≠ 0 := by unfold rest; positivity
  field_simp

variable (R : ∀ i, Submodule (ZMod 2) (Block (d i)))

private theorem coord_lt (hR : ∀ i, Module.finrank (ZMod 2) (R i) = d i) (i : Ω) :
    (∑ g : Flag d, weight d g * (Module.finrank (ZMod 2) ↥(R i ⊓ retained (g i)) : ℝ)) < 1 := by
  rw [flag_coord_mean d i (fun m => (Module.finrank (ZMod 2) ↥(R i ⊓ retained m) : ℝ))]
  exact intersection_bound _ (hR i)

/-- The expected total intersection dimension is at most the number of blocks. -/
theorem intersection_sum_le (hR : ∀ i, Module.finrank (ZMod 2) (R i) = d i) :
    (∑ g : Flag d, weight d g *
      ∑ i, (Module.finrank (ZMod 2) ↥(R i ⊓ retained (g i)) : ℝ)) ≤ Fintype.card Ω := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun i _ => (coord_lt d R hR i).le).trans_eq (by simp)

/-- For a nonempty collection of blocks the bound is strict. -/
theorem intersection_sum_lt [Nonempty Ω] (hR : ∀ i, Module.finrank (ZMod 2) (R i) = d i) :
    (∑ g : Flag d, weight d g *
      ∑ i, (Module.finrank (ZMod 2) ↥(R i ⊓ retained (g i)) : ℝ)) < Fintype.card Ω := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (sum_lt_sum_of_nonempty univ_nonempty fun i _ => coord_lt d R hR i).trans_eq (by simp)

end Flags
end Noncomputability.Mask
end

/- Noncomputability.SwapTwirls -/
section
/-! # Commuting two local averages on a joint state -/

namespace Noncomputability.ReferencePurity
open Finset
open scoped Matrix Classical

variable {A B G D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup G] [Fintype G] [AddCommGroup D] [Fintype D]

/-- The coefficients of the local average do not depend on the reference
indices. Group the two summation indices of each conjugation with its flag. -/
private theorem twirl_entry (V : D → unitary (Matrix B B ℂ)) (K : AddSubgroup D)
    (ρ : QIT.State (A × B)) (i j : A) (x y : B) :
    (twirlState V K ρ).matrix (i,x) (j,y) =
      ∑ h : ↥K × B × B, ((Fintype.card K : ℂ)⁻¹ * (V h.1.val).val x h.2.2 *
        star ((V h.1.val).val y h.2.1)) * ρ.matrix (i,h.2.2) (j,h.2.1) := by
  change block (twirlState V K ρ).matrix i j x y = _
  rw [twirl_block, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul, mul_sum,
    Fintype.sum_prod_type, block]
  refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ac_rfl

private theorem swap_entry (ρ : QIT.State (A × B)) (x y : B) (i j : A) :
    (ρ.reindex (Equiv.prodComm A B)).matrix (x,i) (y,j) = ρ.matrix (i,x) (j,y) := rfl

variable (U : G → unitary (Matrix A A ℂ)) (V : D → unitary (Matrix B B ℂ))
  (H : AddSubgroup G) (K : AddSubgroup D) (ρ : QIT.State (A × B))

/-- Both orders give the same output once the registers are put in the
same order. This holds for mixed and entangled inputs as well. -/
theorem swap_twirls_state :
    twirlState U H ((twirlState V K ρ).reindex (Equiv.prodComm _ _)) =
      (twirlState V K ((twirlState U H (ρ.reindex (Equiv.prodComm _ _))).reindex
        (Equiv.prodComm _ _))).reindex (Equiv.prodComm _ _) := by
  apply QIT.State.ext
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp only [swap_entry, twirl_entry, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem swap_twirls :
    (twirlState U H ((twirlState V K ρ).reindex (Equiv.prodComm _ _))).vonNeumann =
      (twirlState V K ((twirlState U H (ρ.reindex (Equiv.prodComm _ _))).reindex
        (Equiv.prodComm _ _))).vonNeumann := by
  rw [swap_twirls_state, QIT.State.vonNeumann_reindex]

end Noncomputability.ReferencePurity
end

/- Noncomputability.FullWidth -/
section
/-! # Width of the full register from its Pauli coordinates -/

namespace Noncomputability.Mask
open Finset Sharing

/-- Each qubit contributes four Pauli labels. A bijection of label spaces
therefore fixes the total number of qubits. -/
theorem full_width {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) : width d univ = b*m := by
  classical
  have block (k : ℕ) : Fintype.card (Block k) = 4^k := by
    have word : Fintype.card (Word k) = 2^k := by simp [Word, ZMod.card]
    rw [Fintype.card_prod, word, ← mul_pow, show (2:ℕ)*2 = 4 by decide]
  have rows : Fintype.card (Survival.Rows b m) = 2^(b*m) := by
    simp [Survival.Rows, Word, ZMod.card, pow_mul]
  apply (pow_right_strictMono₀ (show (1:ℕ) < 4 by decide)).injective
  calc
    4 ^ width d univ = ∏ i, Fintype.card (Block (d i)) := by
      simp only [block, prod_pow_eq_pow_sum, width]
    _ = Fintype.card (Label d) := Fintype.card_pi.symm
    _ = Fintype.card (Survival.Label b m) := Fintype.card_congr e.toEquiv
    _ = 4^(b*m) := by
      rw [Fintype.card_prod, rows, ← mul_pow, show (2:ℕ)*2 = 4 by decide]

theorem graph_full_width (b n : ℕ) :
    width (portWidths (Graph.widths b) n) univ = Graph.total b * n :=
  full_width _ (portEquiv (Graph.widths b) ((Graph.pack b).trans (Graph.flat b)) n)

end Noncomputability.Mask
end

/- Noncomputability.Retain -/
section
/-! # Submodularity of entropy as a function of the retained blocks -/

noncomputable section
namespace Noncomputability.Mask
open Finset Nonadditivity Entropy EntropyTwirl
open scoped Classical Matrix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

/-- Project a label onto its entries in the indicated blocks. -/
private def selectBlocks (S : Finset Ω) : Label d →+ Label d where
  toFun x i := if i ∈ S then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

private theorem select_support (S : Finset Ω) (x : Label d) :
    support d (selectBlocks d S x) = S ∩ support d x := by
  ext i
  by_cases hi : i ∈ S <;> simp [support, selectBlocks, hi]

private theorem split_label (S : Finset Ω) (x : Label d) :
    selectBlocks d Sᶜ x + selectBlocks d S x = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [selectBlocks, hi]

omit [DecidableEq Ω] in
theorem forget_antitone : Antitone (forget d) := by
  intro S T h φ hφ x hx
  exact hφ x (hx.trans h)

theorem forget_union (S T : Finset Ω) :
    forget d (S ∪ T) = forget d S ⊓ forget d T := by
  have anti := forget_antitone d
  refine le_antisymm (le_inf (anti subset_union_left) (anti subset_union_right)) ?_
  intro φ h x hx
  have hs : support d (selectBlocks d S x) ⊆ S := by
    rw [select_support]
    exact inter_subset_left
  have ht : support d (selectBlocks d Sᶜ x) ⊆ T := by
    rw [select_support]
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    exact (mem_union.mp (hx h₂)).resolve_left (mem_compl.mp h₁)
  rw [← split_label d S x, map_add, h.2 _ ht, h.1 _ hs, zero_add]

theorem forget_inter (S T : Finset Ω) :
    forget d (S ∩ T) = forget d S ⊔ forget d T := by
  have anti := forget_antitone d
  refine le_antisymm ?_ (sup_le (anti inter_subset_left) (anti inter_subset_right))
  intro φ hφ
  refine AddSubgroup.mem_sup.mpr
    ⟨φ.comp (selectBlocks d Sᶜ), ?_, φ.comp (selectBlocks d S), ?_, ?_⟩
  · intro x hx
    apply hφ
    rw [select_support]
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    exact (mem_compl.mp h₁ (hx h₂)).elim
  · intro x hx
    apply hφ
    rw [select_support]
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨h₁, hx h₂⟩
  · apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      ← map_add, split_label]

/-- Taking the annihilator exchanges joins and meets, preserving the
submodularity inequality for the entropy of subgroup twirls. -/
theorem retain_submodular {A : Type} [Fintype A] [DecidableEq A]
    (U : Dual d → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A) (S T : Finset Ω) :
    let f := fun L : Finset Ω => (twirl (fun i : forget d L => U i) ρ).vonNeumann
    f (S ∩ T) + f (S ∪ T) ≤ f S + f T := by
  dsimp only
  rw [forget_inter, forget_union, add_comm]
  exact Masks.submodular U mul ρ (forget d S) (forget d T)

end Noncomputability.Mask
end
end

/- Noncomputability.Profile -/
section
/-! # A bound at any retained set from the mean over a fair subset -/

namespace Noncomputability.Mask
open Nonadditivity Entropy Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {A : Type} [Fintype A] [DecidableEq A]
    (U : Dual d → unitary (Matrix A A ℂ)) (ρ : Flag d → DensityMatrix A)
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))

include mul in
theorem profile_submodular (S T : Finset Ω) :
    profile d U ρ (S ∩ T) + profile d U ρ (S ∪ T) ≤ profile d U ρ S + profile d U ρ T := by
  have mean : meanRetained d U ρ (S ∩ T) + meanRetained d U ρ (S ∪ T) ≤
      meanRetained d U ρ S + meanRetained d U ρ T := by
    unfold meanRetained
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_add, ← mul_add, ← add_div, ← add_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (retain_submodular d U mul (ρ g) S T)
        (Real.log_pos one_lt_two).le) (weight_nonneg d g)
  have widths : (width d (S ∪ T) : ℝ) + width d (S ∩ T) = width d S + (width d T : ℝ) := by
    unfold width
    rw [← Nat.cast_add, ← Nat.cast_add, Finset.sum_union_inter]
  unfold profile
  linarith only [mean, widths]

/-- A uniformly chosen subset has half of the total width on average,
including when blocks have different widths. -/
private theorem width_pairs :
    (∑ S : Finset Ω, (width d S : ℝ)) + (∑ S : Finset Ω, (width d S : ℝ)) =
      Fintype.card (Finset Ω) * (width d univ : ℝ) := by
  let C : Equiv.Perm (Finset Ω) := ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  have pair (S : Finset Ω) : (width d S : ℝ) + width d (C S) = (width d univ : ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_add_sum_compl S d)
  have h := sum_congr (s₁ := univ) rfl fun S _ => pair S
  rw [sum_add_distrib, Equiv.sum_comp C (fun S => (width d S : ℝ)), sum_const,
    card_univ, nsmul_eq_mul] at h
  exact h

theorem profile_mean :
    (∑ S, profile d U ρ S) / Fintype.card (Finset Ω) = excess d U ρ := by
  have nonzero : (Fintype.card (Finset Ω) : ℝ) ≠ 0 := by positivity
  unfold profile excess
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    div_eq_iff nonzero, sub_mul, div_mul_cancel₀ _ nonzero]
  linarith only [width_pairs d]

include mul in
theorem profile_bound (n : ℕ) (lb : ∀ S, -300 * (n : ℝ) ≤ profile d U ρ S) (S : Finset Ω) :
    profile d U ρ S - profile d U ρ ∅ ≤ 4 * excess d U ρ + 1200 * n := by
  have h := Sampling.fixed_deficit (profile d U ρ) (profile_submodular d U ρ mul)
    S (300 * n) (by simpa only [neg_mul] using lb)
  rw [profile_mean] at h
  linarith only [h]

end Noncomputability.Mask
end

/- Noncomputability.PairedProfile -/
section
/-!
# The ordinary masks and the excess G

These estimates hold for every joint density matrix, for every retained
set, and for any implementations of the two displacement actions.
The factor used for the purity estimate need not coincide with a block.
-/
namespace Noncomputability.Mask
open Nonadditivity FlagEntropy ReferencePurity Purity RealPauli Survival Finset

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (n : ℕ) (hc : Fintype.card Ω = 60*n)
    (small : ∀ S, nullity d e S ≤ 240*n)
    (U V : Dual d → unitary (Register b m)) (hU : ActsBySigns d e U) (hV : ActsBySigns d e V)
    (ρ : QIT.State (PairRows b m))

theorem paired_mean (S : Finset Ω) :
    meanRetained d (onFirst d U) (fun g => density (afterSecond d V ρ g)) S =
      ∑ g, weight d g * (twirlState U (forget d S) (afterSecond d V ρ g)).vonNeumann := by
  unfold meanRetained
  refine sum_congr rfl fun g _ => ?_
  rw [← toState_entropy, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rfl

include hc small hU hV

theorem paired_lower (S : Finset Ω) :
    -300 * (n : ℝ) ≤ pairedProfile d U V ρ S := by
  have h := paired_purity d e n hc small U V hU hV ρ S
  rw [mul_comm] at h
  have gain := entropy_of_mean_purity (weight d) (weight_nonneg d) (weight_sum d)
    (fun g => twirlState U (forget d S) (afterSecond d V ρ g))
    (show 0 < (2 : ℝ)^(width d S + 300*n) / 2^(2*(b*m)) by positivity)
    ((le_div_iff₀ (by positivity)).mpr h)
  rw [QIT.log2, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at gain
  rw [pairedProfile, profile, paired_mean, full_width d e]
  push_cast at gain ⊢
  linarith only [gain]

theorem paired_bounds :
    -300 * (n : ℝ) ≤ pairedExcess d U V ρ ∧
    ∀ S, pairedProfile d U V ρ S - pairedProfile d U V ρ ∅ ≤ 4 * pairedExcess d U V ρ + 1200*n := by
  have fixed (S) : pairedProfile d U V ρ S - pairedProfile d U V ρ ∅ ≤
      4 * pairedExcess d U V ρ + 1200*n :=
    profile_bound d (onFirst d U) _ (first_projective d e U hU) n
      (paired_lower d e n hc small U V hU hV ρ) S
  exact ⟨by linarith only [fixed ∅], fixed⟩

end Noncomputability.Mask
end

/- Noncomputability.ResponseLaws -/
section
/-! # Entropy as a function of second-port noise

Commute the two displacement averages first. Now the second side acts
on one fixed joint state for each choice of the first mask. The entropy
inequalities then pass to the mean over that choice.
-/
namespace Noncomputability.Mask
open Nonadditivity FlagEntropy ReferencePurity RealPauli Purity Masks Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Label d ≃+ Survival.Label b m)
    (U V : Dual d → unitary (Register b m)) (act : ActsBySigns d e V)
    (ρ : QIT.State (PairRows b m))

theorem response_average :
    (∑ g, weight d g * responseMean d U V ρ (erase d g)) =
      pairedExcess d U V ρ + 3 * (width d univ : ℝ) / 2 := by
  rw [pairedExcess, excess, sub_add_cancel]
  simp_rw [paired_mean]
  unfold responseMean fairFirst
  simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  rfl

private theorem second_gain (τ : QIT.State (PairRows b m)) (H : AddSubgroup (Dual d)) :
    (twirlState V H τ).vonNeumann =
      gain (onFirst d V) (density τ) H + τ.vonNeumann := by
  have h : τ.vonNeumann * Real.log 2 = (density τ).vonNeumann := toState_entropy (density τ)
  rw [gain, ← h, ← toState_entropy, ← sub_mul, mul_div_cancel_right₀ _
    (Real.log_pos one_lt_two).ne', sub_add_cancel]
  rfl

include act in
theorem response_laws :
    Monotone (responseMean d U V ρ) ∧
    (∀ H K, responseMean d U V ρ (H ⊓ K) + responseMean d U V ρ (H ⊔ K) ≤
      responseMean d U V ρ H + responseMean d U V ρ K) ∧
    ∀ H K : AddSubgroup (Dual d), H ≤ K → ∀ r : ℕ, Nat.card K ≤ Nat.card H * 2^r →
      responseMean d U V ρ K ≤ responseMean d U V ρ H + (r : ℝ) := by
  let τ (S : Finset Ω) :=
    (twirlState U (forget d S) (ρ.reindex (Equiv.prodComm _ _))).reindex (Equiv.prodComm _ _)
  let f (S : Finset Ω) := gain (onFirst d V) (density (τ S))
  let a := (Fintype.card (Finset Ω) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have eq (H) : responseMean d U V ρ H = (∑ S, (f S H + (τ S).vonNeumann)) / a := by
    unfold responseMean fairFirst
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [swap_twirls]
    exact second_gain d V (τ S) H
  have mul := first_projective d e V act
  have laws (S) := gain_laws (onFirst d V) mul (density (τ S))
  refine ⟨?_,?_,?_⟩
  · intro H K h
    rw [eq,eq]
    exact div_le_div_of_nonneg_right (sum_le_sum fun S _ =>
      add_le_add_left ((laws S).2.1 h) _) ha.le
  · intro H K
    simp only [eq, ← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ ha.le
    refine sum_le_sum fun S _ => ?_
    have h : f S (H ⊓ K) + f S (H ⊔ K) ≤ f S H + f S K := (laws S).2.2 H K
    linarith only [h]
  · intro H K h r hc
    rw [eq,eq, div_add' _ _ _ ha.ne']
    apply div_le_div_of_nonneg_right _ ha.le
    have c : (r : ℝ) * a = ∑ _ : Finset Ω, (r : ℝ) := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    rw [c, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have bound : f S K ≤ f S H + r := gain_cost _ mul (density (τ S)) H K h r hc
    linarith only [bound]

end Noncomputability.Mask
end

/- Noncomputability.SwitchComparison -/
section
/-! # Interpolating at an arbitrary replacement string

Fix the replacement masks before drawing the ordinary flags. The switches
may be correlated. Only the marginal probability of a switch is used.
-/
namespace Noncomputability.Mask
open RealPauli Switching Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} {p : ℝ} (w : Law n p)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A) (ρ : QIT.State (PairRows b m))

private noncomputable def retainedCommonRank (h : Fin n → Flag d) (g : Flag (portWidths d n)) : ℝ :=
  ∑ j, ((∑ i, Module.finrank (ZMod 2) ↥(retained (h j i) ⊓ retained (g (j,i))) : ℕ) : ℝ)

private theorem common_mean (h : Fin n → Flag d) :
    (∑ g, weight (portWidths d n) g * retainedCommonRank d n h g) ≤ (n : ℝ) * Fintype.card Ω := by
  have c := intersection_sum_le (portWidths d n) (fun i => retained (h i.1 i.2))
    (fun _ => finrank_retained _)
  simpa only [retainedCommonRank, Nat.cast_sum, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] using! c

include act in
private theorem fixed_switch (h : Fin n → Flag d) (g : Flag (portWidths d n)) :
    let D := portWidths d n
    let F := responseMean D A A ρ
    (1-2*p)*F (erase D g) + p*(F ⊥ + F ⊤) - p * retainedCommonRank d n h g ≤
      ∑ S, w.mass S * F (erase D (flagEquiv d n (patch ((flagEquiv d n).symm g) h S))) := by
  intro D F
  let f := (flagEquiv d n).symm g
  let L (j) := erase d (f j)
  let R (j) := erase d (h j)
  let r (j) := ∑ i, Module.finrank (ZMod 2) ↥(retained (h j i) ⊓ retained (f j i))
  let T (H : Fin n → AddSubgroup (Dual d)) := F (bundle d H)
  obtain ⟨mono,sub,cost⟩ := response_laws D e A A act ρ
  have hsub (H K) : T (H ⊓ K) + T (H ⊔ K) ≤ T H + T K := by
    unfold T
    rw [bundle_inf,bundle_sup]
    exact sub _ _
  have step := noise_chord w T (mono.comp (bundle_mono d)) hsub
    (fun H K hk k h => cost _ _ (bundle_mono d hk) k (by rwa [bundle_card,bundle_card]))
    L R r (fun j => by
      rw [sup_comm]
      exact noise_rank d (h j) (f j))
  have orig : T L = F (erase D g) := by
    unfold T L f
    rw [bundle_erase,Equiv.apply_symm_apply]
  have mixed (S) : T (patch L R S) = F (erase D (flagEquiv d n (patch f h S))) := by
    have eq : patch L R S = fun j => erase d (patch f h S j) := by
      funext j
      by_cases hj : j ∈ S <;> simp [patch,hj,L,R]
    unfold T
    rw [eq,bundle_erase]
  have bot : T ⊥ = F ⊥ := by unfold T; rw [bundle_bot]
  have top : T ⊤ = F ⊤ := by unfold T; rw [bundle_top]
  simp only [orig, bot, top, mixed] at step
  exact step

include act in
theorem switch_comparison (hp : 0 ≤ p) (h : Fin n → Flag d) :
    let D := portWidths d n
    let F := responseMean D A A ρ
    (1-2*p)*pairedExcess D A A ρ +
      p * (F ⊥ + F ⊤ - 3 * (width D univ : ℝ)) - p * n * Fintype.card Ω ≤
      switchedExcess d n w A ρ h := by
  intro D F
  have bound := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (fixed_switch d n w e A act ρ h g) (weight_nonneg D g)
  let a := 1-2*p
  let c := p * (F ⊥ + F ⊤)
  have dist (g) : weight D g * (a * F (erase D g) + c - p * retainedCommonRank d n h g) =
      a * (weight D g * F (erase D g)) + weight D g * c - p * (weight D g * retainedCommonRank d n h g) := by
    ring
  change (∑ g, weight D g * (a * F (erase D g) + c - p * retainedCommonRank d n h g)) ≤
    ∑ g, weight D g * ∑ S, w.mass S *
      F (erase D (flagEquiv d n (patch ((flagEquiv d n).symm g) h S))) at bound
  simp only [dist, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, weight_sum, one_mul] at bound
  have mean : ∑ g, weight D g * F (erase D g) =
      pairedExcess D A A ρ + 3 * (width D univ : ℝ) / 2 := response_average D A A ρ
  rw [mean] at bound
  have err := mul_le_mul_of_nonneg_left (common_mean d n h) hp
  unfold a c at bound
  change _ ≤ (∑ g, weight D g * ∑ S, w.mass S *
    F (erase D (flagEquiv d n (patch ((flagEquiv d n).symm g) h S)))) - 3 * (width D univ : ℝ) / 2
  linarith only [bound,err]

end Noncomputability.Mask
end

/- Noncomputability.FairEndpoints -/
section
/-! # The two endpoints of the fair response

At the noiseless endpoint pair every first mask with its complement.
At the fully erased endpoint the second register already contributes
its full width in bits, and a further average cannot decrease entropy.
-/

namespace Noncomputability.Mask
open Nonadditivity Entropy EntropyTwirl FlagEntropy Purity ReferencePurity RealPauli Finset
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

private theorem mixed_bits (b m : ℕ) :
    (QIT.State.maximallyMixed (Survival.Rows b m)).vonNeumann = ((b*m : ℕ) : ℝ) := by
  have eq : QIT.State.maximallyMixed (Survival.Rows b m) =
      toState (maximallyMixed (Survival.Rows b m)) := by
    apply QIT.State.ext
    simp only [QIT.State.maximallyMixed_matrix, toState, maximallyMixed, one_div]
  have dim : (Fintype.card (Survival.Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
    simp [Survival.Rows, Sharing.Word, ZMod.card, pow_mul]
  apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
  rw [eq, toState_entropy, maximallyMixed_entropy, dim, Real.log_pow]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m)
    (U : Dual d → unitary (RealPauli.Register b m)) (act : ActsBySigns d e U)

include act

private theorem fair_half (τ : QIT.State (PairRows b m)) :
    (((b*m : ℕ) : ℝ) + τ.marginalA.vonNeumann) / 2 ≤ fairFirst d U τ := by
  let f (S : Finset Ω) := (twirlState U (forget d S) τ).vonNeumann
  have sub (S T : Finset Ω) : f (S ∩ T) + f (S ∪ T) ≤ f S + f T := by
    apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
    unfold f twirlState
    rw [add_mul, add_mul, toState_entropy, toState_entropy, toState_entropy, toState_entropy]
    exact retain_submodular d (onFirst d U) (first_projective d e U act) (density τ) S T
  have pair := Sampling.fair_mean f sub ∅
  rw [compl_empty] at pair
  have empty : f ∅ = τ.marginalA.vonNeumann + ((b*m : ℕ) : ℝ) := by
    unfold f
    rw [empty_twirl d e U act τ, QIT.State.vonNeumann_prod, mixed_bits]
  have pos : 0 ≤ f univ := QIT.State.vonNeumann_nonneg _
  unfold fairFirst
  linarith only [empty, pair, pos]

private theorem fair_increases (τ : QIT.State (PairRows b m)) :
    τ.vonNeumann ≤ fairFirst d U τ := by
  have inc (S : Finset Ω) : τ.vonNeumann ≤ (twirlState U (forget d S) τ).vonNeumann := by
    have h := (Masks.gain_laws (onFirst d U) (first_projective d e U act)
      (density τ)).1 (forget d S)
    rw [Masks.gain, le_div_iff₀ (Real.log_pos one_lt_two), zero_mul, sub_nonneg] at h
    apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
    rw [twirlState, toState_entropy,
      show τ.vonNeumann * Real.log 2 = (density τ).vonNeumann from toState_entropy (density τ)]
    exact h
  unfold fairFirst
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
    (sum_le_sum (s := univ) fun S _ => inc S)

theorem fair_endpoints (ρ : QIT.State (PairRows b m)) :
    responseMean d U U ρ ⊥ + responseMean d U U ρ ⊤ ≥
      (((b*m : ℕ) : ℝ) + (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann) / 2 +
        (((b*m : ℕ) : ℝ) + ρ.marginalA.vonNeumann) := by
  have all : forget d univ = ⊥ := by
    apply eq_bot_iff.mpr
    intro φ h
    exact AddSubgroup.mem_bot.mpr (AddMonoidHom.ext fun x => h x (subset_univ _))
  have none : forget d ∅ = ⊤ := by
    apply eq_top_iff.mpr
    intro φ _ x hx
    have zero : x = 0 := by
      funext i
      by_contra hi
      exact notMem_empty i (hx (mem_filter.mpr ⟨mem_univ i,hi⟩))
    rw [zero, map_zero]
  have full : twirlState U (forget d univ) ρ = ρ := by
    apply coeff_ext (fun x => W (e x)) (pauli_basis d e)
    intro x
    rw [retain_coeff d e univ U act ρ x, if_pos (subset_univ _)]
  unfold responseMean
  rw [← all, full, ← none]
  refine add_le_add (fair_half d e U act _) ?_
  refine le_trans ?_ (fair_increases d e U act _)
  rw [QIT.State.vonNeumann_reindex, empty_twirl d e U act ρ,
    QIT.State.vonNeumann_prod, mixed_bits, add_comm]

end Noncomputability.Mask
end

/- Noncomputability.SwitchFloor -/
section
/-! # Stability of the ordinary excess under switching

In a mixed joint state the two marginal deficits can differ. The first
enters with coefficient one and the second with coefficient one half.
For a pure input the Schmidt spectra agree.
-/
namespace Noncomputability.Mask
open RealPauli Switching
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} {p : ℝ} (w : Law n p)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)

include act in
theorem switch_floor (hp : 0 ≤ p) (ρ : QIT.State (PairRows b m))
    (h : Fin n → Flag d) :
    let D := ((b*m : ℕ) : ℝ)
    let Δ₁ := D - ρ.marginalA.vonNeumann
    let Δ₂ := D - (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann
    (1-2*p)*pairedExcess (portWidths d n) A A ρ - p * (Δ₁ + Δ₂/2) -
      p * n * Fintype.card Ω ≤ switchedExcess d n w A ρ h := by
  have c := switch_comparison d n w e A act ρ hp h
  dsimp only at c ⊢
  rw [full_width _ e] at c
  have endpt := mul_le_mul_of_nonneg_left (fair_endpoints (portWidths d n) e A act ρ) hp
  linarith only [c,endpt]

/-- With the constants of equation (2), switching keeps at least nine
tenths of the shifted ordinary excess. No increase in the shift is needed. -/
theorem switch_stable {G H Δ N C p : ℝ}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hp : 0 ≤ p) (small : p ≤ 1 / (20*(1+C)))
    (low : -300*N ≤ G) (high : Δ ≤ C*(G+345*N))
    (compare : (1-2*p)*G - 3*p*Δ/2 - 60*p*N ≤ H) :
    9/10*(G+345*N) + 630*p*N ≤ H+345*N ∧
    9*Δ ≤ 10*C*(H+345*N) := by
  have coeff : 9/10 ≤ 1-2*p-3*p*C/2 := by
    have hp' := (le_div_iff₀ (by positivity : 0 < 20*(1+C))).mp small
    linarith only [hp',mul_nonneg hp hC]
  have nonneg : 0 ≤ G + 345*N := by linarith only [low,hN]
  have key : 9/10*(G+345*N) + 630*p*N ≤ H+345*N := by
    linarith only [compare, mul_le_mul_of_nonneg_right coeff nonneg,
      mul_le_mul_of_nonneg_left high hp]
  have half : 9/10*(G+345*N) ≤ H+345*N :=
    (le_add_of_nonneg_right (by positivity)).trans key
  exact ⟨key,by linarith only [high,mul_le_mul_of_nonneg_left half hC]⟩

end Noncomputability.Mask
end

/- Noncomputability.PureSides -/
section
/-! # Entropies of the two sides of a pure input -/

namespace Noncomputability.Mask
open Nonadditivity Channels FlagEntropy Entropy
open scoped Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : I × J → ℂ) (hv : ∑ x, Complex.normSq (v x) = 1)

/-- The swapped marginal is the transpose of the right Gram matrix.
Both physical marginals have the same entropy in bits. -/
theorem pure_sides :
    let ρ := toState (pureState v hv)
    (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann = ρ.marginalA.vonNeumann := by
  let ρ := toState (pureState v hv)
  let A : Matrix I J ℂ := fun i j => v (i,j)
  have norm : (A * Aᴴ).trace = 1 := ρ.marginalA.trace_eq_one
  have left : ρ.marginalA = toState (bipartiteLeft A norm) := by
    apply QIT.State.ext
    rfl
  have right : (ρ.reindex (Equiv.prodComm _ _)).marginalA =
      toState (bipartiteRight A norm).conjugate := by
    apply QIT.State.ext
    ext j k : 1
    change (∑ i, v (i,j) * star (v (i,k))) = ∑ i, star (v (i,k)) * v (i,j)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann = ρ.marginalA.vonNeumann
  apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
  rw [left, right, toState_entropy, toState_entropy, bipartite_physical_reductions_entropy_eq]

theorem pure_first_bound :
    let ρ := toState (pureState v hv)
    ρ.marginalA.vonNeumann ≤ QIT.log2 (Fintype.card I) :=
  (toState (pureState v hv)).marginalA.vonNeumann_le_log_card

end Noncomputability.Mask
end

/- Noncomputability.ProductFloor -/
section
/-! # The stability estimate with the physical product law -/
namespace Noncomputability.Mask
open Nonadditivity Channels FlagEntropy RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192

theorem mean_three_lower {n : ℕ} (f : (Fin n → Fin 3) → ℝ) (a : ℝ)
    (h : ∀ t, a ≤ f t) : a ≤ (∑ t, f t) / 3^n := by
  rw [le_div_iff₀ (by positivity)]
  have card : (Fintype.card (Fin n → Fin 3) : ℝ) = 3^n := by simp
  simpa only [sum_const,card_univ,nsmul_eq_mul,card,mul_comm a] using
    sum_le_sum (s := univ) fun t _ => h t

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ) {b m : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)

include act hp hp1

theorem product_floor (ρ : QIT.State (PairRows b m)) :
    let D := ((b*m : ℕ) : ℝ)
    let Δ₁ := D - ρ.marginalA.vonNeumann
    let Δ₂ := D - (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann
    (1-2*p)*pairedExcess (portWidths d n) A A ρ - p * (Δ₁ + Δ₂/2) -
      p * n * Fintype.card Ω ≤ productExcess d n p R A ρ := by
  obtain ⟨w,_,eq⟩ := product_excess d n p hp hp1 R A ρ
  rw [eq]
  exact mean_three_lower _ _ fun t => switch_floor d n w e A act hp ρ (R ∘ t)

theorem pure_switch (count : Fintype.card Ω = 60)
    (v : PairRows b m → ℂ) (hv : ∑ x, Complex.normSq (v x) = 1) :
    let ρ := toState (pureState v hv)
    let Δ := ((b*m : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    (1-2*p)*pairedExcess (portWidths d n) A A ρ - 3*p*Δ/2 - 60*p*n ≤
      productExcess d n p R A ρ := by
  intro ρ Δ
  have eq : (ρ.reindex (Equiv.prodComm _ _)).marginalA.vonNeumann =
      ρ.marginalA.vonNeumann := pure_sides v hv
  have h := product_floor d n p hp hp1 R e A act ρ
  simp only [eq,count,Nat.cast_ofNat] at h
  unfold Δ
  linarith only [h]

end Noncomputability.Mask
end

/- Noncomputability.SwitchReference -/
section
/-! # The switched second mask with an arbitrary quantum reference

The two comparisons use the same switch string. Dropping the switched
noise keeps the joint input entropy. Completing it costs at most one
port width per switch and keeps the entropy of the reference.
-/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

theorem switched_reference {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Survival.Rows b m)) :
    (1-p)*(((b*m : ℕ) : ℝ) - 180*n) + p*max ρ.vonNeumann ρ.marginalA.vonNeumann ≤
      ∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
        (twirlState A (erase (portWidths d n) (flagEquiv d n (choice d R ∘ u))) ρ).vonNeumann := by
  let D := portWidths d n
  let F (K) := (twirlState A K ρ).vonNeumann
  have count : Fintype.card (Fin n × Ω) = 60*n := by
    rw [Fintype.card_prod,Fintype.card_fin,hc,Nat.mul_comm]
  obtain ⟨mono,sub,cost⟩ := reference_laws D e A act ρ
  have mix := replacement_mean d n F mono sub cost p hp hp1 R
  have mean := reference_ordinary D e A act ρ n count small
  obtain ⟨left,right⟩ := reference_ends D e A act ρ
  unfold F at mix
  dsimp only at mix
  rw [left,right,full_width _ e, add_sub_cancel_right] at mix
  exact (add_le_add (mul_le_mul_of_nonneg_left mean (sub_nonneg.mpr hp1)) le_rfl).trans mix

end Noncomputability.Mask
end

/- Noncomputability.SwitchProbability -/
section
/-! # The one-port law of a switched mask -/

namespace Noncomputability.Mask
open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (p : ℝ)

theorem switchWeight_sum : ∑ u, switchWeight d p u = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [switchWeight, ← mul_sum, weight_sum, mul_one, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
  push_cast
  ring

theorem switchWeight_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (u : SwitchFlag d) :
    0 ≤ switchWeight d p u :=
  mul_nonneg (div_nonneg (ite_nonneg hp (sub_nonneg.mpr hp1)) (by norm_num))
    (weight_nonneg d u.2)

end Noncomputability.Mask
end

/- Noncomputability.SwitchInformation -/
section
/-! # Information in the switched readout of a finite ensemble -/

namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)

include hp hp1

/-- The reference is a singleton, so each branch has at most b*m bits. -/
theorem switch_entropy_upper (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (Survival.Rows b m)) :
    switchEntropy d n p R A ρ ≤ ((b*m : ℕ) : ℝ) := by
  let w (u : Fin n → SwitchFlag d) := ∏ j, switchWeight d p (u j)
  have one : ∑ u, w u = 1 := by
    simpa [w, switchWeight_sum] using (Fintype.prod_sum (fun _ : Fin n => switchWeight d p)).symm
  have dim : (Fintype.card (Unit × Survival.Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
    simp [Survival.Rows, Sharing.Word, ZMod.card, pow_mul]
  calc
    _ ≤ ∑ u, w u * ((b*m : ℕ) : ℝ) := by
      unfold switchEntropy switchMean
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun j _ => switchWeight_nonneg d p hp hp1 (u j))
      refine QIT.State.vonNeumann_le_log_card _ |>.trans_eq ?_
      rw [QIT.log2, dim, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    _ = _ := by rw [← sum_mul, one, one_mul]

/-- The information gain is controlled by the input deficit and the
Shannon entropy of the label, with the ordinary-mask correction. -/
theorem switch_information (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (E : QIT.Ensemble ι (Survival.Rows b m)) :
    let F := switchEntropy d n p R A
    let D := ((b*m : ℕ) : ℝ)
    let Δ := D - E.averageState.vonNeumann
    let I := F E.averageState - ∑ x, (E.probs x : ℝ) * F (E.states x)
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    I ≤ p*(Δ+H) + (1-p)*(180*n) := by
  refine conditional_information E (switchEntropy d n p R A) ((b*m : ℕ) : ℝ) p (180*n) hp
    (switch_entropy_upper d n p hp hp1 R A E.averageState) (fun ρ => ?_)
  let τ := ρ.reindex (Equiv.uniqueProd _ Unit).symm
  refine le_trans ?_ (switched_reference d n p hp hp1 R e A act hc small τ)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)
  exact (QIT.State.vonNeumann_reindex ρ _).ge.trans (le_max_left _ _)

end Noncomputability.Mask
end


