-- Prove2me | Definitions.hex_d0.hex_37.Def_NCEntropy19
-- name    : NCEntropy19
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:47:36.894362+00:00
-- url     : https://prove2.me/theorems/d037dcaa-f95e-5190-9cdd-848c962b60f0
-- title:
--   A common distribution for both payload arrays
-- statement:
--   The commuting payload observables have joint eigenspaces of equal dimension. Their character expectations determine one joint probability law for the two arrays and all first-side reports. A local recorder can copy the exposed sector label of the switched second mask while retaining the residual state. This description applies to the same channels on arbitrary inputs and on Bell pairs.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ArrayConditioning, Noncomputability.SparseSectors, Noncomputability.SectorDimension, Noncomputability.SectorEntropy.

import Definitions.hex_9d.hex_80.Def_NCEntropy18
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker

/- Noncomputability.ArrayConditioning -/
section
/-! # Averaging conditional input ensembles before reading the second array -/
namespace Noncomputability.Layout.Ports
open Graph RealPauli Survival Finset
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {b n : ℕ} (C : Ports b)

/-- The probabilities of the whole array are affine in the input state. -/
theorem outcomes_average {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : QIT.Ensemble ι (Rows (Graph.total b*n) 1)) (y : Rows b n) :
    C.outcomes E.averageState y = ∑ x, (E.probs x : ℝ) * C.outcomes (E.states x) y := by
  have moment_avg (v : Rows b n) :
      C.moment E.averageState v = ∑ x, ((E.probs x : ℝ) : ℂ) * C.moment (E.states x) v := by
    unfold moment
    rw [QIT.Ensemble.averageState_matrix, Matrix.sum_mul, Matrix.trace_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul]
    rfl
  let F (ρ : QIT.State (Rows (Graph.total b*n) 1)) :=
    (∑ v, sign (parity (v,y)) * C.moment ρ v) / (Fintype.card (Rows b n) : ℂ)
  have avg : F E.averageState = ∑ x, ((E.probs x : ℝ) : ℂ) * F (E.states x) := by
    unfold F
    simp only [moment_avg, mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_div_assoc, mul_sum]
    exact congrArg (fun z : ℂ => z / (Fintype.card (Rows b n) : ℂ))
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  change (F E.averageState).re = ∑ x, (E.probs x : ℝ) * (F (E.states x)).re
  rw [avg, Complex.re_sum]
  exact sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _

/-- Restricting to any fixed set of ports commutes with forgetting the message. -/
theorem restricted_average {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : QIT.Ensemble ι (Rows (Graph.total b*n) 1)) (S : Finset (Fin n)) (y : Rows b S.card) :
    C.restricted E.averageState S y = ∑ x, (E.probs x : ℝ) * C.restricted (E.states x) S y := by
  unfold restricted
  simp only [C.outcomes_average E, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  split <;> simp

/-- Two first-side readouts with the same average second input give a
single unconditional second-array distribution, even for different label sets. -/
theorem same_outcomes {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : QIT.Ensemble ι (Rows (Graph.total b*n) 1))
    (F : QIT.Ensemble κ (Rows (Graph.total b*n) 1)) (h : E.averageState = F.averageState)
    (y : Rows b n) :
    (∑ x, (E.probs x : ℝ) * C.outcomes (E.states x) y) =
      ∑ x, (F.probs x : ℝ) * C.outcomes (F.states x) y := by
  rw [← C.outcomes_average E, ← C.outcomes_average F, h]

end Noncomputability.Layout.Ports
end

/- Noncomputability.SparseSectors -/
section
/-! # Joint payload sectors on a selected set of ports -/

namespace Noncomputability.Control
open RealPauli Survival Graph
open scoped Matrix Kronecker

private theorem diagonal_identity {I J : Type} [DecidableEq I] [DecidableEq J] (a : I → ℂ) :
    Matrix.diagonal a ⊗ₖ (1 : Matrix J J ℂ) =
      Matrix.diagonal (fun x : I × J => a x.1) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [mul_one]

/-- Permute the selected payload eigenvalues to the front and put the
remaining ones in the spectator register. No choice of basis depends
on the shift being measured. -/
theorem sparse_sectors {b n k m : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (s : (Fin k ⊕ Fin m) ≃ Fin n) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (P : Rows b k × J ≃ Rows (Graph.total b*n) 1)
      (U : unitary (Matrix (Rows b k × J) (Rows b k × J) ℂ)),
      ∀ v : Rows b k,
        U.val * (Noncomputability.RealPauli.W (payloadMap L w n (extendRows s v,0))).submatrix P P * U.valᴴ =
          Matrix.diagonal (fun y : Rows b k => sign (parity (v,y))) ⊗ₖ (1 : Matrix J J ℂ) := by
  obtain ⟨J, fJ, dJ, nJ, P, U, sectors⟩ := payload_sectors L w n
  let split : Rows b n ≃ Rows b k × Rows b m :=
    (s.symm.arrowCongr (Equiv.refl (Sharing.Word b))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let e : Rows b k × (Rows b m × J) ≃ Rows b n × J :=
    (Equiv.prodAssoc _ _ _).symm.trans (split.symm.prodCongr (Equiv.refl J))
  have restriction (x : Rows b k × (Rows b m × J)) :
      (fun i => (e x).1 (s (.inl i))) = x.1 :=
    congrArg Prod.fst (split.apply_symm_apply (x.1,x.2.1))
  have unit : (U.val.submatrix e e)ᴴ * U.val.submatrix e e = 1 := by
    have h : U.valᴴ * U.val = 1 := U.property.1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
  refine ⟨Rows b m × J, inferInstance, inferInstance, inferInstance, e.trans P,
    ⟨U.val.submatrix e e, unit, mul_eq_one_comm.mp unit⟩, fun v => ?_⟩
  change U.val.submatrix e e *
    ((Noncomputability.RealPauli.W (payloadMap L w n (extendRows s v,0))).submatrix P P).submatrix e e *
      (U.val.submatrix e e)ᴴ = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    sectors, diagonal_identity, diagonal_identity, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext x
  simp only [Function.comp_apply, extend_parity, restriction]

end Noncomputability.Control
end

/- Noncomputability.SectorDimension -/
section
/-! # Spectator dimension and the full selection of ports -/

namespace Noncomputability.Control
open Survival

/-- Selecting k words of b bits leaves a spectator of log dimension a − bk. -/
theorem sector_dimension {a b k : ℕ} {J : Type} [Fintype J] [Nonempty J]
    (P : Rows b k × J ≃ Rows a 1) :
    QIT.log2 (Fintype.card J) = (a : ℝ) - b*k := by
  have count : (2 : ℝ)^(b*k) * Fintype.card J = 2^a := by
    have h := Fintype.card_congr P
    simp only [Rows, Sharing.Word, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, pow_one] at h
    rw [pow_mul]
    exact_mod_cast h
  have h := congrArg Real.log count
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_mul] at h
  rw [QIT.log2, div_eq_iff (Real.log_pos one_lt_two).ne', sub_mul, ← h, add_sub_cancel_left]

/-- With no complementary ports, the selected coordinates keep their order. -/
theorem full_coordinates {n : ℕ} :
    ∃ s : (Fin n ⊕ Fin 0) ≃ Fin n, ∀ i, s (.inl i) = i :=
  ⟨Equiv.sumEmpty _ _, fun _ => rfl⟩

end Noncomputability.Control
end

/- Noncomputability.SectorEntropy -/
section
/-! # Entropy on a commutative family of equal-dimensional sectors -/
namespace Noncomputability.ReferencePurity
open scoped Matrix Kronecker ComplexOrder

variable {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

omit [Fintype I] [Fintype J] in
private theorem sector_form (X : Matrix (I × J) (I × J) ℂ)
    (mem : X ∈ Submodule.span ℂ (Set.range
      (fun f : I → ℂ => Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ)))) :
    ∃ f : I → ℂ, X = Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ) := by
  induction mem using Submodule.span_induction with
  | mem X h =>
    obtain ⟨f,rfl⟩ := h
    exact ⟨f,rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add X Y _ _ hX hY =>
    obtain ⟨f,rfl⟩ := hX
    obtain ⟨g,rfl⟩ := hY
    exact ⟨fun i => f i + g i, by rw [← Matrix.diagonal_add, Matrix.add_kronecker]⟩
  | smul c X _ hX =>
    obtain ⟨f,rfl⟩ := hX
    exact ⟨c • f, by rw [Matrix.diagonal_smul, Matrix.smul_kronecker]⟩

/-- Tracing out the spectator recovers the sector probabilities, including
any sectors of weight zero. Their Shannon entropy and the log spectator
dimension give the full entropy in bits. -/
theorem sector_entropy [Nonempty J] (P : I × J ≃ A)
    (L : unitary (Matrix (I × J) (I × J) ℂ)) (ρ : QIT.State A)
    (mem : L.val * ρ.matrix.submatrix P P * L.valᴴ ∈ Submodule.span ℂ
      (Set.range (fun f : I → ℂ => Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ)))) :
    ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      L.val * ρ.matrix.submatrix P P * L.valᴴ = Matrix.diagonal (fun i => (q i : ℂ)) ⊗ₖ
        (QIT.State.maximallyMixed J).matrix ∧
      ρ.vonNeumann = Control.bits q + QIT.log2 (Fintype.card J) := by
  let σ := ρ.reindex P.symm
  have hu : L.valᴴ * L.val = 1 := L.property.1
  let τ : QIT.State (I × J) :=
    ⟨L.val * σ.matrix * L.valᴴ, σ.pos.mul_mul_conjTranspose_same L.val, by
      rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, σ.trace_eq_one]⟩
  obtain ⟨f,hf⟩ := sector_form _ mem
  have form : τ.matrix = Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ) := hf
  have marginal : τ.marginalA.matrix = (Fintype.card J : ℂ) • Matrix.diagonal f := by
    rw [QIT.State.marginalA_matrix, form]
    refine (QIT.partialTraceB_kronecker (Matrix.diagonal f) (1 : Matrix J J ℂ)).trans ?_
    rw [Matrix.trace_one]
    rfl
  let q (i : I) := (τ.marginalA.matrix i i).re
  have diag : τ.marginalA.matrix = Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact Complex.ext rfl (Complex.nonneg_iff.mp (τ.marginalA.pos.diag_nonneg (i := i))).2.symm
    · rw [marginal]
      simp [h]
  have out : τ.matrix = Matrix.diagonal (fun i => (q i : ℂ)) ⊗ₖ
      (QIT.State.maximallyMixed J).matrix := by
    have nz : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← diag, marginal, form, QIT.State.maximallyMixed_matrix, Complex.ofReal_inv,
      Complex.ofReal_natCast, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      mul_inv_cancel₀ nz, one_smul]
  obtain ⟨pos,one⟩ := Control.diag_prob τ.marginalA
  refine ⟨q,pos,one,out,?_⟩
  rw [← QIT.State.vonNeumann_reindex ρ P.symm]
  exact Control.pinched_entropy (Equiv.refl _) L.val hu σ q out

end Noncomputability.ReferencePurity
end

/- Noncomputability.MeasuredSectors -/
section
/-!
# The sector law of a Pauli twirl

The surviving observables determine moments of the sector probabilities.
These moments can be computed on the original input, before any noise.
-/
namespace Noncomputability.ReferencePurity
open Finset RealPauli
open scoped Classical Matrix Kronecker

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

private theorem fixed_trace {B G : Type} [Fintype B] [DecidableEq B]
    [AddGroup G] [Fintype G] (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G)
    (X Y : Matrix B B ℂ) (h : ∀ g ∈ H, (U g).valᴴ * Y * (U g).val = Y) :
    (noiseMap U H X * Y).trace = (X * Y).trace := by
  have term (g : H) : ((U g.val).val * X * (U g.val).valᴴ * Y).trace = (X * Y).trace := by
    rw [Matrix.mul_assoc _ (U g.val).valᴴ, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, h g.val g.property]
  change (((Fintype.card H : ℂ)⁻¹ •
    (∑ g : H, (U g.val).val * X * (U g.val).valᴴ)) * Y).trace = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
  simp only [term, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

private theorem rotated_trace {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : B ≃ A) (L : unitary (Matrix B B ℂ)) (X Y : Matrix A A ℂ) :
    (X * Y).trace = ((L.val * X.submatrix P P * L.valᴴ) *
      (L.val * Y.submatrix P P * L.valᴴ)).trace := by
  have unit : L.valᴴ * L.val = 1 := L.property.1
  have prod : (L.val * X.submatrix P P * L.valᴴ) * (L.val * Y.submatrix P P * L.valᴴ) =
      L.val * (X.submatrix P P * (L.valᴴ * L.val) * Y.submatrix P P) * L.valᴴ := by
    simp only [Matrix.mul_assoc]
  rw [prod, unit, Matrix.mul_one, Matrix.trace_mul_cycle, unit, Matrix.one_mul,
    Matrix.submatrix_mul_equiv]
  exact (P.sum_comp fun i => (X * Y) i i).symm

/-- A single probability law gives both the output entropy and the
expectations of all surviving labels in the original state. -/
theorem measured_sectors {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {a : ℕ}
    (e : Mask.Label d ≃+ Survival.Label a 1)
    (U : Mask.Dual d → unitary (Register a 1)) (act : Mask.ActsBySigns d e U)
    (H : AddSubgroup (Mask.Dual d)) {I J V : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] (P : I × J ≃ Survival.Rows a 1)
    (L : unitary (Matrix (I × J) (I × J) ℂ)) (z : V → Mask.Label d) (f : V → I → ℂ)
    (survives : ∀ x, (∀ φ ∈ H, φ x = 0) ↔ ∃ v, x = z v)
    (basis : ∀ v, L.val * (W (e (z v))).submatrix P P * L.valᴴ =
      Matrix.diagonal (f v) ⊗ₖ (1 : Matrix J J ℂ))
    (ρ : QIT.State (Survival.Rows a 1)) :
    ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      (twirlState U H (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann =
        Control.bits q + QIT.log2 (Fintype.card J) ∧
      ∀ v, (ρ.matrix * W (e (z v))).trace = ∑ i, (q i : ℂ) * f v i := by
  let C := Submodule.span ℂ (Set.range
    (fun g : I → ℂ => Matrix.diagonal g ⊗ₖ (1 : Matrix J J ℂ)))
  let rotate : Register a 1 →ₗ[ℂ] Matrix (I × J) (I × J) ℂ := {
    toFun X := L.val * X.submatrix P P * L.valᴴ
    map_add' X Y := by
      rw [show (X+Y).submatrix P P = X.submatrix P P + Y.submatrix P P from rfl,
        Matrix.mul_add, Matrix.add_mul]
    map_smul' c X := by
      rw [show (c • X).submatrix P P = c • X.submatrix P P from rfl,
        Matrix.mul_smul, Matrix.smul_mul]
      rfl }
  have image (X : Register a 1) : rotate (noiseMap U H X) ∈ C := by
    have hx : X ∈ Submodule.span ℂ (Set.range (fun x => W (e x))) := by
      rw [(Mask.pauli_basis d e).span]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem X h =>
      obtain ⟨x,rfl⟩ := h
      change rotate (noiseMap U H (W (e x))) ∈ C
      rw [Mask.noise_character d e U act H x]
      split
      · rename_i h
        obtain ⟨v,rfl⟩ := (survives x).mp h
        exact Submodule.subset_span ⟨f v, (basis v).symm⟩
      · rw [map_zero]
        exact C.zero_mem
    | zero => rw [map_zero, map_zero]; exact C.zero_mem
    | add X Y _ _ hX hY => rw [map_add, map_add]; exact C.add_mem hX hY
    | smul c X _ hX => rw [map_smul, map_smul]; exact C.smul_mem c hX
  let t := Equiv.uniqueProd (Survival.Rows a 1) Unit
  let σ := (twirlState U H (ρ.reindex t.symm)).reindex t
  have matrix : σ.matrix = noiseMap U H ρ.matrix :=
    noise_block U H (ρ.reindex t.symm) () ()
  have mem : rotate σ.matrix ∈ C := by rw [matrix]; exact image _
  obtain ⟨q,pos,one,out,entropy⟩ := sector_entropy P L σ mem
  unfold σ at entropy
  rw [QIT.State.vonNeumann_reindex] at entropy
  refine ⟨q,pos,one,entropy,?_⟩
  intro v
  have fixed (g) (hg : g ∈ H) : (U g).valᴴ * W (e (z v)) * (U g).val = W (e (z v)) := by
    rw [act, (survives (z v)).mpr ⟨v,rfl⟩ g hg, RealPauli.sign_zero, one_smul]
  rw [← fixed_trace U H _ _ fixed, ← matrix, rotated_trace P L, out, basis,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    QIT.State.trace_eq_one, mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

end Noncomputability.ReferencePurity
end

/- Noncomputability.PayloadFourier -/
section
/-! # Recovery of payload probabilities from their binary characters -/

namespace Noncomputability.Control
open RealPauli Survival Finset

private theorem payload_orthogonal {b k : ℕ} (y z : Rows b k) :
    (∑ v : Rows b k, sign (parity (v,y)) * sign (parity (v,z))) =
      if z = y then (Fintype.card (Rows b k) : ℂ) else 0 := by
  by_cases h : z = y
  · subst z
    simp
  have ne : (0, y + z) ≠ (0 : Label b k) := by
    intro e
    have yz : y + z = 0 := congrArg Prod.snd e
    have yy : y + y = 0 := funext fun _ => Sharing.word_add_self _
    exact h (add_left_cancel (yz.trans yy.symm))
  have add (v : Rows b k) : parity (y+z,v) = parity (v,y) + parity (v,z) := by
    simp [parity, dot, mul_add, sum_add_distrib, mul_comm]
  rw [if_neg h]
  simpa only [Matrix.trace, Matrix.diag_apply, W_apply, add_zero, if_true, add, sign_add]
    using W_trace_zero (0, y + z) ne

/-- Invert the character expectations on the full array of payload words. -/
theorem payload_inversion {b k : ℕ} (q : Rows b k → ℝ) (f : Rows b k → ℂ)
    (hf : ∀ v, f v = ∑ z, (q z : ℂ) * sign (parity (v,z))) (y : Rows b k) :
    q y = ((∑ v, sign (parity (v,y)) * f v) / (Fintype.card (Rows b k) : ℂ)).re := by
  have numerator : (∑ v, sign (parity (v,y)) * f v) =
      (q y : ℂ) * (Fintype.card (Rows b k) : ℂ) := by
    simp only [hf, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (sign _) (Complex.ofReal _), ← mul_sum, payload_orthogonal]
    simp
  rw [numerator, mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero),
    Complex.ofReal_re]

/-- Agreement of the character expectations determines the marginal.
This holds for every coordinate map, including one with repeated indices. -/
theorem payload_marginal {b n k : ℕ} (s : Fin k → Fin n) (q : Rows b n → ℝ)
    (r : Rows b k → ℝ)
    (h : ∀ v : Rows b k, (∑ z, (r z : ℂ) * sign (parity (v,z))) =
      ∑ z, (q z : ℂ) * sign (parity (v,z ∘ s))) (y : Rows b k) :
    r y = ∑ z, if z ∘ s = y then q z else 0 := by
  let f (v : Rows b k) := ∑ z, (q z : ℂ) * sign (parity (v,z ∘ s))
  let p (x : Rows b k) := ∑ z, if z ∘ s = x then q z else 0
  have hp (v) : f v = ∑ x, (p x : ℂ) * sign (parity (v,x)) := by
    simp only [p, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    simp [f, apply_ite Complex.ofReal, ite_mul]
  exact (payload_inversion r f (fun v => (h v).symm) y).trans (payload_inversion p f hp y).symm

end Noncomputability.Control
end

/- Noncomputability.ArrayEntropy -/
section
/-! # Recovering every selected output from one joint distribution -/
namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)

include valid act

/-- The full array has a probability law fixed by its character moments on ρ. -/
theorem outcomes_law (ρ : QIT.State (Survival.Rows (total b*n) 1)) :
    let d := widths b
    let K := Mask.erase d (C.R 0) ⊔ Mask.erase d (C.R 1) ⊔ Mask.erase d (C.R 2)
    (∀ y, 0 ≤ C.outcomes ρ y) ∧ (∑ y, C.outcomes ρ y = 1) ∧
    (twirlState A (Mask.bundle d (fun _ : Fin n => K))
      (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann =
        Control.bits (C.outcomes ρ) + (((total b*n : ℕ) : ℝ) - b*n) ∧
    ∀ v, C.moment ρ v = ∑ y, (C.outcomes ρ y : ℂ) * sign (Survival.parity (v,y)) := by
  intro d K
  obtain ⟨J,fJ,dJ,nJ,P,L,basis⟩ := Control.payload_sectors C.control C.helper n
  obtain ⟨q,hq,one,ent,mom⟩ := measured_sectors (Mask.portWidths d n) _ A act
    (Mask.bundle d (fun _ : Fin n => K)) P L (fun v : Survival.Rows b n => Control.payloadArray b n (v,0))
    (fun v y => sign (Survival.parity (v,y))) (common_payload_iff C.R valid.retained n) basis ρ
  have eq : q = C.outcomes ρ := funext (Control.payload_inversion q (C.moment ρ) mom)
  rw [Control.sector_dimension P] at ent
  rw [← eq]
  exact ⟨hq, one, ent, mom⟩

/-- The coordinates outside S are fully mixed. The remaining entropy
is the Shannon entropy of the S-marginal, with no independence assumption. -/
theorem restricted_entropy (S : Finset (Fin n)) (ρ : QIT.State (Survival.Rows (total b*n) 1)) :
    let d := widths b
    let K := Mask.erase d (C.R 0) ⊔ Mask.erase d (C.R 1) ⊔ Mask.erase d (C.R 2)
    (twirlState A (Mask.bundle d (fun j : Fin n => if j ∈ S then K else ⊤))
      (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann =
        Control.bits (C.restricted ρ S) + (((total b*n : ℕ) : ℝ) - b*S.card) := by
  intro d K
  obtain ⟨s,hs,hr⟩ := Mask.port_partition S
  have hl (i) : s (.inl i) ∈ S := by rw [hs]; exact (S.equivFin.symm i).property
  obtain ⟨J,fJ,dJ,nJ,P,L,basis⟩ := Control.sparse_sectors C.control C.helper s
  obtain ⟨r,_,_,ent,mom⟩ := measured_sectors (Mask.portWidths d n) _ A act
    (Mask.bundle d (fun j : Fin n => if j ∈ S then K else ⊤)) P L
    (fun v : Survival.Rows b S.card => Control.payloadArray b n (Control.extendRows s v,0))
    (fun v y => sign (Survival.parity (v,y)))
    (sparse_payload_iff C.R valid.retained S s hl hr) basis ρ
  have full := (C.outcomes_law p valid A act ρ).2.2.2
  let idx (i : Fin S.card) := (S.equivFin.symm i).val
  have agree (v : Survival.Rows b S.card) :
      (∑ z, (r z : ℂ) * sign (Survival.parity (v,z))) =
      ∑ z, (C.outcomes ρ z : ℂ) * sign (Survival.parity (v,z ∘ idx)) := by
    refine (mom v).symm.trans ((full (Control.extendRows s v)).trans ?_)
    simp only [Control.extend_parity, hs]
    rfl
  have eq : r = C.restricted ρ S :=
    funext (Control.payload_marginal idx (C.outcomes ρ) r agree)
  rw [ent, eq, Control.sector_dimension P]

end Noncomputability.Layout.Ports
end

/- Noncomputability.JointArrays -/
section
/-! # A common joint law for the two payload arrays and all first reports -/

namespace Noncomputability.Layout.Ports
open Graph Control Survival Finset
open scoped Classical

variable {b n : ℕ} (C : Ports b)

/-- The first measurement supplies the conditional input for the second.
Ignoring either output recovers the corresponding physical marginal. -/
theorem joint_arrays (p : ℝ) (valid : C.Valid p) (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (h : C.Reads ρ E) :
    (∀ x y, 0 ≤ C.arrayLaw E x y) ∧ (∑ x, ∑ y, C.arrayLaw E x y) = 1 ∧
    (∀ x, ∑ y, C.arrayLaw E x y = C.outcomes ρ.marginalA x) ∧
    ∀ y, ∑ x, C.arrayLaw E x y = C.outcomes ρ.marginalB y := by
  obtain ⟨A, act⟩ := Mask.displacements (Mask.portWidths (widths b) n)
    (Mask.flatEquiv (widths b) (physical C.control C.helper) n)
  have law (x) := C.outcomes_law p valid A act (E.states x)
  have left (x) : (∑ y, C.arrayLaw E x y) = (E.probs x : ℝ) := by
    unfold arrayLaw
    rw [← mul_sum, (law x).2.1, mul_one]
  refine ⟨fun x y => mul_nonneg (E.prob_nonneg x) ((law x).1 y), ?_,
    fun x => (left x).trans (h.2.1 x), ?_⟩
  · simp_rw [left]
    exact_mod_cast E.weights_sum
  · intro y
    rw [← h.1, C.outcomes_average E y]
    rfl

/-- A report and a restricted second array are a deterministic
coarse-graining of the same joint law, even for reports of mass zero. -/
theorem reported_joint {M : Type} [Fintype M] [DecidableEq M]
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (F : QIT.Ensemble M (PortWord b n))
    (f : Rows b n → M) (reports : Reports E F f)
    (S : Finset (Fin n)) (m : M) (y : Rows b S.card) :
    (F.probs m : ℝ) * C.restricted (F.states m) S y =
      ∑ x, ∑ z, if f x = m ∧ (fun i => z (S.equivFin.symm i).val) = y
        then C.arrayLaw E x z else 0 := by
  let q (x) := if f x = m then (E.probs x : ℝ) else 0
  have grouped : (F.probs m : ℝ) • (F.states m).matrix = ∑ x, q x • (E.states x).matrix := by
    simpa only [q, ite_smul, zero_smul] using reports.2.2 m
  rw [C.restricted_weighted E.states (F.states m) q _ grouped S y]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = m <;> simp [q, hx, restricted, arrayLaw, mul_sum, mul_ite]

end Noncomputability.Layout.Ports
end

/- Noncomputability.ReportScore -/
section
/-! # The score of a physical report

The statistical experiment stores a pair of words at each port. Its
messages define the same partition as the reported labels. The conditional
entropy is therefore determined by the single joint law of both arrays.
-/

namespace Noncomputability
open Control Switching Survival Finset

namespace Sampling

/-- Equality of messages tests the raw or hashed word at precisely the
activated and eligible ports. -/
theorem message_fibers {b n : ℕ} (t : Assignment b n) (S : Finset (Fin n))
    (x y : Rows b n) :
    message (draw t S) x = message (draw t S) y ↔
      ∀ i ∈ S, (i ∈ assigned true t → x i = y i) ∧
        (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i)) := by
  have test (i : Fin n) (a : Bool) :
      (draw t S i).1 = some a ↔ i ∈ S ∧ i ∈ assigned a t := by
    by_cases h : i ∈ S ∧ i ∈ assigned (t.2.2.1 i) t
    · have ha := (mem_filter.mp h.2).2
      simp [draw, h, assigned, ha.1, ha.2.1]
    · have hn : ¬(i ∈ S ∧ i ∈ assigned a t) := by
        intro e
        apply h
        rw [(mem_filter.mp e.2).2.2.2]
        exact e
      simp [draw,h,hn]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [message, Prod.mk.injEq, test]
  by_cases h : i ∈ S
  · by_cases ha : i ∈ assigned true t <;> by_cases hb : i ∈ assigned false t <;>
      simp [h, ha, hb, draw]
  · simp [h]

variable {Ω I J K : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Conditional entropy is unchanged by a relabeling of the conditioning
variable, even when the available alphabets have different sizes. -/
theorem given_fibers (q : Ω → ℝ) (nonneg : ∀ x, 0 ≤ q x) (one : ∑ x, q x = 1)
    (f : Ω → I) (g : Ω → J) (h : Ω → K) (eq : ∀ x y, g x = g y ↔ h x = h y) :
    given q f g = given q f h := by
  unfold given
  congr 1
  · apply le_antisymm
    · apply determined_bits q nonneg one
      intro x y e
      exact Prod.ext ((eq x y).mpr (congrArg Prod.fst e)) (Prod.mk.inj e).2
    · apply determined_bits q nonneg one
      intro x y e
      exact Prod.ext ((eq x y).mp (congrArg Prod.fst e)) (Prod.mk.inj e).2
  · exact le_antisymm (determined_bits q nonneg one g h fun x y => (eq x y).mpr)
      (determined_bits q nonneg one h g fun x y => (eq x y).mp)

private theorem xlog_product (x y : ℝ) :
    QIT.xlog2 (x*y) = x * QIT.xlog2 y + y * QIT.xlog2 x := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2]
  by_cases hy : y = 0
  · simp [hy, QIT.xlog2]
  simp only [QIT.xlog2, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
    QIT.log2, Real.log_mul hx hy]
  ring

/-- Chain rule for a joint law presented by its weights and normalized
conditional rows. In particular, zero weights require no division. -/
theorem given_rows (q : Ω → ℝ) (f : Ω → I) (g : Ω → J) (w : J → ℝ) (R : J → I → ℝ)
    (joint : ∀ x y, law q (fun a => (g a, f a)) (x,y) = w x * R x y)
    (norm : ∀ x, ∑ y, R x y = 1) :
    given q f g = ∑ x, w x * bits (R x) := by
  have marg : law q g = w := by
    funext x
    calc
      _ = ∑ y, law q (fun a => (g a, f a)) (x,y) := by
        unfold law
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        by_cases h : g a = x <;> simp [h]
      _ = w x := by simp only [joint, ← mul_sum, norm, mul_one]
  have row (x) : -(∑ y, QIT.xlog2 (w x * R x y)) =
      -QIT.xlog2 (w x) + w x * bits (R x) := by
    simp only [xlog_product, sum_add_distrib, ← mul_sum, ← sum_mul, norm, one_mul, bits]
    ring
  rw [given, marg, bits, Fintype.sum_prod_type, ← sum_neg_distrib]
  simp only [joint, row, sum_add_distrib, sum_neg_distrib, bits]
  ring

end Sampling

namespace Layout.Ports
open Graph Sampling

/-- Exposure for the ensemble of reported outcomes equals the classical
sampling score for the joint law of the two full payload arrays. -/
theorem report_score {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (E F : QIT.Ensemble (Rows b n) (PortWord b n)) (read : C.Reads ρ E)
    (t : Assignment b n) (S : Finset (Fin n)) (g : Rows b n → Rows b n)
    (rep : Reports E F g)
    (fibers : ∀ x y, g x = g y ↔ ∀ i ∈ S, (i ∈ assigned true t → x i = y i) ∧
      (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) :
    C.exposed p F = score (fun a => C.arrayLaw E a.1 a.2) p (draw t S) := by
  let q : Rows b n × Rows b n → ℝ := fun a => C.arrayLaw E a.1 a.2
  obtain ⟨pos,mass,_⟩ := C.joint_arrays p valid ρ E read
  have one : ∑ a, q a = 1 := by rw [Fintype.sum_prod_type]; exact mass
  obtain ⟨A, act⟩ := Mask.displacements (Mask.portWidths (widths b) n)
    (Mask.flatEquiv (widths b) (physical C.control C.helper) n)
  unfold exposed score
  refine sum_congr rfl fun T _ => ?_
  have norm (x) : ∑ y, C.restricted (F.states x) T y = 1 := by
    unfold restricted
    rw [sum_comm]
    simpa using (C.outcomes_law p valid A act (F.states x)).2.1
  have joint (x y) : law q (fun a => (g a.1, tuple T a.2)) (x,y) =
      (F.probs x : ℝ) * C.restricted (F.states x) T y := by
    rw [C.reported_joint E F g rep T x y, law, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, q]
    rfl
  have h := given_rows q (tuple T ∘ Prod.snd) (g ∘ Prod.fst)
    (fun x => (F.probs x : ℝ)) (fun x => C.restricted (F.states x) T) joint norm
  rw [given_fibers q (fun a => pos _ _) one _ (message (draw t S) ∘ Prod.fst)
    (g ∘ Prod.fst) (fun a c => (message_fibers t S a.1 c.1).trans (fibers _ _).symm), h]

end Layout.Ports
end Noncomputability
end

/- Noncomputability.JointReadouts -/
section
/-! # One family of side states for the entropy bound and the channel -/

namespace Noncomputability.Layout.Ports
open Graph Control Switching Sharing RealPauli ReferencePurity Sampling Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5700000

/-- Choose the side states before the input measurement, the report
encoding and the activation. The same readout loss occurs in the local
entropy estimate and in the actual pair of recorded words. -/
theorem joint_readouts {b n : ℕ} (C : Ports b) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (Graph.total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    (avg : ∀ τ : QIT.State (PortWord b n),
      Mask.switchEntropy (widths b) n p C.R A τ = C.meanOutput n τ)
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    let X := PortWord b n
    let F := Fin n → Mask.SwitchFlag (widths b)
    let K := Fin n → Word b × Word (b/2)
    let d := Mask.portWidths (widths b) n
    let flag := fun u : F => Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u)
    let G := fun u => Mask.erase d (flag u)
    let q := fun u : F => ∏ j, Mask.switchWeight (widths b) p (u j)
    ∃ side : Assignment b n → QIT.State ((Fin n → Word b) × X × F × X),
      ∀ (E : QIT.Ensemble (Survival.Rows b n) X)
        (R : Readouts b n (Assignment b n) (Word b) (X × F × X) (Survival.Rows b n)),
        C.Reads ρ E → R.state = side →
        (∀ t S, ∃ g, Reports E (R.input t S) g ∧ ReportFibres t S g) →
        R.LocalReadout C (Mask.switchProfile (widths b) n p C.R A ρ) ∧
        ∀ (t : Assignment b n) (S : Finset (Fin n)),
          let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
          let N := noiseMap A (Mask.forget d U)
          ∃ σ : QIT.State (K × X × F × X),
            σ.marginalB.vonNeumann - bits q =
              ∑ u, q u * (twirlState A (Mask.forget d U) (Mask.afterSecond d A ρ (flag u))).vonNeumann ∧
            σ.conditionalEntropy = R.bits t S - R.loss t S ∧
            ∃ (e : (K × X × F × X) ≃ (((K × X) × X) × F))
              (M : F → QIT.CMatrix ((K × X) × X)),
              (σ.reindex e).matrix = Matrix.blockDiagonal M ∧
              ∀ u z v x y a c,
                let B := Matrix.of fun i j => noiseMap A (G u)
                  (Matrix.of fun l r => ρ.matrix (i,l) (j,r)) a c
                let D := ∑ w, if message (draw t S) w = z then C.arrayProjector w else 0
                M u ((z,x),a) ((v,y),c) = (q u : ℂ) * (if z = v then N (B * D) x y else 0) := by
  intro X F K d flag G q
  haveI : Nonempty F := (Mask.switch_law (widths b) p hp hp1 n).1
  obtain ⟨Z,hZ,base,gap⟩ := Mask.joint_profile_reference (widths b) n p hp hp1 C.R A ρ
  choose side selected using fun t => assignment_readout C.control C.helper t A act Z
  refine ⟨side, ?_⟩
  intro E R read same reports
  refine ⟨C.assignment_local_readout p hp hp1 A avg ρ Z hZ gap side selected
    E R read same reports, ?_⟩
  intro t S U N
  obtain ⟨σ,marg,cond,blocks⟩ := assignment_blocks C t A G q ρ Z hZ (side t)
    (selected t) S (message (draw t S)) (message_fibers t S)
  refine ⟨σ,?_,?_,blocks⟩
  · rw [marg]
    exact base U
  · unfold Readouts.bits Readouts.loss readoutDeficit
    rw [same, sub_sub_cancel]
    exact cond

end Noncomputability.Layout.Ports
end

/- Noncomputability.RecordSector -/
section
/-! # Recording an orthogonal sector on the retained output -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix

/-- Record a sector and correct it by the corresponding unitary. On
matrices commuting with the sectors the isometry already writes a
classical record. Empty sectors allow unused labels in the alphabet. -/
theorem record_sector {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (P : Y → Matrix A A ℂ)
    (K : Y → unitary (Matrix A A ℂ))
    (adj : ∀ y, (P y)ᴴ = P y) (complete : ∑ y, P y = 1)
    (orth : ∀ y z, P y * P z = if y = z then P y else 0) :
    let R := fun y => (K y).val * P y
    ∃ V : Matrix (Y × A) A ℂ, Vᴴ * V = 1 ∧
      (∀ y a c, V (y,a) c = R y a c) ∧
      ∀ M : Matrix A A ℂ, (∀ y, P y * M = M * P y) →
        ∀ y z a c, (V * M * Vᴴ) (y,a) (z,c) =
          if y = z then (R y * M * (R y)ᴴ) a c else 0 := by
  intro R
  let V : Matrix (Y × A) A ℂ := Matrix.of fun y a => R y.1 y.2 a
  refine ⟨V,?_,fun _ _ _ => rfl,?_⟩
  · have product (y : Y) : (R y)ᴴ * R y = P y := by
      have hk : (K y).valᴴ * (K y).val = 1 := (K y).property.1
      unfold R
      rw [Matrix.conjTranspose_mul, adj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (K y).valᴴ, hk, Matrix.one_mul, orth, if_pos rfl]
    have gram : Vᴴ * V = ∑ y, (R y)ᴴ * R y := by
      ext a c : 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
      rfl
    rw [gram]
    simp only [product, complete]
  · intro M comm y z a c
    change (R y * M * (R z)ᴴ) a c = _
    by_cases h : y = z
    · subst z
      exact (if_pos rfl).symm
    · have hz : R y * M * (R z)ᴴ = 0 := by
        unfold R
        rw [Matrix.conjTranspose_mul, adj, Matrix.mul_assoc _ (P y) M, comm,
          Matrix.mul_assoc, ← Matrix.mul_assoc (M * P y), Matrix.mul_assoc M, orth,
          if_neg h, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
      rw [hz, if_neg h]
      rfl

end Noncomputability.Switching
end

/- Noncomputability.SecondRecorder -/
section
/-! # A padded recorder for a masked second port -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix

/-- If every surviving basis element preserves the sectors, the entire
output commutes with their projectors, even on off-diagonal input blocks. -/
theorem noise_sector_commutes {A I Y : Type} [Fintype A]
    (P : Y → Matrix A A ℂ) (D : I → Matrix A A ℂ)
    (span : Submodule.span ℂ (Set.range D) = ⊤)
    (keep : I → Prop) [DecidablePred keep]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (action : ∀ i, N (D i) = if keep i then D i else 0)
    (preserves : ∀ i, keep i → ∀ y, D i * P y = P y * D i)
    (X : Matrix A A ℂ) (y : Y) : P y * N X = N X * P y := by
  have hx : X ∈ Submodule.span ℂ (Set.range D) := by rw [span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem M h =>
    obtain ⟨i,rfl⟩ := h
    rw [action]
    by_cases hi : keep i
    · rw [if_pos hi, preserves i hi y]
    · rw [if_neg hi, Matrix.mul_zero, Matrix.zero_mul]
  | zero => rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  | add M T _ _ hm ht => rw [map_add, Matrix.mul_add, Matrix.add_mul, hm, ht]
  | smul c M _ hm => rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hm]

/-- In the switched case the record consists of a sector and a zero hash.
In the quiet case both fields are zero. A single isometry chosen before
the input realizes the whole output map on top of the mask. -/
theorem second_recorder {A I Y H : Type}
    [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Zero Y]
    [Fintype H] [DecidableEq H] [Zero H]
    (switched : Bool) (P : Y → Matrix A A ℂ) (K : Y → unitary (Matrix A A ℂ))
    (adj : ∀ y, (P y)ᴴ = P y) (complete : ∑ y, P y = 1)
    (orth : ∀ y z, P y * P z = if y = z then P y else 0)
    (D : I → Matrix A A ℂ) (span : Submodule.span ℂ (Set.range D) = ⊤)
    (keep : I → Prop) [DecidablePred keep]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (action : ∀ i, N (D i) = if keep i then D i else 0)
    (M : Matrix A A ℂ → Matrix ((Y × H) × A) ((Y × H) × A) ℂ) :
    let R := fun y => (K y).val * P y
    (if switched then
      (∀ i, keep i → ∀ y, D i * P y = P y * D i) ∧
      ∀ X (y z : Y × H) a c, M X (y,a) (z,c) =
        if y.2 = 0 ∧ z.2 = 0 then
          if y.1 = z.1 then (R y.1 * N X * (R y.1)ᴴ) a c else 0
        else 0
    else ∀ X (y z : Y × H) a c, M X (y,a) (z,c) =
      if y = 0 ∧ z = 0 then N X a c else 0) →
    ∃ J : Matrix ((Y × H) × A) A ℂ, Jᴴ * J = 1 ∧ ∀ X, J * N X * Jᴴ = M X := by
  intro R out
  cases switched with
  | false =>
    simp only [Bool.false_eq_true, if_false] at out
    let J : Matrix ((Y × H) × A) A ℂ := Matrix.of fun i j =>
      if i.1 = 0 then (1 : Matrix A A ℂ) i.2 j else 0
    refine ⟨J, ?_, ?_⟩
    · ext i j : 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem 0 (mem_univ _)]
      · simp [J, Matrix.one_apply, apply_ite star, eq_comm]
      · intro y _ hy
        simp [J, hy]
    · intro X
      ext ⟨y,a⟩ ⟨z,c⟩ : 1
      rw [out]
      by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
        simp [J, Matrix.mul_apply, Matrix.one_apply, hy, hz, ite_mul, mul_ite]
  | true =>
    simp only [if_true] at out
    let Q := fun y : Y × H => if y.2 = 0 then P y.1 else 0
    have qad (y) : (Q y)ᴴ = Q y := by
      by_cases h : y.2 = 0 <;> simp [Q, h, adj]
    have qsum : ∑ y, Q y = 1 := by
      simp [Q, Fintype.sum_prod_type, complete]
    have qorth (y z : Y × H) : Q y * Q z = if y = z then Q y else 0 := by
      by_cases h : y.2 = 0 <;> by_cases k : z.2 = 0 <;>
        simp [Q, h, k, Prod.ext_iff, orth, eq_comm]
    obtain ⟨J,iso,_,entry⟩ := record_sector Q (fun y => K y.1) qad qsum qorth
    refine ⟨J,iso,?_⟩
    intro X
    have comm (y : Y × H) : Q y * N X = N X * Q y := by
      unfold Q
      split
      · exact noise_sector_commutes P D span keep N action out.1 X y.1
      · rw [Matrix.zero_mul, Matrix.mul_zero]
    ext ⟨y,a⟩ ⟨z,c⟩ : 1
    rw [entry (N X) comm, out.2]
    by_cases h : y.2 = 0 <;> by_cases k : z.2 = 0 <;>
      simp [Q, R, h, k, Prod.ext_iff, eq_comm]

end Noncomputability.Switching
end

/- Noncomputability.PortRecorder -/
section
/-! # Reading a second port without disturbing the masked input -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling
open scoped Matrix Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

/-- The same recorder works on every matrix block, including a block
at two distinct indices of an entangled reference system. -/
theorem port_recorder {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (physical L w) U)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w U) Φ)
    (R : Mask.Flag (widths b)) (switched : Prop) [Decidable switched]
    (preserve : switched → SectorMask L w (Mask.erase (widths b) R))
    (N : QIT.Channel (Rows (total b) 1) ((Word b × Word (b/2)) × Rows (total b) 1))
    (out : if switched then
      ∀ (M : Register (total b) 1) (y z : Word b × Word (b/2)),
        block (N.map M) y z = if y.2 = 0 ∧ z.2 = 0 then
          block (Φ.map (noiseMap U (Mask.erase (widths b) R) M)) y.1 z.1 else 0
    else ∀ (M : Register (total b) 1) (y z : Word b × Word (b/2)),
      block (N.map M) y z = if y = 0 ∧ z = 0 then noiseMap U (Mask.erase (widths b) R) M
        else 0) :
    ∃ J : Matrix ((Word b × Word (b/2)) × Rows (total b) 1) (Rows (total b) 1) ℂ,
      Jᴴ * J = 1 ∧ ∀ M, J * noiseMap U (Mask.erase (widths b) R) M * Jᴴ = N.map M := by
  let H := Mask.erase (widths b) R
  refine Switching.second_recorder (decide switched) (payloadProjector L w)
    (fun y => U (flipCharacter y)) (payload_projector_adjoint L w)
    (payload_projector_sum L w) (fun y z => by
      rw [payload_projector_mul]
      by_cases h : y = z <;> simp [h])
    (fun x => W (physical L w x)) (Mask.pauli_basis (widths b) (physical L w)).span
    (fun x => ∀ φ ∈ H, φ x = 0) (noiseMap U H)
    (Mask.noise_character (widths b) (physical L w) U act H) N.map ?_
  dsimp only
  by_cases h : switched
  · rw [if_pos h] at out
    rw [if_pos (decide_eq_true h)]
    refine ⟨preserve h, ?_⟩
    intro M y z a c
    change block (N.map M) y z a c = _
    rw [out]
    split
    · rw [store]
      split <;> rfl
    · rfl
  · rw [if_neg h] at out
    rw [if_neg (mt of_decide_eq_true h)]
    intro M y z a c
    change block (N.map M) y z a c = _
    rw [out]
    split <;> rfl

end Noncomputability.Graph
end

/- Noncomputability.NoiseRules -/
section
/-! # Two consequences of the Pauli action for a displacement average -/

namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Classical
set_option synthInstance.maxSize 8192

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))
    (hU : ActsBySigns d e U)

include hU

/-- The signs determine the whole linear map, independently of phases. -/
theorem noise_independent (V : Dual d → unitary (Register b m)) (hV : ActsBySigns d e V)
    (H : AddSubgroup (Dual d)) : noiseMap U H = noiseMap V H := by
  apply LinearMap.ext_on_range (pauli_basis d e).span
  intro x
  rw [noise_character d e U hU, noise_character d e V hV]

/-- An empty retained set leaves only the trace, also on off-diagonal
blocks of a joint input. -/
theorem noise_empty (M : Register b m) :
    noiseMap U (forget d ∅) M = M.trace • (QIT.State.maximallyMixed (Survival.Rows b m)).matrix := by
  have span : M ∈ Submodule.span ℂ (Set.range (fun x => W (e x))) := by
    rw [(pauli_basis d e).span]
    exact Submodule.mem_top
  induction span using Submodule.span_induction with
  | mem M h =>
    obtain ⟨x,rfl⟩ := h
    change noiseMap U (forget d ∅) (W (e x)) = (W (e x)).trace • _
    rw [noise_support d e U hU]
    split
    · rename_i h
      have hx : x = 0 := by
        funext i
        by_contra hi
        exact notMem_empty i (h (mem_filter.mpr ⟨mem_univ i, hi⟩))
      rw [hx, map_zero, W_zero, Matrix.trace_one, QIT.State.maximallyMixed_matrix,
        Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
    · rename_i h
      have ne : e x ≠ 0 := by
        intro hx
        have z := e.injective (hx.trans (map_zero e).symm)
        exact h (by simp [z, support])
      rw [W_trace_zero _ ne, zero_smul]
  | zero => simp
  | add X Y _ _ h k => rw [map_add, h, k, Matrix.trace_add, add_smul]
  | smul c X _ h => rw [map_smul, h, Matrix.trace_smul, smul_assoc]

end Noncomputability.Mask
end

/- Noncomputability.MaskedWidth -/
section
/-! # Bell entropy of a whole-block mask paired with any half-space mask -/

namespace Noncomputability.Mask
open RealPauli Survival Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

theorem mem_common_masks (S : Finset Ω) (g : Flag d) (x : Mask.Label d) :
    x ∈ common d (forget d S) (erase d g) ↔
      support d x ⊆ S ∧ ∀ i, (g i (x i)).2 = 0 := by
  rw [common, mem_filter, and_iff_right (mem_univ x)]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨(forget_iff d S x).mpr (fun φ => by rw [h φ.val φ.property, sign_zero]),?_⟩
    have kept := (keep_iff d g x).mpr fun φ => by rw [k φ.val φ.property, sign_zero]
    exact of_decide_eq_true kept
  · rintro ⟨h,k⟩
    exact ⟨fun φ hφ => hφ x h, fun φ hφ => hφ x (decide_eq_true k)⟩

/-- In every retained block the common label is freely specified by
the first word after the local change of basis. -/
theorem common_card (S : Finset Ω) (g : Flag d) :
    (common d (forget d S) (erase d g)).card = 2^(∑ i ∈ S, d i) := by
  let A := ∀ i : ↥S, Word (d i.val)
  let lift (a : A) : Mask.Label d := fun i =>
    if hi : i ∈ S then (g i).symm (a ⟨i,hi⟩,0) else 0
  have read (a : A) (i : ↥S) : (g i.val (lift a i.val)).1 = a i := by
    simp [lift,i.property]
  have injective : Function.Injective lift := by
    intro a c eq
    funext i
    rw [← read a i, eq, read]
  have all : common d (forget d S) (erase d g) = univ.image lift := by
    ext x
    rw [mem_common_masks, mem_image]
    constructor
    · rintro ⟨hs,hg⟩
      refine ⟨fun i => (g i.val (x i.val)).1,mem_univ _,?_⟩
      funext i
      by_cases hi : i ∈ S
      · apply (g i).injective
        simp only [lift,dif_pos hi, LinearEquiv.apply_symm_apply]
        exact Prod.ext rfl (hg i).symm
      · have hz : x i = 0 := by
          by_contra ne
          exact hi (hs (mem_filter.mpr ⟨mem_univ _,ne⟩))
        simp [lift,hi,hz]
    · rintro ⟨a,_,rfl⟩
      constructor
      · intro i hi
        by_contra out
        exact (mem_filter.mp hi).2 (dif_neg out)
      · intro i
        by_cases hi : i ∈ S <;> simp [lift,hi]
  rw [all, card_image_of_injective _ injective, card_univ]
  unfold A
  rw [Fintype.card_pi, ← sum_coe_sort, ← prod_pow_eq_pow_sum]
  simp [Word, ZMod.card]

/-- The entropy depends on the selected blocks alone, including when
the second flag is one of the distinguished switching choices. -/
theorem masked_width {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m)
    (U V : Dual d → unitary (Register b m))
    (actU : ActsBySigns d e U) (actV : ActsBySigns d e V)
    (S : Finset Ω) (g : Flag d) :
    (maskedBell d U V (forget d S) (erase d g)).vonNeumann =
      2*((b:ℝ)*m) - ∑ i ∈ S, (d i : ℝ) := by
  have card : Fintype.card (Rows b m) = 2^(b*m) := by
    simp [Rows, Word, ZMod.card, pow_mul]
  rw [masked_bell_entropy d e U V actU actV, common_card, card, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sum, Nat.cast_mul]
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']
  ring

end Noncomputability.Mask
end

/- Noncomputability.ActivatedFull -/
section
/-! # Untouched first port of an activated pair -/

namespace Noncomputability.ReferencePurity
open Nonadditivity Channels Finset
open scoped Classical Matrix

variable {B G : Type} [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]
    (V : G → unitary (Matrix B B ℂ)) (K : AddSubgroup G)

/-- The subgroup average on matrices is a channel. -/
theorem noise_channel : ∃ Q : QIT.Channel B B, ∀ X, Q.map X = noiseMap V K X := by
  let T := KrausChannel.uniformUnitary (fun a : K => V a.val)
  let Q : QIT.Channel B B := {
    map := QIT.MatrixMap.ofKraus T.kraus
    completelyPositive := QIT.MatrixMap.ofKraus_completelyPositive _
    tracePreserving := T.trace_map
    mapsPositive := T.map_posSemidef }
  refine ⟨Q, fun X => ?_⟩
  change (KrausChannel.uniformUnitary (fun a : K => V a.val)).map X =
    (Fintype.card K : ℂ)⁻¹ • ∑ a : K, (V a.val).val * X * (V a.val).valᴴ
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, smul_sum]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The identity on an arbitrary reference tensored with the noise channel
reproduces the same twirl, including off-diagonal blocks. -/
theorem noise_apply {A : Type} [Fintype A] [DecidableEq A] (Q : QIT.Channel B B)
    (hQ : ∀ X, Q.map X = noiseMap V K X) (ρ : QIT.State (A × B)) :
    twirlState V K ρ = ((QIT.Channel.idChannel A).prod Q).applyState ρ := by
  apply QIT.State.ext
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  change block (twirlState V K ρ).matrix i j x y =
    QIT.MatrixMap.kron (QIT.Channel.idChannel A).map Q.map ρ.matrix (i,x) (j,y)
  rw [noise_block, QIT.MatrixMap.kron_idChannel_left_apply_slice]
  exact congrArg (fun M => M x y) (hQ (block ρ.matrix i j)).symm

end Noncomputability.ReferencePurity

namespace Noncomputability.Mask
open Finset

theorem forget_univ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) :
    forget d univ = ⊥ := by
  apply eq_bot_iff.mpr
  intro φ h
  exact AddSubgroup.mem_bot.mpr (AddMonoidHom.ext fun x => h x (subset_univ _))

end Noncomputability.Mask

namespace Noncomputability.Graph
open ReferencePurity RealPauli Sharing Survival RandomPair Finset
open scoped Classical

set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- On activation the original first input is available for measurement.
The swap puts the masked second port first, as in the sector instrument. -/
theorem activated_full {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (K : AddSubgroup (Mask.Dual (widths b)))
    (Q : QIT.Channel (Rows (total b) 1) (Rows (total b) 1))
    (hQ : ∀ X, Q.map X = noiseMap V' K X) :
    Mask.maskedBell (widths b) U V' (Mask.forget (widths b) univ) K =
      (((QIT.Channel.idChannel _).prod Q).applyState
        (Mask.bellState (total b) 1)).reindex (Equiv.prodComm _ _) := by
  rw [Mask.maskedBell, Mask.full_first (widths b) (physical L w) U actU,
    noise_apply V' K Q hQ]

/-- With the full first mask, the second flag alone decides whether a
payload shift is a common label. -/
theorem full_kept_iff {b : ℕ} (R : Mask.Flag (widths b)) (y : Word b) :
    payload (y,0) ∈ Mask.common (widths b) (Mask.forget (widths b) univ)
      (Mask.erase (widths b) R) ↔ Mask.keep (widths b) R (payload (y,0)) = true := by
  rw [Mask.mem_common_masks, and_iff_right (subset_univ _), Mask.keep, decide_eq_true_eq]

end Noncomputability.Graph
end

/- Noncomputability.LocalMapExists -/
section
/-! # Existence and uniqueness of the two local channels -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n : ℕ}

private theorem quiet_exists (U : Signs b) (H : AddSubgroup (Mask.Dual (widths b))) :
    ∃ N, quiet U H N := by
  obtain ⟨Q, hQ⟩ := noise_channel U H
  obtain ⟨N, hN⟩ := blank_report (0 : PortData b) Q
  refine ⟨N, fun X i j => ?_⟩
  rw [hN, hQ]

theorem first_exists (U : Signs b) (Ψ : RawMap b) (χ : QIT.State (Atom b))
    (S : Finset Site) (s : Seed b n) : ∃ N, firstOutput U Ψ χ S s N := by
  rcases h : s.1 with (_ | t) | ⟨⟩ <;> simp only [firstOutput, h]
  · exact quiet_exists U _
  · exact padded_report (Ψ s.2.1 t) χ
  · exact quiet_exists U _

theorem second_exists (V : Signs b) (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (R : Mask.Flag (widths b)) (t : Seed b n) : ∃ N, secondOutput V Φ R t N := by
  by_cases h : t.1 = .inl (some true)
  · simp only [secondOutput, if_pos h]
    let f : Word b ↪ PortData b := ⟨fun x => (x,0), fun _ _ e => congrArg Prod.fst e⟩
    obtain ⟨Q, hQ⟩ := noise_channel V (Mask.erase (widths b) R)
    obtain ⟨N, hN⟩ := widen_report f (Φ.comp Q)
    refine ⟨N, ?_⟩
    rintro X ⟨i,a⟩ ⟨j,c⟩
    have act : (Φ.comp Q).map X = Φ.map (noiseMap V (Mask.erase (widths b) R) X) := by
      change Φ.map (Q.map X) = _
      rw [hQ]
    rw [hN, act]
    have hf (x : Word b) : f x = (x,0) := rfl
    by_cases ha : a = 0 <;> by_cases hc : c = 0 <;>
      simp [hf, @eq_comm (Word (b/2)) 0 a, @eq_comm (Word (b/2)) 0 c, ha, hc]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro k _ hk
      simp [hk]
  · simp only [secondOutput, if_neg h]
    exact quiet_exists V _

private theorem local_ext (N P : LocalMap b)
    (same : ∀ (X : QIT.CMatrix (Atom b)) (i j : PortData b),
      ReferencePurity.block (N.map X) i j = ReferencePurity.block (P.map X) i j) : N.map = P.map := by
  apply LinearMap.ext
  intro X
  ext ⟨i,a⟩ ⟨j,c⟩ : 1
  exact congrFun (congrFun (same X i j) a) c

theorem first_unique (U : Signs b) (Ψ : RawMap b) (χ : QIT.State (Atom b))
    (S : Finset Site) (s : Seed b n) (N P : LocalMap b)
    (h : firstOutput U Ψ χ S s N) (k : firstOutput U Ψ χ S s P) : N.map = P.map := by
  apply local_ext
  intro X i j
  rcases e : s.1 with (_ | t) | ⟨⟩ <;>
    simp only [firstOutput, e, quiet] at h k <;>
    exact (h X i j).trans (k X i j).symm

theorem second_unique (V : Signs b) (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (R : Mask.Flag (widths b)) (t : Seed b n) (N P : LocalMap b)
    (h : secondOutput V Φ R t N) (k : secondOutput V Φ R t P) : N.map = P.map := by
  apply local_ext
  intro X i j
  by_cases e : t.1 = .inl (some true) <;>
    simp only [secondOutput, e, if_true, if_false, quiet] at h k <;>
    exact (h X i j).trans (k X i j).symm

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.GatesUnique -/
section
/-! # Independence of the port channels from the later check coins -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

theorem at_port_unique (J : Gates C) (a : BellChoice b n) (c c' : Coins m k)
    (i : Fin n) (N P : PairMap b)
    (h : AtPort J a c i N) (k : AtPort J a c' i P) : N.map = P.map := by
  obtain ⟨L, R, hL, hR, rfl⟩ := h
  obtain ⟨L', R', hL', hR', rfl⟩ := k
  have left := first_unique J.U J.Ψ J.χ (BellDraw.mask a.draw i) ((tapeOf a c).1 i)
    L L' hL hL'
  have right := second_unique J.V J.Φ (a.second i) ((tapeOf a c).2.1 i) R R' hR hR'
  simp only [parallelRead, QIT.Channel.comp, QIT.Channel.prod, left, right]

theorem at_block_unique (J : Gates C) (a : BellChoice b n) (c c' : Coins m k)
    (N P : Branch b n (Pair b))
    (h : AtBlock J a c N) (k : AtBlock J a c' P) : N.map = P.map := by
  obtain ⟨L, hL, l⟩ := h
  obtain ⟨R, hR, r⟩ := k
  have same (i : Fin n) := at_port_unique J a c c' i (L i) (R i) (hL i) (hR i)
  apply LinearMap.ext
  intro X
  rw [QIT.MatrixMap.map_eq_sum_single N.map X, QIT.MatrixMap.map_eq_sum_single P.map X]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (X i j • ·) ?_
  ext u v : 1
  rw [l i j u v, r i j u v]
  exact prod_congr rfl fun t _ => by rw [same t]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BellSectors -/
section
/-! # Recording a switched symbol preserves the entropy of a masked Bell pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Finset ReferencePurity
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

/-- All three physical switches preserve the payload sectors. -/
theorem switch_sector_mask (t : Fin 3) (R : Mask.Flag (widths b))
    (hR : ∀ i, Mask.retained (R i) = switch b t i) :
    SectorMask L w (Mask.erase (widths b) R) := by
  intro x hx y
  have keep := (Mask.keep_iff (widths b) R x).mpr fun φ => by
    rw [hx φ.val φ.property,RealPauli.sign_zero]
  rw [Mask.keep, decide_eq_true_eq] at keep
  refine switch_projector L w t x ?_ y
  intro i
  rw [← hR,Mask.mem_retained]
  exact keep i

variable (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
    (H K : AddSubgroup (Mask.Dual (widths b)))

/-- The isometry records the outcome before applying its correction. -/
theorem bell_recorder_isometry : (bellRecorder L w V')ᴴ * bellRecorder L w V' = 1 := by
  have effect (y : Word b) : (bellBranch L w V' y)ᴴ * bellBranch L w V' y =
      payloadProjector L w y ⊗ₖ (1 : Register (total b) 1) := by
    have unit : (V' (flipCharacter y)).valᴴ * (V' (flipCharacter y)).val = 1 :=
      (V' (flipCharacter y)).property.1
    rw [bellBranch,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      payload_projector_adjoint,Matrix.mul_assoc,← Matrix.mul_assoc _ (V' (flipCharacter y)).val,
      unit,Matrix.one_mul,payload_projector_mul,if_pos rfl]
  calc
    _ = ∑ y, (bellBranch L w V' y)ᴴ * bellBranch L w V' y := by
      ext i j : 1
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
        bellRecorder,Matrix.sum_apply]
    _ = (∑ y, payloadProjector L w y) ⊗ₖ (1 : Register (total b) 1) := by
      simp_rw [effect]
      ext i j : 1
      simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,sum_mul]
    _ = 1 := by rw [payload_projector_sum,Matrix.one_kronecker_one]

include actU actV

/-- Projecting the second port onto distinct sectors on opposite sides
of the density matrix gives zero. The first mask is arbitrary. -/
theorem bell_diagonal (diag : SectorMask L w K) (y z : Word b) (ne : y ≠ z) :
    (payloadProjector L w y ⊗ₖ (1 : Register (total b) 1)) *
      (Mask.maskedBell (widths b) U V' H K).matrix *
      (payloadProjector L w z ⊗ₖ (1 : Register (total b) 1)) = 0 := by
  rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV,Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine (congrArg (_ • ·) (sum_eq_zero ?_)).trans (smul_zero _)
  intro x hx
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc,diag x (mem_filter.mp hx).2.2 z,← Matrix.mul_assoc,
    payload_projector_mul,if_neg ne,Matrix.zero_mul,Matrix.zero_kronecker]

private theorem bell_local_trace (A : Register (total b) 1) :
    let M := A ⊗ₖ (1 : Register (total b) 1)
    (M * (Mask.maskedBell (widths b) U V' H K).matrix * Mᴴ).trace =
      ((Fintype.card (Rows (total b) 1) : ℂ)^2)⁻¹ *
        ((A * Aᴴ).trace * (Fintype.card (Rows (total b) 1) : ℂ)) := by
  dsimp only
  rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
  have zero : 0 ∈ Mask.common (widths b) H K :=
    mem_filter.mpr ⟨mem_univ _,fun φ _ => map_zero φ,fun φ _ => map_zero φ⟩
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_kronecker]
  rw [sum_eq_single_of_mem 0 zero]
  · rw [map_zero,W_zero,Matrix.mul_one,Matrix.trace_one]
  · intro x _ hx
    have ne : physical L w x ≠ 0 :=
      fun eq => hx ((physical L w).injective (eq.trans (map_zero _).symm))
    rw [W_trace_zero _ ne,mul_zero]

/-- The probability of a corrected sector is uniform for any two masks.
Only the identity Pauli contributes to the local trace. -/
theorem bell_branch_trace (y : Word b) :
    (bellBranch L w V' y * (Mask.maskedBell (widths b) U V' H K).matrix *
      (bellBranch L w V' y)ᴴ).trace = (Fintype.card (Word b) : ℂ)⁻¹ := by
  let A := (V' (flipCharacter y)).val * payloadProjector L w y
  refine (bell_local_trace L w U V' actU actV H K A).trans ?_
  exact (bell_local_trace L w U V' actU actV (Mask.forget (widths b) ∅) K A).symm.trans
    (bell_independent_trace L w U V' actU actV ∅ K (notMem_empty _) y)


private theorem corrected_off_diagonal (diag : SectorMask L w K) (y z : Word b)
    (ne : y ≠ z) :
    bellBranch L w V' y * (Mask.maskedBell (widths b) U V' H K).matrix *
      (bellBranch L w V' z)ᴴ = 0 := by
  let P (u) := payloadProjector L w u ⊗ₖ (1 : Register (total b) 1)
  let R (u) := (V' (flipCharacter u)).val ⊗ₖ (1 : Register (total b) 1)
  have split (u) : bellBranch L w V' u = R u * P u := by
    rw [bellBranch]
    dsimp only [R,P]
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have adj : (P z)ᴴ = P z := by
    dsimp only [P]
    rw [Matrix.conjTranspose_kronecker,payload_projector_adjoint,Matrix.conjTranspose_one]
  rw [split,split,Matrix.conjTranspose_mul,adj,Matrix.mul_assoc (R y),← Matrix.mul_assoc,
    Matrix.mul_assoc (R y),bell_diagonal L w U V' actU actV H K diag y z ne,
    Matrix.mul_zero,Matrix.zero_mul]

/-- Keeping the sector label makes the corrected readout isometric on
the masked state. Its label is classical, uniform and costs no entropy. -/
theorem bell_sectors (diag : SectorMask L w K) :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let M := bellRecorder L w V'
    ∃ σ : QIT.State (Word b × Mask.PairRows (total b) 1),
      σ.matrix = M * ρ.matrix * Mᴴ ∧ σ.vonNeumann = ρ.vonNeumann ∧
      (∀ y z, block σ.matrix y z = if y = z then
        bellBranch L w V' y * ρ.matrix * (bellBranch L w V' y)ᴴ else 0) ∧
      ∀ y, (block σ.matrix y y).trace = (Fintype.card (Word b) : ℂ)⁻¹ := by
  intro ρ M
  have iso : Mᴴ * M = 1 := bell_recorder_isometry L w V'
  let σ : QIT.State (Word b × Mask.PairRows (total b) 1) :=
    ⟨M * ρ.matrix * Mᴴ,ρ.pos.mul_mul_conjTranspose_same M,by
      rw [Matrix.trace_mul_cycle,iso,Matrix.one_mul,ρ.trace_eq_one]⟩
  refine ⟨σ,rfl,?_,?_,?_⟩
  · let r := ((Mask.common (widths b) H K).card : ℝ) /
      (Fintype.card (Rows (total b) 1) : ℝ)^2
    have flat : ρ.matrix * ρ.matrix = (r:ℂ) • ρ.matrix :=
      Mask.masked_bell_flat (widths b) (physical L w) U V' actU actV H K
    rw [Sampling.flat_spectrum ρ r flat]
    apply Sampling.flat_spectrum
    change M * ρ.matrix * Mᴴ * (M * ρ.matrix * Mᴴ) = (r : ℂ) • (M * ρ.matrix * Mᴴ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (M * ρ.matrix) Mᴴ M,
      iso,Matrix.mul_one,Matrix.mul_assoc M ρ.matrix ρ.matrix,flat,
      Matrix.mul_smul,Matrix.smul_mul]
  · intro y z
    change bellBranch L w V' y * ρ.matrix * (bellBranch L w V' z)ᴴ = _
    by_cases h : y = z
    · subst z
      exact (if_pos rfl).symm
    · rw [if_neg h]
      exact corrected_off_diagonal L w U V' actU actV H K diag y z h
  · exact bell_branch_trace L w U V' actU actV H K

end Noncomputability.Graph
end

/- Noncomputability.GateProducts -/
section
/-! # The actual local channels in a provisional branch -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {b n m k : ℕ} {C : Ports b} {p : ℝ}

/-- A fixed first channel works for all choices of the second masks.
Both local identities hold on the entire matrix algebra. -/
theorem gate_products (J : Gates C) (valid : C.Valid p) (t : Assignment b n) (S : Masks n)
    (β : (Fin n → Mask.SwitchFlag (widths b)) → Branch b n (Pair b))
    (build : ∀ u, let v := representative m k (activeFlags t S u)
      AtBlock J (chosen C valid v) (initialCoins v) (β u)) :
    let U := t.1 ∪ (t.2.1 ×ˢ univ)
    let L := fun i => noiseMap J.U (Mask.forget (widths b) (Mask.portSet U i))
    let R := fun (u : Fin n → Mask.SwitchFlag (widths b)) i =>
      noiseMap J.V (Mask.erase (widths b) (Mask.choice (widths b) C.R (u i)))
    let g := fun i => ⇑(readWord (draw t S i).1 (draw t S i).2)
    ∃ (Φ : Fin n → LocalMap b) (Ψ : (Fin n → Mask.SwitchFlag (widths b)) → Fin n → LocalMap b),
      (∀ i, if i ∈ univ.filter (fun j => (draw t S j).1 ≠ none) then
        (∀ M, L i M = M.trace • (QIT.State.maximallyMixed (Atom b)).matrix) ∧
          ∃ Λ : QIT.Channel (Atom b) (PortData b),
            ReportsLabel (payloadProjector C.control C.helper) (g i) Λ ∧
            ∀ M z w, ReferencePurity.block ((Φ i).map M) z w = (Λ.map M z w) • J.χ.matrix
      else (∀ w, g i w = 0) ∧
        ∀ M (z w : PortData b), ReferencePurity.block ((Φ i).map M) z w =
          if z = 0 ∧ w = 0 then L i M else 0) ∧
      (∀ u i, ∃ W : Matrix (PortData b × Atom b) (Atom b) ℂ, Wᴴ * W = 1 ∧
        ∀ M, W * R u i M * Wᴴ = (Ψ u i).map M) ∧
      ∀ u, Along (atoms b n) (pairRows (letters b n) (Equiv.refl _))
        (fun i => parallelRead (Φ i) (Ψ u i)) (β u) := by
  intro U L R g
  let a (u : Fin n → Mask.SwitchFlag (widths b)) :=
    chosen C valid (representative m k (activeFlags t S u))
  let c : Coins m k := fun _ => false
  let u₀ : Fin n → Mask.SwitchFlag (widths b) := fun _ => ((false,0),fun _ => LinearEquiv.refl _ _)
  choose Φ left using fun i => first_exists J.U J.Ψ J.χ
    (BellDraw.mask (a u₀).draw i) ((tapeOf (a u₀) c).1 i)
  choose Ψ right using fun u i => second_exists J.V J.Φ
    ((a u).second i) ((tapeOf (a u) c).2.1 i)
  refine ⟨Φ, Ψ, ?_, ?_, ?_⟩
  · intro i
    have masks : firstMask t i = Mask.portSet U i := by
      ext j
      simp [firstMask, Mask.mem_portSet, U, or_comm]
    have law := left i
    change firstOutput J.U J.Ψ J.χ (firstMask t i) _ (Φ i) at law
    have mode : ((tapeOf (a u₀) c).1 i).1 =
        if .inr () ∈ firstMask t i then .inr () else .inl (draw t S i).1 := rfl
    have hash : ((tapeOf (a u₀) c).1 i).2.1 = (draw t S i).2 := rfl
    rw [masks] at law mode
    simp only [mem_filter, mem_univ, true_and]
    cases h : (draw t S i).1 with
    | none =>
        simp only [ne_eq, not_true_eq_false, if_false]
        refine ⟨fun w => ?_, ?_⟩
        · simp [g, h, readWord]
        · by_cases keep : .inr () ∈ Mask.portSet U i <;>
            simp only [firstOutput, mode, keep, h, if_false, if_true] at law <;> exact law
    | some q =>
        have emp : Mask.portSet U i = ∅ := by
          change (if i ∈ S ∧ i ∈ assigned (t.2.2.1 i) t then some (t.2.2.1 i) else none) =
            some q at h
          split at h
          · rename_i active
            obtain ⟨-, h₁, h₂, -⟩ := mem_filter.mp active.2
            ext j
            simp [Mask.mem_portSet, U, h₁, h₂]
          · contradiction
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true]
        refine ⟨?_, J.Ψ (draw t S i).2 q, ?_, ?_⟩
        · intro M
          dsimp only [L]
          rw [emp]
          exact Mask.noise_empty (widths b) (physical C.control C.helper) J.U J.first M
        · dsimp only [g]
          rw [h]
          exact J.report _ _
        · simp only [firstOutput, mode, emp, notMem_empty, if_false, h, hash] at law
          exact law
  · intro u i
    have picked_eq : (a u).second i = Mask.choice (widths b) C.R (u i) := by
      change picked C (activeFlags t S u).1 (activeFlags t S u).2 i = _
      simp only [picked, activeFlags, switches, mem_filter, mem_univ, true_and, Mask.choice]
    dsimp only [R]
    rw [← picked_eq]
    refine Graph.port_recorder C.control C.helper J.V J.second J.Φ J.store ((a u).second i)
      (((tapeOf (a u) c).2.1 i).1 = .inl (some true)) ?_ (Ψ u i) (right u i)
    intro hs
    have mode : ((tapeOf (a u) c).2.1 i).1 =
        .inl (if i ∈ switches (a u).draw then some true else none) := rfl
    rw [mode] at hs
    have hi : i ∈ switches (a u).draw := by
      by_contra hn
      simp [hn] at hs
    obtain ⟨l, hl⟩ := (a u).switched i hi
    exact switch_sector_mask C.control C.helper l ((a u).second i) hl
  · intro u
    obtain ⟨K, loc, tensor⟩ := build u
    intro x y z w
    rw [tensor x y z w]
    refine prod_congr rfl fun i _ => ?_
    have same := at_port_unique J (a u) c c i (K i) (parallelRead (Φ i) (Ψ u i))
      (loc i) ⟨Φ i, Ψ u i, left i, right u i, rfl⟩
    rw [same]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.MaskAverageProduct -/
section
/-! # Factorization of a finite average of conjugations in port coordinates -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix

/-- The averaging index may be a single subgroup. Its equivalence with
a product of local indices suffices, even when the subgroups vary by port.
No positivity or normalization condition is imposed on the matrix. -/
theorem mask_product {n : ℕ} {A X G : Type} {I : Fin n → Type}
    [Fintype A] [Fintype X] [Fintype G] [∀ k, Fintype (I k)]
    (a : X ≃ (Fin n → A)) (p : (∀ k, I k) ≃ G)
    (U : G → Matrix X X ℂ) (V : ∀ k, I k → Matrix A A ℂ)
    (tensor : ∀ f x y, U (p f) x y = ∏ k, V k (f k) (a x k) (a y k))
    (M : Matrix X X ℂ) (F : Fin n → Matrix A A ℂ)
    (entries : ∀ x y, M x y = ∏ k, F k (a x k) (a y k)) (x y : X) :
    ((Fintype.card G : ℂ)⁻¹ • ∑ g, U g * M * (U g)ᴴ) x y =
      ∏ k, ((Fintype.card (I k) : ℂ)⁻¹ •
        ∑ i, V k i * F k * (V k i)ᴴ) (a x k) (a y k) := by
  have product (D E : Matrix X X ℂ) (L R : Fin n → Matrix A A ℂ)
      (hd : ∀ i j, D i j = ∏ k, L k (a i k) (a j k))
      (he : ∀ i j, E i j = ∏ k, R k (a i k) (a j k)) (i j : X) :
      (D * E) i j = ∏ k, (L k * R k) (a i k) (a j k) := by
    simp only [Matrix.mul_apply, hd, he, ← prod_mul_distrib]
    let term (k : Fin n) (b : A) := L k (a i k) b * R k b (a j k)
    exact (a.sum_comp fun z => ∏ k, term k (z k)).trans (Fintype.prod_sum term).symm
  let term (k : Fin n) (i : I k) := (V k i * F k * (V k i)ᴴ) (a x k) (a y k)
  have item (f : ∀ k, I k) : (U (p f) * M * (U (p f))ᴴ) x y = ∏ k, term k (f k) := by
    refine product _ _ (fun k => V k (f k) * F k) (fun k => (V k (f k))ᴴ)
      (product _ _ _ _ (tensor f) entries) ?_ x y
    intro i j
    simp only [Matrix.conjTranspose_apply, tensor, star_prod]
  have avg : (∑ g, (U g * M * (U g)ᴴ) x y) = ∏ k, ∑ i, term k i := by
    rw [← p.sum_comp, Fintype.prod_sum term]
    exact sum_congr rfl fun f _ => item f
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, prod_mul_distrib,
    avg, ← Fintype.card_congr p, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  rfl

end Noncomputability.Sampling
end

/- Noncomputability.PortNoiseProducts -/
section
/-! # A common array mask for the two one-port actions -/

namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- The same global action works for either family of one-port unitaries.
The matrix factors are arbitrary, in particular they can be matrix units. -/
theorem port_noise_products {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b n : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (a : Survival.Rows (b*n) 1 ≃ (Fin n → Survival.Rows b 1))
    (rows : ∀ x i, a x i = fun _ => (flatRows b n).symm x i)
    (A : Dual (portWidths d n) → unitary (Register (b*n) 1))
    (act : ActsBySigns (portWidths d n) (flatEquiv d e n) A)
    (U : Dual d → unitary (Register b 1)) (hU : ActsBySigns d e U)
    (M : Register (b*n) 1) (F : Fin n → Register b 1)
    (entries : ∀ i j, M i j = ∏ k, F k (a i k) (a j k)) :
    (∀ S : Finset (Fin n × Ω), ∀ x y,
      noiseMap A (forget (portWidths d n) S) M x y =
        ∏ k, noiseMap U (forget d (portSet S k)) (F k) (a x k) (a y k)) ∧
    (∀ g : Fin n → Flag d, ∀ x y,
      noiseMap A (erase (portWidths d n) (flagEquiv d n g)) M x y =
        ∏ k, noiseMap U (erase d (g k)) (F k) (a x k) (a y k)) := by
  obtain ⟨B,signs,_,left,right⟩ := port_implementation d n e U hU
  have factor (H : AddSubgroup (Dual (portWidths d n))) (K : Fin n → AddSubgroup (Dual d))
      (p : (∀ j, ↥(K j)) ≃ ↥H)
      (tensor : ∀ f, (B (p f)).val = portMatrix d n U (fun j => (f j).val))
      (x y : Survival.Rows (b*n) 1) :
      noiseMap A H M x y = ∏ k, noiseMap U (K k) (F k) (a x k) (a y k) := by
    rw [noise_independent (portWidths d n) (flatEquiv d e n) A act B signs H]
    refine Sampling.mask_product a p (fun g : H => (B g.val).val)
      (fun k (g : K k) => (U g.val).val) ?_ M F entries x y
    intro f i j
    rw [tensor]
    simp only [portMatrix, rows]
  constructor
  · intro S
    obtain ⟨p,hp⟩ := left S
    exact factor _ (fun k => forget d (portSet S k)) p hp
  · intro g
    obtain ⟨p,hp⟩ := right g
    exact factor _ (fun k => erase d (g k)) p hp

end Noncomputability.Mask
end

/- Noncomputability.MaskedExpansion -/
section
/-! # Matrix-unit expansion with masked side information -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker
set_option maxHeartbeats 1200000

/-- Restrict the first observable to a report fibre and apply both masks.
The masks need only act independently on products of local matrices.
The input matrix itself is unrestricted. -/
theorem masked_expansion {n : ℕ} {X Y A B W Z : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq Z]
    (a : X ≃ (Fin n → A)) (b : Y ≃ (Fin n → B))
    (N : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (H : Matrix Y Y ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (L : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (R : Fin n → Matrix B B ℂ →ₗ[ℂ] Matrix B B ℂ)
    (first : ∀ (M : Matrix X X ℂ) (F : Fin n → Matrix A A ℂ), (∀ i j, M i j = ∏ k, F k (a i k) (a j k)) →
      ∀ x y, N M x y = ∏ k, L k (F k) (a x k) (a y k))
    (second : ∀ (M : Matrix Y Y ℂ) (F : Fin n → Matrix B B ℂ), (∀ i j, M i j = ∏ k, F k (b i k) (b j k)) →
      ∀ x y, H M x y = ∏ k, R k (F k) (b x k) (b y k))
    (P : (Fin n → W) → Matrix X X ℂ) (D : Fin n → W → Matrix A A ℂ)
    (effect : ∀ w i j, P w i j = ∏ k, D k (w k) (a i k) (a j k))
    (g : Fin n → W → Z) (ρ : Matrix (X × Y) (X × Y) ℂ)
    (z t : Fin n → Z) (x y : X) (u v : Y) :
    let M := Matrix.of fun i j => H (Matrix.of fun r s => ρ (i,r) (j,s)) u v
    let E := ∑ w : Fin n → W, if (fun k => g k (w k)) = z then P w else 0
    (if z = t then N (M * E) x y else 0) =
      ∑ w : (X × Y) × (X × Y), ρ w.1 w.2 * ∏ k,
        ((if z k = t k then L k (Matrix.single (a w.1.1 k) (a w.2.1 k) 1 *
          ∑ r, if g k r = z k then D k r else 0) (a x k) (a y k) else 0) *
          R k (Matrix.single (b w.1.2 k) (b w.2.2 k) 1) (b u k) (b v k)) := by
  intro M E
  have expand : M = ∑ w : (X × Y) × (X × Y),
      (ρ w.1 w.2 * H (Matrix.single w.1.2 w.2.2 1) u v) •
        Matrix.single w.1.1 w.2.1 1 := by
    ext i j : 1
    let T : Matrix Y Y ℂ := Matrix.of fun r s => ρ (i,r) (j,s)
    change H T u v = _
    conv_lhs => rw [Matrix.matrix_eq_sum_single T]
    have entry (r s) : Matrix.single r s (T r s) = T r s • (Matrix.single r s (1:ℂ)) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [entry, map_sum, map_smul]
    simp only [T, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, ite_and,
      mul_ite, mul_one, mul_zero]
    simp
  let Q (k : Fin n) := ∑ r, if g k r = z k then D k r else 0
  have fibre (i j : X) : E i j = ∏ k, Q k (a i k) (a j k) := by
    simp only [E, Q, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.prod_ite_zero, effect]
    simp only [funext_iff]
    by_cases h : ∀ k, g k (w k) = z k <;> simp [h]
  have left (i j : X) : N (Matrix.single i j 1 * E) x y =
      ∏ k, L k (Matrix.single (a i k) (a j k) 1 * Q k) (a x k) (a y k) := by
    apply first
    intro r s
    by_cases h : r = i
    · subst r
      simp only [Matrix.single_mul_apply_same, one_mul, fibre]
    · obtain ⟨k,hk⟩ : ∃ k, a r k ≠ a i k :=
        not_forall.mp (fun hri => h (a.injective (funext hri)))
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
      exact (prod_eq_zero (mem_univ k) (Matrix.single_mul_apply_of_ne _ _ _ _ _ hk _)).symm
  have right (i j : Y) : H (Matrix.single i j 1) u v =
      ∏ k, R k (Matrix.single (b i k) (b j k) 1) (b u k) (b v k) := by
    apply second
    intro r s
    simp only [Matrix.single_apply, Fintype.prod_ite_zero, prod_const_one, forall_and,
      ← funext_iff, b.injective.eq_iff]
  by_cases h : z = t
  · subst t
    rw [if_pos rfl, expand, Finset.sum_mul, map_sum, Matrix.sum_apply]
    refine sum_congr rfl fun w _ => ?_
    simp only [Matrix.smul_mul, map_smul, Matrix.smul_apply, smul_eq_mul, left, right,
      if_true, prod_mul_distrib, Q]
    ac_rfl
  · obtain ⟨k,hk⟩ : ∃ k, z k ≠ t k := not_forall.mp (fun H => h (funext H))
    rw [if_neg h]
    symm
    refine sum_eq_zero fun w _ => ?_
    rw [prod_eq_zero (mem_univ k) (by rw [if_neg hk, zero_mul]), mul_zero]

end Noncomputability.Sampling
end


