-- Prove2me | Definitions.hex_b7.hex_0e.Def_NCEntropy13
-- name    : NCEntropy13
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:34:01.110257+00:00
-- url     : https://prove2.me/theorems/b70ea36d-70b9-5966-8f04-f173d800f66d
-- title:
--   Joint laws of control measurements with a reference
-- statement:
--   A local change of basis identifies the output of a retained Pauli factor with its marginal together with a maximally mixed register. Measuring the factor and its reference cannot increase mutual information. The resulting conditional laws include histories of probability zero and keep the joint law of the first and third controls independent of the basis chosen for the second.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.FrameFactors, Noncomputability.FactorProjection, Noncomputability.OverlapModel, Noncomputability.TruncateModel.

import Definitions.hex_e1.hex_36.Def_NCEntropy12
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/- Noncomputability.FrameFactors -/
section
/-!
# Tensor factors for the controls and each fixed graph

The frame and its row permutation depend only on the chosen sites. All
Paulis supported there act on the first tensor coordinate alone.
-/

namespace Noncomputability.Control
open Graph Finset Sharing RandomPair RealPauli
open scoped Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {b n : ℕ} (L : Fin 5 → Change (Graph.V b)) (w : Fin 56 → Change (Graph.V b))

private theorem frame_factor (a : Fin n → Fin 3 → Bool)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : PortData b n ≃ I × J) (S : Finset (Fin n × Site))
    (size : Fintype.card I = 2^Mask.width (Mask.portWidths (widths b) n) S)
    (acts : ∀ l : PortLabel b n, Mask.support (Mask.portWidths (widths b) n) l ⊆ S →
      ∃ (c : Fin n → Ctrl b) (h : Fin n → Help b),
      (∀ j, shear (signs L) kind w (pack b (fun k => l (j,k))) = ((c j,0),h j)) ∧
      ∃ (move : I → I) (phase : I → ZMod 2), ∀ t : PortData b n,
        Sends a c h t (s.symm (move (s t).1, (s t).2)) ∧
        exponent a c h t = phase (s t).1) :
    FactorSites (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n) S := by
  let M := portFrame b a
  refine ⟨I, J, inferInstance, inferInstance, inferInstance, inferInstance, size,
    (encodePorts b n).symm.trans s, M.submatrix s.symm id, reorder_isometry M (frame_columns _) s,
    ?_⟩
  intro l inside
  obtain ⟨c, h, lab, move, phase, rule⟩ := acts l inside
  obtain ⟨α, action⟩ := frame_action L w l c h lab a
  refine row_operator M (frame_rows _) s (portPauli L w l) move (fun i => α * sign (phase i)) ?_
  intro t u
  have hit := action t _ (rule t).1 u
  rw [(rule t).2] at hit
  exact hit

private theorem block_card (r n : ℕ) : Fintype.card (BlockWord r n) = 2^(r*n) := by
  simp only [BlockWord, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]

/-- Take all three control arrays as the first tensor coordinate. -/
theorem control_factor (n : ℕ) :
    FactorSites (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      (controlsSites n univ) := by
  let a : Fin n → Fin 3 → Bool := fun _ _ => true
  apply frame_factor L w a (Equiv.prodComm (PortRest b n) (Past (b+b) n))
  · rw [controlsSites_width, card_univ, Fintype.card_fin]
    have card := Fintype.card_congr (xyzSplit (b+b) n)
    rw [Fintype.card_prod, Fintype.card_prod, block_card, ← pow_add, ← pow_add,
      show (b+b)*n + ((b+b)*n + (b+b)*n) = (b+b)*n*3 by omega] at card
    exact card
  · intro l inside
    refine ⟨(fun j k => l (j,.inl (.inl k))), 0, controlsSites_shear L w _ l inside, ?_⟩
    exact all_move a _

private theorem selected_factor (a : Fin n → Fin 3 → Bool) (r : Route) :
    FactorSites (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      (helperSites (selected a r)) := by
  let i := selected a r
  apply frame_factor L w a (graphCut (pick (b+b) (BlockWord b n) i) (routeSplit L r) (corrMap w i))
  · rw [helperSites_width, block_card]
  · intro l inside
    let p (j) := (l (j,.inl (.inr (i j)))).1
    let q (j) := (l (j,.inl (.inr (i j)))).2
    let A (j) := graphWord L w (i j) (p j,q j)
    refine ⟨fun j => (A j).1.1, fun j => (A j).2, ?_, graph_move L w a r p q⟩
    intro j
    rw [helperSites_shear L w i l inside j]
    change A j = (((A j).1.1,0),(A j).2)
    unfold A
    simp only [graphWord_eq]

/-- Any fixed helper is selected at every port by reversing the basis
bit of the unused control in its defining triple. -/
theorem graph_factor (n : ℕ) (i : Fin 56) :
    FactorSites (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      (helperSites (fun _ : Fin n => i)) := by
  obtain ⟨⟨a,r⟩,rfl⟩ := helperIndex.symm.surjective i
  let basis : Fin n → Fin 3 → Bool := fun _ k => if k = unused r then !(a k) else a k
  have chosen : selected basis r = fun _ : Fin n => helperIndex.symm (a,r) := by
    funext j
    apply congrArg helperIndex.symm
    refine Prod.ext ?_ rfl
    funext k
    by_cases hk : k = unused r <;> simp [basis,hk]
  rw [← chosen]
  exact selected_factor L w basis r

end Noncomputability.Control
end

/- Noncomputability.FactorProjection -/
section
/-!
# A local twirl in tensor coordinates

It suffices to test the coordinate change on individual Pauli
labels. The resulting projection formula is linear, so it applies
to every off-diagonal reference block as well as every state.
-/
namespace Noncomputability.Control
open RealPauli Survival Mask
open scoped Matrix Kronecker

private theorem restore_identity {I J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (Y : Matrix I I ℂ) :
    QIT.partialTraceB (Y ⊗ₖ (1 : Matrix J J ℂ)) ⊗ₖ (QIT.State.maximallyMixed J).matrix =
      Y ⊗ₖ (1 : Matrix J J ℂ) := by
  have tr : QIT.partialTraceB (Y ⊗ₖ (1 : Matrix J J ℂ)) = (Fintype.card J : ℂ) • Y := by
    ext i k : 1
    simp [QIT.partialTraceB, Matrix.smul_apply]
  rw [tr, QIT.State.maximallyMixed_matrix, Complex.ofReal_inv, Complex.ofReal_natCast,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := J)), one_smul]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    (U : Dual d → unitary (Register b m)) (hU : ActsBySigns d e U)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (M : Matrix (I × J) (Rows b m) ℂ) (factor : PauliFactor d e S M)

include hU factor

set_option maxHeartbeats 700000 in
omit [Fintype I] [DecidableEq I] in
theorem factor_projection (X : Register b m) :
    M * projection d S U X * Mᴴ =
      QIT.partialTraceB (M * X * Mᴴ) ⊗ₖ (QIT.State.maximallyMixed J).matrix := by
  have hx : X ∈ Submodule.span ℂ (Set.range (fun x => W (e x))) := by
    rw [(pauli_basis d e).span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨x,rfl⟩ := h
    rw [project_label d e S U hU]
    have label := factor x
    by_cases hs : Mask.support d x ⊆ S
    · rw [if_pos hs] at label ⊢
      obtain ⟨Y,hY⟩ := label
      rw [hY, restore_identity]
    · rw [if_neg hs] at label ⊢
      rw [label, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  | zero =>
    have hz : QIT.partialTraceB (0 : Matrix (I × J) (I × J) ℂ) = 0 := by
      ext i k : 1
      simp [QIT.partialTraceB]
    simp [projection, hz]
  | add X Y _ _ hX hY =>
    rw [projection_add, Matrix.mul_add, Matrix.add_mul, hX, hY, Matrix.mul_add, Matrix.add_mul,
      QIT.partialTraceB_add, Matrix.add_kronecker]
  | smul c X _ hX =>
    rw [projection_smul, Matrix.mul_smul, Matrix.smul_mul, hX, Matrix.mul_smul,
      Matrix.smul_mul, QIT.partialTraceB_smul, Matrix.smul_kronecker]

end Noncomputability.Control
end

/- Noncomputability.OverlapModel -/
section
/-! # Coefficients and marginals in the overlap estimate of Section IV

The two distinguished registers have basis labels I and J. A pure vector
is given by its slices ψ (i,j) on the remaining register B.
-/
noncomputable section
namespace Noncomputability.Overlap

open scoped InnerProductSpace Matrix
variable {I J B U V : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype U] [Fintype V]

/-- The projector onto the support of the B marginal acts on these columns. -/
def columns (ψ : I × J → EuclideanSpace ℂ B) : Matrix B (I × J) ℂ :=
  Matrix.of fun b z => ψ z b

def leftMarginal (ψ : I × J → EuclideanSpace ℂ B) : Matrix I I ℂ :=
  Matrix.of fun i k => ∑ j, ⟪ψ (k,j), ψ (i,j)⟫_ℂ

def rightMarginal (ψ : I × J → EuclideanSpace ℂ B) : Matrix J J ℂ :=
  Matrix.of fun j k => ∑ i, ⟪ψ (i,k), ψ (i,j)⟫_ℂ

def restMarginal (ψ : I × J → EuclideanSpace ℂ B) : Matrix B B ℂ :=
  columns ψ * (columns ψ)ᴴ

/-- Product vector in the computational coordinates of a split B = U × V. -/
def productKet (u : EuclideanSpace ℂ U) (v : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (U × V) :=
  WithLp.toLp 2 fun z => u z.1 * v z.2

/-- The test vector across IU : JV in Schmidt coordinates. -/
def schmidtTest (p : I → ℝ) (q : J → ℝ)
    (u : I → EuclideanSpace ℂ U) (v : J → EuclideanSpace ℂ V)
    (z : I × J) : EuclideanSpace ℂ (U × V) :=
  (Real.sqrt (p z.1 * q z.2) : ℂ) • productKet (u z.1) (v z.2)

end Noncomputability.Overlap
end
end

/- Noncomputability.TruncateModel -/
section
/-! # Simultaneous coordinate projections of a tripartite pure vector -/
noncomputable section
namespace Noncomputability.Smoothing

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

/-- Squared norm of the vector represented by its slices. -/
def mass (ψ : I × J → EuclideanSpace ℂ B) : ℝ := ∑ z, ‖ψ z‖ ^ 2

variable [DecidableEq I] [DecidableEq J] [DecidableEq B]
  (ψ : I × J → EuclideanSpace ℂ B) (s : Finset I) (t : Finset J) (w : Finset B)

/-- Project each register onto the span of its selected basis vectors. -/
def truncate (z : I × J) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => if z.1 ∈ s ∧ z.2 ∈ t ∧ b ∈ w then ψ z b else 0

def success : ℝ := mass (truncate ψ s t w)

/-- The postselected vector. The normalization claims require positive success. -/
def normalized (z : I × J) : EuclideanSpace ℂ B :=
  (Real.sqrt (success ψ s t w) : ℂ)⁻¹ • truncate ψ s t w z

end Noncomputability.Smoothing
end
end

/- Noncomputability.ResponseState -/
section
/-!
# From a mask's matrix-unit response to the state identity

Extension by linearity works for every input matrix on the three
registers. For a normalized pure input, tracing out the middle register
gives the reference state required by the overlap estimate.
-/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity.Channels Smoothing ReferencePurity Finset
open scoped Matrix

variable {I J B K : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype K]

theorem slices_norm (ψ : I × J → EuclideanSpace ℂ B) (h : mass ψ = 1) :
    ∑ z : (I × J) × B, Complex.normSq (ψ z.1 z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [mass, PiLp.norm_sq_eq_of_L2, Complex.normSq_eq_norm_sq] using h

variable [DecidableEq I] [DecidableEq J] [DecidableEq B]

/-- Keep the reference I and the register B, discarding J. -/
def reducedInput (ψ : I × J → EuclideanSpace ℂ B) (h : mass ψ = 1) : QIT.State (I × B) :=
  let ρ := pureState (fun z : (I × J) × B => ψ z.1 z.2) (slices_norm ψ h)
  QIT.State.marginalAC ⟨ρ.matrix, ρ.positive, ρ.normalized⟩

theorem reducedInput_matrix (ψ : I × J → EuclideanSpace ℂ B) (h : mass ψ = 1)
    (i k : I) (u v : B) :
    (reducedInput ψ h).matrix (i,u) (k,v) = ∑ j, ψ (i,j) u * star (ψ (k,j) v) := rfl

/-- Partial trace on arbitrary matrices, with J the middle register. -/
def discardMiddle (X : Matrix ((I × J) × B) ((I × J) × B) ℂ) :
    Matrix (I × B) (I × B) ℂ :=
  fun a b => ∑ j, X ((a.1,j), a.2) ((b.1,j), b.2)

variable (N : KrausChannel ((I × J) × B) (I × B) K)

private theorem response_single (P : Matrix B B ℂ) (x y : (I × J) × B)
    (c : ℂ) (i k : I) :
    coeff (N.map (Matrix.single x y c)) P i k = c * response N P x y i k := by
  have entry (a : K) (u v : B) :
      (N.kraus a * Matrix.single x y c * (N.kraus a)ᴴ) (i,u) (k,v) =
        N.kraus a (i,u) x * c * star (N.kraus a (k,v) y) := by
    rw [Matrix.mul_apply, sum_eq_single_of_mem y (mem_univ _)]
    · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
    · intro z _ hz
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, zero_mul]
  have eq : block (N.map (Matrix.single x y c)) i k =
      ∑ a, Matrix.of (fun u v => N.kraus a (i,u) x * c * star (N.kraus a (k,v) y)) := by
    ext u v : 1
    simp only [block, KrausChannel.map, Matrix.sum_apply, Matrix.of_apply, entry]
  rw [coeff, eq, Matrix.sum_mul, Matrix.trace_sum, response, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ac_rfl

omit [Fintype I] in
private theorem target_single (P : Matrix B B ℂ) (x y : (I × J) × B)
    (c : ℂ) (i k : I) :
    coeff (discardMiddle (Matrix.single x y c)) P i k = c * target P x y i k := by
  obtain ⟨⟨i',j⟩,u⟩ := x
  obtain ⟨⟨k',l⟩,v⟩ := y
  have eq : block (discardMiddle (Matrix.single ((i',j),u) ((k',l),v) c)) i k =
      if i' = i ∧ k' = k ∧ j = l then Matrix.single u v c else 0 := by
    ext a b : 1
    rw [block, discardMiddle, sum_eq_single_of_mem j (mem_univ _)]
    · by_cases hi : i' = i <;> by_cases hk : k' = k <;> by_cases hj : j = l <;>
        simp [Matrix.single_apply, hi, hk, hj, Ne.symm]
    · intro z _ hz
      simp [Ne.symm hz]
  rw [coeff, eq, target]
  dsimp only
  split
  · rw [Matrix.trace_single_mul, smul_eq_mul]
  · simp

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
private theorem coeff_add (X Y : Matrix (I × B) (I × B) ℂ) (P : Matrix B B ℂ) :
    coeff (X+Y) P = coeff X P + coeff Y P := by
  ext i k : 1
  simp [coeff, block, Matrix.trace, Matrix.mul_apply, add_mul, sum_add_distrib]

/-- A pointwise response on matrix units determines every coefficient,
without assumptions on the rank, sign, or trace of the input. -/
theorem response_matrix (X : Matrix ((I × J) × B) ((I × J) × B) ℂ)
    (P : Matrix B B ℂ) (q : Bool)
    (hyp : ∀ x y i k, response N P x y i k = if q then target P x y i k else 0) :
    coeff (N.map X) P = if q then coeff (discardMiddle X) P else 0 := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    ext i k : 1
    cases q <;> simp [coeff, block, discardMiddle, Matrix.trace, Matrix.mul_apply]
  | h_add X Y hx hy =>
    have add : discardMiddle (X+Y) = discardMiddle X + discardMiddle Y := by
      ext i k : 1
      simp [discardMiddle, sum_add_distrib]
    rw [N.map_add, add, coeff_add, coeff_add, hx, hy]
    split <;> simp
  | h_std_basis x y c =>
    ext i k : 1
    rw [response_single, hyp]
    split
    · exact (target_single P x y c i k).symm
    · simp

/-- The prescribed response of a branch yields the mask identity on
an arbitrary tripartite pure vector. -/
theorem response_state (ψ : I × J → EuclideanSpace ℂ B) (h : mass ψ = 1)
    (hu : ∑ z : (I × J) × B, Complex.normSq (ψ z.1 z.2) = 1)
    (P : Matrix B B ℂ) (q : Bool)
    (hyp : ∀ x y i k, response N P x y i k = if q then target P x y i k else 0) :
    coeff (N.output (pureState (fun z => ψ z.1 z.2) hu)).matrix P =
      if q then coeff (reducedInput ψ h).matrix P else 0 :=
  response_matrix N (pureState (fun z : (I × J) × B => ψ z.1 z.2) hu).matrix P q hyp

end Noncomputability.Mask
end
end

/- Noncomputability.MaskedView -/
section
/-!
# Viewing a mask channel as a displacement twirl

We compare all Pauli coefficients, including off-diagonal blocks on the
retained reference register. The input may be mixed and arbitrarily
correlated across all three registers.
-/

namespace Noncomputability.Control
open Nonadditivity Channels Entropy FlagEntropy Sharing Survival RealPauli ReferencePurity
open scoped Matrix

set_option synthInstance.maxSize 8192

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1)
    (V : Mask.Dual d → unitary (Register b 1)) (hV : Mask.ActsBySigns d e V)
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (A : Mask.Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K)
    (hA : Mask.Implements d e A) (u : DensityMatrix ((I × J) × Word b)) (g : Mask.Flag d)

omit [Fintype Ω] [DecidableEq Ω] in
private theorem word_coeff (ρ : QIT.State (I × Rows b 1)) (z : Mask.Label d) :
    coeff (ρ.reindex (Equiv.prodCongr (Equiv.refl I) (rowWord b))).matrix (Mask.singleW d e z) =
      coeff ρ.matrix (W (e z)) := by
  let f := (rowWord b).symm
  ext i k : 1
  change ((block ρ.matrix i k).submatrix f f * (W (e z)).submatrix f f).trace =
    (block ρ.matrix i k * W (e z)).trace
  rw [Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp f (fun x => (block ρ.matrix i k * W (e z)) x x)

theorem beforeMask_discard :
    ((beforeMask u).reindex (Equiv.prodCongr (Equiv.refl I) (rowWord b))).matrix =
      Mask.discardMiddle u.matrix := rfl

include hV hA

/-- A Kraus implementation and the displacement average have the same
output for every flag and every input density matrix. -/
theorem masked_view :
    toState ((A g).output u) =
      (twirlState V (Mask.erase d g) (beforeMask u)).reindex
        (Equiv.prodCongr (Equiv.refl I) (rowWord b)) := by
  have act : MaskAction (fun z => W (e z)) (beforeMask u)
      (fun a => twirlState V (Mask.erase d a) (beforeMask u)) (Mask.keep d) :=
    twirl_action _ (beforeMask u) V (Mask.erase d) (Mask.keep d) (fun φ z => sign (φ z))
      (fun φ ψ z => sign_add (φ z) (ψ z)) hV (Mask.keep_iff d)
  have basis : Purity.TraceBasis (Mask.singleW d e) :=
    (Mask.pauli_basis d e).reindex (rowWord b).symm
  apply Mask.coeff_ext (Mask.singleW d e) basis
  intro z
  change coeff ((A g).map u.matrix) (Mask.singleW d e z) = _
  rw [Mask.response_matrix _ _ _ _ (hA g z), ← beforeMask_discard u,
    word_coeff d e, word_coeff d e]
  exact (act g z).symm

/-- If the input marginal was obtained by extracting a factor, the same
factor may be extracted after applying the mask on the other register. -/
theorem masked_factor (ρ : QIT.State (Mask.PairRows b 1))
    (L : Matrix (I × J) (Rows b 1) ℂ) (hL : Lᴴ * L = 1)
    (h : beforeMask u =
      (factorState (ρ.reindex (Equiv.prodComm _ _)) L hL).reindex (Equiv.prodComm _ _)) :
    toState ((A g).output u) =
      (factorState (Mask.afterSecond d V ρ g) L hL).reindex
        ((Equiv.prodComm (Rows b 1) I).trans (Equiv.prodCongr (Equiv.refl I) (rowWord b))) := by
  rw [masked_view d e V hV A hA u g, h, Mask.afterSecond, factor_swap]
  apply QIT.State.ext
  rfl

end Noncomputability.Control
end

/- Noncomputability.LocalViewModel -/
section
/-! # Extracting a local register and a uniform spectator -/

noncomputable section
namespace Noncomputability.Control
open scoped Matrix

variable {B A I D : Type}

/-- Put the retained register first and the spectator last. -/
def reorder (f : B ≃ D) (I J : Type) : B × (I × J) ≃ (I × D) × J where
  toFun z := ((z.2.1, f z.1), z.2.2)
  invFun y := (f.symm y.1.2, y.1.1, y.2)
  left_inv z := by simp
  right_inv y := by simp

variable [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- The coordinate change is local on A. The other factor is only relabelled. -/
def LocalView (ω : QIT.State (B × A)) (σ : QIT.State (I × D))
    (J : Type) [Fintype J] [DecidableEq J] (f : B ≃ D) : Prop :=
  ∃ (_ : Nonempty J) (_ : A ≃ I × J) (M : Matrix (I × J) A ℂ) (hM : Mᴴ * M = 1),
    (ReferencePurity.embedState ω M hM).reindex (reorder f I J) =
      σ.prod (QIT.State.maximallyMixed J)

end Noncomputability.Control
end
end

/- Noncomputability.LocalView -/
section
/-!
# A local change of coordinates preserves the opposite marginal

An isometry with equally many input and output coordinates becomes a
unitary after relabelling. The inverse yields the spectator representation.
Tracing out its entire image recovers the untouched register.
-/

namespace Noncomputability.Control
open ReferencePurity
open scoped Matrix Kronecker

variable {B A I D : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private theorem embed_marginal (ω : QIT.State (B × A)) (M : Matrix I A ℂ)
    (hM : Mᴴ * M = 1) : (embedState ω M hM).marginalA = ω.marginalA := by
  apply QIT.State.ext
  ext x y : 1
  change (block (embedState ω M hM).matrix x y).trace = (block ω.matrix x y).trace
  rw [embedState, block_local, Matrix.trace_mul_cycle, hM, Matrix.one_mul]

private theorem reorder_marginal {J : Type} [Fintype J] [DecidableEq J]
    (ρ : QIT.State (B × (I × J))) (f : B ≃ D) :
    (ρ.reindex (reorder f I J)).marginalA.marginalB = ρ.marginalA.reindex f := by
  apply QIT.State.ext
  ext x y : 1
  simp only [QIT.State.marginalB_matrix, QIT.State.marginalA_matrix, QIT.State.reindex_matrix,
    QIT.partialTraceA, QIT.partialTraceB, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rfl

theorem local_view (ω : QIT.State (B × A)) (σ : QIT.State (I × D))
    (J : Type) [Fintype J] [DecidableEq J] (f : B ≃ D) (h : LocalView ω σ J f) :
    WithSpectator ω σ J ∧ ω.marginalA.reindex f = σ.marginalB := by
  obtain ⟨hJ, e, M, hM, eq⟩ := h
  constructor
  · let R := reorder f I J
    let F := (Equiv.prodCongr (Equiv.refl B) e).trans R
    let K := (1 : Matrix B B ℂ) ⊗ₖ M
    let U := K.submatrix R.symm F.symm
    have hk : Kᴴ * K = 1 := by
      dsimp only [K]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hM, Matrix.one_kronecker_one]
    have hu : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hk,
        Matrix.submatrix_one_equiv]
    have out : (σ.prod (QIT.State.maximallyMixed J)).matrix =
        U * (ω.reindex F).matrix * Uᴴ := by
      rw [← eq]
      change (K * ω.matrix * Kᴴ).submatrix R.symm R.symm = _
      simp only [U, QIT.State.reindex_matrix, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv]
    refine ⟨hJ, F, Uᴴ, ?_, ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hu]
    · rw [out, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  · rw [← embed_marginal ω M hM, ← reorder_marginal, eq]
    apply congrArg QIT.State.marginalB
    exact QIT.State.ext (QIT.State.partialTraceB_prod _ _)

end Noncomputability.Control
end

/- Noncomputability.BlockView -/
section
/-! # From reference blocks to a local view with a mixed spectator -/

namespace Noncomputability.Control
open ReferencePurity
open scoped Matrix Kronecker

variable {B A I J D : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Nonempty J]

/-- The two swaps cancel, leaving only the relabelling of the second register. -/
theorem swap_reindex (ρ : QIT.State (I × B)) (f : B ≃ D) :
    (ρ.reindex (Equiv.prodComm I B)).reindex
        ((Equiv.prodComm B I).trans (Equiv.prodCongr (Equiv.refl I) f)) =
      ρ.reindex (Equiv.prodCongr (Equiv.refl I) f) := by
  apply QIT.State.ext
  ext x y : 1
  rfl

/-- A common spectator in every reference block factors out of the full
state. The hypothesis includes the off-diagonal blocks, so the reference
may be entangled with the retained factor. -/
theorem block_view (ω τ : QIT.State (B × A)) (e : A ≃ I × J)
    (M : Matrix (I × J) A ℂ) (hM : Mᴴ * M = 1) (f : B ≃ D)
    (blocks : ∀ u v, M * block ω.matrix u v * Mᴴ =
      QIT.partialTraceB (M * block τ.matrix u v * Mᴴ) ⊗ₖ (QIT.State.maximallyMixed J).matrix) :
    LocalView ω ((factorState τ M hM).reindex
      ((Equiv.prodComm B I).trans (Equiv.prodCongr (Equiv.refl I) f))) J f := by
  refine ⟨inferInstance, e, M, hM, ?_⟩
  apply QIT.State.ext
  ext ⟨⟨i,d⟩,j⟩ ⟨⟨i',d'⟩,j'⟩ : 1
  have h := blocks (f.symm d) (f.symm d')
  rw [← block_local, ← factor_block τ M hM] at h
  exact congrArg (fun X : Matrix (I × J) (I × J) ℂ => X (i,j) (i',j')) h

end Noncomputability.Control
end

/- Noncomputability.RealizedModel -/
section
/-!
# Matching a retained block union to a specified tensor factor

In the joint output at set S, the unused factor J is maximally mixed.
At the empty set both I and J are maximally mixed. The two descriptions
refer to the same input and the same mask branch. These are matrix
conditions. They impose no numerical bounds on entropies.
-/
namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy Sharing RealPauli ReferencePurity

set_option synthInstance.maxSize 8192

def Realized {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1) (U V : Mask.Dual d → unitary (Register b 1))
    (ρ : QIT.State (Mask.PairRows b 1)) {T I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (s : T ≃ I × J) : Prop :=
  ∃ (S : Finset Ω) (_ : Fintype.card I = 2^Mask.width d S)
    (K : Type) (_ : Fintype K)
    (A : Mask.Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K)
    (_ : Mask.Implements d e A)
    (hu : ∑ z : (I × J) × Word b, Complex.normSq (x z.2 (s.symm z.1)) = 1),
    let u := pureState (fun z : (I × J) × Word b => x z.2 (s.symm z.1)) hu
    ∀ g, let σ := toState ((A g).output u)
         let τ := Mask.afterSecond d V ρ g
         WithSpectator (twirlState U (Mask.forget d S) τ) σ J ∧
         WithSpectator (twirlState U (Mask.forget d ∅) τ) σ.marginalB (I × J)

end Noncomputability.Control
end

/- Noncomputability.ImplementMask -/
section
/-! # A Kraus realization of the ordinary mask branches

Retain the reference I, trace out J and apply the selected twirl to the
word register. The matrix-unit response records the action on every input,
including states with arbitrary correlations among the three registers.
-/
noncomputable section
namespace Noncomputability.Mask

open Nonadditivity.Channels Sharing Finset
open scoped Matrix

section Reference

variable {B K : Type} [Fintype B] [DecidableEq B] [Fintype K]
  (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (T : KrausChannel B B K)

private def leg (a : J × K) : Matrix (I × B) ((I × J) × B) ℂ :=
  fun u x => if x.1 = (u.1,a.1) then T.kraus a.2 u.2 x.2 else 0

omit [Fintype J] in
private theorem leg_product (a : J × K) (x y : (I × J) × B) :
    ((leg I J T a)ᴴ * leg I J T a) x y =
      if x.1.2 = a.1 then
        if x.1 = y.1 then ((T.kraus a.2)ᴴ * T.kraus a.2) x.2 y.2 else 0
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem x.1.1 (mem_univ _)]
  · by_cases hj : x.1.2 = a.1
    · by_cases hi : y.1 = x.1
      · simp [leg, ← hj, hi, Matrix.mul_apply]
      · simp [leg, ← hj, hi, Ne.symm hi]
    · simp [leg, Prod.ext_iff, hj]
  · intro i _ hi
    simp [leg, Prod.ext_iff, Ne.symm hi]

private def withReference : KrausChannel ((I × J) × B) (I × B) (J × K) where
  kraus := leg I J T
  complete := by
    ext x y : 1
    rw [Matrix.sum_apply, Fintype.sum_prod_type, sum_eq_single_of_mem x.1.2 (mem_univ _)]
    · by_cases h : x.1 = y.1
      · have iff : x = y ↔ x.2 = y.2 := Prod.ext_iff.trans (and_iff_right h)
        simp only [leg_product, h, if_true, ← Matrix.sum_apply, T.complete,
          Matrix.one_apply, iff]
      · have ne : x ≠ y := fun e => h (congrArg Prod.fst e)
        simp [leg_product, h, ne]
    · intro j _ hj
      simp [leg_product, Ne.symm hj]

private theorem withReference_response (P : Matrix B B ℂ) (x y : (I × J) × B) (i k : I) :
    response (withReference I J T) P x y i k = target (T.adjointMap P) x y i k := by
  rw [response, Fintype.sum_prod_type, sum_eq_single_of_mem x.1.2 (mem_univ _)]
  · by_cases hi : x.1.1 = i
    · by_cases hk : y.1.1 = k
      · by_cases hj : x.1.2 = y.1.2
        · simp only [withReference, leg, target, Prod.ext_iff, hi, hk, hj, and_self, if_true,
            KrausChannel.adjointMap, Matrix.sum_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, sum_mul]
          refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          ring
        · simp [withReference, leg, target, Prod.ext_iff, hj, Ne.symm hj]
      · simp [withReference, leg, target, Prod.ext_iff, hk]
    · simp [withReference, leg, target, Prod.ext_iff, hi]
  · intro j _ hj
    simp [withReference, leg, Prod.ext_iff, Ne.symm hj]

end Reference

/-- A single finite environment realizes every flag on these registers. -/
theorem implements_mask {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    ∃ (K : Type) (_ : Fintype K)
      (N : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K), Implements d e N := by
  obtain ⟨T, hT⟩ := word_twirl d e
  refine ⟨J × Dual d, inferInstance, fun g => withReference I J (T g), ?_⟩
  intro g z x y i k
  rw [withReference_response, hT]
  split
  · rfl
  · simp [target]

end Noncomputability.Mask
end
end

/- Noncomputability.FactorTest -/
section
/-!
# Recognizing a physical cut before the masks

Once the coordinate change is checked on Pauli labels, there are no
flag-dependent state hypotheses. The empty-set output follows from
preservation of the opposite marginal by every first-side twirl.
-/
namespace Noncomputability.Control
open Nonadditivity FlagEntropy Channels Sharing RealPauli Survival ReferencePurity
open scoped Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (S : Finset Ω) (U : Mask.Dual d → unitary (Register b m))
    {B : Type} [Fintype B] [DecidableEq B] (τ : QIT.State (B × Rows b m))
private theorem projected_block (i k : B) :
    block (twirlState U (Mask.forget d S) τ).matrix i k =
      Mask.projection d S U (block τ.matrix i k) := by
  rw [twirl_block]
  unfold Mask.projection
  let avg (F : Fintype (Mask.forget d S)) : Register b m :=
    letI := F
    (Fintype.card (Mask.forget d S) : ℂ)⁻¹ •
      ∑ g : Mask.forget d S, (U g.val).val * block τ.matrix i k * (U g.val).valᴴ
  apply congrArg avg
  exact Subsingleton.elim _ _
end

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem factor_view (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    (U : Mask.Dual d → unitary (Register b m)) (hU : Mask.ActsBySigns d e U)
    (p : Rows b m ≃ I × J) (M : Matrix (I × J) (Rows b m) ℂ) (hM : Mᴴ * M = 1)
    (factor : PauliFactor d e S M)
    {B D : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (τ : QIT.State (B × Rows b m)) (f : B ≃ D) :
    LocalView (twirlState U (Mask.forget d S) τ) ((factorState τ M hM).reindex
      ((Equiv.prodComm B I).trans (Equiv.prodCongr (Equiv.refl I) f))) J f := by
  haveI : Nonempty J := ⟨(p 0).2⟩
  apply block_view _ _ p M hM f
  intro i k
  rw [projected_block]
  exact factor_projection d e S U hU M factor (block τ.matrix i k)

set_option maxHeartbeats 900000 in
theorem test_realized (e : Mask.Label d ≃+ Survival.Label b 1)
    (U V : Mask.Dual d → unitary (Register b 1))
    (hU : Mask.ActsBySigns d e U) (hV : Mask.ActsBySigns d e V)
    (ρ : QIT.State (Mask.PairRows b 1)) {T : Type} (x : Word b → T → ℂ) (s : T ≃ I × J)
    (test : FactorTest d e ρ x s) : Realized d e U V ρ x s := by
  obtain ⟨S,size,p,M,hM,hu,factor,input⟩ := test
  obtain ⟨K,fK,A,act⟩ := Mask.implements_mask d e I J
  refine ⟨S,size,K,fK,A,act,hu,?_⟩
  intro u g
  let τ := Mask.afterSecond d V ρ g
  let σ := toState ((A g).output u)
  have view : LocalView (twirlState U (Mask.forget d S) τ) σ J (rowWord b) := by
    unfold σ
    rw [masked_factor d e V hV A act u g ρ M hM input]
    exact factor_view d e S U hU p M hM factor τ (rowWord b)
  obtain ⟨full,marg⟩ := local_view _ _ _ _ view
  refine ⟨full, ?_⟩
  rw [Mask.retain_marginal d e S U hU τ] at marg
  change WithSpectator (twirlState U (Mask.forget d ∅) τ) σ.marginalB (I × J)
  rw [Mask.empty_twirl d e U hU τ]
  exact spectator_reindex _ _ (rowWord b) p marg

end Noncomputability.Control
end

/- Noncomputability.FactorSpan -/
section
/-!
# Testing only the retained Pauli operators

Images of supported labels give linearly independent matrices on the retained
factor. At the prescribed dimension they span its whole matrix algebra.
Orthogonality then forces every discarded Pauli to have zero partial trace.
The coordinate map need only be an isometry.
-/

namespace Noncomputability.Control
open RealPauli Survival Finset
open scoped Matrix Kronecker

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype Ω] in
private theorem pieces_card : Fintype.card (Mask.Pieces d S) = (2^Mask.width d S)^2 := by
  have count (k : ℕ) : Fintype.card (Mask.Block k) = 4^k := by
    have word : Fintype.card (Sharing.Word k) = 2^k := by simp [Sharing.Word, ZMod.card]
    rw [Fintype.card_prod, word, ← mul_pow, show (2:ℕ)*2 = 4 by decide]
  have h : Fintype.card (Mask.Pieces d S) = ∏ i : ↥S, Fintype.card (Mask.Block (d i.val)) :=
    Fintype.card_pi
  rw [h, pow_two, ← mul_pow]
  simp only [count, prod_pow_eq_pow_sum, Mask.width, show (2:ℕ)*2 = 4 by decide]
  exact congrArg ((4:ℕ) ^ ·) (sum_attach S d)

private theorem included_support (x : Mask.Pieces d S) :
    Mask.support d (Mask.includeBlocks d S x) ⊆ S := by
  intro i hi
  by_contra out
  exact (mem_filter.mp hi).2 (by simp [Mask.includeBlocks, out])

omit [DecidableEq I] in
private theorem partial_pair (X : Matrix (I × J) (I × J) ℂ) (Y : Matrix I I ℂ) :
    ((QIT.partialTraceB X)ᴴ * Y).trace = (Xᴴ * (Y ⊗ₖ (1 : Matrix J J ℂ))).trace := by
  rw [QIT.partialTraceB_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.partialTraceB,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq I] [DecidableEq J] in
private theorem isometry_pair (M : Matrix (I × J) (Rows b m) ℂ) (hM : Mᴴ * M = 1)
    (x y : Survival.Label b m) :
    ((M * W x * Mᴴ)ᴴ * (M * W y * Mᴴ)).trace =
      if x = y then (Fintype.card (Rows b m) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_assoc M, Matrix.trace_mul_comm M]
  have eq : ((W x)ᴴ * Mᴴ) * (M * W y * Mᴴ) * M =
      (W x)ᴴ * (Mᴴ * M) * W y * (Mᴴ * M) := by simp only [Matrix.mul_assoc]
  rw [eq, hM, Matrix.mul_one, Matrix.mul_one, W_basis.gram]

private theorem zero_of_trace_pair (R : Matrix I I ℂ)
    (h : ∀ Y : Matrix I I ℂ, (Rᴴ * Y).trace = 0) : R = 0 := by
  have adj : Rᴴ = 0 := by
    ext i j : 1
    have t := h (Matrix.single j i 1)
    rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul] at t
    exact t
  simpa using congrArg Matrix.conjTranspose adj

/-- Testing only the retained labels suffices, even with an arbitrary
spectator dimension and a rectangular isometry. -/
theorem factor_span (M : Matrix (I × J) (Rows b m) ℂ) (hM : Mᴴ * M = 1)
    (cardI : Fintype.card I = 2^Mask.width d S)
    (inside : ∀ x, Mask.support d x ⊆ S → ∃ Y : Matrix I I ℂ,
      M * W (e x) * Mᴴ = Y ⊗ₖ (1 : Matrix J J ℂ)) : PauliFactor d e S M := by
  let R (x : Mask.Label d) := QIT.partialTraceB (M * W (e x) * Mᴴ)
  choose Y hY using fun y : Mask.Pieces d S =>
    inside (Mask.includeBlocks d S y) (included_support d S y)
  have pair (x : Mask.Label d) (y : Mask.Pieces d S) :
      ((R x)ᴴ * Y y).trace =
        if e x = Mask.localLabels d e S y then (Fintype.card (Rows b m) : ℂ) else 0 := by
    unfold R
    rw [partial_pair, ← hY, isometry_pair M hM]
    rfl
  have gram (x y : Mask.Pieces d S) :
      ((R (Mask.includeBlocks d S x))ᴴ * Y y).trace =
        if x = y then (Fintype.card (Rows b m) : ℂ) else 0 := by
    rw [pair]
    change (if Mask.localLabels d e S x = Mask.localLabels d e S y then _ else _) = _
    simp only [(Mask.local_inj d e S).eq_iff]
  have independent : LinearIndependent ℂ Y := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc x
    have test := congrArg (fun Z : Matrix I I ℂ =>
      ((R (Mask.includeBlocks d S x))ᴴ * Z).trace) hc
    have ne : (Fintype.card (Rows b m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      gram, mul_ite, ne] using test
  have full : Submodule.span ℂ (Set.range Y) = ⊤ := by
    apply independent.span_eq_top_of_card_eq_finrank'
    rw [pieces_card]
    simp [Module.finrank_matrix, cardI, pow_two]
  intro x
  dsimp only
  split
  · exact inside x ‹_›
  · rename_i out
    apply zero_of_trace_pair
    intro Z
    change ((R x)ᴴ * Z).trace = 0
    have mem : Z ∈ Submodule.span ℂ (Set.range Y) := by rw [full]; exact Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨y,rfl⟩ := hZ
      rw [pair, if_neg]
      intro eq
      have hx : x = Mask.includeBlocks d S y := e.injective eq
      exact out (hx.symm ▸ included_support d S y)
    | zero => simp
    | add U V _ _ hu hv => rw [Matrix.mul_add, Matrix.trace_add, hu, hv, zero_add]
    | smul r U _ hu => rw [Matrix.mul_smul, Matrix.trace_smul, hu, smul_zero]

end Noncomputability.Control
end

/- Noncomputability.InputFactor -/
section
/-! # Identifying the unmasked input marginal from a change of amplitudes -/

namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy ReferencePurity Sharing Survival Finset
open scoped Matrix

/-- The amplitude identity on a split register determines its entire
joint state with the untouched word, after tracing out J. -/
theorem input_factor {b : ℕ} {I J T : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (v : Mask.PairRows b 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1)
    (x : Word b → T → ℂ) (s : T ≃ I × J)
    (hu : ∑ z : (I × J) × Word b, Complex.normSq (x z.2 (s.symm z.1)) = 1)
    (M : Matrix (I × J) (Rows b 1) ℂ) (hM : Mᴴ * M = 1)
    (link : ∀ (y : I × J) (z : Word b),
      x z (s.symm y) = ∑ a, M y a * v (a, (rowWord b).symm z)) :
    let u := pureState (fun z : (I × J) × Word b => x z.2 (s.symm z.1)) hu
    let ρ := toState (pureState v hv)
    beforeMask u =
      (factorState (ρ.reindex (Equiv.prodComm _ _)) M hM).reindex (Equiv.prodComm _ _) := by
  intro u ρ
  let τ := ρ.reindex (Equiv.prodComm _ _)
  apply QIT.State.ext
  ext ⟨i,z⟩ ⟨k,w⟩ : 1
  change (∑ j, x (rowWord b z) (s.symm (i,j)) * star (x (rowWord b w) (s.symm (k,j)))) =
    block (factorState τ M hM).matrix z w i k
  rw [factor_block, QIT.partialTraceB]
  refine sum_congr rfl fun j _ => ?_
  have entry (a c : Rows b 1) : block τ.matrix z w a c = v (a,z) * star (v (c,w)) := rfl
  rw [link, link, star_sum, mul_sum]
  simp only [Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    entry, sum_mul, star_mul, mul_assoc]

end Noncomputability.Control
end

/- Noncomputability.Reduced -/
section
/-! # Entries and outcome law of the retained bipartite state -/

namespace Noncomputability.Control
open Finset

variable {D T I J : Type} [Fintype D] [Fintype T] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem reduced_matrix (x : D → T → ℂ) (unit : ∑ t, weight x t = 1) (s : T ≃ I × J)
    (z w : I × J) :
    (reduced x unit s).matrix z w = ∑ d, x d (s.symm z) * star (x d (s.symm w)) := by
  rfl

theorem reduced_law (x : D → T → ℂ) (unit : ∑ t, weight x t = 1) (s : T ≃ I × J) :
    (fun z => ((reduced x unit s).matrix z z).re) = law (weight x) s := by
  funext z
  rw [reduced_matrix, law, sum_eq_single (s.symm z)]
  · rw [if_pos (s.apply_symm_apply z)]
    simp [weight, Complex.mul_conj, Complex.re_sum]
  · exact fun t _ ht => if_neg (fun h => ht (s.eq_symm_apply.mpr h))
  · exact fun h => (h (mem_univ _)).elim

end Noncomputability.Control
end

/- Noncomputability.SharedInfo -/
section
/-!
# Information shared by two observations

Two observations which together recover the sample and individually recover
a common variable have mutual information at least the entropy of that variable.
We use the product of the conditional marginals as the comparison law.
-/

noncomputable section
namespace Noncomputability.Control
open Finset

variable {T A B D : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

private theorem observe (p : T → ℝ) (a : T → A) (h : A → ℝ) :
    ∑ x, law p a x * h x = ∑ t, p t * h (a t) := by
  simp only [law, sum_mul]
  rw [sum_comm]
  simp

omit [Fintype A] in
private theorem law_ge_zero (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (a : T → A) (x : A) :
    0 ≤ law p a x :=
  sum_nonneg fun t _ => by split <;> [exact hp t; exact le_rfl]

omit [Fintype A] in
private theorem atom_le_law (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (a : T → A) (t : T) :
    p t ≤ law p a (a t) := by
  unfold law
  have hn (u : T) (_ : u ∈ univ) : 0 ≤ (if a u = a t then p u else 0) := by
    split <;> [exact hp u; exact le_rfl]
  simpa only [if_true] using (single_le_sum hn (mem_univ t))

omit [Fintype D] in
/-- The comparison law is supported on compatible pairs of observations.
Its mass on the image of the sample space is at most one. -/
private theorem trial_mass (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (a : T → A) (b : T → B) (d : T → D) (f : A → D) (g : B → D)
    (ha : ∀ t, f (a t) = d t) (hb : ∀ t, g (b t) = d t)
    (inj : Function.Injective (fun t => (a t, b t))) :
    ∑ t, law p a (a t) * law p b (b t) / law p d (d t) ≤ 1 := by
  let q (z : A × B) := law p a z.1 *
    (if g z.2 = f z.1 then law p b z.2 else 0) / law p d (f z.1)
  have hq (z) : 0 ≤ q z := by
    refine div_nonneg (mul_nonneg (law_ge_zero p hp a _) ?_) (law_ge_zero p hp d _)
    split
    · exact law_ge_zero p hp b _
    · exact le_rfl
  have row (x : A) : ∑ y, q (x,y) ≤ law p a x := by
    have marginal : (∑ y, if g y = f x then law p b y else 0) = law p d (f x) := by
      simpa only [mul_ite, mul_one, mul_zero, hb, law] using
        observe p b (fun y => if g y = f x then 1 else 0)
    simp only [q]
    rw [← sum_div, ← mul_sum, marginal]
    by_cases hz : law p d (f x) = 0
    · simpa only [hz, div_zero] using law_ge_zero p hp a x
    · exact le_of_eq (mul_div_cancel_right₀ _ hz)
  calc
    _ = ∑ t, q (a t, b t) := by simp only [q, ha, hb, if_true]
    _ = ∑ z ∈ univ.image (fun t => (a t,b t)), q z := (sum_image inj.injOn).symm
    _ ≤ ∑ z, q z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hq z)
    _ ≤ ∑ x, law p a x := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun x _ => row x
    _ = 1 := by simpa only [mul_one, one] using observe p a (fun _ => 1)

/-- Gibbs' inequality at one sample, including samples with zero mass. -/
private theorem gibbs_term (p a b d : ℝ) (hp : 0 ≤ p)
    (ha : p ≤ a) (hb : p ≤ b) (hd : p ≤ d) :
    p * QIT.log2 a + p * QIT.log2 b ≤
      p * QIT.log2 d + p * QIT.log2 p + (a*b/d - p) / Real.log 2 := by
  by_cases hz : p = 0
  · subst p
    simpa using div_nonneg (div_nonneg (mul_nonneg ha hb) hd)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have pos := lt_of_le_of_ne hp (Ne.symm hz)
  have pa := pos.trans_le ha
  have pb := pos.trans_le hb
  have pd := pos.trans_le hd
  have pq := div_pos (mul_pos pa pb) pd
  have h := Real.log_le_sub_one_of_pos (div_pos pq pos)
  rw [Real.log_div pq.ne' hz, Real.log_div (mul_pos pa pb).ne' pd.ne',
    Real.log_mul pa.ne' pb.ne'] at h
  replace h := mul_le_mul_of_nonneg_left h hp
  rw [mul_sub p (a*b/d/p) 1, mul_div_cancel₀ _ hz, mul_one] at h
  simp only [QIT.log2, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) (Real.log_pos one_lt_two).le

private theorem xlog_mul_log (x : ℝ) : QIT.xlog2 x = x * QIT.log2 x := by
  by_cases h : x = 0 <;> simp [QIT.xlog2, h]

private theorem observed_bits (p : T → ℝ) (a : T → A) :
    bits (law p a) = -(∑ t, p t * QIT.log2 (law p a (a t))) := by
  simp only [bits, xlog_mul_log]
  rw [observe p a (fun x => QIT.log2 (law p a x))]

theorem shared_info (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (a : T → A) (b : T → B) (d : T → D) (f : A → D) (g : B → D)
    (ha : ∀ t, f (a t) = d t) (hb : ∀ t, g (b t) = d t)
    (inj : Function.Injective (fun t => (a t, b t))) :
    bits (law p d) + bits p ≤ bits (law p a) + bits (law p b) := by
  have h := sum_le_sum fun t (_ : t ∈ univ) => gibbs_term _ _ _ _ (hp t)
    (atom_le_law p hp a t) (atom_le_law p hp b t) (atom_le_law p hp d t)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div,
    sum_sub_distrib, one] at h
  have hq := trial_mass p hp one a b d f g ha hb inj
  have hc := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  rw [observed_bits, observed_bits, observed_bits]
  simp only [bits, xlog_mul_log]
  linarith only [h, hc]

theorem bits_subadditive (p : A × B → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    bits p ≤ bits (law p Prod.fst) + bits (law p Prod.snd) := by
  have h := shared_info p hp one Prod.fst Prod.snd (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h)
  have h0 : bits (law p (fun _ => ())) = 0 := by
    simp [bits, law, one, QIT.xlog2, QIT.log2]
  rwa [h0, zero_add] at h

end Noncomputability.Control
end
end

/- Noncomputability.Observation -/
section
/-!
# Entropy of deterministic observations

An observation determined by a second observation carries no more entropy.
The entropy of a pair is at most the sum of its marginal entropies.
-/

namespace Noncomputability.Control
open Finset

variable {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype B] in
theorem observe_twice (p : T → ℝ) (a : T → A) (g : A → B) :
    law (law p a) g = law p (fun t => g (a t)) := by
  funext y
  unfold law
  have split (x : A) : (if g x = y then ∑ t, if a t = x then p t else 0 else 0) =
      ∑ t, if a t = x then (if g x = y then p t else 0) else 0 := by
    by_cases h : g x = y <;> simp [h]
  simp_rw [split]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp

private theorem observed_probability (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (one : ∑ t, p t = 1) (a : T → A) :
    (∀ x, 0 ≤ law p a x) ∧ ∑ x, law p a x = 1 := by
  constructor
  · exact fun x => sum_nonneg fun t _ => by split <;> simp [hp]
  · unfold law
    rw [sum_comm]
    simpa using one

theorem determined_bits (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (d : T → A) (a : T → B) (h : ∀ t t', a t = a t' → d t = d t') :
    bits (law p d) ≤ bits (law p a) := by
  classical
  have inhabited : Nonempty T := by
    by_contra hempty
    letI : IsEmpty T := not_nonempty_iff.mp hempty
    simp at one
  obtain ⟨t₀⟩ := inhabited
  let g (x : B) := if h : ∃ t, a t = x then d h.choose else d t₀
  have agree (t : T) : g (a t) = d t := by
    have ht : ∃ u, a u = a t := ⟨t, rfl⟩
    rw [show g (a t) = _ from dif_pos ht]
    exact h _ _ ht.choose_spec
  have same : law (law p a) id = law p a := by
    rw [observe_twice]
    rfl
  have obs : law (law p a) g = law p d := by
    rw [observe_twice, funext agree]
  obtain ⟨nonneg, mass⟩ := observed_probability p hp one a
  have bound := shared_info (law p a) nonneg mass id id g g g
    (fun _ => rfl) (fun _ => rfl) (fun _ _ e => congrArg Prod.fst e)
  rw [same, obs] at bound
  exact le_of_add_le_add_right bound

theorem observed_pair (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (a : T → A) (b : T → B) :
    bits (law p (fun t => (a t,b t))) ≤ bits (law p a) + bits (law p b) := by
  obtain ⟨nonneg, mass⟩ := observed_probability p hp one (fun t => (a t, b t))
  have h := bits_subadditive _ nonneg mass
  rw [observe_twice, observe_twice] at h
  exact h

end Noncomputability.Control
end

/- Noncomputability.MeasuredDPI -/
section
/-!
# Mutual information after local measurement

When the joint output of the local channels is diagonal, its quantum mutual
information is exactly the classical mutual information of the readouts.
The local data processing inequality then bounds it by the input value.
-/

namespace Noncomputability.Control
open Matrix Finset

variable {T A B I J : Type} [Fintype T] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem diagonal_information (ω : QIT.State (A × B)) (q : A × B → ℝ)
    (diag : ω.matrix = Matrix.diagonal (fun z => (q z : ℂ))) :
    QIT.mutualInformation ω =
      bits (law q Prod.fst) + bits (law q Prod.snd) - bits q := by
  have first (i : A) : law q Prod.fst i = ∑ j, q (i,j) := by
    rw [law, Fintype.sum_prod_type, sum_eq_single i]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  have second (j : B) : law q Prod.snd j = ∑ i, q (i,j) := by
    simp [law, Fintype.sum_prod_type]
  have hA : ω.marginalA.matrix = Matrix.diagonal (fun i => (law q Prod.fst i : ℂ)) := by
    rw [QIT.State.marginalA_matrix, diag]
    ext i i' : 1
    by_cases h : i = i'
    · subst i'
      simp [QIT.partialTraceB, first]
    · simp [QIT.partialTraceB, h]
  have hB : ω.marginalB.matrix = Matrix.diagonal (fun j => (law q Prod.snd j : ℂ)) := by
    rw [QIT.State.marginalB_matrix, diag]
    ext j j' : 1
    by_cases h : j = j'
    · subst j'
      simp [QIT.partialTraceA, second]
    · simp [QIT.partialTraceA, h]
  rw [QIT.mutualInformation, QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ hA,
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ hB,
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ diag]
  rfl

/-- No assumption about unmeasured coordinates of the classical record is
needed. Only its joint readout law must agree with the measured state. -/
theorem measured_dpi (p : T → ℝ) (f : T → A) (g : T → B) (ρ : QIT.State (I × J))
    (Φ : QIT.Channel I A) (Ψ : QIT.Channel J B)
    (joint : ((Φ.prod Ψ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law p (fun t => (f t, g t)) z : ℂ))) :
    mutualBits p f g ≤ QIT.mutualInformation ρ := by
  refine le_trans ?_ (QIT.mutualInformation_dataProcessing_local_channels_ge ρ Φ Ψ)
  rw [diagonal_information _ _ joint, observe_twice, observe_twice]
  exact le_rfl

end Noncomputability.Control
end

/- Noncomputability.MeasuredLocal -/
section
/-!
# Deterministic readout in the computational basis

Each local channel reads a diagonal entry and prepares the classical label
assigned to that entry. Different basis vectors may give the same label.
-/

noncomputable section
namespace Noncomputability.Control
open Finset
open scoped ComplexOrder

variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def readout (f : I → A) : QIT.Channel I A :=
  QIT.Channel.prepare (fun i => QIT.Classical.basisState (f i))

private theorem readout_single (f : I → A) (i i' : I) :
    (readout f).map (Matrix.single i i' (1 : ℂ)) =
      if i = i' then Matrix.single (f i) (f i) (1 : ℂ) else 0 :=
  QIT.Channel.prepareMap_single (fun k => QIT.Classical.basisState (f k)) i i'

private theorem readout_pair (f : I → A) (g : J → B) (z w : I × J) :
    ((readout f).prod (readout g)).map (Matrix.single z w (1 : ℂ)) =
      if z = w then Matrix.single (f z.1, g z.2) (f z.1, g z.2) (1 : ℂ) else 0 := by
  obtain ⟨i,j⟩ := z
  obtain ⟨i',j'⟩ := w
  rw [QIT.single_prod_eq_kronecker_single, QIT.Channel.prod_map_kronecker,
    readout_single, readout_single]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [hi, hj, QIT.single_prod_eq_kronecker_single]

omit [Fintype A] in
/-- Coalescing labels adds the diagonal weights in each fiber. -/
private theorem label_diagonal (ρ : QIT.State I) (f : I → A) :
    (∑ i, ρ.matrix i i • Matrix.single (f i) (f i) (1 : ℂ)) =
      Matrix.diagonal (fun a => (law (fun i => (ρ.matrix i i).re) f a : ℂ)) := by
  have real_entry (i : I) : ((ρ.matrix i i).re : ℂ) = ρ.matrix i i :=
    Complex.ext rfl (Complex.nonneg_iff.mp (ρ.pos.diag_nonneg (i := i))).2
  ext x y : 1
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq, law, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    by_cases e : f i = x <;> simp [Matrix.smul_apply, Matrix.single, e, real_entry]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply sum_eq_zero
    intro i _
    have ne : ¬ (f i = x ∧ f i = y) := fun e => h (e.1.symm.trans e.2)
    simp [Matrix.smul_apply, Matrix.single, ne]

/-- Local classical functions of basis measurements cannot increase the
mutual information of an arbitrary bipartite input. -/
theorem measured_local (ρ : QIT.State (I × J)) (f : I → A) (g : J → B) :
    mutualBits (fun z => (ρ.matrix z z).re) (fun z => f z.1) (fun z => g z.2) ≤
      QIT.mutualInformation ρ := by
  apply measured_dpi _ _ _ ρ (readout f) (readout g)
  change ((readout f).prod (readout g)).map ρ.matrix = _
  rw [QIT.MatrixMap.map_eq_sum_single, ← label_diagonal ρ (fun z => (f z.1, g z.2))]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single z]
  · rw [readout_pair, if_pos rfl]
  · intro w _ hw
    rw [readout_pair, if_neg (Ne.symm hw), smul_zero]
  · simp

end Noncomputability.Control
end
end

/- Noncomputability.Readout -/
section
/-!
# Joint laws from tensor cuts

Both helper correlations use the same weights. The factorization changes,
but the diagonal in the new coordinates is a permutation of the original
diagonal. Tracing out D takes place before applying data processing.
-/
namespace Noncomputability.Control
open Finset

variable {D T I J A B : Type} [Fintype D] [Fintype T] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem mutual_law (p : T → ℝ) (c : T → I) (f : I → A) (g : I → B) :
    mutualBits (law p c) f g = mutualBits p (fun t => f (c t)) (fun t => g (c t)) := by
  unfold mutualBits
  rw [observe_twice, observe_twice, observe_twice]

theorem cut_observe (x : D → T → ℂ) (s : T ≃ I × J) (δ : ℝ)
    (h : CutBound x s δ) (f : I → A) (g : J → B) :
    mutualBits (weight x) (fun z => f (s z).1) (fun z => g (s z).2) ≤ δ := by
  obtain ⟨unit,bound⟩ := h
  have m := (measured_local (reduced x unit s) f g).trans bound
  rw [reduced_law, mutual_law] at m
  exact m

variable {E G K : Type} [Fintype E] [Fintype G] [Fintype K] [DecidableEq E]
    [DecidableEq G] [DecidableEq K] [DecidableEq T]

theorem control_cuts (x : D → E × T → ℂ) (c : T ≃ G × G × G) (δ : ℝ)
    (h₁ : CutBound x (firstCut E c) δ) (h₂ : CutBound x (pairCut E c) δ) :
    let p := law (weight x) Prod.snd
    mutualBits p (fun t => (c t).1) (fun t => (c t).2.1) ≤ δ ∧
    mutualBits p (fun t => ((c t).1, (c t).2.1)) (fun t => (c t).2.2) ≤ δ := by
  dsimp only
  rw [mutual_law, mutual_law]
  exact ⟨cut_observe x _ δ h₁ id Prod.fst, cut_observe x _ δ h₂ id Prod.fst⟩

omit [DecidableEq T] in
private theorem flip_bound (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (f g : T → G) : mutualBits p f g ≤ mutualBits p g f := by
  unfold mutualBits
  rw [add_comm]
  exact sub_le_sub_left (determined_bits p hp one _ _ fun _ _ e => congrArg Prod.swap e) _

theorem graph_law [AddCommGroup G] (x : D → E × T → ℂ) (h : E ≃ G × K)
    (c : T ≃ G × G × G) (R : G ≃ G) (δ : ℝ)
    (h₁ : CutBound x (Equiv.prodComm E T) δ) (h₂ : CutBound x (graphCut h c R) δ) :
    helperLaw (law (weight x) Prod.snd) (fun t => (c t).1) (fun t => (c t).2.1) δ := by
  let θ (z : E × T) := (h z.1).1
  let u (z : E × T) := (c z.2).1
  let v (z : E × T) := (c z.2).2.1
  let f (z : E × T) := (θ z, u z, v z)
  have pos (z) : 0 ≤ weight x z := sum_nonneg fun d _ => Complex.normSq_nonneg _
  have one := h₁.choose
  refine ⟨law (weight x) f, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact sum_nonneg fun z _ => by split <;> simp [pos]
  · unfold law
    rw [sum_comm]
    simpa using one
  · rw [observe_twice, observe_twice]
  · rw [mutual_law]
    exact (flip_bound _ pos one θ u).trans
      (cut_observe x _ δ h₁ (fun t => (c t).1) (fun e => (h e).1))
  · rw [mutual_law]
    exact cut_observe x _ δ h₂ id (fun z => (z.1, z.2.1))

omit [DecidableEq E] in
theorem rotated_law {r n : ℕ} (ψ : D × E → Past r n → ℂ) (a : Fin n → Bool) :
    law (weight (rotated ψ a)) Prod.snd = born ψ a := by
  funext t
  simp only [law, weight, born, rotated, Fintype.sum_prod_type]
  simp
  exact sum_comm

end Noncomputability.Control
end

/- Noncomputability.RecordLaw -/
section
/-!
# Marginals and entropy of a control record

The record samples W and then the pair (X,Y) according to its conditional
joint law. Only the X marginal of this conditional law is independent of
the chosen basis.
-/

namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r : ℕ} (v : Port r) (a : Bool)

private theorem joint_mass (w : Word r) : ∑ z, v.P w a z = 1 := by
  simp only [Fintype.sum_prod_type, (v.joint w).left, v.norm]

theorem record_pos : ∀ t, 0 ≤ recordLaw v.q v.P a t :=
  fun t => mul_nonneg (v.hq t.1) ((v.joint t.1).nonneg a t.2)

theorem record_mass : ∑ t, recordLaw v.q v.P a t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [recordLaw, ← mul_sum, joint_mass, mul_one, v.one]

private theorem xlog_product (x y : ℝ) :
    QIT.xlog2 (x*y) = x * QIT.xlog2 y + y * QIT.xlog2 x := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2]
  by_cases hy : y = 0
  · simp [hy, QIT.xlog2]
  simp only [QIT.xlog2, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
    QIT.log2, Real.log_mul hx hy]
  ring

/-- The chain rule includes rows whose conditioning value has mass zero. -/
theorem record_bits : bits (recordLaw v.q v.P a) =
    bits v.q + ∑ w, v.q w * bits (v.P w a) := by
  have row (w : Word r) : -(∑ z, QIT.xlog2 (v.q w * v.P w a z)) =
      -QIT.xlog2 (v.q w) + v.q w * bits (v.P w a) := by
    simp only [xlog_product, sum_add_distrib, ← mul_sum, ← sum_mul, joint_mass, one_mul, bits]
    ring
  rw [bits, Fintype.sum_prod_type, ← sum_neg_distrib]
  simp only [recordLaw, row, sum_add_distrib, sum_neg_distrib, bits]

private theorem row_x (w u : Word r) :
    (∑ x, ∑ y, if x = u then v.q w * v.P w a (x,y) else 0) = v.q w * v.p w u := by
  rw [sum_eq_single u]
  · simp [← mul_sum, (v.joint w).left]
  · intro x _ hx
    simp [hx]
  · simp

theorem record_x : law (recordLaw v.q v.P a) readX = xLaw v.q v.p := by
  funext x
  simp only [law, Fintype.sum_prod_type, readX, recordLaw, xLaw]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [← mul_sum, (v.joint w).left]
  · intro z _ hz
    simp [hz]

theorem record_z : law (recordLaw v.q v.P a) readZ = zLaw v.q v.p := by
  have eq (w x z : Word r) : w - x = z ↔ x = w - z :=
    ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩
  funext z
  simp only [law, Fintype.sum_prod_type, readZ, recordLaw, zLaw, eq, row_x]

theorem record_w : law (recordLaw v.q v.P a) readW = v.q := by
  funext w
  rw [law, Fintype.sum_prod_type, sum_eq_single w]
  · simp [readW, recordLaw, ← mul_sum, joint_mass]
  · intro u _ hu
    simp [readW, hu]
  · simp

theorem record_y : law (recordLaw v.q v.P a) readY =
    fun y => ∑ x, mix v.q v.P a (x,y) := by
  funext y
  simp only [law, Fintype.sum_prod_type, readY, recordLaw, mix]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp
  · intro z _ hz
    simp [hz]

theorem record_sum (L : Change (Word r)) : law (recordLaw v.q v.P a) (readSum L) =
    fun s => ∑ y, mix v.q v.P a (s - L y, y) := by
  funext s
  simp only [law, Fintype.sum_prod_type, readSum, recordLaw, mix, ← eq_sub_iff_add_eq]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  simp

end Noncomputability.Control
end

/- Noncomputability.ExtendProcess -/
section
/-! # Starting and extending a finite control process -/

namespace Noncomputability.Control
open Finset

/-- The empty history has probability one, regardless of the register width. -/
theorem empty_process {r : ℕ} (q : (Fin 0 → Bool) → Past r 0 → ℝ) (h : ∀ a t, q a t = 1) :
    ∃ π : Process r 0, π.prob 0 = q := by
  let π : Process r 0 :=
    { prob := fun _ _ _ => 1
      nonneg := fun _ _ _ _ => zero_le_one
      mass := by
        intro n hn a
        obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
        simp [Past]
      next := fun n hn => (Nat.not_lt_zero n hn).elim }
  exact ⟨π, funext fun a => funext fun t => (h a t).symm⟩

/-- Adjoin one more record, using a single conditional port at each past
for both choices of the current basis. The earlier laws remain unchanged. -/
theorem extend_process {r n : ℕ} (π : Process r n)
    (q : (Fin (n+1) → Bool) → Past r (n+1) → ℝ)
    (step : ∀ a : Fin n → Bool, ∃ v : Past r n → Port r,
      ∀ b t c, q (Fin.cons b a) (Fin.cons c t) =
        π.prob n a t * recordLaw (v t).q (v t).P b c) :
    ∃ π' : Process r (n+1), π'.prob (n+1) = q := by
  let p := Function.update π.prob (n+1) q
  have top : p (n+1) = q := Function.update_self _ _ _
  have old (k) (hk : k ≤ n) : p k = π.prob k :=
    Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hk)) _ _
  refine ⟨{ prob := p, nonneg := ?_, mass := ?_, next := ?_ }, top⟩
  · intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | ht
    · rw [top]
      intro s u
      obtain ⟨⟨b,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective s
      obtain ⟨⟨c,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Record r)).surjective u
      obtain ⟨v, hv⟩ := step a
      change 0 ≤ q (Fin.cons b a) (Fin.cons c t)
      rw [hv]
      exact mul_nonneg (π.nonneg n le_rfl a t) (record_pos (v t) b c)
    · have he := Nat.le_of_lt_succ ht
      rw [old k he]
      exact π.nonneg k he
  · intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | ht
    · rw [top]
      intro s
      obtain ⟨⟨b,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective s
      obtain ⟨v, hv⟩ := step a
      change ∑ u, q (Fin.cons b a) u = 1
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Record r)).sum_comp (q (Fin.cons b a)),
        Fintype.sum_prod_type, sum_comm]
      change (∑ t : Past r n, ∑ c : Record r, q (Fin.cons b a) (Fin.cons c t)) = 1
      simp only [hv, ← mul_sum, record_mass, mul_one]
      exact π.mass n le_rfl a
    · have he := Nat.le_of_lt_succ ht
      rw [old k he]
      exact π.mass k he
  · intro k hk
    have he := Nat.le_of_lt_succ hk
    rw [old k he]
    rcases Nat.eq_or_lt_of_le he with rfl | ht
    · rw [top]
      exact step
    · rw [old (k+1) ht]
      exact π.next k ht

end Noncomputability.Control
end

/- Noncomputability.WaveGram -/
section
/-! # Gram states for a single control measurement

The columns of the amplitude matrix are indexed by the unused register and
the first word. Changing the measurement basis acts by left multiplication,
so both settings are read from the same reduced state.
-/

namespace Noncomputability.Control
open Sharing Finset
open scoped Matrix ComplexOrder

section Gram
variable {D C : Type} [Fintype D] [Fintype C]

private theorem gram_trace (A : Matrix D C ℂ) :
    (A * Aᴴ).trace = ((∑ c, ∑ i, Complex.normSq (A i c) : ℝ) : ℂ) := by
  conv_rhs => rw [sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]

private theorem changed_gram (U : Matrix D D ℂ) (A : Matrix D C ℂ) :
    U * (A * Aᴴ) * Uᴴ = (U * A) * (U * A)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

omit [Fintype D] in
private theorem gram_diag (A : Matrix D C ℂ) (i : D) :
    ((A * Aᴴ) i i).re = ∑ c, Complex.normSq (A i c) := by
  simp [Matrix.mul_apply, Complex.mul_conj, Complex.re_sum]

end Gram

variable {r : ℕ} {E : Type} [Fintype E]

theorem gate_norm (b : Bool) (v : Word r → ℂ) :
    (∑ y, Complex.normSq (∑ i, basisGate r b y i * v i)) = ∑ i, Complex.normSq (v i) := by
  let U := basisGate r b
  let A : Matrix (Word r) Unit ℂ := Matrix.of fun i _ => v i
  have unit : Uᴴ * U = 1 := by
    cases b <;> simp [U, basisGate, walsh_unitary]
  have h : ((U * A) * (U * A)ᴴ).trace = (A * Aᴴ).trace := by
    rw [← changed_gram, Matrix.trace_mul_cycle, unit, Matrix.one_mul]
  rw [gram_trace, gram_trace] at h
  simpa only [Fintype.sum_unique, Matrix.mul_apply, U, A, Matrix.of_apply] using Complex.ofReal_injective h

/-- Both conditional outcome laws come from the same state, with arbitrary
correlations between the words and the unused finite register. -/
theorem wave_gram (ψ : E → Word r → Word r → ℂ)
    (norm : ∑ e, ∑ x, ∑ y, Complex.normSq (ψ e x y) = 1) :
    ∃ ρ : QIT.State (Word r), ∀ (b : Bool) y, outcome ρ b y =
      ∑ x, ∑ e, Complex.normSq (∑ i, basisGate r b y i * ψ e x i) := by
  let A : Matrix (Word r) (E × Word r) ℂ := fun i z => ψ z.1 z.2 i
  have tr : (A * Aᴴ).trace = 1 := by
    rw [gram_trace, Fintype.sum_prod_type]
    simp only [A, norm, Complex.ofReal_one]
  let ρ : QIT.State (Word r) := ⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A, tr⟩
  refine ⟨ρ, ?_⟩
  intro b y
  have obs : outcome ρ b y = ((basisGate r b * ρ.matrix * (basisGate r b)ᴴ) y y).re := by
    cases b <;> simp [outcome, basisGate]
  rw [obs]
  change ((basisGate r b * (A * Aᴴ) * (basisGate r b)ᴴ) y y).re = _
  rw [changed_gram, gram_diag, Fintype.sum_prod_type, sum_comm]
  rfl

end Noncomputability.Control
end

/- Noncomputability.NormalizeVector -/
section
/-! # Normalizing finite complex vectors, including zero-probability branches -/

namespace Noncomputability.Control
open Finset

theorem norm_scaled (m : ℝ) (hm : 0 ≤ m) (v : ℂ) :
    Complex.normSq ((Real.sqrt m : ℂ) * v) = m * Complex.normSq v := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hm]

/-- A branch with zero mass can be represented using any unit vector.
For such a branch we choose a single coordinate. -/
theorem normalize_vector {A : Type} [Fintype A] [Nonempty A] (ψ : A → ℂ) :
    ∃ v : A → ℂ, (∑ i, Complex.normSq (v i)) = 1 ∧
      ∀ i, ψ i = (Real.sqrt (∑ j, Complex.normSq (ψ j)) : ℂ) * v i := by
  classical
  let m := ∑ i, Complex.normSq (ψ i)
  have hm : 0 ≤ m := sum_nonneg fun i _ => Complex.normSq_nonneg _
  by_cases h : m = 0
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun i => if i = a then 1 else 0, ?_, ?_⟩
    · simp [apply_ite Complex.normSq]
    · intro i
      have hz : Complex.normSq (ψ i) ≤ m :=
        single_le_sum (fun j _ => Complex.normSq_nonneg (ψ j)) (mem_univ i)
      have hi : ψ i = 0 :=
        Complex.normSq_eq_zero.mp (le_antisymm (hz.trans_eq h) (Complex.normSq_nonneg _))
      change ψ i = (Real.sqrt m : ℂ) * _
      rw [h, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, hi]
  · have hs : (Real.sqrt m : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne hm (Ne.symm h))).ne'
    refine ⟨fun i => ψ i / (Real.sqrt m : ℂ), ?_, fun i => (mul_div_cancel₀ _ hs).symm⟩
    simp only [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hm, ← sum_div]
    exact div_self h

end Noncomputability.Control
end

/- Noncomputability.WavePort -/
section
/-! # Conditional measurement of one port, including histories of mass zero -/
namespace Noncomputability.Control
open Sharing Finset

variable {E : Type} [Fintype E] [Nonempty E] {r : ℕ}

private theorem split_mass (m : Word r → ℝ) (hm : ∀ w, 0 ≤ m w) :
    ∃ q : Word r → ℝ, (∀ w, 0 ≤ q w) ∧ (∑ w, q w = 1) ∧
      ∀ w, (∑ i, m i) * q w = m w := by
  have pos := sum_nonneg (s := univ) fun w _ => hm w
  by_cases h : ∑ w, m w = 0
  · refine ⟨fun w => if w = 0 then 1 else 0, by intro w; by_cases e : w = 0 <;> simp [e], by simp, ?_⟩
    intro w
    rw [h, zero_mul]
    exact le_antisymm (hm w) ((single_le_sum (fun i _ => hm i) (mem_univ w)).trans_eq h)
  · refine ⟨fun w => m w / ∑ i, m i, fun w => div_nonneg (hm w) pos, ?_, ?_⟩
    · rw [← sum_div, div_self h]
    · exact fun w => mul_div_cancel₀ _ h

private theorem conditional_pair (ψ : E → Word r → Word r → ℂ) :
    let m := ∑ e, ∑ x, ∑ i, Complex.normSq (ψ e x i)
    ∃ (p : Word r → ℝ) (ρ : QIT.State (Word r)) (P : Joint r),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ Compatible p ρ P ∧
      ∀ b x y, (∑ e, Complex.normSq (∑ i, basisGate r b y i * ψ e x i)) = m * P b (x,y) := by
  obtain ⟨v,hv,scale⟩ := normalize_vector (fun z : E × Word r × Word r => ψ z.1 z.2.1 z.2.2)
  simp only [Fintype.sum_prod_type] at hv scale
  let u (e : E) (x i : Word r) := v (e,x,i)
  let p (x) := ∑ e, ∑ i, Complex.normSq (u e x i)
  let P : Joint r := fun b z => ∑ e, Complex.normSq (∑ i, basisGate r b z.2 i * u e z.1 i)
  obtain ⟨ρ,meas⟩ := wave_gram u hv
  refine ⟨p,ρ,P,fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _,
    ?_, ⟨fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _,?_,?_⟩, ?_⟩
  · unfold p
    rw [sum_comm]
    exact hv
  · intro b x
    unfold P
    rw [sum_comm]
    exact sum_congr rfl fun e _ => gate_norm b (u e x)
  · exact fun b y => (meas b y).symm
  · intro b x y
    let m := ∑ e, ∑ u, ∑ i, Complex.normSq (ψ e u i)
    unfold P
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have eq : (∑ i, basisGate r b y i * ψ e x i) =
        (Real.sqrt m : ℂ) * ∑ i, basisGate r b y i * u e x i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show ψ e x i = (Real.sqrt m : ℂ) * u e x i from scale (e,x,i)]
      ac_rfl
    rw [eq, norm_scaled m]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem wave_port (φ : E → Record r → ℂ) :
    ∃ v : Port r, ∀ b c, branchRead φ b c = branchMass φ * recordLaw v.q v.P b c := by
  let m (w : Word r) := ∑ e, ∑ x, ∑ i, Complex.normSq (φ e (w,x,i))
  have pos (w) : 0 ≤ m w :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  obtain ⟨q,hq,one,weight⟩ := split_mass m pos
  have mass : branchMass φ = ∑ w, m w := by
    simp only [branchMass, Fintype.sum_prod_type, m]
    rw [sum_comm]
  have row (w : Word r) := conditional_pair (fun e x i => φ e (w,x,i))
  dsimp only at row
  choose p ρ P hp norm joint read using row
  refine ⟨⟨q,p,ρ,P,hq,one,hp,norm,joint⟩, ?_⟩
  rintro b ⟨w,x,y⟩
  change _ = branchMass φ * (q w * P w b (x,y))
  rw [mass, ← mul_assoc, weight w]
  exact read w b x y

end Noncomputability.Control
end

/- Noncomputability.WaveSplit -/
section
/-! # Splitting off the newest measurement

A slice stores the newest record in the reference register while the
earlier ports are measured. Reading that record after the earlier ports
gives the same Born probabilities as the full product measurement.
-/

namespace Noncomputability.Control
open Sharing Finset

variable {r n : ℕ}

private theorem split_array_sum {A R : Type} [Fintype A] [AddCommMonoid R]
    (f : (Fin (n+1) → A) → R) :
    (∑ u, f u) = ∑ c : A, ∑ t : Fin n → A, f (Fin.cons c t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Replacing the Y input at every position respects the head and tail split. -/
private theorem replace_cons (t : Past r n) (c : Record r) (i : Word r) (u : Fin n → Word r) :
    (fun j => (((Fin.cons c t : Past r (n+1)) j).1, ((Fin.cons c t : Past r (n+1)) j).2.1,
      (Fin.cons i u : Fin (n+1) → Word r) j)) =
      Fin.cons (c.1, c.2.1, i) (fun j => ((t j).1, (t j).2.1, u j)) := by
  funext j
  cases j using Fin.cases <;> simp

/-- The newest gate acts on the amplitudes conditional on the earlier outcomes. -/
theorem amplitude_cons (ψ : Past r (n+1) → ℂ) (a : Fin n → Bool) (b : Bool)
    (t : Past r n) (c : Record r) :
    amplitude (Fin.cons b a) ψ (Fin.cons c t) =
      ∑ i, basisGate r b c.2.2 i *
        amplitude a (fun u => ψ (Fin.cons (c.1, c.2.1, i) u)) t := by
  unfold amplitude
  rw [split_array_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_succ, replace_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

variable {E : Type} [Fintype E] (ψ : E → Past r (n+1) → ℂ)

theorem born_cons (a : Fin n → Bool) (b : Bool) (t : Past r n) (c : Record r) :
    born ψ (Fin.cons b a) (Fin.cons c t) =
      branchRead (fun e u => amplitude a (slice ψ (e,u)) t) b c := by
  simp only [born, amplitude_cons, branchRead]
  rfl

theorem slice_mass :
    (∑ z, ∑ t, Complex.normSq (slice ψ z t)) = ∑ e, ∑ t, Complex.normSq (ψ e t) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => (split_array_sum (fun t => Complex.normSq (ψ e t))).symm

theorem slice_born (a : Fin n → Bool) (t : Past r n) :
    born (slice ψ) a t = branchMass (fun e u => amplitude a (slice ψ (e,u)) t) := by
  rw [born, Fintype.sum_prod_type]
  rfl

end Noncomputability.Control
end

/- Noncomputability.WaveProcess -/
section
/-!
# Prefix laws of an arbitrary entangled control input

Put the last record into the reference, apply induction to the
preceding records, then measure the saved record. The conditional
state for the last setting is constructed before using that setting.
-/
namespace Noncomputability.Control
open Sharing Finset

variable {r n : ℕ} {E : Type} [Fintype E]

theorem empty_amplitude (ψ : Past r 0 → ℂ) (a : Fin 0 → Bool) (t : Past r 0) :
    amplitude a ψ t = ψ t := by
  rw [amplitude, Fintype.sum_unique, Fintype.prod_empty, one_mul]
  exact congrArg ψ (Subsingleton.elim _ _)

theorem wave_process (ψ : E → Past r n → ℂ)
    (unit : ∑ e, ∑ t, Complex.normSq (ψ e t) = 1) :
    ∃ π : Process r n, π.prob n = born ψ := by
  induction n generalizing E with
  | zero =>
    refine empty_process _ fun a t => ?_
    simp only [born, empty_amplitude]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) unit
    rw [Fintype.sum_unique]
    exact congrArg (fun u => Complex.normSq (ψ e u)) (Subsingleton.elim _ _)
  | succ n ih =>
    haveI : Nonempty E := by
      by_contra h
      letI : IsEmpty E := not_nonempty_iff.mp h
      simp at unit
    obtain ⟨π,last⟩ := ih (slice ψ) ((slice_mass ψ).trans unit)
    refine extend_process π _ fun a => ?_
    let φ (t : Past r n) (e : E) (u : Record r) := amplitude a (slice ψ (e,u)) t
    choose v hv using fun t => wave_port (φ t)
    refine ⟨v, fun b t c => ?_⟩
    rw [last, born_cons, slice_born]
    exact hv t b c

end Noncomputability.Control
end

/- Noncomputability.WaveStable -/
section
/-! # Independence of the X,Z marginal from the choice of Y bases -/
namespace Noncomputability.Control
open Sharing Finset

variable {r n : ℕ} {E : Type} [Fintype E]

private theorem branch_sum (φ : E → Record r → ℂ) (b : Bool) :
    ∑ c, branchRead φ b c = branchMass φ := by
  simp only [branchRead, branchMass, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => gate_norm b (fun i => φ e (w,x,i))

/-- Subnormalized inputs include projections onto events of probability zero. -/
theorem born_total (ψ : E → Past r n → ℂ) (a : Fin n → Bool) :
    ∑ t, born ψ a t = ∑ e, ∑ t, Complex.normSq (ψ e t) := by
  induction n generalizing E with
  | zero =>
    simp only [born, empty_amplitude, Fintype.sum_unique]
  | succ n ih =>
    obtain ⟨⟨b,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective a
    rw [← slice_mass ψ, ← ih (slice ψ) a, ← (Fin.consEquiv (fun _ : Fin (n+1) => Record r)).sum_comp]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    change (∑ c, born ψ (Fin.cons b a) (Fin.cons c t)) = born (slice ψ) a t
    simp only [born_cons, slice_born]
    exact branch_sum _ b

theorem born_stable (ψ : E → Past r n → ℂ) (a b : Fin n → Bool) :
    law (born ψ a) (fun t => (arrayRead readX t, arrayRead readZ t)) =
    law (born ψ b) (fun t => (arrayRead readX t, arrayRead readZ t)) := by
  let f (t : Past r n) := (arrayRead readX t, arrayRead readZ t)
  funext z
  let φ (e : E) (t : Past r n) := if f t = z then ψ e t else 0
  have eq (c : Fin n → Bool) (t : Past r n) :
      (if f t = z then born ψ c t else 0) = born φ c t := by
    have same (i : Fin n → Word r) : f (fun j => ((t j).1,(t j).2.1,i j)) = f t := rfl
    by_cases h : f t = z <;> simp [born, amplitude, φ, same, h]
  change (∑ t, if f t = z then born ψ a t else 0) = ∑ t, if f t = z then born ψ b t else 0
  simp only [eq, born_total]

end Noncomputability.Control
end


