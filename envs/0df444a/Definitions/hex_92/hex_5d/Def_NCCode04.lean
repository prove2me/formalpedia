-- Prove2me | Definitions.hex_92.hex_5d.Def_NCCode04
-- name    : NCCode04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:17:06.701344+00:00
-- url     : https://prove2.me/theorems/925d526c-2819-5b12-bd41-b7ea20e30bea
-- title:
--   Bell sectors and finite-block channel tests
-- statement:
--   The auxiliary registers keep track of the Bell sectors and their outcome maps. Separate arithmetic routines evaluate finite channel expressions and their complementary outputs from the coded data for a strict comparison.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BellDecisionsModel, Noncomputability.SwitchModel, Noncomputability.PayloadModel, Noncomputability.BellCorrectionModel.

import Definitions.hex_33.hex_ee.Def_NCCode03
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Computability.Reduce
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/- Noncomputability.BellDecisionsModel -/
section
/-! # Public deletion and nomination decisions for a Bell draw -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Switching Nomination Finset

variable {b n : ℕ} (ω : BellDraw b n)

def firstWidth : Widths n := fun i => initialFirst (.inr ()) (mask ω i) (report ω i)

def secondWidth : Widths n := initialSecond (switches ω)

/-- Only a raw activation can be deleted or nominated on the first side.
A payload in the provisional mask also has full width but is never raw. -/
def raw : Masks n := whole (report ω)

def firstMarks (M : Masks n) : Marks b n := fun i =>
  ((firstWidth ω i, ω.1.2.2.2 i), decide (i ∈ M ∩ raw ω))

def secondMarks (N : Masks n) (h : Fin n → Hash b) : Marks b n := fun i =>
  ((secondWidth ω i, h i), decide (i ∈ N ∩ switches ω))

/-- M and N propose marks. I and J list the survivors among marked ports. -/
def dropFirst (M I : Masks n) := (M ∩ raw ω) \ I

def dropSecond (N J : Masks n) := (N ∩ switches ω) \ J

/-- Each proposal is ignored unless its source was eligible and survives. -/
def offer (d : Option Bool) (eligible : Bool) (u : Option (Fin n)) : Port n :=
  if eligible && d == some true then
    match u with
    | some j => .inr j
    | none => .inl d
  else .inl d

def flags (M N I J : Masks n) (u v : Fin n → Option (Fin n)) : Flags n :=
  (fun i => offer (post (firstWidth ω) (dropFirst ω M I) i) (decide (i ∈ raw ω)) (u i),
   fun j => offer (post (secondWidth ω) (dropSecond ω N J) j) (decide (j ∈ switches ω)) (v j))

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.SwitchModel -/
section
/-! # Three readout masks for one port

A switch uses the same choice of t across the old blocks. The payload
retains its shift coordinate independently of t.
-/

noncomputable section
namespace Noncomputability.Graph
open Sharing Mask

/-- Binary concatenation as a linear map. -/
def switchJoin (b : ℕ) : Block b ≃ₗ[ZMod 2] V b :=
  { join b with
    map_smul' := by
      intro a x
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) a with rfl | rfl <;> simp }

/-- In the first control we always omit the first phase half.
For t = 0, 1, 2 we also omit, respectively, the second phase half,
the second shift half, or the first shift half. -/
def switchControl (b : ℕ) (t : Fin 3) : V b →ₗ[ZMod 2] Block (b+b) :=
  let J := (switchJoin b).toLinearMap
  let left := J.comp (LinearMap.inl _ _ _)
  let right := J.comp (LinearMap.inr _ _ _)
  if t = 0 then LinearMap.inl _ _ _
  else ((if t = 1 then left else right).prodMap right).comp (switchJoin b).symm.toLinearMap

/-- Pure shift, pure phase, and diagonal for the remaining old blocks. -/
def switchOrdinary (r : ℕ) (t : Fin 3) : Word r →ₗ[ZMod 2] Block r :=
  if t = 0 then LinearMap.inl _ _ _
  else if t = 1 then LinearMap.inr _ _ _
  else LinearMap.id.prod LinearMap.id

def switchMap (b : ℕ) (t : Fin 3) :
    (i : Site) → Word (widths b i) →ₗ[ZMod 2] Block (widths b i)
  | .inl j => if j = .inl 0 then switchControl b t else switchOrdinary (b+b) t
  | .inr _ => LinearMap.inl _ _ _

/-- The retained subspace in one block for switch choice t. -/
def switch (b : ℕ) (t : Fin 3) (i : Site) : Submodule (ZMod 2) (Block (widths b i)) :=
  LinearMap.range (switchMap b t i)

end Noncomputability.Graph
end
end

/- Noncomputability.PayloadModel -/
section
/-! # The payload observables in the physical Pauli basis -/
noncomputable section
namespace Noncomputability.Graph
open Sharing

/-- Label before the physical coordinate change. -/
def payload {b : ℕ} (a : Mask.Block b) : Mask.Label (widths b) :=
  (pack b).symm ((0,join b a),0)

/-- The first binary control is coupled only through its phase label. -/
def firstPhase {b : ℕ} (x : Mask.Label (widths b)) : V b :=
  (x (.inl (.inl 0))).2

/-- Retention by one of the three public switch choices. -/
def Retained {b : ℕ} (t : Fin 3) (x : Mask.Label (widths b)) : Prop :=
  ∀ i, x i ∈ switch b t i

end Noncomputability.Graph
end
end

/- Noncomputability.BellCorrectionModel -/
section
/-! # Fourier projection and correction of a single switched payload -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli

variable {b : ℕ}

/-- This displacement flips exactly the indicated payload eigenvalues.
It acts with trivial sign on every old label. -/
def flipCharacter (y : Word b) : Mask.Dual (widths b) where
  toFun x := dot y (x (.inr ())).1
  map_zero' := by change dot y 0 = 0; simp [dot]
  map_add' x z := dot_add y (x (.inr ())).1 (z (.inr ())).1

/-- Joint eigenspace for the signs v ↦ (-1)^(y·v), in physical coordinates. -/
def payloadProjector (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)) (y : Word b) :
    Register (total b) 1 :=
  (Fintype.card (Word b) : ℂ)⁻¹ •
    ∑ v : Word b, sign (dot y v) • W (physical L w (payload (v,0)))

end Noncomputability.Graph
end
end

/- Noncomputability.MaskedBellModel -/
section
/-! # The input pair and its two local masks -/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity ReferencePurity RealPauli Survival Finset
open scoped Classical

/-- The normalized vectorization of the identity, as a state. -/
def bellState (b m : ℕ) : QIT.State (PairRows b m) :=
  FlagEntropy.toState (BellColumns.input W W_basis.gram (0 : Survival.Label b m))

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}

/-- Pauli labels annihilated by every displacement on both sides. -/
def common (H K : AddSubgroup (Dual d)) : Finset (Label d) :=
  univ.filter (fun x => (∀ φ ∈ H, φ x = 0) ∧ ∀ φ ∈ K, φ x = 0)

/-- Act on the second register with K and on the first with H. As in the
paired profile, the output order is second register, first register. -/
def maskedBell (U V : Dual d → unitary (Register b m)) (H K : AddSubgroup (Dual d)) :
    QIT.State (PairRows b m) :=
  twirlState U H ((twirlState V K (bellState b m)).reindex (Equiv.prodComm _ _))

end Noncomputability.Mask
end
end

/- Noncomputability.BellSectorModel -/
section
/-! # Projection, correction and recording of the payload on a pair -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RealPauli RandomPair
open scoped Kronecker

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

/-- The surviving second-port Pauli operators preserve each payload sector. -/
def SectorMask (K : AddSubgroup (Mask.Dual (widths b))) : Prop :=
  ∀ x : Mask.Label (widths b), (∀ φ ∈ K, φ x = 0) → ∀ y : Word b,
    W (physical L w x) * payloadProjector L w y = payloadProjector L w y * W (physical L w x)

variable (U : Mask.Dual (widths b) → unitary (Register (total b) 1))

/-- Output registers are ordered second port, first port. -/
def bellBranch (y : Word b) :
    Matrix (Mask.PairRows (total b) 1) (Mask.PairRows (total b) 1) ℂ :=
  ((U (flipCharacter y)).val * payloadProjector L w y) ⊗ₖ (1 : Register (total b) 1)

/-- Store the measured symbol as a separate first register. -/
def bellRecorder :
    Matrix (Word b × Mask.PairRows (total b) 1) (Mask.PairRows (total b) 1) ℂ :=
  fun i j => bellBranch L w U i.1 i.2 j

end Noncomputability.Graph
end
end

/- Noncomputability.SectorOperatorModel -/
section
/-! # Correction of a measured sector -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair RealPauli Finset
open scoped Matrix Kronecker ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V : Mask.Dual (widths b) → unitary (Register (total b) 1))

/-- A switched port records the symbol y, then moves its sector to zero. -/
def sectorOperator (y : Word b) : Register (total b) 1 :=
  (V (flipCharacter y)).val * payloadProjector L w y

end Noncomputability.Graph
end
end

/- Noncomputability.OutcomeMapModel -/
section
/-! # A local instrument and a coarse classical report -/

noncomputable section
namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

variable {A B X Y Z : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Record the outcome and retain the corresponding quantum output. -/
def StoresOutcome (M : Y → QIT.CMatrix A) (Φ : QIT.Channel A (Y × A)) : Prop :=
  ∀ (T : QIT.CMatrix A) (y z : Y), block (Φ.map T) y z =
    if y = z then M y * T * (M y)ᴴ else 0

/-- Report a function of the outcome and discard the measured system. -/
def ReportsLabel (P : X → QIT.CMatrix B) (g : X → Z) (Ψ : QIT.Channel B Z) : Prop :=
  ∀ (T : QIT.CMatrix B) (z w : Z), Ψ.map T z w =
    if z = w then ∑ x, if g x = z then (P x * T * (P x)ᴴ).trace else 0 else 0

/-- Put both labels first, in report then instrument order. -/
def recordPair (A Y Z : Type) : ((Y × A) × Z) ≃ ((Z × Y) × A) where
  toFun x := ((x.2,x.1.1),x.1.2)
  invFun x := ((x.1.2,x.2),x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def jointOutcome (Φ : QIT.Channel A (Y × A)) (Ψ : QIT.Channel B Z) (ρ : QIT.State (A × B)) :=
  ((Φ.prod Ψ).applyState ρ).reindex (recordPair A Y Z)

def singleOutcome (Ψ : QIT.Channel B Z) (ρ : QIT.State (A × B)) :=
  (((QIT.Channel.idChannel A).prod Ψ).applyState ρ).reindex (Equiv.prodComm A Z)

end Noncomputability.Sampling
end
end

/- Noncomputability.PairResidualModel -/
section
/-! # Residual systems at one Bell pair -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))

/-- An isolated ordinary pair uses an extra independent symbol if its
first mask contains the payload. With an activated first port the ordinary
second register is instead counted as a spectator. -/
def pairExtra (b : ℕ) (S : Finset Site) (r : Option Bool) (s : Bool) : ℝ :=
  if s then 0 else if r.isSome then (total b : ℝ) else if .inr () ∈ S then -(b:ℝ) else 0

/-- Identify the residual state in each branch of the two local maps.
A fixed pure state fills unused tensor factors. The ordinary activated
partner is a spectator, so only the report marginal is specified. -/
def PairResidual (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1)) (h : Hash b)
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)
    (T : Word b → QIT.State (Mask.PairRows (total b) 1)) : Prop :=
  let X := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S) (Mask.erase (widths b) R)
  let Y := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) univ) (Mask.erase (widths b) R)
  let q := (Fintype.card (Word b) : ℝ)⁻¹
  match r, s with
  | none, false => ∀ y, T y = X
  | none, true =>
    let σ := ((Φ.prod (QIT.Channel.idChannel _)).applyState X).reindex
      (Equiv.prodAssoc (Word b) (Rows (total b) 1) (Rows (total b) 1))
    (∀ i j, block σ.matrix i j = if i = j then q • (T i).matrix else 0) ∧
    (.inr () ∈ S → ∀ i, ((1 : Register (total b) 1) ⊗ₖ payloadProjector L w i) *
      (T i).matrix = (T i).matrix)
  | some t, false =>
    let g := Pivot.readWord (some t) h
    (∀ y, T y = χ.prod χ) ∧
    (singleOutcome (Ψ t) Y).marginalA.matrix =
      Matrix.diagonal (fun i => (law (fun _ : Word b => q) g i : ℂ))
  | some t, true =>
    let g := Pivot.readWord (some t) h
    ∃ η : QIT.State (Rows (total b) 1), (∀ y, T y = η.prod χ) ∧
      (∀ i j, block (jointOutcome Φ (Ψ t) Y).matrix i j = if i = j then
        ∑ x, if (g x,x) = i then q • η.matrix else 0 else 0)

end Noncomputability.Graph
end
end

/- Noncomputability.WordOutputModel -/
section
/-! # The conditional output on matched words -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical ComplexOrder
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Mix a finite family of states with equal probabilities. -/
def uniformOutput {X B : Type} [Fintype X] [Nonempty X] [Fintype B] [DecidableEq B]
    (ρ : X → QIT.State B) : QIT.State B where
  matrix := ∑ x, (Fintype.card X : ℝ)⁻¹ • (ρ x).matrix
  pos := Matrix.posSemidef_sum _ fun x _ => (ρ x).pos.smul (by positivity)
  trace_eq_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul, QIT.State.trace_eq_one, Complex.real_smul,
      mul_one, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (by positivity)

/-- The spectator can depend on every word. The live set uses the actual
equality outcomes, even at a moved position where two words can coincide. -/
def wordOutput {m k b n : ℕ} {Y B C : Type} [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (g : Rows b n → Y) (live : Rows b n → Finset (Slot m k))
    (D : Rows b n → QIT.State B) (side : Rows b n → QIT.State C) :
    QIT.State (C × Strings m k b × Y × B) :=
  uniformOutput fun x => (side x).prod
    ((freshWords (live x) b).prod ((QIT.Classical.basisState (g x)).prod (D x)))

namespace BellDraw
variable {n b : ℕ} (σ : Equiv.Perm (Fin n)) (ω : BellDraw b n)

/-- Full copies introduced only for the isolated ordinary pairs. -/
def isolated : Masks n :=
  univ.filter fun i => σ i ∉ switches ω ∧ .inr () ∈ mask ω i

/-- Ordinary second outputs left untouched after the first measurement. -/
def spectators : Masks n :=
  univ.filter fun i => σ i ∉ switches ω ∧ (report ω i).isSome = true

abbrev Aux := Rows b (isolated σ ω).card

abbrev Side := Rows (Graph.total b) (spectators σ ω).card

end BellDraw

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- The second copy on the input is x composed with the inverse pairing. -/
def live (w : Flags r.n) (c : Coins m k) (x : Rows b r.n) : Finset (Slot m k) :=
  ((univ ×ˢ r.V) ×ˢ univ).filter fun j =>
    r.e j.1 ∈ checks r.S w ∧
      (j.2 = false ∨ c j.1 = true ∧ agrees r.e (x,x ∘ r.π.symm) j.1 = false)

end BellPlan

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ReferencePurity -/
section
/-!
# The ordinary mask in the presence of a reference

The input on the reference and the masked register is arbitrary. We
apply Parseval to each matrix block, group the operator coefficients by
support, then complete each group inside the corresponding factor.
-/

noncomputable section
namespace Noncomputability.ReferencePurity
open Finset Purity
open scoped Matrix ComplexOrder

variable {E B V F Ω : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [Fintype V] [DecidableEq V] [Fintype F] [Fintype Ω] [DecidableEq Ω]

section Parseval

omit [DecidableEq B] in
theorem hsSq_nonneg (X : Matrix B B ℂ) : 0 ≤ hsSq X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq B] in
theorem hsSq_trace (X : Matrix B B ℂ) : (hsSq X : ℂ) = (X * Xᴴ).trace := by
  simp only [hsSq, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]

theorem hsSq_density (ρ : QIT.State B) : hsSq ρ.matrix = (density ρ).purity := by
  apply Complex.ofReal_injective
  rw [hsSq_trace, ρ.pos.isHermitian.eq]
  exact (density ρ).trace_square_eq_purity

variable [Nonempty B] (P : V → Matrix B B ℂ) (hP : TraceBasis P)
include hP

/-- Expand the adjoint of an arbitrary matrix using the trace pairing. -/
private theorem expand_adjoint (X : Matrix B B ℂ) :
    (Fintype.card B : ℂ) • Xᴴ = ∑ v, star (X * P v).trace • P v := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    simp only [Matrix.conjTranspose_add, smul_add, Matrix.add_mul, Matrix.trace_add, star_add,
      add_smul, sum_add_distrib, hX, hY]
  | h_std_basis i j c =>
    have he := congrArg (fun Y : Matrix B B ℂ => star c • Y)
      (RealPauli.single_expansion P hP j i)
    rw [smul_comm, Finset.smul_sum] at he
    simpa only [Matrix.conjTranspose_single, Matrix.smul_single, smul_eq_mul, one_mul, mul_one,
      Matrix.trace_single_mul, star_mul, smul_smul, mul_comm] using he

/-- Scalar Parseval, including off-diagonal reference blocks. -/
theorem parseval_matrix (X : Matrix B B ℂ) :
    (∑ v, Complex.normSq (X * P v).trace) = (Fintype.card B : ℝ) * hsSq X := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, hsSq_trace, ← smul_eq_mul,
    ← Matrix.trace_smul, ← Matrix.mul_smul, expand_adjoint P hP]
  simp only [Complex.ofReal_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def, mul_comm, Complex.mul_conj]

omit [DecidableEq E] in
/-- Operator-valued Parseval on the full joint matrix. -/
theorem parseval (X : Matrix (E × B) (E × B) ℂ) :
    (∑ v, hsSq (coeff X (P v))) = (Fintype.card B : ℝ) * hsSq X := by
  calc
    _ = ∑ i : E, ∑ j : E, ∑ v, Complex.normSq (block X i j * P v).trace := by
      unfold hsSq coeff
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [parseval_matrix P hP, ← mul_sum]
      congr 1
      simp only [hsSq, Fintype.sum_prod_type, block]
      exact sum_congr rfl fun _ _ => sum_comm

theorem parseval_state (ρ : QIT.State (E × B)) :
    (∑ v, hsSq (coeff ρ.matrix (P v))) = (Fintype.card B : ℝ) * (density ρ).purity := by
  rw [parseval P hP, hsSq_density]

end Parseval

section Projection
variable (P : V → Matrix B B ℂ) (ρ : QIT.State (E × B))

omit [Fintype V] [DecidableEq V] in
/-- Complete the chosen labels to the full basis of the enclosing factor. -/
theorem projection_le (s : Finset V) (R : Enclosure P ρ s) :
    ∑ v ∈ s, hsSq (coeff ρ.matrix (P v)) ≤ (R.dim : ℝ) * R.purity := by
  letI := R.finite
  letI := R.decidable
  letI := R.nonempty
  letI := R.labels
  letI := R.eqLabel
  let f (w : R.W) := hsSq (coeff R.reduced.matrix (R.basis w))
  calc
    _ = ∑ v : ↥s, f (R.index v) := by
      rw [← Finset.sum_attach]
      exact sum_congr rfl fun v _ => congrArg hsSq (R.matching v)
    _ = ∑ w ∈ univ.map R.index, f w := (sum_map _ _ _).symm
    _ ≤ ∑ w, f w := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hsSq_nonneg _)
    _ = _ := parseval_state R.basis R.full R.reduced

end Projection

section Averaging

variable [Nonempty B]

/-- The weighted purity is exactly a sum of squared operator coefficients
weighted by the respective probabilities of survival. -/
theorem mean_identity (P : V → Matrix B B ℂ) (hP : TraceBasis P)
    (ρ : QIT.State (E × B)) (σ : F → QIT.State (E × B)) (p : F → ℝ)
    (keep : F → V → Bool) (act : MaskAction P ρ σ keep) :
    (Fintype.card B : ℝ) * ∑ f, p f * (density (σ f)).purity =
      ∑ v, survive p keep v * hsSq (coeff ρ.matrix (P v)) := by
  calc
    _ = ∑ f, p f * ∑ v, hsSq (coeff (σ f).matrix (P v)) := by
      rw [mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [parseval_state P hP, mul_left_comm]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [survive, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [act f v]
      split <;> simp [hsSq]

/-- At most 2^(60N) supports contribute. The per-support factor 2^w
is cancelled by the bound 2^(-w) on the survival probability. -/
theorem mean_purity (N D : ℕ) (M : ℝ) (P : V → Matrix B B ℂ) (hP : TraceBasis P)
    (ρ : QIT.State (E × B)) (σ : F → QIT.State (E × B)) (p : F → ℝ)
    (keep : F → V → Bool) (support : V → Finset Ω) (width : Finset Ω → ℕ)
    (hd : Fintype.card B = 2^D) (hc : Fintype.card Ω = 60*N)
    (act : MaskAction P ρ σ keep)
    (hs : ∀ v, survive p keep v ≤ 1 / 2^(width (support v)))
    (proj : ∀ U, ∑ v ∈ fibre support U, hsSq (coeff ρ.matrix (P v)) ≤
      (2 : ℝ)^(width U + 120*N) * M) :
    (2 : ℝ)^D * ∑ f, p f * (density (σ f)).purity ≤ (2 : ℝ)^(180*N) * M := by
  have he := mean_identity P hP ρ σ p keep act
  rw [hd, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [he, ← sum_fiberwise univ support]
  calc
    _ ≤ ∑ _ : Finset Ω, (2 : ℝ)^(120*N) * M := by
      refine sum_le_sum fun U _ => ?_
      calc
        _ ≤ (1 / (2 : ℝ)^width U) * ∑ v ∈ fibre support U, hsSq (coeff ρ.matrix (P v)) := by
          rw [mul_sum]
          refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hsSq_nonneg _)
          rw [← (mem_filter.mp hv).2]
          exact hs v
        _ ≤ (1 / (2 : ℝ)^width U) * (2^(width U + 120*N) * M) :=
          mul_le_mul_of_nonneg_left (proj U) (by positivity)
        _ = _ := by
          rw [pow_add, mul_assoc ((2 : ℝ)^width U), one_div, inv_mul_cancel_left₀ (by positivity)]
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_finset, hc, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add]
      rw [show 60*N + 120*N = 180*N by omega]

/-- Reference purity from explicit enclosing factors, including the cost
of up to 120N additional qubits for each factor. -/
theorem reference_bound (N D : ℕ) (M : ℝ) (P : V → Matrix B B ℂ) (hP : TraceBasis P)
    (ρ : QIT.State (E × B)) (σ : F → QIT.State (E × B)) (p : F → ℝ)
    (keep : F → V → Bool) (support : V → Finset Ω) (width : Finset Ω → ℕ)
    (hd : Fintype.card B = 2^D) (hc : Fintype.card Ω = 60*N)
    (act : MaskAction P ρ σ keep)
    (hs : ∀ v, survive p keep v ≤ 1 / 2^(width (support v)))
    (R : ∀ U, Enclosure P ρ (fibre support U))
    (dim : ∀ U, (R U).dim ≤ 2^(width U + 120*N))
    (bound : ∀ U, (R U).purity ≤ M) :
    (2 : ℝ)^D * ∑ f, p f * (density (σ f)).purity ≤ (2 : ℝ)^(180*N) * M := by
  refine mean_purity N D M P hP ρ σ p keep support width hd hc act hs ?_
  intro U
  letI := (R U).finite
  letI := (R U).decidable
  have hpos : 0 ≤ (R U).purity := (density (R U).reduced).purity_pos.le
  exact (projection_le P ρ _ (R U)).trans
    (mul_le_mul (by exact_mod_cast dim U) (bound U) hpos (by positivity))

end Averaging

section Consequences

omit [Fintype Ω] [DecidableEq Ω] in
/-- The exact product of one-block survival probabilities implies the
coarser inverse-dimension bound used in the reference estimate. -/
theorem survival_product (d : Ω → ℕ) (U : Finset Ω) :
    (∏ i ∈ U, 1 / ((2 : ℝ)^d i + 1)) ≤ 1 / (2 : ℝ)^(∑ i ∈ U, d i) := by
  calc
    _ ≤ ∏ i ∈ U, 1 / (2 : ℝ)^d i :=
      prod_le_prod (fun _ _ => by positivity) (fun _ _ =>
        one_div_le_one_div_of_le (by positivity) (by linarith))
    _ = _ := by rw [prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]

theorem purity_le_one (ρ : QIT.State B) : (density ρ).purity ≤ 1 := by
  let τ := density ρ
  change (∑ i, τ.weights i ^ 2) ≤ 1
  refine le_trans ?_ τ.weights_sum.le
  refine sum_le_sum fun i _ => ?_
  have ht : τ.weights i ≤ 1 :=
    (single_le_sum (fun j _ => τ.weights_nonneg j) (mem_univ i)).trans_eq τ.weights_sum
  rw [sq]
  exact mul_le_of_le_one_right (τ.weights_nonneg i) ht

/-- Jensen's inequality yields the entropy lower bound in bits.
No bound on the dimension of the reference occurs in the conclusion. -/
theorem mean_entropy [Nonempty B] (N D : ℕ) (P : V → Matrix B B ℂ) (hP : TraceBasis P)
    (ρ : QIT.State (E × B)) (σ : F → QIT.State (E × B)) (p : F → ℝ)
    (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (keep : F → V → Bool) (support : V → Finset Ω) (width : Finset Ω → ℕ)
    (hd : Fintype.card B = 2^D) (hc : Fintype.card Ω = 60*N)
    (act : MaskAction P ρ σ keep)
    (hs : ∀ v, survive p keep v ≤ 1 / 2^(width (support v)))
    (R : ∀ U, Enclosure P ρ (fibre support U))
    (dim : ∀ U, (R U).dim ≤ 2^(width U + 120*N)) :
    (D : ℝ) - 180 * N ≤ ∑ f, p f * (σ f).vonNeumann := by
  have bound (U) : (R U).purity ≤ 1 := by
    letI := (R U).finite
    letI := (R U).decidable
    exact purity_le_one (R U).reduced
  have hm := reference_bound N D 1 P hP ρ σ p keep support width hd hc act hs R dim bound
  rw [mul_one, mul_comm] at hm
  have he := entropy_of_mean_purity p hp hp1 σ
    (show 0 < (2 : ℝ)^(180*N) / 2^D by positivity)
    ((le_div_iff₀ (by positivity)).mpr hm)
  rw [QIT.log2, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    Nat.cast_mul, Nat.cast_ofNat, neg_sub] at he
  exact he

end Consequences

section Factor
open scoped Kronecker
variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq C]

private theorem trace_partial (X : Matrix (A × C) (A × C) ℂ) (W : Matrix A A ℂ) :
    (QIT.partialTraceB X * W).trace = (X * (W ⊗ₖ (1 : Matrix C C ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.partialTraceB,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype E] [DecidableEq E] [DecidableEq B] in
/-- Checking the inclusion of one Pauli in a factor suffices to identify
its entire matrix of reference coefficients. The same change of basis J
is used for all reference indices. -/
theorem coeff_reduction (X : Matrix (E × B) (E × B) ℂ)
    (Y : Matrix (E × A) (E × A) ℂ) (J : Matrix (A × C) B ℂ)
    (h : ∀ i j, block Y i j = QIT.partialTraceB (J * block X i j * Jᴴ))
    (W : Matrix A A ℂ) :
    coeff X (Jᴴ * (W ⊗ₖ (1 : Matrix C C ℂ)) * J) = coeff Y W := by
  ext i j : 1
  simp only [coeff, h, trace_partial, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm J]
  simp only [Matrix.mul_assoc]

end Factor

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.MaskSurvival -/
section
/-! # Survival under independent half-dimensional masks

Each nonzero vector in a binary block has the same orbit average. Counting
the vectors with zero second word gives the one-block probability, and the
product law yields the exact formula of Section IV for every support.
-/

noncomputable section
namespace Noncomputability.Mask

open Sharing ReferencePurity Finset

variable {b : ℕ}

/-- Extend the isomorphism of the lines generated by x and y. -/
theorem transitive {x y : Block b} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : Change b, g x = y := by
  let X := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ x hx
  let Y := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (X.symm.trans Y)
  refine ⟨g, ?_⟩
  have h := (hg (X 1)).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [X, Y] using h

/-- The image of a nonzero vector is uniform over all nonzero vectors. -/
theorem orbit_average (f : Block b → ℝ) {x : Block b} (hx : x ≠ 0) :
    (∑ g : Change b, f (g x)) / (Fintype.card (Change b) : ℝ) =
      ((∑ y, f y) - f 0) / ((Fintype.card (Block b) : ℝ) - 1) := by
  have hcard : 1 < Fintype.card (Block b) := Fintype.one_lt_card_iff.mpr ⟨x, 0, hx⟩
  have hpos : 0 < (Fintype.card (Block b) : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_eq_div_iff (by positivity) hpos.ne').mpr
  rw [mul_comm]
  calc
    _ = ∑ _ ∈ univ.erase (0 : Block b), ∑ g : Change b, f (g x) := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub hcard.le, Nat.cast_one]
    _ = ∑ y ∈ univ.erase (0 : Block b), ∑ g : Change b, f (g y) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨e, he⟩ := transitive hx (mem_erase.mp hy).1
      rw [← he]
      exact (Equiv.sum_comp (Equiv.mulRight e) (fun g : Change b => f (g x))).symm
    _ = ∑ _ : Change b, ((∑ y, f y) - f 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_erase_eq_sub (mem_univ _), map_zero]
      exact congrArg (· - f 0) (Equiv.sum_comp g.toEquiv f)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The zero label always survives. Among the other labels exactly
2^b − 1 of 2^(2b) − 1 have vanishing second component. -/
theorem one_block (x : Block b) :
    (∑ g : Change b, if (g x).2 = 0 then (1:ℝ) else 0) /
      (Fintype.card (Change b) : ℝ) =
      if x ≠ 0 then 1 / ((2:ℝ)^b + 1) else 1 := by
  by_cases hx : x = 0
  · simp [hx, Fintype.card_ne_zero]
  rw [if_pos hx, orbit_average (fun y : Block b => if y.2 = 0 then 1 else 0) hx]
  have hcard : 1 < Fintype.card (Block b) := Fintype.one_lt_card_iff.mpr ⟨x, 0, hx⟩
  have hpos : 0 < (Fintype.card (Block b) : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_eq_div_iff hpos.ne' (by positivity)).mpr
  rw [Fintype.sum_prod_type]
  simp [Block, Word, ZMod.card]
  ring

/-- The actual retained subspace of a single mask. -/
def retained (g : Change b) : Submodule (ZMod 2) (Block b) :=
  LinearMap.ker ((LinearMap.snd (ZMod 2) (Word b) (Word b)).comp g.toLinearMap)

@[simp] theorem mem_retained (g : Change b) (x : Block b) :
    x ∈ retained g ↔ (g x).2 = 0 := Iff.rfl

theorem finrank_retained (g : Change b) :
    Module.finrank (ZMod 2) (retained g) = b := by
  let f := g.symm.toLinearMap.comp (LinearMap.inl (ZMod 2) (Word b) (Word b))
  have hf : Function.Injective f := fun _ _ he =>
    congrArg Prod.fst (g.symm.injective he)
  have hr : retained g = LinearMap.range f := by
    ext x
    rw [mem_retained, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨(g x).1, g.injective ?_⟩
      change g (g.symm ((g x).1, 0)) = g x
      rw [g.apply_symm_apply]
      exact Prod.ext rfl h.symm
    · rintro ⟨y, rfl⟩
      change (g (g.symm (y, 0))).2 = 0
      rw [g.apply_symm_apply]
  rw [hr, LinearMap.finrank_range_of_inj hf]
  simp [Word, Module.finrank_fintype_fun_eq_card]

open scoped Classical in
/-- Right translation identifies the fibers above any two subspaces of
the required dimension. Thus the uniform flag gives a uniform subspace. -/
theorem uniform_retained (U V : Submodule (ZMod 2) (Block b))
    (hU : Module.finrank (ZMod 2) U = b) (hV : Module.finrank (ZMod 2) V = b) :
    #{g : Change b | retained g = U} = #{g : Change b | retained g = V} := by
  let e := LinearEquiv.ofFinrankEq U V (hU.trans hV.symm)
  obtain ⟨s, hs⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have image (x : Block b) : s x ∈ V ↔ x ∈ U := by
    constructor
    · intro h
      let z : V := ⟨s x, h⟩
      have he : (e.symm z).val = x := s.injective
        ((hs _).symm.trans (congrArg Subtype.val (e.apply_symm_apply z)))
      exact he ▸ (e.symm z).property
    · intro h
      exact (hs ⟨x,h⟩) ▸ (e ⟨x,h⟩).property
  refine card_equiv (Equiv.mulRight s.symm) fun g => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
  rw [SetLike.ext_iff, SetLike.ext_iff]
  conv_rhs => rw [s.surjective.forall]
  simp [image]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

theorem weight_nonneg (g : Flag d) : 0 ≤ weight d g := by
  unfold weight
  positivity

theorem weight_sum : ∑ g, weight d g = 1 := by
  simp only [weight, sum_const, card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (by positivity)

/-- Exact probability of surviving all masks, including empty supports
and blocks of width zero. -/
theorem survive_eq (x : Label d) :
    survive (weight d) (keep d) x =
      ∏ i ∈ support d x, 1 / ((2:ℝ)^d i + 1) := by
  let hit (i : Ω) (g : Change (d i)) : ℝ := if (g (x i)).2 = 0 then 1 else 0
  have factor (g : Flag d) :
      (if keep d g x then weight d g else 0) =
        (∏ i, hit i (g i)) / (Fintype.card (Flag d) : ℝ) := by
    simp only [keep, decide_eq_true_eq]
    by_cases h : ∀ i, (g i (x i)).2 = 0
    · simp [h, hit, weight]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by simp [hit, hi]), zero_div]
  unfold survive
  simp_rw [factor]
  have hc : Fintype.card (Flag d) = ∏ i, Fintype.card (Change (d i)) := Fintype.card_pi
  rw [← sum_div, ← Fintype.prod_sum hit, hc, Nat.cast_prod,
    ← prod_div_distrib, support, prod_filter]
  exact prod_congr rfl fun i _ => one_block (x i)

/-- The survival hypothesis of the reference purity bound. -/
theorem survive_le (x : Label d) :
    survive (weight d) (keep d) x ≤ 1 / (2:ℝ)^(width d (support d x)) := by
  rw [survive_eq]
  exact survival_product d _

end Noncomputability.Mask
end
end

/- Noncomputability.BellChoiceModel -/
section
/-! # Public flags and the entropy of the conditional word output -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A fine public outcome before adjoining the coins for the checks.
All three choices of a switched mask preserve the common payload. -/
structure BellChoice (b n : ℕ) where
  draw : BellDraw b n
  second : Fin n → Mask.Flag (Graph.widths b)
  switched : ∀ j ∈ BellDraw.switches draw,
    ∃ t, ∀ i, Mask.retained (second j i) = Graph.switch b t i
  hash : Fin n → Hash b
  markX : Masks n
  markY : Masks n
  keepX : Masks n
  keepY : Masks n
  offerX : Fin n → Option (Fin n)
  offerY : Fin n → Option (Fin n)

namespace BellChoice
variable {b n : ℕ} (a : BellChoice b n)

def flag : Flags n :=
  BellDraw.flags a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY

def table : Tables b n := (a.draw.1.2.2.2, a.hash)

def initial (σ : Equiv.Perm (Fin n)) :=
  copyReports σ (BellDraw.firstWidth a.draw) (BellDraw.secondWidth a.draw) a.table

def base (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, preliminaryPair (Graph.widths b) b (BellDraw.mask a.draw i) (BellDraw.report a.draw i)
    (decide (σ i ∈ BellDraw.switches a.draw))

end BellChoice

/-- The residual state stores one padded pair at every position. -/
abbrev Residual (b n : ℕ) := Rows b n → QIT.State (Fin n → Mask.PairRows (Graph.total b) 1)

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- Subtract the independent words used only for bookkeeping. -/
def wordCost (a : BellChoice b r.n) (c : Coins m k) (D : Residual b r.n)
    (side : Rows b r.n → QIT.State (BellDraw.Side r.π a.draw)) :=
  (wordOutput (r.record a.flag a.table) (r.live a.flag c) D side).vonNeumann -
    QIT.log2 (Fintype.card (BellDraw.Aux r.π a.draw))

/-- The entropy of a preliminary masked pair, summed before type deletion. -/
def preliminaryTotal (p : ℝ) (b n : ℕ) :=
  (2-4/5-rawRate p-rawRate p)*n*(Graph.total b : ℝ) + (1-p)*(rawRate p+rawRate p/2)*n*b

/-- The expression for the residual entropy uses only the two dimensions
and the mean entropy of the corrected states. -/
def balance (a : BellChoice b r.n) (D : Residual b r.n) : Prop :=
  QIT.log2 (Fintype.card (BellDraw.Side r.π a.draw)) -
    QIT.log2 (Fintype.card (BellDraw.Aux r.π a.draw)) +
      (∑ x, (Fintype.card (Rows b r.n) : ℝ)⁻¹ * (D x).vonNeumann) +
      copyBits (a.initial r.π) = a.base r.π

end BellPlan

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.RationalRates -/
section
/-! # Exact rational codes for the rate parameters -/

namespace Noncomputability.Named

variable {α : Type} [Primcodable α] {f g p : α → ℝ} {n k b d : α → ℕ}

theorem mul (hf : Named f) (hg : Named g) : Named (fun a => f a * g a) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_, Fraction.times_rec.to_comp.comp hu hv, fun a => ?_⟩
  change ((u a).times (v a)).val = f a * g a
  rw [← eu, ← ev, Fraction.val, Fraction.rat_times, Rat.cast_mul]
  rfl

theorem invNat (hn : Computable n) (pos : ∀ a, 1 ≤ n a) :
    Named (fun a => (n a : ℝ)⁻¹) := by
  refine ⟨_, Fraction.over_rec.to_comp.comp (Computable.const (1,0,0)) hn, fun a => ?_⟩
  rw [Fraction.val, Fraction.rat_over _ _ (pos a)]
  simp [Fraction.rat]

theorem divNat (hf : Named f) (hn : Computable n) (pos : ∀ a, 1 ≤ n a) :
    Named (fun a => f a / n a) := by
  simpa only [div_eq_mul_inv] using hf.mul (invNat hn pos)

theorem finSum {u : α × ℕ → ℝ} (hn : Computable n) (hu : Named u) :
    Named (fun a => ∑ i : Fin (n a), u (a,i.val)) := by
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨_, Fraction.sum_comp (f := fun a i => v (a,i)) hn hv.to₂, fun a => ?_⟩
  rw [Fraction.val, Fraction.rat_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => ev (a,i.val)

theorem replacementRate (hd : Computable d) :
    Named (fun a => Sampling.replacementRate (d a)) := by
  exact ⟨_, Sampling.replacementCode_rec.to_comp.comp hd,
    fun a => Sampling.replacementCode_val (d a)⟩

theorem rawRate (hp : Named p) :
    Named (fun a => Sampling.Pivot.rawRate (p a)) := by
  have c := invNat (α := α) (Computable.const (2^60)) (fun _ => by decide)
  have rate := (hp.mul c).divNat (Computable.const 5) (fun _ => by decide)
  norm_num [Sampling.Pivot.rawRate] at rate ⊢
  exact rate

private theorem one : Named (fun _ : α => (1 : ℝ)) := by
  simpa using (const (α := α) 1)

private theorem fourFifths : Named (fun _ : α => (4 : ℝ)/5) := by
  simpa using (const (α := α) 4).divNat (Computable.const 5) (fun _ => by decide)

private theorem half (hf : Named f) : Named (fun a => f a / 2) := by
  simpa using hf.divNat (Computable.const 2) (fun _ => by decide)

private theorem joint (hf : Named f) (hg : Named g) :
    Named (fun a => Repair.jointWidth (f a) (g a)) :=
  (hf.add hg).sub (hf.mul hg)

theorem deletionMean (hk : Computable k) (pos : ∀ a, 0 < k a) (hp : Named p) :
    Named (fun a => Sampling.Pivot.deletionMean (k a) (p a)) := by
  let δ := fun z : α × ℕ => p z.1 ^ 3 * (z.2 + 1 : ℝ) / k z.1
  have cube : Named (fun a => p a ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using (hp.mul hp).mul hp
  have rate : Named δ :=
    ((cube.comp Computable.fst).mul ((nat Computable.snd).add one)).divNat
      (hk.comp Computable.fst) (fun z => pos z.1)
  have raw := rawRate hp
  have start := (fourFifths.add raw).add raw.half
  have left := (start.comp Computable.fst).sub ((raw.comp Computable.fst).mul rate)
  have right := (hp.comp Computable.fst).mul (one.sub rate)
  exact finSum hk (((joint start hp).comp Computable.fst).sub (joint left right))

theorem preliminaryTotal (hk : Computable k) (hb : Computable b) (hp : Named p) :
    Named (fun a => Sampling.Pivot.BellPlan.preliminaryTotal (p a) (b a) (k a)) := by
  have twice := Primrec.nat_add.to_comp.comp hb hb
  have total : Computable (fun a => Graph.total (b a)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) twice)
        (Primrec.nat_mul.to_comp.comp (Computable.const 56) twice)) hb
  have two : Named (fun _ : α => (2 : ℝ)) := by simpa using (const (α := α) 2)
  have raw := rawRate hp
  have first := ((((two.sub fourFifths).sub raw).sub raw).mul (nat hk)).mul (nat total)
  have second := (((one.sub hp).mul (raw.add raw.half)).mul (nat hk)).mul (nat hb)
  exact first.add second

end Noncomputability.Named
end


/- Positivity.Blocks -/
section
/-!
# Strict capacity witnesses on finite blocks

Section I of positivity.tex. Block index n represents n + 1 uses. The rate is
in bits per use, whereas the two objective functions use natural logarithms.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo

private theorem lt_sup_range {α : Type} (f : α → ℝ) (a : α) (r : ℝ)
    (hb : ∀ i, f i ≤ sSup (Set.range f)) :
    r < sSup (Set.range f) ↔ ∃ i, r < f i := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    refine csSup_le ⟨_, a, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact hn i
  · rintro ⟨i, hi⟩
    exact hi.trans_le (hb i)

variable (T : Channel) (n : ℕ) (r : ℝ)

/-- The quantum test uses a density matrix on the entire tensor power. -/
theorem lt_q_iff :
    r < T.q n ↔ ∃ ρ, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      coherent (positiveTensorPower T.kraus n) ρ := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  rw [q, lt_div_iff₀ (by positivity), lt_div_iff₀ Scalar.log_two_pos]
  exact lt_sup_range _ (maximallyMixed _) _ (coherent_le_quantumInfo _)

/-- The private test allows any finite ensemble, including mixed signals. -/
theorem lt_p_iff :
    r < T.p n ↔ ∃ e, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      privateDifference (positiveTensorPower T.kraus n) e := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  rw [p, lt_div_iff₀ (by positivity), lt_div_iff₀ Scalar.log_two_pos]
  exact lt_sup_range _ (spectralSignals (maximallyMixed _)) _
    (fun e => le_csSup (private_bdd _) ⟨e, rfl⟩)

theorem lt_Q_iff :
    r < T.Q ↔ ∃ n ρ, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      coherent (positiveTensorPower T.kraus n) ρ :=
  (lt_sup_range T.q 0 r T.q_le_Q).trans (exists_congr fun i => lt_q_iff T i r)

theorem lt_P_iff :
    r < T.P ↔ ∃ n e, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      privateDifference (positiveTensorPower T.kraus n) e :=
  (lt_sup_range T.p 0 r T.p_le_P).trans (exists_congr fun i => lt_p_iff T i r)

/-- A single positive block gives both strict lower bounds. -/
theorem simultaneous_positive_iff :
    (0 < T.Q ∧ T.Q ≤ T.P) ↔
      ∃ n ρ, 0 < coherent (positiveTensorPower T.kraus n) ρ := by
  simp only [and_iff_left T.Q_le_P, lt_Q_iff, zero_mul]

/-- All private differences being nonpositive gives both zero capacities. -/
theorem simultaneous_zero_iff :
    (T.P = 0 ∧ T.Q = 0) ↔
      ∀ n e, privateDifference (positiveTensorPower T.kraus n) e ≤ 0 := by
  have h : 0 ≤ T.Q := (T.q_nonneg 0).trans (T.q_le_Q 0)
  have hs : (T.P = 0 ∧ T.Q = 0) ↔ ¬ 0 < T.P := by
    rw [not_lt]
    exact ⟨fun hp => hp.1.le, fun hp =>
      ⟨le_antisymm hp (h.trans T.Q_le_P), le_antisymm (T.Q_le_P.trans hp) h⟩⟩
  simp only [hs, lt_P_iff, zero_mul, not_exists, not_lt]

end CapacityPositivity
end
end

/- Positivity.BlockSearch -/
section
/-!
# Turning finite rational checks into a search over all blocks

Only the encoded power is passed to the verifier. Its environment and the
input realizing a strict inequality are never part of the program input.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Encodable

theorem search_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr
    ⟨_, Primrec.and.to_comp.comp hf hg, funext fun x => propext (by simp)⟩

theorem block_search {W : Type} [Primcodable W] [Inhabited W]
    (A : Channel → Prop) (R : ℕ → Channel → Prop)
    (test : MatrixCode → ℕ → W → Prop)
    (ht : ComputablePred (fun z : MatrixCode × ℕ × W => test z.1 z.2.1 z.2.2))
    (hA : ∀ T, A T ↔ ∃ n, R n (T.power n))
    (hR : ∀ s T n, Encodes s T → (R n T ↔ ∃ w, test s n w)) :
    RecognizableOn unrestricted A := by
  let d := fun k : ℕ => (decode (α := ℕ × W) k).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let pair := fun z : MatrixCode × ℕ =>
    ((z.1.power (d z.2).1).rebuild, d z.2)
  have hp : Computable pair := by
    have hw := hd.comp (Computable.snd (α := MatrixCode))
    exact (MatrixCode.rebuild_rec.to_comp.comp
      (MatrixCode.power_rec.to_comp.comp Computable.fst (Computable.fst.comp hw))).pair hw
  refine ⟨_, search_re (comp_pred ht hp), fun s T h _ => ?_⟩
  rw [hA]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(d k).1, (hR _ _ _ (h.power (d k).1)).mpr ⟨(d k).2, hk⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨w, hw⟩ := (hR _ _ _ (h.power n)).mp hn
    exact ⟨encode (n,w), by simpa only [pair, d, encodek, Option.getD_some] using hw⟩

theorem quantum_blocks (T : Channel) (r : ℝ) :
    r < T.Q ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < (T.power n).q 0 := by
  rw [lt_Q_iff]
  refine exists_congr fun n => ?_
  rw [T.q_power, grouped, mul_comm r, mul_lt_mul_iff_right₀ (by positivity), lt_q_iff, mul_comm r]

theorem private_blocks (T : Channel) (r : ℝ) :
    r < T.P ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < (T.power n).p 0 := by
  rw [lt_P_iff]
  refine exists_congr fun n => ?_
  rw [T.p_power, grouped, mul_comm r, mul_lt_mul_iff_right₀ (by positivity), lt_p_iff, mul_comm r]

end CapacityPositivity
end

/- Positivity.LogTwo -/
section
/-!
# Rational upper bounds for the conversion from bits to nats

The maximally mixed qubit has entropy `log 2` in nats. Its rational matrix
allows exact evaluation of every entropy polynomial. The dimension-two
remainder bound gives a sequence of upper approximations.
-/

noncomputable section
namespace CapacityPositivity

open Filter Topology Noncomputability Nonadditivity.Entropy

def logUpper (k : ℕ) : ℝ :=
  entropySum (maximallyMixed (Fin 2)).matrix k + 2 / ((k : ℝ) + 1)

private theorem qubit_table :
    ∃ t, RationalMatrix.matrix 2 t = (maximallyMixed (Fin 2)).matrix := by
  apply (RationalMatrix.table_iff _).mpr
  intro i j
  by_cases h : i = j
  · refine ⟨1 / 2, 0, ?_⟩
    norm_num [maximallyMixed, Matrix.one_apply, h]
  · refine ⟨0, 0, ?_⟩
    norm_num [maximallyMixed, Matrix.one_apply, h]

theorem logUpper_named : Named logUpper := by
  obtain ⟨t, ht⟩ := qubit_table
  have approx : Named (entropySum (maximallyMixed (Fin 2)).matrix) := by
    refine ⟨RationalMatrix.entropySum (2,t),
      RationalMatrix.entropySum_rec.to_comp.comp (Computable.const (2,t)) Computable.id, ?_⟩
    intro k
    rw [RationalMatrix.val_entropySum, ht]
    rfl
  have error : Named (fun k : ℕ => 2 / ((k : ℝ) + 1)) := by
    refine ⟨fun k => (2,0,k), (Computable.const 2).pair
      ((Computable.const 0).pair Computable.id), ?_⟩
    intro k
    simp [Fraction.val_eq]
  exact approx.add error

theorem log_le_logUpper (k : ℕ) : Real.log 2 ≤ logUpper k := by
  have h := (entropySum_bounds (maximallyMixed (Fin 2)) k).2
  simpa [logUpper, maximallyMixed_entropy] using sub_le_iff_le_add'.mp h

theorem logUpper_tendsto : Tendsto logUpper atTop (𝓝 (Real.log 2)) := by
  have h : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  unfold logUpper
  simpa [maximallyMixed_entropy] using
    (entropySum_tendsto (maximallyMixed (Fin 2))).add h

/-- Upper approximation in the sense of exact computable rational output codes. -/
theorem exists_logUpper :
    ∃ f : ℕ → ℝ, Named f ∧ (∀ k, Real.log 2 ≤ f k) ∧ Tendsto f atTop (𝓝 (Real.log 2)) :=
  ⟨logUpper, logUpper_named, log_le_logUpper, logUpper_tendsto⟩

end CapacityPositivity
end
end

/- Advances.Threshold.Entropy -/
section
/-!
# An upper semidecision procedure for the regularized output entropy

Every successful table gives a valid state, and every strict inequality
survives passage to a sufficiently close rational Gram state.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity Nonadditivity Entropy Channels
open CapacityPositivity.RationalMatrix (Table matrix)
open Filter Topology

namespace Threshold

section Programs
variable {α : Type} [Primcodable α] {s : α → MatrixCode} {t : α → Table} {k : α → ℕ}

theorem outputLower_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => outputLower (s x) (t x) (k x) := by
  have hd := Computable.fst.comp (Computable.snd.comp hs)
  exact ⟨_, RationalMatrix.entropySum_rec.to_comp.comp
    (hd.pair (Evaluate.receiver_rec.to_comp.comp hs ht)) hk, fun _ => rfl⟩

theorem outputUpper_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => outputUpper (s x) (t x) (k x) := by
  have hd := Named.nat (Computable.fst.comp (Computable.snd.comp hs))
  simpa only [outputUpper,Nat.cast_succ] using
    (outputLower_named hs ht hk).add (hd.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

end Programs

private theorem logLower_named : Named logLower := by
  have he : Named fun k : ℕ => 2 / ((k : ℝ)+1) :=
    ⟨fun k => (2,0,k), (Computable.const 2).pair
      ((Computable.const 0).pair Computable.id), fun k => by simp [Fraction.val_eq]⟩
  simpa only [logLower, logUpper, add_sub_cancel_right] using! logUpper_named.sub he

theorem entropyTest_computable :
    ComputablePred (fun z : Instance (Table × ℕ) =>
      entropyTest z.1.2 z.1.1 z.2.1 z.2.2) := by
  let X := Instance (Table × ℕ)
  have hs : Computable (fun z : X => z.1.1) := Computable.fst.comp Computable.fst
  have hr : Named (fun z : X => z.1.2.val) :=
    ⟨_, Computable.snd.comp Computable.fst, fun _ => rfl⟩
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  have hx := (hr.mul (Named.nat (Computable.succ.comp hn))).mul (logLower_named.comp hk)
  exact search_and (h0.lt hr) (search_and (h0.lt hm)
    ((outputUpper_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk).lt hx))

end Threshold

theorem entropy_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ T.hInf < r.val := by
  refine ⟨_, Threshold.enumerate Threshold.entropyTest Threshold.entropyTest_computable,
    fun s T he r => ?_⟩
  have hb : T.hInf < r.val ↔ ∃ n, T.h n < r.val := by
    constructor
    · intro h
      exact (T.h_tendsto_hInf.eventually_lt_const h).exists
    · rintro ⟨n,hn⟩
      exact (T.hInf_le_h n).trans_lt hn
  rw [hb]
  refine exists_congr fun n => ?_
  rw [← Threshold.entropyTest_iff (he.power n), T.h_power, Channel.grouped, mul_comm r.val,
    mul_lt_mul_iff_right₀ (by positivity)]

end Noncomputability.Advances
end
end

/- Positivity.Choi -/
section
/-!
# Quantum and private information from the unnormalized Choi matrix

For a factorization ρ = A A†, purify the input with coefficient matrix A.
The joint reference and receiver density is determined by the channel map.
Its entropy is the entropy of the complementary output, even for nonminimal
dilations whose environment dimensions need not agree.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section Dilation
variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

private def coeff (N : KrausChannel I O K) (A : Matrix I I ℂ) :
    Matrix (O × I) K ℂ := fun p e => (N.kraus e * A) p.1 p.2

omit [DecidableEq O] [DecidableEq K] in
private theorem receiver (N : KrausChannel I O K) (A : Matrix I I ℂ) (p q : O × I) :
    (coeff N A * (coeff N A)ᴴ) p q =
    N.map (Matrix.vecMulVec (fun i => A i p.2) (star (fun j => A j q.2))) p.1 q.1 := by
  simp only [KrausChannel.map, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, coeff, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul]

omit [DecidableEq O] [DecidableEq K] in
private theorem environment (N : KrausChannel I O K) (A : Matrix I I ℂ) :
    N.complementary.map (A * Aᴴ) = ((coeff N A)ᴴ * coeff N A).transpose := by
  ext e f
  rw [N.complementary_map_entry, ← Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul]
  simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, coeff, mul_comm]

private theorem coeff_entropy (N : KrausChannel I O K) (ρ : DensityMatrix I)
    (A : Matrix I I ℂ) (ha : A * Aᴴ = ρ.matrix) :
    ∃ h, (N.complementary.output ρ).vonNeumann = (bipartiteLeft (coeff N A) h).vonNeumann := by
  have hm : (N.complementary.output ρ).matrix = ((coeff N A)ᴴ * coeff N A).transpose := by
    change N.complementary.map ρ.matrix = _
    rw [← ha, environment]
  have ht := (N.complementary.output ρ).normalized
  rw [hm, Matrix.trace_transpose, Matrix.trace_mul_comm] at ht
  refine ⟨ht, ?_⟩
  rw [bipartite_physical_reductions_entropy_eq]
  exact congrArg DensityMatrix.vonNeumann (DensityMatrix.ext hm)

/-- The complementary entropy of a mixed input depends only on the channel map. -/
theorem complement_entropy_eq (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) (ρ : DensityMatrix I) :
    (N.complementary.output ρ).vonNeumann = (M.complementary.output ρ).vonNeumann := by
  let A := CFC.sqrt ρ.matrix
  have hs : Aᴴ = A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  have ha : A * Aᴴ = ρ.matrix := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg
  obtain ⟨u, hu⟩ := coeff_entropy N ρ A ha
  obtain ⟨v, hv⟩ := coeff_entropy M ρ A ha
  rw [hu, hv]
  apply congrArg DensityMatrix.vonNeumann
  apply DensityMatrix.ext
  change coeff N A * (coeff N A)ᴴ = coeff M A * (coeff M A)ᴴ
  ext p q
  rw [receiver, receiver, h]

theorem coherent_eq_of_map (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) : coherent N = coherent M := by
  funext ρ
  have hs : N.output ρ = M.output ρ := DensityMatrix.ext (h ρ.matrix)
  rw [coherent, coherent, hs, complement_entropy_eq N M h]

theorem privateDifference_eq_of_map (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) : privateDifference N = privateDifference M := by
  funext e
  rw [privateDifference_eq, privateDifference_eq, coherent_eq_of_map N M h]

end Dilation

theorem blocks_eq_of_code {T S : Channel} {s : MatrixCode}
    (hT : Encodes s T) (hS : Encodes s S) (n : ℕ) :
    T.q n = S.q n ∧ T.p n = S.p n := by
  obtain ⟨i,o,k,hi,ho,N⟩ := T
  obtain ⟨i',o',k',hi',ho',M⟩ := S
  have ei : i = i' := hT.dims.1.symm.trans hS.dims.1
  have eo : o = o' := hT.dims.2.symm.trans hS.dims.2
  subst i' o'
  have he : ∀ X, (positiveTensorPower N n).map X = (positiveTensorPower M n).map X := by
    apply Channel.map_eq_of_units
    intro a b
    ext x y : 1
    exact (hT.power_entry n a b x y).trans (hS.power_entry n a b x y).symm
  simp only [q, p, quantumInfo, privateInfo, coherent_eq_of_map _ _ he,
    privateDifference_eq_of_map _ _ he, and_self]

theorem capacities_eq_of_code {T S : Channel} {s : MatrixCode}
    (hT : Encodes s T) (hS : Encodes s S) :
    T.Q = S.Q ∧ T.P = S.P := by
  have hq : T.q = S.q := funext fun n => (blocks_eq_of_code hT hS n).1
  have hp : T.p = S.p := funext fun n => (blocks_eq_of_code hT hS n).2
  rw [Q, Q, P, P, hq, hp]
  exact ⟨rfl, rfl⟩

end CapacityPositivity
end
end

/- Positivity.Complement -/
section
/-!
# Estimating complementary entropy without computing a dilation

Contracting a Choi matrix with the input gives a generally non-Hermitian
matrix on the receiver and reference indices. Its nonconstant trace moments
are those of the environment. A second rectangular factorization bounds
the approximation error in terms of the two dimensions available to the
algorithm, regardless of the environment dimension.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section Rectangular
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem entropySum_mul_comm (A : Matrix I J ℂ) (B : Matrix J I ℂ) (r : ℕ) :
    entropySum (A * B) r = entropySum (B * A) r := by
  have slide (k : ℕ) : B * (1 - A * B) ^ k = (1 - B * A) ^ k * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : B * (1 - A * B) = (1 - B * A) * B := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, step, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_assoc, slide, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

theorem entropySum_reindex (A : Matrix I I ℂ) (e : I ≃ J) (r : ℕ) :
    entropySum (Matrix.reindex e e A) r = entropySum A r := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  change entropySum (f A) r = _
  apply Finset.sum_congr rfl
  intro k _
  have hf : f A * (1 - f A) ^ (k+1) = f (A * (1 - A) ^ (k+1)) := by
    rw [map_mul, map_pow, map_sub, map_one]
  have ht (X : Matrix I I ℂ) : (f X).trace = X.trace := e.symm.sum_comp fun i => X i i
  rw [hf, ht]

end Rectangular

/-- The matrix entries needed to compute entropy polynomials of the environment. -/
def choiProduct (T : Channel) (X : Matrix (Fin T.input) (Fin T.input) ℂ) :
    Matrix (Fin T.output × Fin T.input) (Fin T.output × Fin T.input) ℂ :=
  Matrix.of fun p q => ∑ b, T.choi (p.2, p.1) (b, q.1) * X q.2 b

private theorem choi_sum (T : Channel) (i j : Fin T.input) (x y : Fin T.output) :
    T.choi (i,x) (j,y) = ∑ e, T.kraus.kraus e x i * star (T.kraus.kraus e y j) := by
  rw [choi, Matrix.of_apply, KrausChannel.map, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

/-- The trace formula is exact for every truncation order. -/
theorem entropySum_choiProduct (T : Channel) (ρ : DensityMatrix (Fin T.input)) (r : ℕ) :
    entropySum (choiProduct T ρ.matrix) r =
      entropySum (T.kraus.complementary.output ρ).matrixᵀ r := by
  let A : Matrix (Fin T.output × Fin T.input) (Fin T.env) ℂ :=
    Matrix.of fun p e => T.kraus.kraus e p.1 p.2
  let B : Matrix (Fin T.env) (Fin T.output × Fin T.input) ℂ :=
    Matrix.of fun e q => ∑ b, ρ.matrix q.2 b * star (T.kraus.kraus e q.1 b)
  have left : choiProduct T ρ.matrix = A * B := by
    ext p q
    simp only [choiProduct, Matrix.of_apply, choi_sum, Matrix.mul_apply, A, B,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  have right : (T.kraus.complementary.output ρ).matrixᵀ = B * A := by
    ext e f
    rw [Matrix.transpose_apply, KrausChannel.output_matrix, KrausChannel.complementary_map_entry]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Finset.sum_mul, A, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [left, right, entropySum_mul_comm]

/-- The error uses input times output dimension. Neither a Kraus table nor
an environment dimension is part of the classical description. -/
theorem complementary_bounds (T : Channel) (ρ : DensityMatrix (Fin T.input)) (r : ℕ) :
    let err := (T.kraus.complementary.output ρ).vonNeumann - entropySum (choiProduct T ρ.matrix) r
    0 ≤ err ∧ err ≤ (↑(T.output * T.input) : ℝ) / ((r : ℝ) + 1) := by
  let W := CFC.sqrt ρ.matrix
  have hs : Wᴴ = W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  have hw : W * Wᴴ = ρ.matrix := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg
  let G : Matrix (Fin T.output × Fin T.input) (Fin T.env) ℂ :=
    Matrix.of fun p e => (T.kraus.kraus e * W) p.1 p.2
  have he : (T.kraus.complementary.output ρ).matrix = (Gᴴ * G)ᵀ := by
    ext e f
    rw [KrausChannel.output_matrix, ← hw, KrausChannel.complementary_map_entry,
      ← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
    simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, G, Matrix.of_apply, mul_comm]
  have ht := (T.kraus.complementary.output ρ).normalized
  rw [he, Matrix.trace_transpose, Matrix.trace_mul_comm] at ht
  have hS : (T.kraus.complementary.output ρ).vonNeumann = (bipartiteLeft G ht).vonNeumann := by
    rw [bipartite_physical_reductions_entropy_eq]
    exact congrArg DensityMatrix.vonNeumann (DensityMatrix.ext he)
  dsimp only
  rw [hS, entropySum_choiProduct, he, Matrix.transpose_transpose, entropySum_mul_comm]
  simpa only [bipartiteLeft, Fintype.card_prod, Fintype.card_fin] using entropySum_bounds (bipartiteLeft G ht) r

end CapacityPositivity
end
end


