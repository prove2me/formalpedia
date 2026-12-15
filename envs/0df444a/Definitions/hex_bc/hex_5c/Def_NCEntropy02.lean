-- Prove2me | Definitions.hex_bc.hex_5c.Def_NCEntropy02
-- name    : NCEntropy02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:24.389724+00:00
-- url     : https://prove2.me/theorems/bc5c7563-ca4b-5676-aa91-f0ff0b96f8af
-- title:
--   Public randomness and the two payload measurements
-- statement:
--   At each port the public choices determine a measurement, a survival decision and a possible nomination for comparison. Recording these choices before deletion gives a single probability space for the two payload arrays and their residual registers. The tensor coordinates also describe the Pauli corrections that cancel changes to the helper signs.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.TwirlAction, Noncomputability.FactorReduction, Noncomputability.FactorTestModel, Noncomputability.BasisCutModel.

import Definitions.hex_e9.hex_31.Def_NCEntropy01
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/- Noncomputability.TwirlAction -/
section
/-!
# The action of a displacement twirl on a register with a reference

The calculation holds for arbitrary finite subgroups and complex characters.
No product assumption on the input is needed, even between different uses.
-/
noncomputable section
namespace Noncomputability.ReferencePurity
open Nonadditivity Channels BellTensor Finset Purity
open scoped Matrix Kronecker Classical ComplexOrder

variable {E B A C G F V : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [AddGroup G] [Fintype G]

omit [DecidableEq B] in
/-- The reference block of a local conjugation is a conjugated reference block. -/
theorem block_local (X : Matrix (E × B) (E × B) ℂ) (J : Matrix A B ℂ) (i j : E) :
    block (((1 : Matrix E E ℂ) ⊗ₖ J) * X * ((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ) i j =
      J * block X i j * Jᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext a c : 1
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_ite]

/-- Averaging the actual channel gives the same local twirl on every block,
including the off-diagonal blocks of the reference. -/
theorem twirl_block (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G)
    (ρ : QIT.State (E × B)) (i j : E) :
    block (twirlState U H ρ).matrix i j =
    (Fintype.card H : ℂ)⁻¹ • ∑ g : H, (U g.val).val * block ρ.matrix i j * (U g.val).valᴴ := by
  change block ((KrausChannel.uniformUnitary (fun g : H =>
    tensorUnitary (1 : unitary (Matrix E E ℂ)) (U g.val))).map ρ.matrix) i j = _
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Finset.smul_sum]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  ext a c : 1
  simp only [block, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_congr rfl fun g _ => ?_
  exact congrArg (fun Y : Matrix B B ℂ => (Fintype.card H : ℂ)⁻¹ • Y a c)
    (block_local ρ.matrix (U g.val).val i j)

/-- A character on a finite subgroup has mean one or zero according as
it is trivial or nontrivial. -/
theorem character_mean (H : AddSubgroup G) (χ : G → ℂ)
    (hχ : ∀ g h, χ (g+h) = χ g * χ h) :
    (Fintype.card H : ℂ)⁻¹ * ∑ g : H, χ g.val =
      if (∀ g : H, χ g.val = 1) then 1 else 0 := by
  split
  · rename_i h
    simp [h, Fintype.card_ne_zero]
  · rename_i h
    obtain ⟨a,ha⟩ := not_forall.mp h
    have eq : χ a.val * (∑ g : H, χ g.val) = ∑ g : H, χ g.val := by
      simp only [mul_sum, ← hχ]
      exact Equiv.sum_comp (Equiv.addLeft a) (fun g : H => χ g.val)
    have hz : (χ a.val - 1) * (∑ g : H, χ g.val) = 0 := by
      rw [sub_mul, one_mul, eq, sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha), mul_zero]

/-- A displacement mask acts by projecting the entire matrix of coefficients
onto those labels with trivial character on the averaging subgroup. -/
theorem twirl_action (P : V → Matrix B B ℂ) (ρ : QIT.State (E × B))
    (U : G → unitary (Matrix B B ℂ)) (H : F → AddSubgroup G) (keep : F → V → Bool)
    (χ : G → V → ℂ) (hχ : ∀ g h v, χ (g+h) v = χ g v * χ h v)
    (hU : ∀ g v, (U g).valᴴ * P v * (U g).val = χ g v • P v)
    (hk : ∀ f v, keep f v = true ↔ ∀ g : H f, χ g.val v = 1) :
    MaskAction P ρ (fun f => twirlState U (H f) ρ) keep := by
  intro f v
  ext i j : 1
  have term (g : H f) :
      ((U g.val).val * block ρ.matrix i j * (U g.val).valᴴ * P v).trace =
        χ g.val v * coeff ρ.matrix (P v) i j := by
    rw [Matrix.mul_assoc _ (U g.val).valᴴ, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hU, Matrix.mul_smul, Matrix.trace_smul]
    rfl
  change (block (twirlState U (H f) ρ).matrix i j * P v).trace = _
  rw [twirl_block, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [term]
  rw [← sum_mul, ← mul_assoc,
    character_mean (H f) (fun g => χ g v) (fun g h => hχ g h v)]
  simp only [← hk]
  split <;> simp

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.FactorReduction -/
section
/-!
# Enclosing a supported family of observables in a tensor factor

A single local isometry exhibits all the observables on the retained
factor. The joint reference state is obtained by applying this isometry
to the second register and tracing out its spectator.
-/

noncomputable section
namespace Noncomputability.ReferencePurity
open Purity
open scoped Matrix Kronecker ComplexOrder

variable {E B A C V W : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- Apply an isometry on the second register of a joint state. -/
def embedState (ρ : QIT.State (E × B)) (J : Matrix A B ℂ) (hJ : Jᴴ * J = 1) :
    QIT.State (E × A) where
  matrix := ((1 : Matrix E E ℂ) ⊗ₖ J) * ρ.matrix * ((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ
  pos := ρ.pos.mul_mul_conjTranspose_same _
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      hJ, Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_eq_one]

/-- The reduced state on the reference and the factor exhibited by J. -/
def factorState (ρ : QIT.State (E × B)) (J : Matrix (A × C) B ℂ) (hJ : Jᴴ * J = 1) :
    QIT.State (E × A) :=
  ((embedState ρ J hJ).reindex (Equiv.prodAssoc E A C).symm).marginalA

theorem factor_block (ρ : QIT.State (E × B)) (J : Matrix (A × C) B ℂ) (hJ : Jᴴ * J = 1)
    (i j : E) :
    block (factorState ρ J hJ).matrix i j =
    QIT.partialTraceB (J * block ρ.matrix i j * Jᴴ) := by
  rw [← block_local]
  ext a b : 1
  rfl

/-- Embedding the supported observables into a basis of the factor
automatically matches the coefficients of the entire joint state. -/
def factorEnclosure [Nonempty A] [Fintype W] [DecidableEq W] (P : V → Matrix B B ℂ)
    (ρ : QIT.State (E × B)) (s : Finset V) (J : Matrix (A × C) B ℂ) (hJ : Jᴴ * J = 1)
    (Q : W → Matrix A A ℂ) (hQ : TraceBasis Q) (index : ↥s ↪ W)
    (incl : ∀ v : ↥s, P v = Jᴴ * (Q (index v) ⊗ₖ (1 : Matrix C C ℂ)) * J) :
    Enclosure P ρ s where
  A := A
  W := W
  reduced := factorState ρ J hJ
  basis := Q
  full := hQ
  index := index
  matching v := by
    rw [incl v]
    exact coeff_reduction _ _ J (factor_block ρ J hJ) _

/-- The projection bound on a concrete tensor factor. -/
theorem factor_projection [Nonempty A] [Fintype W] [DecidableEq W] (P : V → Matrix B B ℂ)
    (ρ : QIT.State (E × B)) (s : Finset V) (J : Matrix (A × C) B ℂ) (hJ : Jᴴ * J = 1)
    (Q : W → Matrix A A ℂ) (hQ : TraceBasis Q) (index : ↥s ↪ W)
    (incl : ∀ v : ↥s, P v = Jᴴ * (Q (index v) ⊗ₖ (1 : Matrix C C ℂ)) * J) :
    ∑ v ∈ s, hsSq (coeff ρ.matrix (P v)) ≤
      (Fintype.card A : ℝ) * (density (factorState ρ J hJ)).purity :=
  projection_le P ρ s (factorEnclosure P ρ s J hJ Q hQ index incl)

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.FactorTestModel -/
section
/-! # Testing a tensor factor on Pauli coordinates

A retained label acts on I alone. A discarded label has zero partial
trace over J. The remaining input condition only compares two marginals
before applying either ordinary mask.
-/
namespace Noncomputability.Control
open Sharing RealPauli Survival ReferencePurity Nonadditivity Channels FlagEntropy Entropy
open scoped Matrix Kronecker

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def PauliFactor (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    (M : Matrix (I × J) (Rows b m) ℂ) : Prop :=
  ∀ v, let P := M * W (e v) * Mᴴ
       if Mask.support d v ⊆ S then ∃ Y : Matrix I I ℂ, P = Y ⊗ₖ (1 : Matrix J J ℂ)
       else QIT.partialTraceB P = 0

def FactorTest (e : Mask.Label d ≃+ Survival.Label b 1) (ρ : QIT.State (Mask.PairRows b 1))
    {T : Type} (x : Word b → T → ℂ) (s : T ≃ I × J) : Prop :=
  ∃ (S : Finset Ω) (_ : Fintype.card I = 2^Mask.width d S)
    (_ : Rows b 1 ≃ I × J) (M : Matrix (I × J) (Rows b 1) ℂ) (hM : Mᴴ * M = 1)
    (hu : ∑ z : (I × J) × Word b, Complex.normSq (x z.2 (s.symm z.1)) = 1),
    let u := pureState (fun z : (I × J) × Word b => x z.2 (s.symm z.1)) hu
    PauliFactor d e S M ∧
    beforeMask u = (factorState (ρ.reindex (Equiv.prodComm _ _)) M hM).reindex (Equiv.prodComm _ _)

end Noncomputability.Control
end

/- Noncomputability.BasisCutModel -/
section
/-! # Input coordinates for a retained tensor factor -/
namespace Noncomputability.Control
open RealPauli Survival Sharing
open scoped Matrix Kronecker

/-- A basis change on the first side both rewrites the given vector and
puts every retained Pauli on the first tensor factor. There are no tests
on the omitted Paulis or the channel outputs. -/
def BasisCut {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1) (v : Mask.PairRows b 1 → ℂ)
    {T I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (s : T ≃ I × J) : Prop :=
  ∃ (S : Finset Ω) (_ : Fintype.card I = 2^Mask.width d S)
    (_ : Rows b 1 ≃ I × J) (M : Matrix (I × J) (Rows b 1) ℂ),
    Mᴴ * M = 1 ∧
    (∀ u, Mask.support d u ⊆ S →
      ∃ Y : Matrix I I ℂ, M * W (e u) * Mᴴ = Y ⊗ₖ (1 : Matrix J J ℂ)) ∧
    ∀ (y : I × J) (z : Word b), x z (s.symm y) =
      ∑ a, M y a * v (a, (rowWord b).symm z)

end Noncomputability.Control
end

/- Noncomputability.PortBasisModel -/
section
/-! # Physical basis coordinates at the input of the ordinary mask -/

noncomputable section
namespace Noncomputability.Control
open Graph Sharing Survival

abbrev PortData (b n : ℕ) := Extra (b+b) n (BlockWord b n) × Past (b+b) n

variable {b n : ℕ}

/-- Unpack a record into the three controls, helpers and payload, at one port. -/
def portAxis (z : PortData b n) (j : Fin n) : Axis b :=
  ((![readX (z.2 j), readY (z.2 j), readZ (z.2 j)], z.1.1 j), z.1.2 j)

def axisDot (x y : Axis b) : ZMod 2 :=
  (∑ i, dot (x.1.1 i) (y.1.1 i)) + (∑ j, dot (x.1.2 j) (y.1.2 j)) + dot x.2 y.2

private def portAxes (b n : ℕ) : PortData b n ≃ (Fin n → Axis b) where
  toFun := portAxis
  invFun x :=
    ((fun j => (x j).1.2, fun j => (x j).2),
      fun j => ((x j).1.1 0 + (x j).1.1 2, (x j).1.1 0, (x j).1.1 1))
  left_inv z := by
    refine Prod.ext rfl ?_
    funext j
    simp [portAxis, readX, readY, readZ]
  right_inv x := by
    funext j
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext k
    fin_cases k <;> simp [portAxis, readX, readY, readZ]

/-- Flatten each port, then concatenate the ports in increasing order. -/
def encodePorts (b n : ℕ) : PortData b n ≃ Rows (Graph.total b*n) 1 :=
  ((portAxes b n).trans (Equiv.piCongrRight fun _ => (flattenAxis b).toEquiv)).trans
    (Mask.flatRows (Graph.total b) n).toEquiv

end Noncomputability.Control
end
end

/- Noncomputability.GateArrayModel -/
section
/-! # Independent basis choices on an array of controls -/
noncomputable section
namespace Noncomputability.Control
open Sharing

/-- One computational or Walsh measurement per control. In an array
of n ports with three controls each, the index set is Fin n × Fin 3. -/
def gateArray {K : Type} [Fintype K] (r : ℕ) (a : K → Bool) :
    Matrix (K → Word r) (K → Word r) ℂ :=
  fun t z => ∏ i, basisGate r (a i) (t i) (z i)

end Noncomputability.Control
end
end

/- Noncomputability.PortFrameModel -/
section
/-! # Reading the three control registers of the concatenated physical word -/
noncomputable section
namespace Noncomputability.Control
open Graph Sharing Survival

abbrev PortRest (b n : ℕ) := Extra (b+b) n (BlockWord b n)
abbrev PortWord (b n : ℕ) := Rows (Graph.total b*n) 1
abbrev CtrlArray (b n : ℕ) := Fin n × Fin 3 → V b

variable {b n : ℕ}

/-- Order the three measured arrays as X,Y,Z. -/
def fields (b n : ℕ) : PortData b n ≃ PortRest b n × CtrlArray b n where
  toFun t := (t.1, fun k => (portAxis t k.1).1.1 k.2)
  invFun x := (x.1, fun j => (x.2 (j,0) + x.2 (j,2), x.2 (j,0), x.2 (j,1)))
  left_inv t := by
    refine Prod.ext rfl ?_
    funext j
    simp [portAxis, readX, readY, readZ]
  right_inv x := by
    refine Prod.ext rfl ?_
    funext ⟨j,k⟩
    fin_cases k <;> simp [portAxis, readX, readY, readZ]

/-- Change the control bases. Helpers and payload use their original labels. -/
def portFrame (b : ℕ) (a : Fin n → Fin 3 → Bool) :
    Matrix (PortData b n) (PortWord b n) ℂ :=
  fun t y =>
    let z := (encodePorts b n).symm y
    if t.1 = z.1 then
      gateArray (b+b) (fun i : Fin n × Fin 3 => a i.1 i.2) (fields b n t).2 (fields b n z).2
    else 0

/-- Vector coefficients before reading the Y registers. -/
def portInput (x z : Fin n → Bool) (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    (f : Word (Graph.total b*n) × PortRest b n) (t : Past (b+b) n) : ℂ :=
  ∑ y, portFrame b (settings x z (fun _ => true)) (f.2,t) y * v (y,(rowWord _).symm f.1)

end Noncomputability.Control
end
end

/- Noncomputability.FirstArrayModel -/
section
/-! # One first-array measurement for all choices of observations -/
noncomputable section
namespace Noncomputability.Layout
open Graph RealPauli ReferencePurity Control Sharing Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {b n : ℕ}

/-- Measure the payload shifts of the first input. The weighted branches
are the diagonal blocks summed over the spectator. This definition also
specifies what happens at outcomes of probability zero. -/
def Ports.Reads (C : Ports b) (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) : Prop :=
  E.averageState = ρ.marginalB ∧ (∀ x, (E.probs x : ℝ) = C.outcomes ρ.marginalA x) ∧
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (P : Survival.Rows b n × J ≃ PortWord b n)
    (U : unitary (Matrix (Survival.Rows b n × J) (Survival.Rows b n × J) ℂ)),
    (∀ v : Survival.Rows b n,
      U.val * (W (payloadMap C.control C.helper n (v,0))).submatrix P P * U.valᴴ =
        Matrix.diagonal (fun x : Survival.Rows b n => sign (Survival.parity (v,x))) ⊗ₖ
          (1 : Matrix J J ℂ)) ∧
    let L := U.val ⊗ₖ (1 : Matrix (PortWord b n) (PortWord b n) ℂ)
    let R := P.prodCongr (Equiv.refl (PortWord b n))
    ∀ x, (E.probs x : ℝ) • (E.states x).matrix =
      ∑ j : J, block (L * ρ.matrix.submatrix R R * Lᴴ) (x,j) (x,j)

/-- The label is obtained solely by applying f to the same first array.
The conditional states may be arbitrary when the label has zero weight. -/
def Reports {M : Type} [Fintype M] [DecidableEq M]
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
    (F : QIT.Ensemble M (PortWord b n)) (f : Survival.Rows b n → M) : Prop :=
  F.averageState = E.averageState ∧
  (∀ m, (F.probs m : ℝ) = ∑ x, if f x = m then (E.probs x : ℝ) else 0) ∧
  ∀ m, (F.probs m : ℝ) • (F.states m).matrix =
    ∑ x, if f x = m then (E.probs x : ℝ) • (E.states x).matrix else 0

/-- Joint probabilities of the two full arrays. -/
def Ports.arrayLaw (C : Ports b) (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
    (x y : Survival.Rows b n) : ℝ :=
  (E.probs x : ℝ) * C.outcomes (E.states x) y

end Noncomputability.Layout
end
end

/- Noncomputability.ArrayProjectorModel -/
section
/-! # Payload array measurement effects -/

noncomputable section
namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Control Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

def arrayProjector {b n : ℕ} (C : Ports b) (y : Survival.Rows b n) :
    Register (Graph.total b*n) 1 :=
  (Fintype.card (Survival.Rows b n) : ℂ)⁻¹ •
    ∑ v, sign (Survival.parity (v,y)) • W (Control.payloadMap C.control C.helper n (v,0))

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.OfferSeedModel -/
section
/-! # One site before applying the deletion coin -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The proposal, hash and mark are sampled even if the mode ignores them. -/
abbrev Seed (b n : ℕ) := Mode × Hash b × Bool × Option (Fin n)

variable {b n : ℕ}

def seedMass (θ a u t d : ℝ) (π : Fin n → ℝ) (s : Seed b n) : ℝ :=
  modeMass θ a u s.1 * (Fintype.card (Hash b) : ℝ)⁻¹ * (if s.2.2.1 then t else 1-t) *
    proposal (eligibleRate a t d) π s.2.2.2

/-- Only a raw full word can carry a mark. -/
def seedMark (s : Seed b n) : MarkedDraw b :=
  match s.1 with
  | .inr () => ((some true, s.2.1), false)
  | .inl (some true) => ((some true, s.2.1), s.2.2.1)
  | .inl w => ((w, s.2.1), false)

def seedPort (s : Seed b n) (k : Bool) : Nomination.Port n :=
  decision s.1 (s.2.2.1, k, s.2.2.2)

def survival (d : ℝ) (k : Bool) : ℝ := if k then 1-d else d

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.EncodeRecordModel -/
section
/-! # Relabelling a classical record and keeping a reference -/

noncomputable section
namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Matrix Kronecker

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K]

def encodeRecord (f : A → K) (ρ : QIT.State (A × B)) :=
  (((QIT.Channel.prepare (fun a => QIT.Classical.basisState (f a))).prod
    (QIT.Channel.idChannel B)).applyState ρ)

end Noncomputability.Sampling
end
end

/- Noncomputability.SplitOutputModel -/
section
/-! # Separating the erased label from the record that survives -/

noncomputable section
namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {A B V K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Split a classical record in the presence of a quantum reference.
The two parts can overlap, for example when a difference is computed
from symbols that are about to be erased. -/
def splitOutput (v : A → V) (k : A → K) (ρ : QIT.State (A × B)) :=
  (encodeRecord (fun a => (v a, k a)) ρ).reindex (Equiv.prodAssoc V K B)

/-- The preparation channel seen by the receiver. The label v selects
the fresh state. Only k is reported together with that state. -/
def prepareOutput {F : Type} [Fintype F] [DecidableEq F]
    (v : A → V) (k : A → K) (W : V → QIT.State F) (ρ : QIT.State (A × B)) :=
  (((QIT.Channel.prepare fun a => (W (v a)).prod (QIT.Classical.basisState (k a))).prod
    (QIT.Channel.idChannel B)).applyState ρ).reindex (Equiv.prodAssoc F K B)


end Noncomputability.Sampling
end
end

/- Noncomputability.PortRuleModel -/
section
/-! # The comparison channel in the original port numbering -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

abbrev PortData (b : ℕ) := Word b × Word (b/2)
abbrev PortRows (b n : ℕ) := Fin n → PortData b
abbrev PortReports (b n : ℕ) := PortRows b n × PortRows b n
abbrev FinalRecord (b n : ℕ) := Differences b n × PortReports b n

/-- The comparison rule uses only the numbering, the graph and public
choices. It has no access to a permutation of the second inputs. -/
structure PortRule (m k n : ℕ) where
  e : Repair.Port m (Fin k) ≃ Fin n
  V : Masks k
  G : Edges n
  w : Flags n
  c : Coins m k

namespace PortRule

variable {m k n b : ℕ} (d : PortRule m k n)

def checked := checks (representatives d.e d.V) d.w

def edges := d.G.filter fun u =>
  d.w.1 u.1 = .inr u.2 ∧ d.w.2 u.2 = .inr u.1

def first := post (post (width ∘ d.w.1) d.checked) (d.edges.image Prod.fst)

def second := post (post (width ∘ d.w.2) d.checked) (d.edges.image Prod.snd)

def full (z : PortReports b n) : Arrays b n :=
  (fun i => (z.1 i).1, fun j => (z.2 j).1)

def keep (a : Widths n) (z : PortRows b n) : PortRows b n :=
  fun i => if a i = none then 0 else z i

/-- Compute differences from observed full words and discard consumed records. -/
def finish (z : PortReports b n) : FinalRecord b n :=
  (diffs d.edges (full z).1 (full z).2, keep d.first z.1, keep d.second z.2)

/-- The same formula applies to the measured words and to the original
arrays when all checked endpoints were observed in full. -/
def active (xy : Arrays b n) : Finset (Slot m k) :=
  ((univ ×ˢ d.V) ×ˢ univ).filter fun j =>
    d.e j.1 ∈ d.checked ∧
      (j.2 = false ∨ d.c j.1 = true ∧ agrees d.e xy j.1 = false)

/-- The only output of an equality check is its fresh strings. -/
def channel (b : ℕ) : QIT.Channel (PortReports b n) (Strings m k b × FinalRecord b n) :=
  QIT.Channel.prepare fun z =>
    (freshWords (d.active (full z)) b).prod (QIT.Classical.basisState (d.finish z))

/-- Apply the comparison channel while retaining any quantum reference. -/
def run {B : Type} [Fintype B] [DecidableEq B] (ρ : QIT.State (PortReports b n × B)) :=
  (((d.channel b).prod (QIT.Channel.idChannel B)).applyState ρ).reindex
    (Equiv.prodAssoc (Strings m k b) (FinalRecord b n) B)

end PortRule

def BellPlan.rule {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (w : Flags r.n) (c : Coins m k) : PortRule m k r.n :=
  ⟨r.e, r.V, r.G, w, c⟩

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.SplitReportModel -/
section
/-! # Splitting the consumed full words from the residual reports -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.PortRule
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b : ℕ} (d : PortRule m k n)

def erasedLeft := d.edges.image Prod.fst ∪ d.checked

def erasedRight := d.edges.image Prod.snd ∪ d.checked

def removed (z : PortReports b n) : Arrays b n :=
  (retain (full z).1 d.erasedLeft, retain (full z).2 d.erasedRight)

/-- Clear only the consumed full words. Preserve both half-word slots
even for arbitrary inputs outside the support of the experiment. -/
def rest (z : PortReports b n) : PortReports b n :=
  (fun i => (if i ∈ d.erasedLeft then 0 else (z.1 i).1, (z.1 i).2),
   fun i => (if i ∈ d.erasedRight then 0 else (z.2 i).1, (z.2 i).2))

end Noncomputability.Sampling.Pivot.PortRule
end
end

/- Noncomputability.PassiveShiftModel -/
section
/-! # Translating first reports in the original port numbering -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.PortRule
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ}

def shiftIn (u : Rows b n) (z : PortReports b n) : PortReports b n :=
  (fun i => ((z.1 i).1 + u i, (z.1 i).2), z.2)

def shiftOut (u : Rows b n) (z : FinalRecord b n) : FinalRecord b n :=
  (z.1, shiftIn u z.2)

def shiftInPerm (u : Rows b n) : Equiv.Perm (PortReports b n) :=
  Equiv.prodCongr (Equiv.piCongrRight fun i : Fin n =>
    Equiv.prodCongr (Equiv.addRight (u i)) (Equiv.refl (Word (b/2)))) (Equiv.refl _)

def shiftOutPerm (u : Rows b n) : Equiv.Perm (FinalRecord b n) :=
  Equiv.prodCongr (Equiv.refl _) (shiftInPerm u)

end Noncomputability.Sampling.Pivot.PortRule
end
end

/- Noncomputability.PublicReportModel -/
section
/-! # Public comparison data and a separate measurement of the retained payloads -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PortRule

abbrev PublicReport (m k b n : ℕ) := Flags n × Tables b n × Coins m k × PortReports b n

namespace PublicReport
variable {m k b n : ℕ}

def rule (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (a : PublicReport m k b n) : PortRule m k n := ⟨e,V,G,a.1,a.2.2.1⟩

/-- Only unoffered full first words can come from a quantum payload.
All other positions of the auxiliary measurement are ignored. -/
def fill (a : PublicReport m k b n) (z : Rows b n) : Rows b n :=
  fun i => if a.1.1 i = .inl (some true) then z i else 0

def complete (a : PublicReport m k b n) (z : Rows b n) : PublicReport m k b n :=
  (a.1,a.2.1,a.2.2.1,shiftIn (fill a z) a.2.2.2)

def observe (a : PublicReport m k b n) (z : Rows b n) : Test.Observed b n :=
  (a.1,a.2.1,(complete a z).2.2.2)

variable (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (a : PublicReport m k b n)

def erased := (rule e V G a).removed a.2.2.2

def slots := (rule e V G a).active (full a.2.2.2)

/-- A reversible split keeps even the unused padding slots. -/
def saved : Differences b n × PublicReport m k b n :=
  let d := rule e V G a
  ((d.finish a.2.2.2).1, a.1,a.2.1,a.2.2.1,d.rest a.2.2.2)

/-- The records actually kept by the channel. -/
def kept : Differences b n × PublicReport m k b n :=
  let y := (rule e V G a).finish a.2.2.2
  (y.1,a.1,a.2.1,a.2.2.1,y.2)

def read (z : (Differences b n × PublicReport m k b n) × Rows b n) :=
  (z.1.1, observe z.1.2 z.2)

def run {B : Type} [Fintype B] [DecidableEq B] (ρ : QIT.State (PublicReport m k b n × B)) :=
  prepareOutput (slots e V G) (kept e V G) (fun s => freshWords s b) ρ

end PublicReport

namespace Test

variable {D : Type} {m k b n Δ : ℕ} (T : Test D b n Δ)

def reportAt (t : Nomination.Trial D n) (c : Coins m k) : PublicReport m k b n :=
  (t.2,T.h t.1,c,reports (firstW t) (secondW t) (T.h t.1) (T.X t.1) (T.Y t.1))

/-- The only probability identity required before the comparison.
The measurement may have arbitrary correlations with the public record. -/
def ReportLaw [Fintype D] [DecidableEq D] {B : Type} [Fintype B] [DecidableEq B]
    (p : Nomination.Trial D n → Coins m k → ℝ)
    (Γ : QIT.Channel B (Rows b n)) (ρ : QIT.State (PublicReport m k b n × B)) : Prop :=
  law (observationLaw Γ ρ) (fun i => PublicReport.complete i.1 i.2) =
    law (fun j : Nomination.Trial D n × Coins m k => p j.1 j.2)
      (fun j => T.reportAt j.1 j.2)

end Test


end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.CoinProductModel -/
section
/-! # Independent coins for the equality checks -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b Δ : ℕ} {D : Type}

/-- Preassign every representative its own coin. All remaining bits
are fixed to false, so their inclusion has no entropy cost. -/
def coinWeight (V : Finset (Fin k)) (γ : Fin k → ℝ) (i : Repair.Port m (Fin k)) (z : Bool) :=
  let p := if i.2 ∈ V then γ i.2 else 0
  if z then p else 1 - p

def coinMass (V : Finset (Fin k)) (γ : Fin k → ℝ) (c : Coins m k) :=
  ∏ i, coinWeight V γ i (c i)

def Test.productCoins (T : Test D b n Δ) (V : Finset (Fin k)) (γ : Fin k → ℝ)
    (t : Nomination.Trial D n) (c : Coins m k) :=
  T.w t * coinMass V γ c

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.FlagDrawModel -/
section
/-! # The public experiment through deletion and nomination -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

abbrev Experiment (b n : ℕ) := BellDraw b n × (Fin n → Decision n) × (Fin n → Decision n)

variable {b n : ℕ} {p : ℝ}

def decided (z : Experiment b n) := finalFlags z.1 z.2.1 z.2.2

def decisionArray (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (x : Fin n → Decision n) :=
  ∏ i, decisionMass a (t i) d (P i) (x i)

/-- Preassign the mark, survival and proposal even when a port will
ignore them. The deletion rate on marked words is p³ on both sides. -/
def experimentMass (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ) (z : Experiment b n) :=
  mass up act sw z.1 *
    (decisionArray (rawRate p) (p^3) t P z.2.1 * decisionArray p (p^3) t R z.2.2)

/-- A port's nomination budget is bounded by the probability of a
surviving raw observation at that port. -/
structure Feasible (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < eligibleRate a (t i) d
  budget : ∀ i, ∑ j, P i j ≤ eligibleRate a (t i) d
  nn : ∀ i j, 0 ≤ P i j
  mark : ∀ i, t i ∈ Set.Icc (0:ℝ) 1
  drop : d ∈ Set.Icc (0:ℝ) 1

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.OfferGraphModel -/
section
/-! # Comparison tests built from the two nomination lists -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Possible operations, including equality checks on the diagonal. -/
def incident {n : ℕ} (H : Edges n) (S : Masks n) (i j : Fin n) : Prop :=
  (i,j) ∈ H ∨ i = j ∧ i ∈ S

/-- The degree bounds include checks, and a check cannot also be an
ordinary comparison. -/
structure OfferGraph (n Δ : ℕ) where
  H : Edges n
  S : Masks n
  apart : ∀ i ∈ S, (i,i) ∉ H
  outdeg : ∀ i, (univ.filter fun j => incident H S i j).card ≤ Δ
  indeg : ∀ j, (univ.filter fun i => incident H S i j).card ≤ Δ

/-- The source distribution before nominations. Neither array has to
be independent of the other one. -/
structure ArraySource (D : Type) [Fintype D] (b n : ℕ) where
  base : D → ℝ
  X : D → Rows b n
  Y : D → Rows b n
  h : D → Tables b n
  pos : ∀ d, 0 ≤ base d
  one : ∑ d, base d = 1
  hx : ∀ a y, law base (fun d => (h d,X d)) (y,a) = law base h y * law base X a
  hy : ∀ a y, law base (fun d => (h d,Y d)) (y,a) = law base h y * law base Y a

namespace OfferGraph
variable {n Δ b : ℕ} {D : Type} [Fintype D] (g : OfferGraph n Δ)

def lists : Nomination.Graph n Δ where
  first i := univ.filter fun j => incident g.H g.S i j
  second j := univ.filter fun i => incident g.H g.S i j
  first_degree := g.outdeg
  second_degree := g.indeg

def rate (q : ℝ) (i j : Fin n) :=
  if (i,j) ∈ g.H then q else if i = j ∧ i ∈ g.S then q^3 else 0

def ordinary (w : Flags n) := g.H.filter fun e =>
  w.1 e.1 = .inr e.2 ∧ w.2 e.2 = .inr e.1

def test (A : ArraySource D b n) (p : ℝ) (t : Fin n → ℝ) : Test D b n Δ where
  G := g.lists
  base := A.base
  X := A.X
  Y := A.Y
  h := A.h
  p i := portMass (4/5) (eligibleRate (rawRate p) (t i) (p^3)) (rawRate p) (g.rate (p^5) i)
  r j := portMass 0 (eligibleRate p (t j) (p^3)) 0 (fun i => g.rate (p^5) i j)
  arrows := g.ordinary

end OfferGraph

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.GeneratedPlanModel -/
section
/-! # A Bell plan with explicit arrays, nominations and check coins -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

def markRate (i : Fin r.n) := typeShare (r.e.symm i).2

/-- All the randomness in the comparison test comes from a uniform
first tuple, independent hash tables and the specified local draws. -/
def Uses (g : OfferGraph r.n Δ) : Prop :=
  letI := r.fd
  g.H = r.G ∧ g.S = r.S ∧
  (∃ (A : ArraySource r.D b r.n) (v : r.D ≃ Tables b r.n × Rows b r.n),
    r.T = g.test A p r.markRate ∧
    A.h = (fun i => (v i).1) ∧ A.X = (fun i => (v i).2) ∧
    A.Y = (fun i => (v i).2 ∘ r.π.symm) ∧
    A.base = (fun _ => (Fintype.card (Tables b r.n × Rows b r.n) : ℝ)⁻¹)) ∧
  r.P = r.T.productCoins r.V r.γ ∧
  ∀ i ∈ r.V, 0 ≤ r.γ i ∧ r.γ i ≤ 1

end BellPlan

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ReportInputModel -/
section
/-! # A raw report law with the same public choices as the Bell experiment -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

namespace BellPlan
variable (r : BellPlan m k Δ b p F)

/-- Choose the arrays jointly, the tables uniformly and independently,
then use the public offer and coin probabilities of the fixed plan. -/
def reportMass (q : Arrays b r.n → ℝ) :=
  let base := fun z : Tables b r.n × Arrays b r.n => (Fintype.card (Tables b r.n) : ℝ)⁻¹ * q z.2
  fun j : Nomination.Trial (Tables b r.n × Arrays b r.n) r.n × Coins m k =>
    mass base r.T.p r.T.r j.1 * coinMass r.V r.γ j.2

def publicLaw (q : Arrays b r.n → ℝ) : PublicReport m k b r.n → ℝ :=
  law (r.reportMass q) fun j =>
    let t := j.1
    (t.2,t.1.1,j.2,reports (firstW t) (secondW t) t.1.1 t.1.2.1 t.1.2.2)

end BellPlan

/-- Data for one arbitrary input. The state ρ precedes the execution
of comparisons. Its diagonal condition only concerns classical registers.
The residual systems and unused flags remain together in B. -/
structure ReportInput (L : PermutationTest) (r : BellPlan m k Δ b p F)
    (reps : Fin L.queries → Option (Fin k)) (u ξ S : ℝ) where
  q : Arrays b r.n → ℝ
  nn : ∀ z, 0 ≤ q z
  one : ∑ z, q z = 1
  X : ℝ
  size : 8*(r.n:ℝ) ≤ X
  tests : Tests q (rawRate p) (rawRate p) p ((18*17090328+132)*X)
  A : Type
  [fa : Fintype A]
  [da : DecidableEq A]
  δ : Masks r.n → Masks r.n → QIT.State (Arrays b r.n × A)
  measure : Masks r.n → Masks r.n → QIT.Channel A (Survivors b r.n)
  deletion : MeasuresDeletion q (fun i => (r.e.symm i).2) (4/5) (rawRate p) (rawRate p) p δ measure
  B : Type
  [fb : Fintype B]
  [db : DecidableEq B]
  ρ : QIT.State (PublicReport m k b r.n × B)
  diag : ∀ i j, i ≠ j → ReferencePurity.block ρ.matrix i j = 0
  start : (m+1:ℝ)*u + X - 246*r.n - quantumLoss p δ = ρ.vonNeumann
  Γ : QIT.Channel B (Rows b r.n)
  observed : law (observationLaw Γ ρ) (fun j => PublicReport.complete j.1 j.2) = r.publicLaw q
  final : ReplacementBlock m ξ (b*p^31) (PublicReport.run r.e r.V r.G ρ).vonNeumann
    (∑ z, q z * Repair.rejection L reps (agrees r.e z)) S


end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.MarkSplitModel -/
section
/-! # Reordering full reports for typed deletion -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Sharing Switching Pivot Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

/-- Empty only the full-word slot of a deleted port. -/
def clear (I : Masks n) (z : PortRows b n) : PortRows b n :=
  fun i => (if i ∈ I then 0 else (z i).1, (z i).2)

/-- The second array is restored first. -/
def dropPair (I J : Masks n) (a : Survivors b n) : Arrays b n :=
  (retain (PortRule.full a.2.2).2 (a.2.1.2 \ J), retain (PortRule.full a.2.2).1 (a.1.2 \ I))

def savePair (I J : Masks n) (a : Survivors b n) : Survivors b n :=
  (a.1, a.2.1, clear (a.1.2 \ I) a.2.2.1, clear (a.2.1.2 \ J) a.2.2.2)

/-- An auxiliary measurement can supply unmarked first words. -/
def fillPair (a : Survivors b n) (z : Rows b n) : Survivors b n :=
  (a.1, a.2.1, PortRule.shiftIn (fun i => if i ∈ a.1.2 then 0 else z i) a.2.2)

def rawPair (x : Arrays b n) (s t : Marks b n) : Survivors b n :=
  (markPlan s, markPlan t, message (markPlan s).1 x.1, message (markPlan t).1 x.2)

end Noncomputability.Sampling
end
end

/- Noncomputability.MeasuredMarksModel -/
section
/-! # One joint measurement before all survival masks -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Sharing Switching Pivot Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Marked choices and full array symbols, reported before the survival
coins. The quantum side supplies only unmarked first words. -/
def MeasuredMarks {b n k : ℕ} (q : Arrays b n → ℝ) (τ : Fin n → Fin k) (θ a u p : ℝ)
    {B : Type} [Fintype B] [DecidableEq B] (ρ : QIT.State (Survivors b n × B))
    (Γ : QIT.Channel B (Rows b n)) : Prop :=
  law (observationLaw Γ ρ) (fun i => fillPair i.1 i.2) =
    law (planLaw q (markLaw τ θ a u) (markLaw τ 0 p 0))
      (fun t => rawPair t.1 t.2.1 t.2.2)


end Noncomputability.Sampling
end
end

/- Noncomputability.ReportDrawModel -/
section
/-! # Two records of the same local random choices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ}

abbrev Seeds (b n : ℕ) := Fin n → Seed b n
abbrev Tape (m k b n : ℕ) := Seeds b n × Seeds b n × Coins m k
abbrev Record (m k b n : ℕ) := Tape m k b n × PortReports b n
abbrev Source (m k b n : ℕ) := (Arrays b n × Seeds b n × Seeds b n) × Coins m k
abbrev Keeps (n : ℕ) := Masks n × Masks n
abbrev TrialCoin (m k b n : ℕ) := Nomination.Trial (Tables b n × Arrays b n) n × Coins m k

def marks (s : Seeds b n) : Marks b n := fun i => seedMark (s i)

def offers (s : Seeds b n) (I : Masks n) : Fin n → Nomination.Port n :=
  fun i => seedPort (s i) (decide (i ∈ I))

def hashes (s : Seeds b n) := fun i => (s i).2.1

def prior (a : Record m k b n) : Survivors b n :=
  (markPlan (marks a.1.1), markPlan (marks a.1.2.1), a.2)

def saved (K : Keeps n) (a : Record m k b n) : Record m k b n :=
  (a.1,(savePair K.1 K.2 (prior a)).2.2)

/-- The comparison rule sees the offers and the surviving classical reports. -/
def posted (K : Keeps n) (a : Record m k b n) : PublicReport m k b n :=
  ((offers a.1.1 K.1,offers a.1.2.1 K.2),
    (hashes a.1.1,hashes a.1.2.1),a.1.2.2,a.2)

def held (s : Seeds b n) := univ.filter fun i => (s i).1 = .inr ()

/-- The first word at a retained position is available only in the
auxiliary measurement. Its classical slot is empty. -/
def readout (x : Source m k b n) : Record m k b n × Rows b n :=
  let s := x.1.2.1
  let t := x.1.2.2
  let y := rawPair x.1.1 (marks s) (marks t)
  (((s,t,x.2),clear (held s) y.2.2.1,y.2.2.2),retain x.1.1.1 (held s))

def trial (K : Keeps n) (x : Source m k b n) : TrialCoin m k b n :=
  ((((hashes x.1.2.1,hashes x.1.2.2),x.1.1),
    offers x.1.2.1 K.1,offers x.1.2.2 K.2),x.2)

def result (j : TrialCoin m k b n) : PublicReport m k b n :=
  (j.1.2,j.1.1.1,j.2,reports (firstW j.1) (secondW j.1) j.1.1.1 j.1.1.2.1 j.1.1.2.2)

def priorRead (i : Record m k b n × Rows b n) := fillPair (prior i.1) i.2

def postRead (K : Keeps n) (i : Record m k b n × Rows b n) :=
  PublicReport.complete (posted K (saved K i.1)) i.2

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SourceMassModel -/
section
/-! # Weights of the common experiment for both readouts -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

def rowMass (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (s : Seeds b n) :=
  ∏ i, seedMass θ a u (t i) d (P i) (s i)

def rowPorts (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (v : (Fin n → Nomination.Port n) × (Fin n → Hash b)) :=
  (∏ i, portMass θ (eligibleRate a (t i) d) u (P i) (v.1 i)) *
    (Fintype.card (Fin n → Hash b) : ℝ)⁻¹

def portHash (y : Seeds b n × Masks n) := (offers y.1 y.2,hashes y.1)

def keepMass (p : ℝ) (K : Keeps n) := maskMass (1-p^3) K.1 * maskMass (1-p^3) K.2

variable (r : BellPlan m k Δ b p F) (g : OfferGraph r.n Δ) (q : Arrays b r.n → ℝ)

def sourceMass (x : Source m k b r.n) :=
  planLaw q (rowMass (4/5) (rawRate p) (rawRate p) (p^3) r.markRate (g.rate (p^5)))
    (rowMass 0 p 0 (p^3) r.markRate (fun j i => g.rate (p^5) i j)) x.1 *
    coinMass r.V r.γ x.2

def maskedMass (z : Keeps r.n × Source m k b r.n) := keepMass p z.1 * sourceMass r g q z.2

/-- The measured symbol is supplied by the auxiliary channel Γ.
No product structure is imposed on the distribution of the two arrays. -/
def Measured {B : Type} [Fintype B] [DecidableEq B]
    (σ : QIT.State (Record m k b r.n × B)) (Γ : QIT.Channel B (Rows b r.n)) :=
  observationLaw Γ σ = law (sourceMass r g q) readout

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.LiftSeedModel -/
section
/-! # Local proposals embedded in the block of ports -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Only the target of the proposal needs a new index. -/
def liftSeed {b k n : ℕ} (f : Fin k → Fin n) (s : Seed b k) : Seed b n :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.map f)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.LocalTapeModel -/
section
/-! # Independent one-use tapes of preassigned public choices -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k n b Δ : ℕ}

abbrev LocalTape (b k : ℕ) := Seeds b k × Seeds b k × (Fin k → Bool)

def embedAt (e : Repair.Port m (Fin k) ≃ Fin n) (i : Fin n) (t : Fin k) :=
  e ((e.symm i).1,t)

def numberSeeds (e : Repair.Port m (Fin k) ≃ Fin n)
    (x : Site m → Seeds b k) : Seeds b n :=
  fun i => liftSeed (embedAt e i) (x (e.symm i).1 (e.symm i).2)

def numberTape (e : Repair.Port m (Fin k) ≃ Fin n) (x : Site m → LocalTape b k) :
    Tape m k b n :=
  (numberSeeds e (fun v => (x v).1),numberSeeds e (fun v => (x v).2.1),
    fun j => (x j.1).2.2 j.2)

def checkBit (V : Masks k) (γ : Fin k → ℝ) (i : Fin k) (z : Bool) :=
  let a := if i ∈ V then γ i else 0
  if z then a else 1-a

/-- The alphabet, rates and hash spaces depend only on the single-use test. -/
def localMass (g : OfferGraph k Δ) (γ : Fin k → ℝ) (p : ℝ) (x : LocalTape b k) :=
  rowMass (4/5) (rawRate p) (rawRate p) (p^3) typeShare (g.rate (p^5)) x.1 *
    (rowMass 0 p 0 (p^3) typeShare (fun j i => g.rate (p^5) i j) x.2.1 *
      ∏ i, checkBit g.S γ i (x.2.2 i))

variable {p F : ℝ} (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)

def tapeMass (x : Tape m k b r.n) :=
  rowMass (4/5) (rawRate p) (rawRate p) (p^3) r.markRate (h.rate (p^5)) x.1 *
    (rowMass 0 p 0 (p^3) r.markRate (fun j i => h.rate (p^5) i j) x.2.1 *
      coinMass r.V r.γ x.2.2)

def pack (z : Arrays b n × Tape m k b n) : Source m k b n :=
  ((z.1,z.2.1,z.2.2.1),z.2.2.2)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.LocalSourceModel -/
section
/-! # The public law fixed before choosing a blocklength -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k n b Δ : ℕ} {p F : ℝ}

def checkBias (p : ℝ) (i : Fin k) :=
  1 - Repair.firstWidth (4/5 + rawRate p + rawRate p/2) (rawRate p) (Repair.rate p i) -
    Repair.secondWidth p (Repair.rate p i)

def oneUse (g : OfferGraph k Δ) (p : ℝ) : LocalTape b k → ℝ :=
  localMass g (checkBias p) p

def flagCost (b : ℕ) (g : OfferGraph k Δ) (p : ℝ) :=
  bits (oneUse g p : LocalTape b k → ℝ) + bits (keepMass p : Keeps k → ℝ)

/-- Only the auxiliary measurement reads the retained labels. The arrays
can have any joint distribution. All further choices are local. -/
def MeasuredLocally (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ)
    (q : Arrays b r.n → ℝ) {B : Type} [Fintype B] [DecidableEq B]
    (σ : QIT.State (Record m k b r.n × B)) (Γ : QIT.Channel B (Rows b r.n)) :=
  observationLaw Γ σ =
    law (fun z : Arrays b r.n × (Site m → LocalTape b k) =>
      q z.1 * ∏ v, oneUse g p (z.2 v))
      (fun z => readout (pack (z.1,numberTape r.e z.2)))

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.PortOutcomeModel -/
section
/-! # The input coordinates and the two records at a single port -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity
open scoped Matrix Kronecker

variable {b n : ℕ}

abbrev Atom (b : ℕ) := Rows (Graph.total b) 1
abbrev Pair (b : ℕ) := Atom b × Atom b
abbrev Symbols (b : ℕ) := Word b × Word b
abbrev Letters (b : ℕ) := PortData b × PortData b

def portRows (b n : ℕ) : PortWord b n ≃ (Fin n → Atom b) where
  toFun x i _ := (Mask.flatRows (Graph.total b) n).symm x i
  invFun y := Mask.flatRows (Graph.total b) n (fun i => y i 0)
  left_inv x := by simp
  right_inv y := by funext i j; simp [Fin.eq_zero j]

def atoms (b n : ℕ) : PortWord b n × PortWord b n ≃ (Fin n → Pair b) :=
  pairRows (portRows b n) (portRows b n)

def symbols (b n : ℕ) : Arrays b n ≃ (Fin n → Symbols b) :=
  pairRows (Equiv.refl _) (Equiv.refl _)

def letters (b n : ℕ) : PortReports b n ≃ (Fin n → Letters b) :=
  pairRows (Equiv.refl _) (Equiv.refl _)

def atomEffect (C : Ports b) (z : Symbols b) : QIT.CMatrix (Pair b) :=
  payloadProjector C.control C.helper z.1 ⊗ₖ payloadProjector C.control C.helper z.2

def jointEffect (C : Ports b) (z : Arrays b n) : QIT.CMatrix (PortWord b n × PortWord b n) :=
  C.arrayProjector z.1 ⊗ₖ C.arrayProjector z.2

def letter (s : Seed b n) (x : Word b) : PortData b :=
  (if (seedMark s).1.1 = some true then x else 0,
    if (seedMark s).1.1 = some false then s.2.1.map x else 0)

/-- A retained first word is supplied solely by the auxiliary observation. -/
def reportAt (s t : Seed b n) (z : Symbols b) : Letters b × Word b :=
  let a := letter s z.1
  (((if s.1 = .inr () then 0 else a.1,a.2),letter t z.2),if s.1 = .inr () then z.1 else 0)

def reportOn (s t : Seeds b n) (z : Arrays b n) : PortReports b n × Rows b n :=
  let y := fun i => reportAt (s i) (t i) (symbols b n z i)
  ((fun i => (y i).1.1, fun i => (y i).1.2),fun i => (y i).2)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.FlagObservationModel -/
section
/-! # Public flags included in the first register -/

noncomputable section
namespace Noncomputability.Sampling
open Finset ReferencePurity

variable {F A B : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : QIT.Ensemble F (A × B))

def flaggedOutput : QIT.State ((F × A) × B) :=
  E.cqState.reindex (Equiv.prodAssoc F A B).symm

end Noncomputability.Sampling
end
end

/- Noncomputability.SeedRowModel -/
section
/-! # Packing modes, hashes and decisions as seeds and a survival set -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

def assemble (v : Fin n → Mode) (h : Fin n → Hash b) (x : Fin n → Decision n) :
    Seeds b n := fun i => (v i,h i,(x i).1,(x i).2.2)

abbrev Parts (b n : ℕ) := (Fin n → Mode) × (Fin n → Hash b) × (Fin n → Decision n)

/-- The survival bits are recorded separately from the one-site seeds. -/
def formRow (z : Parts b n) : Seeds b n × Masks n :=
  (assemble z.1 z.2.1 z.2.2, BellDraw.kept z.2.2)

def partsMass (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (z : Parts b n) :=
  (∏ i, BellDraw.modeMass θ a u (z.1 i)) *
    ((Fintype.card (Fin n → Hash b) : ℝ)⁻¹ * decisionArray a d t P z.2.2)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.DetailMassModel -/
section
/-! # Adding the independent second hash table to the mask experiment -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b Δ : ℕ} {p F : ℝ}

abbrev Details (b n : ℕ) :=
  BellDraw b n × ((Fin n → Decision n) × (Fin n → Decision n)) × (Fin n → Hash b)

def unpack (z : Details b n) : BellDraw.Experiment b n := (z.1,z.2.1)

def rowsOf (z : Details b n) : Parts b n × Parts b n :=
  ((modeX z.1,z.1.1.2.2.2,z.2.1.1),(modeY z.1,z.2.2,z.2.1.2))

def detailMass (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ) (z : Details b n) :=
  experimentMass up act sw t P R (unpack z) * (Fintype.card (Fin n → Hash b) : ℝ)⁻¹

abbrev FullDraw (m k b n : ℕ) := Details b n × Coins m k

def compress (z : FullDraw m k b n) : Keeps n × Tape m k b n :=
  let x := formRow (rowsOf z.1).1
  let y := formRow (rowsOf z.1).2
  ((x.2,y.2),x.1,y.1,z.2)

def fullMass (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) (z : FullDraw m k b r.n) :=
  detailMass up act sw r.markRate (h.rate (p^5)) (fun j i => h.rate (p^5) i j) z.1 *
    coinMass r.V r.γ z.2

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SampledBellModel -/
section
/-! # Forgetting the additional choices in a Bell branch -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Switching
open scoped Classical

/-- Keep all primitive public decisions except the second mask and hash.
Neither of these choices affects whether a nomination is made. -/
def BellChoice.coarse {b n : ℕ} (a : BellChoice b n) : BellDraw.Experiment b n :=
  (a.draw, fun i => (decide (i ∈ a.markX), decide (i ∈ a.keepX), a.offerX i),
    fun i => (decide (i ∈ a.markY), decide (i ∈ a.keepY), a.offerY i))

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.FineSourceModel -/
section
/-! # A common refinement for the two input calculations -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

def fine (a : BellChoice b n) (c : Coins m k) : FullDraw m k b n :=
  ((a.coarse.1,a.coarse.2,a.hash),c)

def reduce (z : FullDraw m k b n) := (unpack z.1,z.2)

def observeDraw (z : Arrays b n × FullDraw m k b n) :=
  readout (pack (z.1,(compress z.2).2))

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.BranchReportsModel -/
section
/-! # Port channels before deletion and their fully flagged output -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity
open scoped Matrix Kronecker

variable {m k b n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def jointLaw (C : Ports b) (E : QIT.Ensemble (Rows b n) (PortWord b n)) (z : Arrays b n) :=
  C.arrayLaw E z.1 z.2

def PortReader (C : Ports b) (s t : Seed b n)
    (Λ : QIT.Channel (Pair b) (Letters b × D)) : Prop :=
  ∃ Γ : QIT.Channel D (Word b), ReadsEffects (atomEffect C) (reportAt s t) Λ Γ

abbrev Branch (b n : ℕ) (D : Type) [Fintype D] [DecidableEq D] :=
  QIT.Channel (PortWord b n × PortWord b n) (PortReports b n × (Fin n → D))

/-- These are identities on the channel, independent of the input. -/
def FromPorts (C : Ports b) (s t : Seeds b n) (Ψ : Branch b n D) : Prop :=
  ∃ Λ : Fin n → QIT.Channel (Pair b) (Letters b × D),
    Along (atoms b n) (pairRows (letters b n) (Equiv.refl _)) Λ Ψ ∧
      ∀ i, PortReader C (s i) (t i) (Λ i)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def tapeOf (a : BellChoice b n) (c : Coins m k) := (compress (fine a c)).2

def recordOf (a : Ω → BellChoice b n) (c : Ω → Coins m k)
    (i : Ω × PortReports b n) : Record m k b n :=
  (tapeOf (a i.1) (c i.1),i.2)

/-- The entire flag label is retained. The side register also carries
all port residuals, including the ones ignored by the proof. -/
def flaggedReports (a : Ω → BellChoice b n) (c : Ω → Coins m k)
    (E : QIT.Ensemble Ω (PortReports b n × (Fin n → D))) :=
  splitOutput (recordOf a c) Prod.fst (flaggedOutput E)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SiteQueryModel -/
section
/-! # Site coordinates and the one-use query measurement -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Layout Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n : ℕ}

/-- Each use has one pair of registers for each of the k types. -/
abbrev SiteInput (b k : ℕ) := Fin k → Pair b

/-- Group all ports by use, in the order specified by the plan. -/
def groupPorts (e : Repair.Port m (Fin k) ≃ Fin n) (X : Type) :
    (Fin n → X) ≃ (Fin (m+1) → Fin k → X) :=
  (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.curry _ _ _)

def groupInput (e : Repair.Port m (Fin k) ≃ Fin n) :
    (PortWord b n × PortWord b n) ≃ (Fin (m+1) → SiteInput b k) :=
  (atoms b n).trans (groupPorts e (Pair b))

def groupSymbols (e : Repair.Port m (Fin k) ≃ Fin n) :
    Arrays b n ≃ (Fin (m+1) → Fin k → Symbols b) :=
  (symbols b n).trans (groupPorts e (Symbols b))

/-- Repeated queries read the same measured pair. Empty words always agree. -/
def queryBits (T : PermutationTest) (reps : Fin T.queries → Option (Fin k))
    (x : Fin k → Symbols b) (j : Fin T.queries) : Bool :=
  (reps j).elim true fun t => decide ((x t).1 = (x t).2)

/-- A complete matrix-unit formula for the channel returning the query string. -/
def QueryRule (C : Ports b) (T : PermutationTest) (reps : Fin T.queries → Option (Fin k))
    (M : QIT.Channel (SiteInput b k) (Fin T.queries → Bool)) : Prop :=
  ∀ (i j : SiteInput b k) (u v : Fin T.queries → Bool),
    M.map (Matrix.single i j 1) u v =
      if u = v then ∑ x : Fin k → Symbols b, if queryBits T reps x = u then
        ∏ t, atomEffect C (x t) (j t) (i t) else 0 else 0

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.PortProduct -/
section
/-! # Matrix units of a product channel -/

namespace Noncomputability.Mask
open Nonadditivity Channels Finset

private theorem unit_response {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype K] (N : KrausChannel A B K) (i j : A) (x y : B) :
    N.map (Matrix.single i j 1) x y = ∑ k, N.kraus k x i * star (N.kraus k y j) := by
  rw [KrausChannel.map, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

theorem product_single {n : ℕ} {A B X Y K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype X] [DecidableEq X] [Fintype Y] [Fintype K]
    (e : X ≃ (Fin n → A)) (f : Y ≃ (Fin n → B)) (N : Fin n → KrausChannel A B K)
    (i j : X) (x y : Y) :
    (productAlong e f N).map (Matrix.single i j 1) x y =
      ∏ a, (N a).map (Matrix.single (e i a) (e j a) 1) (f x a) (f y a) := by
  simp only [unit_response, productAlong, Matrix.of_apply, star_prod, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

end Noncomputability.Mask
end

/- Noncomputability.TensorAlong -/
section
/-! # Products of channels in arbitrary coordinate systems -/

namespace Noncomputability.Sampling

open Nonadditivity Channels QIT.MatrixMap

theorem tensor_along {n : ℕ} {A B X Y : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ (Fin n → A)) (f : Y ≃ (Fin n → B)) (Φ : Fin n → QIT.Channel A B) :
    ∃ Ψ : QIT.Channel X Y, ∀ (i j : X) (x y : Y),
      Ψ.map (Matrix.single i j 1) x y =
        ∏ a, (Φ a).map (Matrix.single (e i a) (e j a) 1) (f x a) (f y a) := by
  choose K hK using fun a =>
    exists_kraus_of_choi_psd (Φ a).map (Φ a).completelyPositive
  let N (a : Fin n) : KrausChannel A B (A × B) :=
    { kraus := K a
      complete := by
        have tp := (Φ a).tracePreserving
        rw [hK a] at tp
        simpa only [krausAdjoint, Matrix.mul_one] using
          krausAdjoint_one_of_tracePreserving (K a) tp }
  let T := Mask.productAlong e f N
  have unit : krausAdjoint T.kraus 1 = 1 := by
    simpa only [krausAdjoint, Matrix.mul_one] using T.complete
  refine ⟨⟨ofKraus T.kraus, ofKraus_completelyPositive T.kraus,
    ofKraus_isTracePreserving_of_krausAdjoint_one T.kraus unit,
    ofKraus_mapsPositive T.kraus⟩, ?_⟩
  intro i j x y
  simp_rw [hK]
  exact Mask.product_single e f N i j x y

end Noncomputability.Sampling
end

/- Noncomputability.AcrossSplit -/
section
/-! # Products split across a subset and its complement -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical Matrix Kronecker
set_option maxHeartbeats 2400000

variable {I A B : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem across_exists (F : I → QIT.Channel A B) :
    ∃ L, Across F L := by
  let e := Fintype.equivFin I
  obtain ⟨L, h⟩ := tensor_along (Equiv.arrowCongr e (Equiv.refl A))
    (Equiv.arrowCongr e (Equiv.refl B)) (fun t => F (e.symm t))
  refine ⟨L, ?_⟩
  intro i j u v
  rw [h]
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

theorem Across.unique {F : I → QIT.Channel A B}
    {L L' : QIT.Channel (I → A) (I → B)}
    (h : Across F L) (h' : Across F L') : L = L' := by
  have eq : L.map = L'.map := by
    apply QIT.MatrixMap.choi_inj
    ext ⟨i,u⟩ ⟨j,v⟩
    exact (h i j u v).trans (h' i j u v).symm
  cases L
  cases L'
  cases eq
  rfl

theorem across_split (s : Finset I) {F : I → QIT.Channel A B}
    {L : QIT.Channel (I → A) (I → B)} (hl : Across F L)
    {X : QIT.Channel (Cyclic.Words A s) (Cyclic.Words B s)}
    {Y : QIT.Channel (Cyclic.Words A sᶜ) (Cyclic.Words B sᶜ)}
    (hx : Across (fun i : ↥s => F i.val) X)
    (hy : Across (fun i : ↥(sᶜ) => F i.val) Y) (ρ : QIT.State (I → A)) :
    (L.applyState ρ).reindex (Cyclic.cut B s) =
      (X.prod Y).applyState (ρ.reindex (Cyclic.cut A s)) := by
  let a := Cyclic.cut A s
  let b := Cyclic.cut B s
  have unit (i j : I → A) :
      (Matrix.single i j (1 : ℂ)).submatrix a.symm a.symm =
        Matrix.kronecker (Matrix.single (a i).1 (a j).1 (1 : ℂ))
          (Matrix.single (a i).2 (a j).2 (1 : ℂ)) := by
    rw [← QIT.single_prod_eq_kronecker_single]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.single_apply, Prod.mk.eta, Equiv.eq_symm_apply]
  have add {U V : Type} (e : V → U) (M N : QIT.CMatrix U) :
      (M + N).submatrix e e = M.submatrix e e + N.submatrix e e := rfl
  have smul {U V : Type} (e : V → U) (c : ℂ) (M : QIT.CMatrix U) :
      (c • M).submatrix e e = c • M.submatrix e e := rfl
  have eq (M : QIT.CMatrix (I → A)) :
      (L.map M).submatrix b.symm b.symm = (X.prod Y).map (M.submatrix a.symm a.symm) := by
    induction M using Matrix.induction_on' with
    | h_zero => simp
    | h_add U V hU hV => simp only [map_add, add, hU, hV]
    | h_std_basis i j c =>
      have hs : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, smul, smul, map_smul,
        unit, QIT.Channel.prod_map_kronecker]
      congr 1
      ext u v
      rw [Matrix.submatrix_apply, hl, Matrix.kronecker, Matrix.kroneckerMap_apply, hx, hy]
      let f := fun t => (F t).map (Matrix.single (i t) (j t) 1) (b.symm u t) (b.symm v t)
      have hu : b (b.symm u) = u := b.apply_symm_apply _
      have hv : b (b.symm v) = v := b.apply_symm_apply _
      have he := prod_mul_prod_compl s f
      rw [prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl),
        prod_subtype sᶜ (p := (· ∈ sᶜ)) (fun _ => Iff.rfl)] at he
      change (∏ t, f t) = _
      rw [← he]
      unfold f
      conv_rhs => rw [← hu, ← hv]
      rfl
  exact QIT.State.ext (eq ρ.matrix)

end Noncomputability.Sampling
end

/- Noncomputability.GraphPack -/
section
/-! # Commutation form of the packed physical registers

The two halves of the payload word are its shift and phase. Pairing
the swapped word against the original coordinate order therefore gives
the same commutator as pairing the two payload Paulis.
-/

namespace Noncomputability.Graph
open Sharing Survival RealPauli Finset

theorem concat_dot {r s : ℕ} (x y : Word r × Word s) :
    dot (concat r s x) (concat r s y) = dot x.1 y.1 + dot x.2 y.2 := by
  change (∑ i, Fin.append x.1 x.2 i * Fin.append y.1 y.2 i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem flattenWords_dot {m r : ℕ} (x y : Fin m → Word r) :
    dot (flattenWords m r x) (flattenWords m r y) = ∑ i, dot (x i) (y i) := by
  let f (z : Fin m × Fin r) := x z.1 z.2 * y z.1 z.2
  exact (finProdFinEquiv.symm.sum_comp f).trans (Fintype.sum_prod_type f)

theorem flattenAxis_dot {b : ℕ} (x y : Axis b) :
    dot (flattenAxis b x) (flattenAxis b y) =
      (∑ i, dot (x.1.1 i) (y.1.1 i)) + (∑ j, dot (x.1.2 j) (y.1.2 j)) + dot x.2 y.2 := by
  let old (a : Axis b) := concat _ _
    (flattenWords 3 (b+b) a.1.1, flattenWords 56 (b+b) a.1.2)
  change dot (concat _ _ (old x, x.2)) (concat _ _ (old y, y.2)) = _
  rw [concat_dot]
  dsimp only [old]
  rw [concat_dot]
  dsimp only
  rw [flattenWords_dot, flattenWords_dot]

variable (b : ℕ)

@[simp] theorem swap_join (x : Word b × Word b) :
    swap b (join b x) = join b x.swap := by
  change join b ((join b).symm (join b x)).swap = _
  rw [AddEquiv.symm_apply_apply]

@[simp] theorem swap_swap (x : V b) : swap b (swap b x) = x := by
  obtain ⟨u, rfl⟩ := (join b).surjective x
  rw [swap_join, swap_join]
  rfl

theorem swap_dot_join (x y : Word b × Word b) :
    dot (swap b (join b x)) (join b y) = pair x y := by
  rw [swap_join, join, concat_dot]
  exact congrArg (dot x.2 y.1 + ·) (dot_symm x.1 y.2)

theorem swap_dot (x y : V b) :
    dot (swap b x) y = pair ((join b).symm x) ((join b).symm y) := by
  simpa only [AddEquiv.apply_symm_apply] using
    swap_dot_join b ((join b).symm x) ((join b).symm y)

theorem swap_dot_symm (x y : V b) : dot (swap b x) y = dot (swap b y) x := by
  rw [swap_dot, swap_dot, pair, pair, add_comm]

@[simp] theorem swap_dot_self (x : V b) : dot (swap b x) x = 0 := by
  rw [swap_dot, pair]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

theorem flat_cross (x y : Data b) :
    cross (flat b x) (flat b y) =
      (∑ i, dot (x.1.1 i).2 (y.1.1 i).1) + (∑ i, dot (x.2 i).2 (y.2 i).1) +
        dot ((join b).symm x.1.2).2 ((join b).symm y.1.2).1 := by
  rw [cross, Fin.sum_univ_one]
  exact flattenAxis_dot (axes b x).2 (axes b y).1

/-- The three control registers, payload and 56 helpers have the direct
sum commutation form in physical coordinates. -/
theorem flat_form (x y : Data b) :
    cross (flat b x) (flat b y) + cross (flat b y) (flat b x) =
      (∑ i, pair (x.1.1 i) (y.1.1 i)) + dot (swap b x.1.2) y.1.2 +
        ∑ i, pair (x.2 i) (y.2 i) := by
  simp only [flat_cross, swap_dot, pair, sum_add_distrib]
  have reorder (a b c u v w : ZMod 2) :
      (a+b+c) + (u+v+w) = (a+u) + (c+w) + (b+v) := by ac_rfl
  exact reorder _ _ _ _ _ _

theorem flat_genForm (x y : Data b) :
    cross (flat b x) (flat b y) + cross (flat b y) (flat b x) =
      genForm (swap b) x y := flat_form b x y

end Noncomputability.Graph
end

/- Noncomputability.Switch -/
section
/-! # Dimensions and common labels of the three readout masks -/

namespace Noncomputability.Graph
open Sharing Mask Survival

variable {b : ℕ}

theorem switchControl_one (x : V b) :
    switchControl b 1 x =
      (join b (((join b).symm x).1, 0), join b (0, ((join b).symm x).2)) := rfl

theorem switchControl_two (x : V b) :
    switchControl b 2 x =
      (join b (0, ((join b).symm x).1), join b (0, ((join b).symm x).2)) := rfl

private theorem control_injective (t : Fin 3) : Function.Injective (switchControl b t) := by
  intro x y h
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) t with rfl | rfl | rfl
  · exact congrArg Prod.fst h
  · rw [switchControl_one, switchControl_one] at h
    apply (join b).symm.injective
    have a := congrArg Prod.fst ((join b).injective (congrArg Prod.fst h))
    have c := congrArg Prod.snd ((join b).injective (congrArg Prod.snd h))
    exact Prod.ext a c
  · rw [switchControl_two, switchControl_two] at h
    apply (join b).symm.injective
    have a := congrArg Prod.snd ((join b).injective (congrArg Prod.fst h))
    have c := congrArg Prod.snd ((join b).injective (congrArg Prod.snd h))
    exact Prod.ext a c

theorem switchMap_injective (b : ℕ) (t : Fin 3) (i : Site) :
    Function.Injective (switchMap b t i) := by
  rcases i with j | ⟨⟩
  · rw [switchMap]
    by_cases hj : j = .inl 0
    · erw [if_pos hj]
      exact control_injective t
    erw [if_neg hj]
    intro x y h
    fin_cases t
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · exact fun _ _ h => congrArg Prod.fst h

/-- Each switch retains exactly half the binary label dimensions at every site. -/
theorem switch_finrank (b : ℕ) (t : Fin 3) (i : Site) :
    Module.finrank (ZMod 2) (switch b t i) = widths b i := by
  rw [switch, LinearMap.finrank_range_of_inj (switchMap_injective b t i)]
  simp [Word, Module.finrank_fintype_fun_eq_card]

/-- All three payload masks retain precisely the shifts. -/
theorem switch_payload (t : Fin 3) (x : Block b) :
    x ∈ switch b t (.inr ()) ↔ x.2 = 0 := by
  change (∃ y : Word b, (y, (0 : Word b)) = x) ↔ _
  exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨_, Prod.ext rfl h.symm⟩⟩

private theorem control_joint {x : Block (b+b)}
    (h : ∀ t, x ∈ LinearMap.range (switchControl b t)) : x = 0 := by
  obtain ⟨u, hu⟩ := h 0
  obtain ⟨v, hv⟩ := h 1
  obtain ⟨w, hw⟩ := h 2
  rw [switchControl_one] at hv
  rw [switchControl_two] at hw
  have cancelled : ((join b).symm v).1 = 0 :=
    congrArg Prod.fst ((join b).injective (congrArg Prod.fst (hv.trans hw.symm)))
  refine Prod.ext ?_ (congrArg Prod.snd hu).symm
  change x.1 = 0
  rw [← hv]
  change join b (((join b).symm v).1, 0) = 0
  rw [cancelled]
  exact map_zero (join b)

/-- A label at any fixed old site cannot survive all three masks unless it is zero. -/
theorem switch_joint (i : Fin 3 ⊕ Fin 56) {x : Block (b+b)}
    (h : ∀ t, x ∈ switch b t (.inl i)) : x = 0 := by
  by_cases hi : i = .inl 0
  · apply control_joint
    intro t
    specialize h t
    unfold switch at h
    erw [switchMap, if_pos hi] at h
    exact h
  have h' : ∀ t, x ∈ LinearMap.range (switchOrdinary (b+b) t) := by
    intro t
    specialize h t
    unfold switch at h
    erw [switchMap, if_neg hi] at h
    exact h
  obtain ⟨_, hs⟩ := h' 0
  obtain ⟨_, hp⟩ := h' 1
  exact Prod.ext (congrArg Prod.fst hp).symm (congrArg Prod.snd hs).symm

theorem switch_inter (b : ℕ) (i : Fin 3 ⊕ Fin 56) :
    (⨅ t, switch b t (.inl i)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  rw [Submodule.mem_iInf] at hx
  exact switch_joint i hx

/-- The first control has no phase on the first b positions. -/
theorem switch_first (t : Fin 3) {x : Block (b+b)}
    (h : x ∈ switch b t (.inl (.inl 0))) (v : Word b) :
    dot x.2 (join b (v, 0)) = 0 := by
  change x ∈ LinearMap.range (switchControl b t) at h
  obtain ⟨u, rfl⟩ := h
  fin_cases t
  · change dot (0 : V b) _ = 0
    simp [dot]
  all_goals
    change dot (join b (0, ((join b).symm u).2)) (join b (v, 0)) = 0
    rw [join, concat_dot]
    simp [dot]

end Noncomputability.Graph
end

/- Noncomputability.GraphSigns -/
section
/-! # Correctness of the control contributions of the graph helpers

For each choice of three bases we recover the seven prescribed functions
of the outcomes. All control labels built in the same bases commute.
-/
namespace Noncomputability.Graph

open RandomPair Survival Finset

variable {b : ℕ} (L : Fin 5 → Change (V b))

theorem transpose_dot (A : Change (V b)) (u v : V b) :
    dot (transposeChange A u) v = dot u (A v) := by
  rw [← dual_apply b, transposeChange, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, dual_apply]

/-- Only computational first-control occurrences contribute to its phase. -/
theorem signs_rule : XRule (signs L) kind := by
  intro x
  change ((∑ i, helperLabel L i (x i)) 0).2 = _
  rw [Finset.sum_apply, Prod.snd_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (helperIndex i).1 0 = true
  · rcases e : (helperIndex i).2 with a | j
    · by_cases ha : a = 0 <;> simp [helperLabel, kind, coefficients, h, e, ha]
    · simp [helperLabel, kind, coefficients, h, e]
  · simp [helperLabel, kind, h]

theorem signs_single (i : Fin 56) (u : V b × V b) :
    signs L (Pi.single i u) = helperLabel L i u := by
  change (∑ k, helperLabel L k ((Pi.single i u : Help b) k)) = _
  rw [sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

/-- This holds even for two distinct helpers using the same control bases. -/
theorem same_basis_commute (i k : Fin 56) (h : (helperIndex i).1 = (helperIndex k).1)
    (u v : V b × V b) :
    ctrlForm (signs L (Pi.single i u)) (signs L (Pi.single k v)) = 0 := by
  rw [signs_single, signs_single, ctrlForm]
  refine sum_eq_zero fun j _ => ?_
  cases hj : (helperIndex k).1 j <;> simp [helperLabel, pair, h, hj, dot]

theorem signs_commute (i : Fin 56) (u v : V b × V b) :
    ctrlForm (signs L (Pi.single i u)) (signs L (Pi.single i v)) = 0 :=
  same_basis_commute L i i rfl u v

/-- In each route the three pulled-back coefficients evaluate to s·u + t·v. -/
theorem coefficients_pair (r : Route) (a : V b × V b) (z : Fin 3 → V b) :
    (∑ j, dot (coefficients L r a j) (z j)) =
      dot a.2 (outputs L r z).1 + dot a.1 (outputs L r z).2 := by
  rcases r with r | i
  · by_cases h : r = 0 <;> simp [coefficients, outputs, h, Fin.sum_univ_succ, dot_add] <;> abel
  · simp [coefficients, outputs, Fin.sum_univ_succ, dot_add, transpose_dot, add_assoc]

/-- Pairing against the opposite Pauli displacement recovers the exponent
of the control sign for the helper's actual basis choice and route. -/
theorem signs_pair (i : Fin 56) (a : V b × V b) (z : Fin 3 → V b) :
    ctrlForm (signs L (Pi.single i a)) (probe (helperIndex i).1 z) =
      dot a.2 (outputs L (helperIndex i).2 z).1 + dot a.1 (outputs L (helperIndex i).2 z).2 := by
  rw [signs_single, ctrlForm, ← coefficients_pair]
  refine sum_congr rfl fun j _ => ?_
  have hz : dot (0 : V b) 0 = 0 := by simp [dot]
  cases hj : (helperIndex i).1 j <;> simp [helperLabel, pair, probe, hj, hz]
  exact dot_symm _ _

/-- Every requested basis and route has its designated helper. -/
theorem signs_at (basis : Fin 3 → Bool) (r : Route) (a : V b × V b) (z : Fin 3 → V b) :
    ctrlForm (signs L (Pi.single (helperIndex.symm (basis,r)) a)) (probe basis z) =
      dot a.2 (outputs L r z).1 + dot a.1 (outputs L r z).2 := by
  simpa only [Equiv.apply_symm_apply] using signs_pair L (helperIndex.symm (basis,r)) a z

end Noncomputability.Graph
end

/- Noncomputability.GraphShear -/
section
/-!
# Cancellation of the helper corrections

The payload shift contributes a control phase. The same phase is produced
a second time by the helper corrections and cancels in the binary field.
Only the prescribed coupling to the first control remains.
-/
namespace Noncomputability.Graph
open RandomPair Survival Finset
variable {b : ℕ}

/-- A shift transformed by M pairs with a phase transformed by M⁻ᵀ. -/
theorem inverseTranspose_dot (M : Change (V b)) (p t : V b) :
    dot (inverseTranspose M p) (M t) = dot p t := by
  rw [← dual_apply b, inverseTranspose, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
    dual_apply]

private def component (k : Option Bool) (x : V b × V b) : V b :=
  match k with
  | none => 0
  | some true => x.2
  | some false => x.1

private theorem helper_pair (M : Change (V b)) (k : Option Bool)
    (x y : V b × V b) (p q : V b) :
    pair ((M x.1,x.2) + correction k M p) ((M y.1,y.2) + correction k M q) =
      pair (M x.1,x.2) (M y.1,y.2) + dot p (component k y) + dot q (component k x) := by
  rcases k with _|(_|_)
  · simp [correction, component, dot]
  · simp only [correction, component, pair, Prod.fst_add, Prod.snd_add,
      add_zero, dot_add_left, inverseTranspose_dot]
    ac_rfl
  · simp only [correction, component, pair, Prod.fst_add, Prod.snd_add, add_zero, dot_add]
    rw [dot_symm x.2 q, dot_symm y.2 p]
    ac_rfl

private theorem helper_terms (G : Help b →+ Ctrl b) (kind : Fin 56 → Option Bool)
    (w : Fin 56 → Change (V b)) (h : XRule G kind)
    (x y : Help b) (p q : V b) :
    helpForm (helperChange w x + helperShift kind w p) (helperChange w y + helperShift kind w q) =
      (∑ i, pair (w i (x i).1, (x i).2) (w i (y i).1, (y i).2)) +
      dot p (G y 0).2 + dot q (G x 0).2 := by
  have eq (v : Help b) : (G v 0).2 = ∑ i, component (kind i) (v i) := h v
  rw [eq y, eq x, dot_sum, dot_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => helper_pair (w i) (kind i) (x i) (y i) p q

private theorem control_terms (x y : Ctrl b) (p q : V b) :
    ctrlForm (x + controlShift p) (y + controlShift q) =
      ctrlForm x y + dot p (y 0).2 + dot q (x 0).2 := by
  have term (i : Fin 3) :
      pair ((x + controlShift p) i) ((y + controlShift q) i) = pair (x i) (y i) +
      (if i = 0 then dot p (y 0).2 + dot q (x 0).2 else 0) := by
    by_cases h : i = 0
    · subst i
      change pair (x 0 + (p,0)) (y 0 + (q,0)) = _
      simp only [pair, Prod.fst_add, Prod.snd_add, add_zero, dot_add, if_true]
      rw [dot_symm (x 0).2 q, dot_symm (y 0).2 p]
      ac_rfl
    · simp [controlShift, h]
  simp only [ctrlForm, term, sum_add_distrib, sum_ite_eq', mem_univ, if_true, add_assoc]

private theorem cancel_terms (a p q x y c d : ZMod 2) :
    a + (p + x) + (q + y) + c + (d + x + y) = a + p + q + c + d := by
  have twice : ∀ z : ZMod 2, z + z = 0 := by decide
  calc
    _ = a + p + q + c + d + (x+x) + (y+y) := by ac_rfl
    _ = _ := by rw [twice, twice, add_zero, add_zero]

/-- The graph terms in the control coordinates are independent of w.
All remaining dependence on w is confined to the diagonal helper blocks. -/
theorem shear_form (G : Help b →+ Ctrl b) (kind : Fin 56 → Option Bool)
    (w : Fin 56 → Change (V b)) (h : XRule G kind) (J : Change (V b)) (x y : Data b) :
    genForm J (shear G kind w x) (shear G kind w y) =
      ctrlForm (x.1.1 + G x.2) (y.1.1 + G y.2) +
      dot x.1.2 (y.1.1 0).2 + dot y.1.2 (x.1.1 0).2 + dot (J x.1.2) y.1.2 +
      ∑ i, pair (w i (x.2 i).1, (x.2 i).2) (w i (y.2 i).1, (y.2 i).2) := by
  change ctrlForm (x.1.1 + G x.2 + controlShift x.1.2) (y.1.1 + G y.2 + controlShift y.1.2) +
      dot (J x.1.2) y.1.2 +
      helpForm (helperChange w x.2 + helperShift kind w x.1.2)
        (helperChange w y.2 + helperShift kind w y.1.2) = _
  rw [control_terms, helper_terms G kind w h]
  simp only [Pi.add_apply, Prod.snd_add, dot_add]
  exact cancel_terms _ _ _ _ _ _ _

end Noncomputability.Graph
end


