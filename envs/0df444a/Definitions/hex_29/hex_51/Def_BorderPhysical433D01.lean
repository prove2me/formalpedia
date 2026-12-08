-- Prove2me | Definitions.hex_29.hex_51.Def_BorderPhysical433D01
-- name    : BorderPhysical433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T17:03:27.601092+00:00
-- url     : https://prove2.me/theorems/2951ad8c-2634-57a0-8da1-df3531fc480a
-- title:
--   Cube tables, tensor networks and measured circuit nodes
-- statement:
--   A fixed cube consists of valid scalar tables, a dimension and a uniform cost estimate for cuts and selector bits. This module defines their tensor data and the circuit-node representation used to evaluate the selected inputs. The crossing decomposition incorporates work by Kirill Khoruzhii under CC BY 4.0. The source preserves the upstream matrix notice. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalFixedCube.lean

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
/-
Kirill Khoruzhii, "Crossing decomposition", CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/
The upstream Matrix subdirectory also preserves an Apache 2.0 notice
https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits/Matrix/NOTICE.md
https://www.apache.org/licenses/LICENSE-2.0
Combined from ZIB-IOL/lemmata, Lean FockCircuits, at
https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits
with the OpenAI Math Lean 4.34.1 compatibility patch at
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/lemmata-lean4341.patch
Adapted for Lean 4.33.1 by updating tactic lemmas and induction cases
and adding proofs for sorted concatenation and graded commutation. Original module boundaries marked below.
-/

set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
-- module Lemmata.FockCircuits.Exterior
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

abbrev OneParticle (R : Type*) [Zero R] := ℕ →₀ R

abbrev Fock (R : Type*) [CommRing R] := ExteriorAlgebra R (OneParticle R)

def doubledEnergy (I : Finset ℕ) : ℕ := ∑ i ∈ I, (2 * i + 1)

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def basis : Module.Basis (Finset ℕ) R (Fock R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra

noncomputable def generator (i : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (Finsupp.single i 1)

noncomputable def create (i : ℕ) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (generator R i)

noncomputable def contract (i : ℕ) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i)

@[simp] theorem create_apply (i : ℕ) (x : Fock R) :
    create R i x = generator R i * x := rfl

@[simp] theorem contract_one (i : ℕ) : contract R i 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem generator_sq (i : ℕ) :
    generator R i * generator R i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem generator_anticommute (i j : ℕ) :
    generator R i * generator R j + generator R j * generator R i = 0 :=
  ExteriorAlgebra.ι_add_mul_swap _ _

@[simp] theorem create_create_self (i : ℕ) (x : Fock R) :
    create R i (create R i x) = 0 := by
  simp only [create_apply, ← mul_assoc, generator_sq, zero_mul]

@[simp] theorem contract_contract_self (i : ℕ) (x : Fock R) :
    contract R i (contract R i x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

theorem contract_create (i j : ℕ) (x : Fock R) :
    contract R i (create R j x) =
      (if i = j then x else 0) - create R j (contract R i x) := by
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (Finsupp.lapply i) (ExteriorAlgebra.ι R (Finsupp.single j 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.lapply, create, generator, contract]
  · simp [Finsupp.lapply, hij, create, generator, contract]

@[simp] theorem contract_generator (i j : ℕ) :
    contract R i (generator R j) = if i = j then 1 else 0 := by
  simpa only [create_apply, mul_one, contract_one, mul_zero, sub_zero] using
    contract_create R i j (1 : Fock R)

end Fock

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.BasisAction
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

@[simp] theorem basis_empty : basis R ∅ = 1 := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra ∅ = 1
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  simp [ExteriorAlgebra.ιMulti_family]

@[simp] theorem basis_singleton (i : ℕ) : basis R {i} = generator R i := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra {i} = _
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton i)]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, generator]

theorem exteriorBasis_eq_sorted_prod {M ι : Type*} [AddCommGroup M] [Module R M]
    [LinearOrder ι] (b : Module.Basis ι R M) (I : Finset ι) :
    b.ExteriorAlgebra I =
      (I.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti R I.card (fun j => b (I.orderEmbOfFin rfl j)) = _
  rw [ExteriorAlgebra.ιMulti_apply,
    List.ofFn_comp' (I.orderEmbOfFin rfl) (fun i => ExteriorAlgebra.ι R (b i))]
  have hsort : List.ofFn (I.orderEmbOfFin rfl) = I.sort := by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange I rfl
  rw [hsort]

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Pascal
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

def positiveCoefficient (m k : ℕ) : ℤ := k.choose m

def negativeCoefficient (m k : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((k + m).choose m : ℤ)

namespace Fock

variable (R : Type*) [CommRing R]

noncomputable def polynomialReflection : Polynomial R ≃ₐ[R] Polynomial R :=
  Polynomial.algEquivOfCompEqX (-(Polynomial.X + 1)) (-(Polynomial.X + 1))
    (by simp) (by simp)

@[simp] theorem polynomialReflection_pow (m : ℕ) :
    polynomialReflection R (Polynomial.X ^ m) = (-(Polynomial.X + 1)) ^ m := by
  simp [polynomialReflection]

noncomputable def polynomialCoordinates : OneParticle R ≃ₗ[R] Polynomial R :=
  (Polynomial.basisMonomials R).repr.symm

noncomputable def pascal : OneParticle R ≃ₗ[R] OneParticle R :=
  (polynomialCoordinates R).trans
    ((polynomialReflection R).toLinearEquiv.trans (polynomialCoordinates R).symm)

@[simp] theorem pascal_symm : (pascal R).symm = pascal R := by
  ext v
  rfl

@[simp] theorem polynomialCoordinates_single (m : ℕ) :
    polynomialCoordinates R (Finsupp.single m 1) = Polynomial.X ^ m := by
  simp [polynomialCoordinates, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow]

@[simp] theorem polynomialCoordinates_coeff (v : OneParticle R) (j : ℕ) :
    (polynomialCoordinates R v).coeff j = v j := by
  rfl

noncomputable def pascalExterior : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (pascal R).toLinearMap

noncomputable def pascalExteriorInverse : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (pascal R).symm.toLinearMap

@[simp] theorem pascalExteriorInverse_eq : pascalExteriorInverse R = pascalExterior R := by
  rw [pascalExteriorInverse, pascal_symm]
  rfl

end Fock

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.Modes
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def coordinateDual :
    OneParticle R →ₗ[R] Module.Dual R (OneParticle R) :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.lapply i

@[simp] theorem coordinateDual_single (i : ℕ) (r : R) (v : OneParticle R) :
    coordinateDual R (Finsupp.single i r) v = r * v i := by
  simp [coordinateDual, Finsupp.lapply_apply, smul_eq_mul]

noncomputable def createVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R v)

noncomputable def contractVector (v : OneParticle R) : Fock R →ₗ[R] Fock R :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))
    (coordinateDual R v)

@[simp] theorem createVector_apply (v : OneParticle R) (x : Fock R) :
    createVector R v x = ExteriorAlgebra.ι R v * x := rfl

@[simp] theorem createVector_single (i : ℕ) (x : Fock R) :
    createVector R (Finsupp.single i 1) x = create R i x := rfl

@[simp] theorem contractVector_single (i : ℕ) :
    contractVector R (Finsupp.single i 1) = contract R i := by
  simp [contractVector, coordinateDual, contract]

@[simp] theorem contractVector_one (v : OneParticle R) :
    contractVector R v 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

@[simp] theorem createVector_createVector_self (v : OneParticle R) (x : Fock R) :
    createVector R v (createVector R v x) = 0 := by
  simp only [createVector_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

@[simp] theorem contractVector_contractVector_self (v : OneParticle R) (x : Fock R) :
    contractVector R v (contractVector R v x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

noncomputable def cutoffVector (N : ℕ) (a : ℕ → R) : OneParticle R :=
  ∑ k ∈ Finset.range N, Finsupp.single k (a k)

@[simp] theorem cutoffVector_apply (N : ℕ) (a : ℕ → R) (k : ℕ) :
    cutoffVector R N a k = if k < N then a k else 0 := by
  classical
  simp [cutoffVector, Finsupp.single_apply, eq_comm]

def contractionCoefficient (m n : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * ((m + n).choose m : ℤ)

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Wick
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

open scoped BigOperators

variable (R : Type*) [CommRing R]

noncomputable def normalList (L : List (OneParticle R × OneParticle R)) :
    Fock R →ₗ[R] Fock R :=
  L.rec LinearMap.id fun a l n =>
    (createVector R a.1).comp n +
      (-1 : R) ^ l.length • n.comp (contractVector R a.2)

@[simp] theorem normalList_nil : normalList R [] = LinearMap.id := rfl

@[simp] theorem normalList_cons (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    normalList R (a :: L) x = createVector R a.1 (normalList R L x) +
      (-1 : R) ^ L.length • normalList R L (contractVector R a.2 x) := rfl

noncomputable def wickDerivative (v : OneParticle R)
    (L : List (OneParticle R × OneParticle R)) : Fock R →ₗ[R] Fock R :=
  L.rec 0 fun a l d =>
    coordinateDual R v a.1 • normalList R l -
      (createVector R a.1).comp d +
      (-1 : R) ^ l.length • d.comp (contractVector R a.2)

@[simp] theorem wickDerivative_nil (v : OneParticle R) :
    wickDerivative R v [] = 0 := rfl

@[simp] theorem wickDerivative_cons (v : OneParticle R)
    (a : OneParticle R × OneParticle R)
    (L : List (OneParticle R × OneParticle R)) (x : Fock R) :
    wickDerivative R v (a :: L) x =
      coordinateDual R v a.1 • normalList R L x -
        createVector R a.1 (wickDerivative R v L x) +
        (-1 : R) ^ L.length • wickDerivative R v L (contractVector R a.2 x) := rfl

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.Kernel
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.TwoColour

variable (R : Type*) [CommRing R]

noncomputable def left (i : ℕ) : Fock R := Fock.generator R (2 * i)

noncomputable def right (i : ℕ) : Fock R := Fock.generator R (2 * i + 1)

noncomputable def factor (i : ℕ) : Fock R := 1 + left R i * right R i

noncomputable def kernel : ℕ → Fock R
  | 0 => 1
  | N + 1 => factor R N * kernel N

@[simp] theorem kernel_zero : kernel R 0 = 1 := rfl

@[simp] theorem kernel_succ (N : ℕ) :
    kernel R (N + 1) = factor R N * kernel R N := rfl

theorem generator_swap (i j : ℕ) :
    Fock.generator R i * Fock.generator R j =
      -(Fock.generator R j * Fock.generator R i) :=
  eq_neg_iff_add_eq_zero.mpr (Fock.generator_anticommute R i j)

@[simp] theorem right_mul_factor (i : ℕ) : right R i * factor R i = right R i := by
  have h : right R i * (left R i * right R i) = 0 := by
    rw [← mul_assoc, right, left, generator_swap]
    simp only [neg_mul, mul_assoc, Fock.generator_sq, mul_zero, neg_zero]
  simp only [factor, mul_add, mul_one, h, add_zero]

noncomputable def leftVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ)) 1

noncomputable def rightVector (N : ℕ) (a : Fin N → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (2 * (i : ℕ) + 1) 1

noncomputable def colouredList (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    List (OneParticle R × OneParticle R) :=
  L.map fun a => (leftVector R N a.1, leftVector R N a.2)

noncomputable def colouredProduct (N : ℕ) (L : List ((Fin N → R) × (Fin N → R))) :
    Fock R :=
  (L.map fun a => ExteriorAlgebra.ι R (leftVector R N a.1) +
    ExteriorAlgebra.ι R (rightVector R N a.2)).prod

end Lemmata.FockCircuits.TwoColour

end

-- module Lemmata.FockCircuits.FiniteIdentity
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev Index (L : ℕ) := ↥((Finset.range L).powerset)

abbrev State (R : Type*) (L : ℕ) := Index L → R

def colourIndex (I J : Finset ℕ) : Finset (ℕ ⊕ₗ ℕ) :=
  I.image (fun i => toLex (Sum.inl i)) ∪ J.image (fun j => toLex (Sum.inr j))

def dualSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card * (I.card - 1) / 2)

def markCoefficient (W w : ℕ) (k : Fin W) : ℤ :=
  (-1) ^ (W + (k : ℕ) + 1) * (((W + w) / 2 - 1).choose k : ℤ)

variable (R : Type*) [CommRing R]

noncomputable def colourBasis :
    Module.Basis (Finset (ℕ ⊕ₗ ℕ)) R (Fock R) :=
  ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)).ExteriorAlgebra

noncomputable def substitution (L : ℕ) : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun m : ℕ =>
    TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
      TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R))

@[simp] theorem substitution_single (L m : ℕ) :
    substitution R L (Finsupp.single m 1) =
      TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R)) +
        TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)) := by
  simp [substitution]

noncomputable def sourceWord (L : ℕ) (I : Index L) :
    List ((Fin L → R) × (Fin L → R)) :=
  I.val.sort.map fun m =>
    ((fun k => (positiveCoefficient m k : R)), (fun k => (negativeCoefficient m k : R)))

noncomputable def realize (L : ℕ) : State R L →ₗ[R] Fock R where
  toFun v := ∑ I, v I • Fock.basis R I.val
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

@[simp] theorem realize_single (L : ℕ) (I : Index L) (c : R) :
    realize R L (Pi.single I c) = c • Fock.basis R I.val := by
  classical
  simp [realize, Pi.single_apply, eq_comm]

noncomputable def kernel (L : ℕ) (v : State R L) : Fock R :=
  ExteriorAlgebra.map (substitution R L) (realize R L v) * TwoColour.kernel R L

noncomputable def matrix (L : ℕ) (v : State R L) : Matrix (Index L) (Index L) R :=
  fun I J => (dualSign J.val : R) *
    (colourBasis R).repr (kernel R L v) (colourIndex I.val J.val)

noncomputable def diagonal (L : ℕ) (r : ℤ) (v : State R L) :
    Matrix (Index L) (Index L) R :=
  fun I J => if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = r then
    matrix R L v I J else 0

noncomputable def mark (L W : ℕ) (k : Fin W) : State R L →ₗ[R] State R L where
  toFun v I := (markCoefficient W (doubledEnergy I.val) k : R) * v I
  map_add' v w := by ext I; simp [mul_add]
  map_smul' c v := by ext I; simp [smul_eq_mul, mul_left_comm]

@[simp] theorem mark_apply (L W : ℕ) (k : Fin W) (v : State R L) (I : Index L) :
    mark R L W k v I = (markCoefficient W (doubledEnergy I.val) k : R) * v I := rfl

@[simp] theorem kernel_add (L : ℕ) (v w : State R L) :
    kernel R L (v + w) = kernel R L v + kernel R L w := by
  simp [kernel, add_mul]

@[simp] theorem matrix_add (L : ℕ) (v w : State R L) :
    matrix R L (v + w) = matrix R L v + matrix R L w := by
  ext I J
  simp [matrix, mul_add]

noncomputable def inversePrefix (d M : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range M, Polynomial.monomial j (((d + j).choose d : ℕ) : R)

@[simp] theorem inversePrefix_coeff (d M n : ℕ) :
    (inversePrefix R d M).coeff n = if n < M then ((d + n).choose d : R) else 0 := by
  classical
  simp [inversePrefix, Polynomial.coeff_monomial, eq_comm]

def UpperBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, i ≤ a

def LowerBound (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ i ∈ p.coeff.support, a ≤ i

@[simp] theorem upperBound_zero (a : ℤ) : UpperBound R 0 a := by
  simp [UpperBound]

@[simp] theorem lowerBound_zero (a : ℤ) : LowerBound R 0 a := by
  simp [LowerBound]

noncomputable def forwardMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient m k * positiveCoefficient n k : ℤ) : R) *
    LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def reverseMonomial (m n k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C ((negativeCoefficient n k * positiveCoefficient m k : ℤ) : R) *
    LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def forwardTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, forwardMonomial R m n k

noncomputable def reverseTail (L M m n : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.Ico L M, reverseMonomial R m n k

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelCoevaluation
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

@[simp] theorem colourBasis_empty : colourBasis R ∅ = 1 := by
  exact (Fock.exteriorBasis_eq_sorted_prod R _ ∅).trans (by simp)

noncomputable def leftParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun i : ℕ => Finsupp.single (2 * i) 1

noncomputable def leftInclusion : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (leftParticle R)

@[simp] theorem leftInclusion_generator (i : ℕ) :
    leftInclusion R (Fock.generator R i) = TwoColour.left R i := by
  simp [leftInclusion, leftParticle, Fock.generator, TwoColour.left]

noncomputable def pairedWord (I : Finset ℕ) : Fock R :=
  (I.sort.map fun i => TwoColour.left R i * TwoColour.right R i).prod

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelOperators
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

@[simp] theorem leftParticle_single (i : ℕ) (a : R) :
    leftParticle R (Finsupp.single i a) = a • Finsupp.single (2 * i) 1 := by
  simp [leftParticle]

noncomputable def finiteVector (L : ℕ) (a : Fin L → R) : OneParticle R :=
  ∑ i, a i • Finsupp.single (i : ℕ) (1 : R)

@[simp] theorem finiteVector_apply (L : ℕ) (a : Fin L → R) (i : Fin L) :
    finiteVector R L a i = a i := by
  simp [finiteVector, Finsupp.finsetSum_apply,
    Finsupp.single_apply, smul_eq_mul, Fin.val_inj]

@[simp] theorem leftInclusion_ι (v : OneParticle R) :
    leftInclusion R (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (leftParticle R v) :=
  ExteriorAlgebra.map_apply_ι _ _

noncomputable def plainList (L : ℕ)
    (S : List ((Fin L → R) × (Fin L → R))) : List (OneParticle R × OneParticle R) :=
  S.map fun a => (finiteVector R L a.1, finiteVector R L a.2)

@[simp] theorem kernel_smul (L : ℕ) (c : R) (v : State R L) :
    kernel R L (c • v) = c • kernel R L v := by
  simp only [kernel, map_smul, smul_mul_assoc]

@[simp] theorem matrix_smul (L : ℕ) (c : R) (v : State R L) :
    matrix R L (c • v) = c • matrix R L v := by
  ext I J
  simp only [matrix, kernel_smul, map_smul, Finsupp.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Partition
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits

def fullCutoff (H : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (H + 1)).powerset.filter fun I => doubledEnergy I ≤ 2 * H

def partitionSlice (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter fun I => doubledEnergy I = k

def partitionDimension (k : ℕ) : ℕ := (partitionSlice k).card

def stateCount (H : ℕ) : ℕ := (fullCutoff H).card

@[simp] theorem partitionDimension_zero : partitionDimension 0 = 1 := by
  rfl

@[simp] theorem mem_partitionSlice {k : ℕ} {I : Finset ℕ} :
    I ∈ partitionSlice k ↔ doubledEnergy I = k := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, h⟩
    intro i hi
    have hb := Finset.single_le_sum (f := fun j : ℕ => 2 * j + 1)
      (fun j _ => Nat.zero_le _) hi
    change 2 * i + 1 ≤ doubledEnergy I at hb
    exact Finset.mem_range.mpr (by omega)

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.KernelRectangle
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.KernelRectangle

noncomputable section

variable {R D E M X : Type*} [CommRing R] [Fintype D]
  [AddCommGroup M] [Module R M]

def projection (b : Module.Basis E R M) (index : D → E) : M →ₗ[R] M where
  toFun v := ∑ d, b.repr v (index d) • b (index d)
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem projection_apply (b : Module.Basis E R M) (index : D → E) (v : M) :
    projection b index v = ∑ d, b.repr v (index d) • b (index d) := rfl

@[simp] theorem projection_basis (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (d : D) :
    projection b index (b (index d)) = b (index d) := by
  classical
  simp only [projection_apply, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

@[simp] theorem repr_projection (b : Module.Basis E R M) (index : D → E)
    (hinj : Function.Injective index) (v : M) (d : D) :
    b.repr (projection b index v) (index d) = b.repr v (index d) := by
  classical
  simp only [projection_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply, hinj.eq_iff]
  simp

def coefficientMatrix (b : Module.Basis E R M) (index : D → E)
    (T : M →ₗ[R] M) (i j : D) : R := b.repr (T (b (index j))) (index i)

abbrev Index (U V : ℕ) := ↥(fullCutoff U) × ↥(fullCutoff V)

@[simp] theorem card_index (U V : ℕ) : Fintype.card (Index U V) = stateCount U * stateCount V := by
  simp only [Index, Fintype.card_prod, Fintype.card_coe, stateCount]

end

end Lemmata.FockCircuits.KernelRectangle

end

-- module Lemmata.FockCircuits.OperatorMatrix
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

def finiteProjection (L : ℕ) : Fock R →ₗ[R] Fock R :=
  KernelRectangle.projection (Fock.basis R) (fun I : Index L => I.val)

end

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Duality
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

open scoped BigOperators

noncomputable def rightParticle : OneParticle R →ₗ[R] OneParticle R :=
  Finsupp.linearCombination R fun n : ℕ =>
    if n % 2 = 1 then Finsupp.single (n / 2) (1 : R) else 0

noncomputable def rightProjection : Fock R →ₐ[R] Fock R :=
  ExteriorAlgebra.map (rightParticle R)

@[simp] theorem rightProjection_left (i : ℕ) :
    rightProjection R (TwoColour.left R i) = 0 := by
  simp [rightProjection, TwoColour.left, Fock.generator, rightParticle]

@[simp] theorem rightProjection_right (i : ℕ) :
    rightProjection R (TwoColour.right R i) = Fock.generator R i := by
  have hm : (2 * i + 1) % 2 = 1 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [rightProjection, TwoColour.right, Fock.generator, rightParticle, hm, hd]

@[simp] theorem rightProjection_kernel (L : ℕ) :
    rightProjection R (TwoColour.kernel R L) = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hm (x y : Fock R) : rightProjection R (x * y) =
        rightProjection R x * rightProjection R y := (rightProjection R).map_mul x y
    rw [TwoColour.kernel_succ, hm, ih]
    simp [TwoColour.factor]

@[simp] theorem rightParticle_leftVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.leftVector R L a) = 0 := by
  simp [TwoColour.leftVector, rightParticle]

@[simp] theorem rightParticle_rightVector (L : ℕ) (a : Fin L → R) :
    rightParticle R (TwoColour.rightVector R L a) = finiteVector R L a := by
  have hm (i : Fin L) : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  have hd (i : Fin L) : (2 * (i : ℕ) + 1) / 2 = i := by omega
  simp [TwoColour.rightVector, rightParticle, finiteVector, hm, hd]

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.PartialCancellation
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

def poleSum (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => p.1 + p.2 + 1).sum

@[simp] theorem poleSum_cons (p : ℕ × ℕ) (P : List (ℕ × ℕ)) :
    poleSum (p :: P) = p.1 + p.2 + 1 + poleSum P := rfl

noncomputable def pairConstant (p : ℕ × ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (Fock.contractionCoefficient p.1 p.2 : R)

noncomputable def clearedForward (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * forwardTail R 0 L p.1 p.2

noncomputable def clearedReverse (L : ℕ) (p : ℕ × ℕ) : LaurentPolynomial R :=
  ((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (p.1 + p.2 + 1) * reverseTail R 0 L p.1 p.2

def pairedLeftWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.1 + 1).sum

def pairedRightWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => 2 * p.2 + 1).sum

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.LaurentExterior
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

def DegreeBound (dir : ℤ) (p : LaurentPolynomial R) (a : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, dir * n ≤ a

@[simp] theorem degreeBound_zero (dir a : ℤ) : DegreeBound R dir 0 a := by
  simp [DegreeBound]

variable {ι M : Type*} [LinearOrder ι] [AddCommGroup M] [Module (LaurentPolynomial R) M]

def exteriorWeight (ω : ι → ℤ) (I : Finset ι) : ℤ := ∑ i ∈ I, ω i

def ExteriorBound (b : Module.Basis ι (LaurentPolynomial R) M) (dir : ℤ)
    (ω : ι → ℤ) (a : ℤ) (x : ExteriorAlgebra (LaurentPolynomial R) M) : Prop :=
  ∀ I, DegreeBound R dir (b.ExteriorAlgebra.repr x I) (exteriorWeight ω I + a)

@[simp] theorem exteriorBound_zero (b : Module.Basis ι (LaurentPolynomial R) M)
    (dir : ℤ) (ω : ι → ℤ) (a : ℤ) : ExteriorBound R b dir ω a 0 := by
  intro I
  simp

noncomputable def colourParticleBasis :
    Module.Basis (ℕ ⊕ₗ ℕ) (LaurentPolynomial R) (OneParticle (LaurentPolynomial R)) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ (LaurentPolynomial R)
    (OneParticle (LaurentPolynomial R))).reindex
      (Equiv.natSumNatEquivNat.symm.trans toLex)

def leftGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl n => 2 * (n : ℤ) + 1
  | Sum.inr _ => 0

def rightGrade (i : ℕ ⊕ₗ ℕ) : ℤ :=
  match ofLex i with
  | Sum.inl _ => 0
  | Sum.inr n => 2 * (n : ℤ) + 1

def SourceBound (a : ℤ) (x : Fock (LaurentPolynomial R)) : Prop :=
  ExteriorBound R (colourParticleBasis R) 1 leftGrade (-a) x ∧
    ExteriorBound R (colourParticleBasis R) (-1) rightGrade a x

noncomputable def scaledPositive (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (positiveCoefficient m k : R) * LaurentPolynomial.T (2 * ((k : ℤ) - m))

noncomputable def scaledNegative (m k : ℕ) : LaurentPolynomial R :=
  LaurentPolynomial.C (negativeCoefficient m k : R) * LaurentPolynomial.T (-2 * ((k : ℤ) + m + 1))

noncomputable def scaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L (fun k => scaledPositive R m k)) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L (fun k => scaledNegative R m k))

noncomputable def unscaledSymbol (L m : ℕ) : Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.leftVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι (LaurentPolynomial R)
      (TwoColour.rightVector (LaurentPolynomial R) L
        (fun k => LaurentPolynomial.C (negativeCoefficient m k : R)))

def sourceWeight (i : ℕ ⊕ ℕ) : ℤ :=
  match i with
  | Sum.inl m => 2 * (m : ℤ) + 1
  | Sum.inr _ => 0

noncomputable def sourceSymbol (L : ℕ) (i : ℕ ⊕ ℕ) : Fock (LaurentPolynomial R) :=
  match i with
  | Sum.inl m => scaledSymbol R L m
  | Sum.inr m => unscaledSymbol R L m

noncomputable def sourceCoefficients (L : ℕ) (i : ℕ ⊕ ℕ) :
    (Fin L → LaurentPolynomial R) × (Fin L → LaurentPolynomial R) :=
  match i with
  | Sum.inl m => (fun k => scaledPositive R m k, fun k => scaledNegative R m k)
  | Sum.inr m => (fun k => LaurentPolynomial.C (positiveCoefficient m k : R),
      fun k => LaurentPolynomial.C (negativeCoefficient m k : R))

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.KernelScaling
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

noncomputable def colourParticles : Module.Basis (ℕ ⊕ₗ ℕ) R (OneParticle R) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).reindex
    (Equiv.natSumNatEquivNat.symm.trans toLex)

def balanceGrade (i : ℕ ⊕ₗ ℕ) : ℤ := leftGrade i - rightGrade i

noncomputable def dilationParticleBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    OneParticle R →ₗ[R] OneParticle (LaurentPolynomial R) :=
  (colourParticles R).constr R
    (fun i => LaurentPolynomial.T (R := R) (ω i) • colourParticles (LaurentPolynomial R) i)

noncomputable def dilationBy (ω : (ℕ ⊕ₗ ℕ) → ℤ) :
    Fock R →ₐ[R] Fock (LaurentPolynomial R) :=
  ExteriorAlgebra.lift R
    ⟨((ExteriorAlgebra.ι (LaurentPolynomial R)).restrictScalars R).comp (dilationParticleBy R ω),
      fun m => ExteriorAlgebra.ι_sq_zero (R := LaurentPolynomial R) (dilationParticleBy R ω m)⟩

noncomputable abbrev dilation := dilationBy R balanceGrade

noncomputable def plainSymbol (L m : ℕ) : Fock R :=
  ExteriorAlgebra.ι R (TwoColour.leftVector R L (fun k => (positiveCoefficient m k : R))) +
    ExteriorAlgebra.ι R (TwoColour.rightVector R L (fun k => (negativeCoefficient m k : R)))

def wordWeight (A : List ℕ) : ℤ := (A.map fun m : ℕ => 2 * (m : ℤ) + 1).sum

@[simp] theorem wordWeight_cons (m : ℕ) (A : List ℕ) :
    wordWeight (m :: A) = 2 * (m : ℤ) + 1 + wordWeight A := rfl

noncomputable abbrev constantEmbedding := dilationBy R (fun _ => 0)

noncomputable def scaledMatrix (L : ℕ) (A : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => (dualSign J.val : LaurentPolynomial R) *
    (colourBasis (LaurentPolynomial R)).repr
      ((A.val.sort.map (scaledSymbol R L)).prod * TwoColour.kernel (LaurentPolynomial R) L)
      (colourIndex I.val J.val)

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Matching
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

structure Term (α : Type*) where
  sign : ℤ
  pairs : List (α × α)
  remaining : List α

variable {α : Type*}

def unmatched (a : α) (t : Term α) : Term α :=
  ⟨t.sign, t.pairs, a :: t.remaining⟩

@[simp] theorem unmatched_remaining (a : α) (t : Term α) :
    (unmatched a t).remaining = a :: t.remaining := rfl

def paired (a b : α) (s : ℕ) (t : Term α) : Term α :=
  ⟨(-1) ^ s * t.sign, (a, b) :: t.pairs, t.remaining⟩

@[simp] theorem paired_remaining (a b : α) (s : ℕ) (t : Term α) :
    (paired a b s t).remaining = t.remaining := rfl

def terms : List α → List α → List (Term α)
  | [], B => [⟨1, [], B⟩]
  | a :: A, B =>
    (terms A B).map (unmatched a) ++
      (List.ofFn fun j : Fin B.length =>
        (terms A (B.eraseIdx j)).map (paired a B[j] (A.length + (j : ℕ)))).flatten

def weight (ν : α → ℕ) (A : List α) : ℕ := (A.map fun a => 2 * ν a + 1).sum

def pole (ν : α → ℕ) (t : Term α) : ℕ :=
  (t.pairs.map fun p => ν p.1 + ν p.2 + 1).sum

@[simp] theorem pole_unmatched (ν : α → ℕ) (a : α) (t : Term α) :
    pole ν (unmatched a t) = pole ν t := rfl

@[simp] theorem pole_paired (ν : α → ℕ) (a b : α) (s : ℕ) (t : Term α) :
    pole ν (paired a b s t) = ν a + ν b + 1 + pole ν t := rfl

@[simp] theorem weight_nil (ν : α → ℕ) : weight ν [] = 0 := rfl

@[simp] theorem weight_cons (ν : α → ℕ) (a : α) (A : List α) :
    weight ν (a :: A) = 2 * ν a + 1 + weight ν A := rfl

variable (R : Type*) [CommRing R]

def coefficient (κ : α → α → R) (t : Term α) : R :=
  (t.sign : R) * (t.pairs.map fun p => κ p.1 p.2).prod

@[simp] theorem coefficient_unmatched (κ : α → α → R) (a : α) (t : Term α) :
    coefficient R κ (unmatched a t) = coefficient R κ t := rfl

@[simp] theorem coefficient_paired (κ : α → α → R) (a b : α) (s : ℕ) (t : Term α) :
    coefficient R κ (paired a b s t) =
      ((-1 : R) ^ s * κ a b) * coefficient R κ t := by
  simp [coefficient, paired, mul_assoc, mul_comm, mul_left_comm]

noncomputable def evaluate (κ : α → α → R) (u v : α → OneParticle R)
    (T : List (Term α)) (x : Fock R) : Fock R :=
  (T.map fun t => coefficient R κ t •
    Fock.normalList R (t.remaining.map fun a => (u a, v a)) x).sum

@[simp] theorem evaluate_nil (κ : α → α → R) (u v : α → OneParticle R) (x : Fock R) :
    evaluate R κ u v [] x = 0 := rfl

@[simp] theorem evaluate_cons (κ : α → α → R) (u v : α → OneParticle R)
    (t : Term α) (T : List (Term α)) (x : Fock R) :
    evaluate R κ u v (t :: T) x = coefficient R κ t •
      Fock.normalList R (t.remaining.map fun a => (u a, v a)) x +
        evaluate R κ u v T x := rfl

section ChangeForm

variable {M : Type*} [AddCommGroup M] [Module R M]

def alternatingPart (B : LinearMap.BilinForm R M) : LinearMap.BilinForm R M :=
  B - B.flip

@[simp] theorem alternatingPart_apply (B : LinearMap.BilinForm R M) (x y : M) :
    alternatingPart R B x y = B x y - B y x := rfl

variable {N : Type*} [AddCommGroup N] [Module R N]

def forwardForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  LinearMap.mk₂ R (fun x y => γ x.1 y.2)
    (by intro x x' y; simp)
    (by intro c x y; simp)
    (by intro x y y'; simp)
    (by intro c x y; simp)

def crossForm (γ : M →ₗ[R] N →ₗ[R] R) : LinearMap.BilinForm R (M × N) :=
  alternatingPart R (forwardForm R γ)

@[simp] theorem crossForm_apply (γ : M →ₗ[R] N →ₗ[R] R) (x y : M × N) :
    crossForm R γ x y = γ x.1 y.2 - γ y.1 x.2 := rfl

@[simp] theorem crossForm_left_right (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (x, 0) (0, y) = γ x y := by simp

@[simp] theorem crossForm_right_left (γ : M →ₗ[R] N →ₗ[R] R) (x : M) (y : N) :
    crossForm R γ (0, y) (x, 0) = -γ x y := by simp

@[simp] theorem crossForm_left_left (γ : M →ₗ[R] N →ₗ[R] R) (x y : M) :
    crossForm R γ (x, 0) (y, 0) = 0 := by simp

@[simp] theorem crossForm_right_right (γ : M →ₗ[R] N →ₗ[R] R) (x y : N) :
    crossForm R γ (0, x) (0, y) = 0 := by simp

theorem negative_form_zero (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    (-B).toQuadraticMap = (0 : QuadraticForm R M) - 0 := by
  rw [sub_self]
  apply LinearMap.BilinMap.toQuadraticMap_eq_zero.mpr
  intro x
  change -(B x x) = 0
  rw [hB x, neg_zero]

noncomputable def twist (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.changeForm (negative_form_zero R B hB)

@[simp] theorem twist_one (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    twist R B hB 1 = 1 := by
  unfold twist
  exact CliffordAlgebra.changeForm_one _

@[simp] theorem twist_ι (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (m : M) :
    twist R B hB (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R m := by
  unfold twist
  exact CliffordAlgebra.changeForm_ι _ _

end ChangeForm

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.NormalSymbol
section
set_option autoImplicit false

namespace Lemmata.FockCircuits.Fock

variable (R : Type*) [CommRing R]

noncomputable def creationLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (Algebra.lmul R (Fock R)).toLinearMap.comp (ExteriorAlgebra.ι R)

noncomputable def contractionLinear : OneParticle R →ₗ[R] Module.End R (Fock R) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (OneParticle R)))).comp
    (coordinateDual R)

@[simp] theorem creationLinear_apply (a : OneParticle R) :
    creationLinear R a = createVector R a := rfl

@[simp] theorem contractionLinear_apply (a : OneParticle R) :
    contractionLinear R a = contractVector R a := rfl

abbrev NormalPair := Module.End R (Fock R) × Module.End R (Fock R)

noncomputable def normalStep :
    (OneParticle R × OneParticle R) →ₗ[R] NormalPair R →ₗ[R] NormalPair R :=
  LinearMap.mk₂ R
    (fun a T => ((createVector R a.1).comp T.1 + T.2.comp (contractVector R a.2),
      -(createVector R a.1).comp T.2 - T.1.comp (contractVector R a.2)))
    (by
      intro a b T
      change ((creationLinear R (a.1 + b.1)).comp T.1 +
          T.2.comp (contractionLinear R (a.2 + b.2)),
        -(creationLinear R (a.1 + b.1)).comp T.2 -
          T.1.comp (contractionLinear R (a.2 + b.2))) = _
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add,
        creationLinear_apply, contractionLinear_apply, Prod.mk_add_mk]
      apply Prod.ext <;> module)
    (by
      intro c a T
      change ((creationLinear R (c • a.1)).comp T.1 +
          T.2.comp (contractionLinear R (c • a.2)),
        -(creationLinear R (c • a.1)).comp T.2 -
          T.1.comp (contractionLinear R (c • a.2))) = _
      simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
        creationLinear_apply, contractionLinear_apply, Prod.smul_mk,
        smul_add, smul_sub, smul_neg])
    (by
      intro a T U
      apply Prod.ext <;>
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp] <;>
        module)
    (by
      intro c a T
      apply Prod.ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul,
          LinearMap.smul_comp, smul_add, smul_sub, smul_neg])

theorem normalStep_square (a : OneParticle R × OneParticle R) (T : NormalPair R) :
    normalStep R a (normalStep R a T) = 0 := by
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    change createVector R a.1
        (createVector R a.1 (T.1 x) + T.2 (contractVector R a.2 x)) +
      (-createVector R a.1 (T.2 (contractVector R a.2 x)) -
        T.1 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_add, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module
  · apply LinearMap.ext
    intro x
    change -createVector R a.1
        (-createVector R a.1 (T.2 x) - T.1 (contractVector R a.2 x)) -
      (createVector R a.1 (T.1 (contractVector R a.2 x)) +
        T.2 (contractVector R a.2 (contractVector R a.2 x))) = 0
    rw [map_sub, map_neg, createVector_createVector_self,
      contractVector_contractVector_self, map_zero]
    module

noncomputable def normalPair :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] NormalPair R :=
  CliffordAlgebra.foldr (0 : QuadraticForm R (OneParticle R × OneParticle R))
    (normalStep R) (by intro a T; simpa using normalStep_square R a T)
    (LinearMap.id, LinearMap.id)

noncomputable def normalSymbol :
    ExteriorAlgebra R (OneParticle R × OneParticle R) →ₗ[R] Module.End R (Fock R) :=
  (LinearMap.fst R (Module.End R (Fock R)) (Module.End R (Fock R))).comp (normalPair R)

@[simp] theorem normalPair_one : normalPair R 1 = (LinearMap.id, LinearMap.id) := by
  unfold normalPair
  rw [CliffordAlgebra.foldr_one]

noncomputable def augmentation : Fock R →ₐ[R] R :=
  ExteriorAlgebra.algebraMapInv

@[simp] theorem augmentation_ι (v : OneParticle R) :
    augmentation R (ExteriorAlgebra.ι R v) = 0 := by
  simp only [augmentation, ExteriorAlgebra.algebraMapInv,
    ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply]

@[simp] theorem augmentation_createVector (v : OneParticle R) (x : Fock R) :
    augmentation R (createVector R v x) = 0 := by
  rw [createVector_apply, map_mul, augmentation_ι, zero_mul]

end Lemmata.FockCircuits.Fock

end

-- module Lemmata.FockCircuits.ExteriorMatching
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {α : Type*}

def word (x : α → M) (A : List α) : ExteriorAlgebra R M :=
  (A.map fun a => ExteriorAlgebra.ι R (x a)).prod

@[simp] theorem word_nil (x : α → M) : word R x [] = 1 := rfl

@[simp] theorem word_cons (x : α → M) (a : α) (A : List α) :
    word R x (a :: A) = ExteriorAlgebra.ι R (x a) * word R x A := rfl

def exteriorEvaluate (κ : α → α → R) (x : α → M) (T : List (Term α)) :
    ExteriorAlgebra R M :=
  (T.map fun t => coefficient R κ t • word R x t.remaining).sum

@[simp] theorem exteriorEvaluate_nil (κ : α → α → R) (x : α → M) :
    exteriorEvaluate R κ x [] = 0 := rfl

@[simp] theorem exteriorEvaluate_cons (κ : α → α → R) (x : α → M)
    (t : Term α) (T : List (Term α)) :
    exteriorEvaluate R κ x (t :: T) = coefficient R κ t • word R x t.remaining +
      exteriorEvaluate R κ x T := rfl

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.MatchingResidue
section
set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Lemmata.FockCircuits.Matching

variable (R : Type*) [CommRing R]

noncomputable def poleSelector (s : R) (d : ℕ) : Polynomial R →ₗ[R] R :=
  ∑ j ∈ Finset.range (d + 1), s ^ (d - j) • Polynomial.lcoeff R j

variable {α : Type*}

noncomputable def sourceNormalMap (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra R (α →₀ R) →ₗ[R] Module.End R (Fock R) :=
  (Fock.normalSymbol R).comp
    (ExteriorAlgebra.map (Finsupp.linearCombination R x)).toLinearMap

/-- Extend each source generator to polynomial coefficients, leaving its exterior factor
over the original ring. -/
noncomputable def sourceExteriorMap :
    ExteriorAlgebra (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) →ₐ[Polynomial R]
      Polynomial R ⊗[R] ExteriorAlgebra R (α →₀ R) := by
  let gen := (ExteriorAlgebra.ι R (M := α →₀ R)).baseChange (Polynomial R)
  have anti (x y : Polynomial R ⊗[R] (α →₀ R)) :
      gen x * gen y + gen y * gen x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul q b =>
        simp [gen, Algebra.TensorProduct.tmul_mul_tmul, mul_comm q p,
          ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap]
      | add y z hy hz =>
        rw [map_add, mul_add, add_mul, add_add_add_comm, hy, hz, add_zero]
    | add x z hx hz =>
      rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hz, add_zero]
  refine ExteriorAlgebra.lift _ ⟨gen, fun x ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p a => simp [gen, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, add_mul, hx, hy, zero_add, add_zero, anti]

noncomputable def residueMap (s : R) (d : ℕ) (x : α → OneParticle R × OneParticle R) :
    ExteriorAlgebra (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) →ₗ[R]
      Module.End R (Fock R) :=
  (TensorProduct.lid R (Module.End R (Fock R))).toLinearMap.comp
    ((TensorProduct.map (poleSelector R s d) (sourceNormalMap R x)).comp
      (LinearMap.restrictScalars R
        (sourceExteriorMap R (α := α)).toLinearMap))

noncomputable def extendedSource (i : α) : Polynomial R ⊗[R] (α →₀ R) :=
  (1 : Polynomial R) ⊗ₜ[R] Finsupp.single i 1

noncomputable def extendedBasis :
    Module.Basis α (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (Finsupp.basisSingleOne : Module.Basis α R (α →₀ R)).baseChange (Polynomial R)

@[simp] theorem extendedBasis_apply (i : α) :
    extendedBasis R i = extendedSource R i := by
  simp [extendedBasis, Module.Basis.baseChange_apply, extendedSource]

noncomputable def sourceForm (κ : α → α → Polynomial R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] (α →₀ R)) :=
  (extendedBasis R).constr (Polynomial R)
    (fun i => (extendedBasis R).constr (Polynomial R) (κ i))

@[simp] theorem sourceForm_apply (κ : α → α → Polynomial R) (i j : α) :
    sourceForm R κ (extendedSource R i) (extendedSource R j) = κ i j := by
  rw [← extendedBasis_apply, ← extendedBasis_apply]
  simp only [sourceForm, Module.Basis.constr_basis]

def crossGamma (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : R :=
  match i, j with
  | Sum.inl m, Sum.inr n => γ m n
  | Sum.inr n, Sum.inl m => -γ m n
  | _, _ => 0

def crossPole (i j : ℕ ⊕ ℕ) : ℕ :=
  Sum.elim id id i + Sum.elim id id j + 1

noncomputable def forwardPolynomial (γ : ℕ → ℕ → R) (i j : ℕ ⊕ ℕ) : Polynomial R :=
  match i, j with
  | Sum.inl m, Sum.inr n => Polynomial.monomial (m + n + 1) (γ m n)
  | _, _ => 0

noncomputable def commonForm (γ : ℕ → ℕ → R) :
    LinearMap.BilinForm (Polynomial R) (Polynomial R ⊗[R] ((ℕ ⊕ ℕ) →₀ R)) :=
  alternatingPart (Polynomial R) (sourceForm R (forwardPolynomial R γ))

noncomputable def selectedEvaluate (s : R) (d : ℕ) (γ : α → α → R)
    (p : α → α → ℕ) (x : α → OneParticle R × OneParticle R) (T : List (Term α)) :
    Module.End R (Fock R) :=
  (T.map fun t =>
    (if (t.pairs.map fun q => p q.1 q.2).sum ≤ d then
      s ^ (d - (t.pairs.map fun q => p q.1 q.2).sum) * coefficient R γ t else 0) •
        Fock.normalList R (t.remaining.map x)).sum

end Lemmata.FockCircuits.Matching

end

-- module Lemmata.FockCircuits.SignedKernel
section
set_option autoImplicit false

open scoped BigOperators

namespace Lemmata.FockCircuits.FiniteIdentity

abbrev SourceIndex := ℕ ⊕ ℕ

def derivative (i : SourceIndex) : ℕ := Sum.elim id id i

def leftSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl m => 2 * m + 1
  | Sum.inr _ => 0

def rightSourceWeight (i : SourceIndex) : ℕ :=
  match i with
  | Sum.inl _ => 0
  | Sum.inr m => 2 * m + 1

def sourceEnergy (A : List ℕ) : ℕ := Matching.weight id A

@[simp] theorem sourceEnergy_nil : sourceEnergy [] = 0 := rfl

@[simp] theorem sourceEnergy_cons (m : ℕ) (A : List ℕ) :
    sourceEnergy (m :: A) = 2 * m + 1 + sourceEnergy A := rfl

def IsCrossPair (p : SourceIndex × SourceIndex) : Prop :=
  (∃ m n, p = (Sum.inl m, Sum.inr n)) ∨ (∃ m n, p = (Sum.inr n, Sum.inl m))

def orientPair (p : SourceIndex × SourceIndex) : ℕ × ℕ :=
  match p.1, p.2 with
  | Sum.inr n, Sum.inl m => (m, n)
  | i, j => (derivative i, derivative j)

def orientedPairs (t : Matching.Term SourceIndex) : List (ℕ × ℕ) := t.pairs.map orientPair

variable (R : Type*) [CommRing R]

noncomputable def normalCoefficient (L : ℕ) (A : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (colourBasis (LaurentPolynomial R)).repr
    (Fock.normalList (LaurentPolynomial R)
      (TwoColour.colouredList (LaurentPolynomial R) L (A.map (sourceCoefficients R L)))
      (TwoColour.kernel (LaurentPolynomial R) L)) (colourIndex I J)

noncomputable def normalSource (L : ℕ) (i : SourceIndex) :
    OneParticle (LaurentPolynomial R) × OneParticle (LaurentPolynomial R) :=
  (TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).1,
    TwoColour.leftVector (LaurentPolynomial R) L (sourceCoefficients R L i).2)

noncomputable def kernelEntry (L : ℕ) (I J : Finset ℕ) :
    Module.End (LaurentPolynomial R) (Fock (LaurentPolynomial R)) →ₗ[LaurentPolynomial R]
      LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp
    ((colourBasis (LaurentPolynomial R)).repr.toLinearMap.comp
      (LinearMap.applyₗ (R := LaurentPolynomial R) (TwoColour.kernel (LaurentPolynomial R) L)))

noncomputable def commonTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (if poleSum (orientedPairs t) ≤ d then
    (LaurentPolynomial.T (R := R) 2 - 1) ^ (d - poleSum (orientedPairs t)) *
      Matching.coefficient (LaurentPolynomial R)
        (Matching.crossGamma (LaurentPolynomial R)
          (fun m n => (Fock.contractionCoefficient m n : LaurentPolynomial R))) t else 0) *
    normalCoefficient R L t.remaining I J

noncomputable def actualTerm (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    Matching.coefficient (LaurentPolynomial R)
      (fun i j => Fock.coordinateDual (LaurentPolynomial R)
        (normalSource R L i).2 (normalSource R L j).1) t *
    normalCoefficient R L t.remaining I J

noncomputable def reverseScalar (L d : ℕ) (t : Matching.Term SourceIndex) (I J : Finset ℕ) : R :=
  if t.remaining = [] then
    ((t.sign : R) * (colourBasis R).repr (TwoColour.kernel R L) (colourIndex I J)) *
      ((-1 : R) ^ d *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod)
  else 0

noncomputable def colourEntry (I J : Finset ℕ) :
    Fock (LaurentPolynomial R) →ₗ[LaurentPolynomial R] LaurentPolynomial R :=
  (Finsupp.lapply (colourIndex I J)).comp (colourBasis (LaurentPolynomial R)).repr.toLinearMap

noncomputable def productPolynomial (L d : ℕ) (A B : List SourceIndex) (I J : Finset ℕ) :
    LaurentPolynomial R :=
  (LaurentPolynomial.T (R := R) 2 - 1) ^ d * colourEntry R I J
    (Fock.normalList (LaurentPolynomial R) (A.map (normalSource R L))
      (Fock.normalList (LaurentPolynomial R) (B.map (normalSource R L))
        (TwoColour.kernel (LaurentPolynomial R) L)))

noncomputable def augmentationEntry : Module.End R (Fock R) →ₗ[R] R :=
  (Fock.augmentation R).toLinearMap.comp (LinearMap.applyₗ (R := R) (1 : Fock R))

noncomputable def fullMatchingSum (γ : SourceIndex → SourceIndex → R)
    (T : List (Matching.Term SourceIndex)) : R :=
  (T.map fun t => if t.remaining = [] then Matching.coefficient R γ t else 0).sum

noncomputable def vacuumSource (L : ℕ) (i : SourceIndex) : OneParticle R × OneParticle R :=
  match i with
  | Sum.inl m =>
    (finiteVector R L (fun k => (positiveCoefficient m k : R)),
      finiteVector R L (fun k => (negativeCoefficient m k : R)))
  | Sum.inr n => (Finsupp.single n 1, 0)

noncomputable def reverseFullSum (A B : List ℕ) : R :=
  ((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map fun t =>
    if t.remaining = [] then
      (t.sign : R) *
        ((orientedPairs t).map fun p => (Fock.contractionCoefficient p.2 p.1 : R)).prod
    else 0).sum

noncomputable def normalMatrix (L : ℕ) (S : List ((Fin L → R) × (Fin L → R))) :
    Matrix (Index L) (Index L) R :=
  fun I J => (Fock.basis R).repr
    (Fock.normalList R (plainList R L S) (Fock.basis R J.val)) I.val

noncomputable def constantMatrix (L : ℕ) (B : Index L) :
    Matrix (Index L) (Index L) (LaurentPolynomial R) :=
  fun I J => LaurentPolynomial.C (matrix R L (Pi.single B 1) I J)

end Lemmata.FockCircuits.FiniteIdentity

end

-- module Lemmata.FockCircuits.Laplace
section
set_option autoImplicit false

namespace Lemmata.FockCircuits

theorem weighted_exp_le_three
    (x q s t u L H : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u) :
    q * Real.exp (-t * x) ≤
      Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) +
      Real.exp (-t * L) * (if x ≤ H then q else 0) +
      Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
  have hlow : 0 ≤ Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  have hcut : 0 ≤ (if x ≤ H then q else 0) := by
    by_cases hx : x ≤ H
    · simpa [hx] using hq
    · simp [hx]
  have hmiddle : 0 ≤ Real.exp (-t * L) * (if x ≤ H then q else 0) :=
    mul_nonneg (Real.exp_nonneg _) hcut
  have hhigh : 0 ≤ Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  by_cases hxL : x ≤ L
  · have hexp : -t * x ≤ (u - t) * L + -u * x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxL)]
    have hbound :
        q * Real.exp (-t * x) ≤
          Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
      calc
        q * Real.exp (-t * x) ≤ q * Real.exp ((u - t) * L + -u * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
        _ = Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
          rw [Real.exp_add]
          ring
    linarith
  · by_cases hxH : x ≤ H
    · have hexp : -t * x ≤ -t * L := by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hxL))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-t * L) * (if x ≤ H then q else 0) := by
        rw [if_pos hxH]
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-t * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-t * L) * q := mul_comm _ _
      linarith
    · have hexp : -t * x ≤ -(t - s) * H + -s * x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hst)
          (sub_nonneg.mpr (le_of_not_ge hxH))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-(t - s) * H + -s * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
            rw [Real.exp_add]
            ring
      linarith

noncomputable def laplaceSeries (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' e : ℕ, q e * Real.exp (-t * (e : ℝ))

noncomputable def cumulativeWeight (q : ℕ → ℝ) (H : ℕ) : ℝ :=
  (Finset.range (H + 1)).sum q

theorem laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    laplaceSeries q t -
        Real.exp ((u - t) * L) * laplaceSeries q u -
        Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s ≤
      Real.exp (-t * L) * cumulativeWeight q H := by
  let qH : ℕ → ℝ := fun e => if e ≤ H then q e else 0
  have hzero : ∀ e ∉ Finset.range (H + 1), qH e = 0 := by
    intro e he
    have hnot : ¬e ≤ H := fun hle =>
      he (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [qH, if_neg hnot]
  have hsum_qH : Summable qH := summable_of_ne_finset_zero hzero
  have hqH_sum : (∑' e : ℕ, qH e) = cumulativeWeight q H := by
    rw [tsum_eq_sum (s := Finset.range (H + 1)) hzero]
    unfold cumulativeWeight
    apply Finset.sum_congr rfl
    intro e he
    simp only [qH, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp he))]
  have hpoint (e : ℕ) :
      q e * Real.exp (-t * (e : ℝ)) ≤
        Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
        Real.exp (-t * L) * qH e +
        Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))) := by
    simpa only [qH, Nat.cast_le] using
      weighted_exp_le_three (e : ℝ) (q e) s t u L (H : ℝ) (hq e) ht hst htu
  have hright :
      HasSum
        (fun e : ℕ =>
          Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
          Real.exp (-t * L) * qH e +
          Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))))
        (Real.exp ((u - t) * L) * laplaceSeries q u +
          Real.exp (-t * L) * (∑' e : ℕ, qH e) +
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
    exact ((hsum_u.hasSum.mul_left _).add (hsum_qH.hasSum.mul_left _)).add
      (hsum_s.hasSum.mul_left _)
  have hbound := hasSum_le hpoint hsum_t.hasSum hright
  rw [hqH_sum] at hbound
  change laplaceSeries q t ≤
    Real.exp ((u - t) * L) * laplaceSeries q u +
      Real.exp (-t * L) * cumulativeWeight q H +
      Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s at hbound
  linarith

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.Asymptotics
section
set_option autoImplicit false

namespace Lemmata.FockCircuits

open Filter
open scoped Topology

theorem cumulativeWeight_pos (q : ℕ → ℝ) (H : ℕ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) :
    0 < cumulativeWeight q H := by
  apply hq0.trans_le
  exact Finset.single_le_sum (fun e _ => hq e) (by simp)

theorem laplaceSeries_pos (q : ℕ → ℝ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    0 < laplaceSeries q t := by
  have h := hsum.le_tsum 0 fun e _ =>
    mul_nonneg (hq e) (Real.exp_nonneg _)
  apply hq0.trans_le
  simpa only [laplaceSeries, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    using h

theorem cumulativeWeight_le_exp_mul_laplaceSeries
    (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    cumulativeWeight q H ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
  have hpoint (e : ℕ) (he : e ∈ Finset.range (H + 1)) :
      q e ≤ Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) := by
    have heH : (e : ℝ) ≤ H := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp he)
    have heq : Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) =
        q e * Real.exp (t * ((H : ℝ) - e)) := by
      rw [show t * ((H : ℝ) - e) = t * (H : ℝ) + -t * (e : ℝ) by ring,
        Real.exp_add]
      ring
    rw [heq]
    have hexp : 1 ≤ Real.exp (t * ((H : ℝ) - e)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr heH))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hq e)
  calc
    cumulativeWeight q H ≤ (Finset.range (H + 1)).sum
        (fun e => Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ)))) :=
      Finset.sum_le_sum hpoint
    _ = Real.exp (t * (H : ℝ)) * (Finset.range (H + 1)).sum
        (fun e => q e * Real.exp (-t * (e : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hsum.sum_le_tsum _ fun e _ => mul_nonneg (hq e) (Real.exp_nonneg _)

theorem log_cumulativeWeight_le (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    Real.log (cumulativeWeight q H) ≤ t * (H : ℝ) + Real.log (laplaceSeries q t) := by
  have h := Real.log_le_log (cumulativeWeight_pos q H hq hq0)
    (cumulativeWeight_le_exp_mul_laplaceSeries q H t hq ht hsum)
  rwa [Real.log_mul (Real.exp_ne_zero _) (laplaceSeries_pos q t hq hq0 hsum).ne',
    Real.log_exp] at h

theorem exp_difference_tendsto_zero {α : Type*} {l : Filter α}
    {scale f g : α → ℝ} {A B : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B)) (hBA : B < A) :
    Tendsto (fun n => Real.exp (g n - f n)) l (𝓝 0) := by
  have hdiff := (hg.sub hf).neg_mul_atTop (sub_neg.mpr hBA) hscale
  have hd : Tendsto (fun n => g n - f n) l atBot := by
    refine hdiff.congr' ?_
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  exact Real.tendsto_exp_atBot.comp hd

theorem eventually_half_exp_le_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n) :
    ∀ᶠ n in l, Real.exp (f n) / 2 ≤ D n := by
  have hg0 := exp_difference_tendsto_zero hscale hf hg hBA
  have hh0 := exp_difference_tendsto_zero hscale hf hh hCA
  have hsmall : ∀ᶠ n in l,
      Real.exp (g n - f n) + Real.exp (h n - f n) < 1 / 2 := by
    exact (hg0.add hh0).eventually_lt_const (by norm_num)
  filter_upwards [hD, hsmall] with n hn hsmall
  have hprod (x : ℝ) : Real.exp x = Real.exp (f n) * Real.exp (x - f n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_lt_mul_of_pos_left hsmall (Real.exp_pos (f n))
  rw [mul_add, ← hprod (g n), ← hprod (h n)] at hmul
  linarith

theorem eventually_log_lower_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n)
    {a : ℝ} (ha : a < A) :
    ∀ᶠ n in l, a < Real.log (D n) / scale n := by
  have hhalf := eventually_half_exp_le_of_three_evaluations hscale hf hg hh hBA hCA hD
  have hlogscale : Tendsto (fun n => Real.log 2 / scale n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hnorm : Tendsto (fun n => (f n - Real.log 2) / scale n) l (𝓝 A) := by
    simpa only [sub_div, sub_zero] using hf.sub hlogscale
  filter_upwards [hhalf, hnorm.eventually_const_lt ha, hscale.eventually_gt_atTop 0]
    with n hn hnorm hnpos
  have hp : 0 < Real.exp (f n) / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hlog := Real.log_le_log hp hn
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  exact hnorm.trans_le (div_le_div_of_nonneg_right hlog hnpos.le)

theorem scaled_laplace_log_tendsto {α : Type*} {l : Filter α}
    (q : ℕ → ℝ) {scale : α → ℝ} {I c : ℝ}
    (hscale : Tendsto scale l atTop) (hc : 0 < c)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun n => Real.log (laplaceSeries q (c / scale n)) / scale n)
      l (𝓝 (I / c)) := by
  have ht : Tendsto (fun n => c / scale n) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hscale, ?_⟩
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    exact div_pos hc hn
  have h := (hZ.comp ht).div_const c
  refine h.congr' ?_
  filter_upwards [hscale.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp [hc.ne', hn.ne']

theorem exp_laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    Real.exp (t * L + Real.log (laplaceSeries q t)) -
        Real.exp (u * L + Real.log (laplaceSeries q u)) -
        Real.exp (t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s)) ≤
      cumulativeWeight q H := by
  have h := laplaceSeries_three_evaluations q H s t u L hq ht hst htu
    hsum_s hsum_t hsum_u
  have hs := laplaceSeries_pos q s hq hq0 hsum_s
  have htpos := laplaceSeries_pos q t hq hq0 hsum_t
  have hu := laplaceSeries_pos q u hq hq0 hsum_u
  calc
    _ = Real.exp (t * L) *
        (laplaceSeries q t - Real.exp ((u - t) * L) * laplaceSeries q u -
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
      rw [Real.exp_add, Real.exp_log htpos,
        Real.exp_add, Real.exp_log hu,
        Real.exp_add, Real.exp_log hs]
      rw [show u * L = t * L + (u - t) * L by ring,
        show t * L - (t - s) * (H : ℝ) = t * L + -(t - s) * (H : ℝ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (t * L) * (Real.exp (-t * L) * cumulativeWeight q H) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = cumulativeWeight q H := by
      rw [← mul_assoc, ← Real.exp_add]
      simp only [show t * L + -t * L = 0 by ring, Real.exp_zero, one_mul]

theorem normalized_energy_term (H : ℕ) (hH : 0 < H) (a : ℝ) :
    ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ) = a := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  calc
    _ = a * (H : ℝ) /
        (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    _ = a := by rw [Real.mul_self_sqrt (Nat.cast_nonneg H)]; field_simp [hHR]

theorem energy_laplace_log_tendsto
    (q : ℕ → ℝ) (a b I : ℝ) (hb : 0 < b)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ) +
        Real.log (laplaceSeries q (b / Real.sqrt (H : ℝ)))) / Real.sqrt (H : ℝ))
      atTop (𝓝 (a + I / b)) := by
  have hscale : Tendsto (fun H : ℕ => Real.sqrt (H : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ)) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    exact (normalized_energy_term H hH a).symm
  simpa only [add_div] using hterm.add (scaled_laplace_log_tendsto q hscale hb hZ)

theorem eventually_log_cumulativeWeight_lower
    (q : ℕ → ℝ) (c r : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c) (hr : 1 < r)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2)))
    {a : ℝ} (ha : a < c / r ^ 3 + c / r) :
    ∀ᶠ H : ℕ in atTop,
      a < Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ) := by
  let f : ℕ → ℝ := fun H =>
    ((c / r ^ 3) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r * c) / Real.sqrt (H : ℝ)))
  let g : ℕ → ℝ := fun H =>
    ((c / r ^ 2) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r ^ 2 * c) / Real.sqrt (H : ℝ)))
  let h : ℕ → ℝ := fun H =>
    ((c / r ^ 3 - r * c + c) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q (c / Real.sqrt (H : ℝ)))
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hrc : 0 < r * c := mul_pos hrpos hc
  have hr2c : 0 < r ^ 2 * c := mul_pos (pow_pos hrpos 2) hc
  have hf : Tendsto (fun H => f H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + c / r)) := by
    have hi : c ^ 2 / (r * c) = c / r := by field_simp [hrpos.ne', hc.ne']
    simpa only [f, hi] using energy_laplace_log_tendsto q (c / r ^ 3) (r * c)
      (c ^ 2) hrc hZ
  have hg : Tendsto (fun H => g H / Real.sqrt (H : ℝ))
      atTop (𝓝 (2 * c / r ^ 2)) := by
    have hi : c / r ^ 2 + c ^ 2 / (r ^ 2 * c) = 2 * c / r ^ 2 := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 2) (r ^ 2 * c) (c ^ 2) hr2c hZ
  have hh : Tendsto (fun H => h H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + 2 * c - r * c)) := by
    have hi : c / r ^ 3 - r * c + c + c ^ 2 / c =
        c / r ^ 3 + 2 * c - r * c := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 3 - r * c + c) c (c ^ 2) hc hZ
  have hgap1 : 2 * c / r ^ 2 < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - 2 * c / r ^ 2 = c * (r - 1) ^ 2 / r ^ 3 := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r ^ 3 :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) (pow_pos hrpos 3)
    linarith
  have hgap2 : c / r ^ 3 + 2 * c - r * c < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - (c / r ^ 3 + 2 * c - r * c) =
        c * (r - 1) ^ 2 / r := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) hrpos
    linarith
  have hD : ∀ᶠ H : ℕ in atTop,
      Real.exp (f H) - Real.exp (g H) - Real.exp (h H) ≤ cumulativeWeight q H := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    let s := c / Real.sqrt (H : ℝ)
    let t := (r * c) / Real.sqrt (H : ℝ)
    let u := (r ^ 2 * c) / Real.sqrt (H : ℝ)
    let L := (H : ℝ) / r ^ 4
    have hspos : 0 < s := div_pos hc hroot
    have htpos : 0 < t := div_pos hrc hroot
    have hupos : 0 < u := div_pos hr2c hroot
    have hst : s ≤ t := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have htu : t ≤ u := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have hfEq : f H = t * L + Real.log (laplaceSeries q t) := by
      dsimp [f, t, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hgEq : g H = u * L + Real.log (laplaceSeries q u) := by
      dsimp [g, u, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hhEq : h H = t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s) := by
      dsimp [h, t, s, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
      ring
    rw [hfEq, hgEq, hhEq]
    exact exp_laplaceSeries_three_evaluations q H s t u L hq hq0 htpos.le hst htu
      (hsum s hspos) (hsum t htpos) (hsum u hupos)
  exact eventually_log_lower_of_three_evaluations
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hf hg hh hgap1 hgap2 hD ha

theorem log_cumulativeWeight_tendsto
    (q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2))) :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ)) atTop (𝓝 (2 * c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ => c / r ^ 3 + c / r)
        (𝓝[>] (1 : ℝ)) (𝓝 (2 * c)) := by
      simpa only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply,
        one_pow, div_one, two_mul] using
        (tendsto_const_nhds.div (hid.pow 3) (by norm_num)).add
          (tendsto_const_nhds.div hid (by norm_num))
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, har⟩ := (hrpos.and (hlim.eventually_const_lt ha)).exists
    exact eventually_log_cumulativeWeight_lower q c r hq hq0 hc hr hsum hZ har
  · intro b hb
    have hi : c + c ^ 2 / c = 2 * c := by field_simp [hc.ne']; ring
    have hlim := energy_laplace_log_tendsto q c c (c ^ 2) hc hZ
    rw [hi] at hlim
    filter_upwards [hlim.eventually_lt_const hb, eventually_gt_atTop (0 : ℕ)]
      with H hlim hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    have ht : 0 < c / Real.sqrt (H : ℝ) := div_pos hc hroot
    have hle := log_cumulativeWeight_le q H (c / Real.sqrt (H : ℝ)) hq hq0 ht.le
      (hsum _ ht)
    exact (div_le_div_of_nonneg_right hle hroot.le).trans_lt hlim

end Lemmata.FockCircuits

end

-- module Lemmata.FockCircuits.PartitionAnalysis
section
set_option autoImplicit false

open scoped BigOperators Topology

namespace Lemmata.FockCircuits

open Filter MeasureTheory Set

noncomputable def fermionLog (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem fermionLog_pos (x : ℝ) : 0 < fermionLog x := by
  apply Real.log_pos
  linarith [Real.exp_pos (-x)]

theorem fermionLog_nonneg (x : ℝ) : 0 ≤ fermionLog x := (fermionLog_pos x).le

theorem fermionLog_le_exp (x : ℝ) : fermionLog x ≤ Real.exp (-x) := by
  have h := Real.log_le_sub_one_of_pos
    (by linarith [Real.exp_pos (-x)] : 0 < 1 + Real.exp (-x))
  dsimp [fermionLog]
  linarith

theorem fermionLog_antitone : Antitone fermionLog := by
  intro x y hxy
  apply Real.log_le_log (by linarith [Real.exp_pos (-y)])
  linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]

theorem continuous_fermionLog : Continuous fermionLog := by
  unfold fermionLog
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    (fun x => by
      simp only [Pi.add_apply, Function.comp_apply]
      linarith [Real.exp_pos (-x)])

theorem summable_odd_exp (t : ℝ) (ht : 0 < t) :
    Summable fun i : ℕ => Real.exp (-t * (2 * i + 1 : ℕ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-2 * t))
    (Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0))
  apply (hg.mul_left (Real.exp (-t))).congr
  intro i
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem finite_exp_product (t : ℝ) (I : Finset ℕ) :
    (∏ i ∈ I, Real.exp (-t * (2 * i + 1 : ℕ))) =
      Real.exp (-t * doubledEnergy I) := by
  rw [← Real.exp_sum]
  congr 1
  simp [doubledEnergy, Finset.mul_sum]

theorem summable_partition_states (t : ℝ) (ht : 0 < t) :
    Summable fun I : Finset ℕ => Real.exp (-t * doubledEnergy I) := by
  apply (summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ)))
    (summable_odd_exp t ht)).congr
  exact finite_exp_product t

theorem partition_energy_fiber_sum (k : ℕ) (t : ℝ) :
    (∑' I : doubledEnergy ⁻¹' {k}, Real.exp (-t * doubledEnergy I.val)) =
      (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have hset : doubledEnergy ⁻¹' {k} = (partitionSlice k : Set (Finset ℕ)) := by
    ext I
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, mem_partitionSlice]
  rw [hset]
  calc
    (∑' I : (partitionSlice k : Set (Finset ℕ)), Real.exp (-t * doubledEnergy I.val)) =
        ∑ I ∈ partitionSlice k, Real.exp (-t * doubledEnergy I) :=
      Finset.tsum_subtype' (partitionSlice k)
        (fun I : Finset ℕ => Real.exp (-t * doubledEnergy I))
    _ = ∑ _I ∈ partitionSlice k, Real.exp (-t * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [mem_partitionSlice.mp hI]
    _ = (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, partitionDimension]

theorem summable_partition_laplace (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ => (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have h := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  exact (h.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)).summable

theorem log_partition_laplace (t : ℝ) (ht : 0 < t) :
    Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) =
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
  have hprod := summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ))) (summable_odd_exp t ht)
  have hgroup := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  have hgroup' := hgroup.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)
  have heuler : (∏' i : ℕ, (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) =
      ∑' I : Finset ℕ, Real.exp (-t * doubledEnergy I) := by
    rw [tprod_one_add hprod]
    exact tsum_congr (finite_exp_product t)
  have hlogs := Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hlogproduct := Real.rexp_tsum_eq_tprod
    (fun i : ℕ => by linarith [Real.exp_pos (-t * (2 * i + 1 : ℕ))]) hlogs
  have hseries : laplaceSeries (fun k => (partitionDimension k : ℝ)) t =
      Real.exp (∑' i : ℕ, Real.log (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) := by
    exact hgroup'.tsum_eq.trans (heuler.symm.trans hlogproduct.symm)
  rw [hseries, Real.log_exp]
  apply tsum_congr
  intro i
  simp only [fermionLog, neg_mul]

theorem integrableOn_fermionLog : IntegrableOn fermionLog (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    continuous_fermionLog.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fermionLog_nonneg x)]
    exact fermionLog_le_exp x

noncomputable def fermionIntegral : ℝ := ∫ x in Ioi (0 : ℝ), fermionLog x

theorem fermionIntegral_pos : 0 < fermionIntegral := by
  apply (integral_pos_iff_support_of_nonneg fermionLog_nonneg integrableOn_fermionLog).mpr
  have hs : Function.support fermionLog = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    change fermionLog x ≠ 0
    exact (fermionLog_pos x).ne'
  rw [hs]
  simp

theorem fermionLog_sum_bounds (t : ℝ) (ht : 0 < t) :
    fermionIntegral / (2 * t) - fermionLog 0 ≤
        ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) ∧
      (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
        fermionIntegral / (2 * t) + fermionLog 0 := by
  let f : ℝ → ℝ := fun x => fermionLog ((2 * t) * x)
  have h2t : 0 < 2 * t := by positivity
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact fermionLog_antitone (mul_le_mul_of_nonneg_left hxy h2t.le)
  have hint : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff fermionLog 0 h2t).mpr
    simpa only [mul_zero] using integrableOn_fermionLog
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x _ => fermionLog_nonneg _
  have hsum : Summable fun i : ℕ => f (i : ℝ) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonneg
  have hsum_shift : Summable fun i : ℕ => f ((i + 1 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_odd : Summable fun i : ℕ => fermionLog (t * (2 * i + 1 : ℕ)) := by
    simpa only [fermionLog, neg_mul] using
      Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hInt : (∫ x in Ioi (0 : ℝ), f x) = fermionIntegral / (2 * t) := by
    simpa only [f, mul_zero, zero_mul, smul_eq_mul, fermionIntegral, div_eq_mul_inv, mul_comm]
      using integral_comp_mul_left_Ioi fermionLog 0 h2t
  have hupper := hanti.tsum_le_integral hint hnonneg
  have hlower := hanti.integral_le_tsum hsum hnonneg
  rw [hInt] at hupper hlower
  have hOddUpper : (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
      ∑' i : ℕ, f (i : ℝ) := by
    apply hsum_odd.tsum_le_tsum _ hsum
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hOddLower : (∑' i : ℕ, f ((i + 1 : ℕ) : ℝ)) ≤
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
    apply hsum_shift.tsum_le_tsum _ hsum_odd
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hshift := hsum.tsum_eq_zero_add
  have hf0 : f 0 = fermionLog 0 := by simp only [f, mul_zero]
  rw [hf0] at hupper
  simp only [Nat.cast_zero, hf0] at hshift
  constructor <;> linarith

theorem partition_laplace_log_error (t : ℝ) (ht : 0 < t) :
    |t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) -
      fermionIntegral / 2| ≤ t * Real.log 2 := by
  obtain ⟨hlower, hupper⟩ := fermionLog_sum_bounds t ht
  have hlog : fermionLog 0 = Real.log 2 := by norm_num [fermionLog]
  rw [hlog] at hlower hupper
  have hlo := mul_le_mul_of_nonneg_left hlower ht.le
  have hhi := mul_le_mul_of_nonneg_left hupper ht.le
  have hInt : t * (fermionIntegral / (2 * t)) = fermionIntegral / 2 := by
    field_simp [ht.ne']
  rw [mul_sub, hInt] at hlo
  rw [mul_add, hInt] at hhi
  rw [log_partition_laplace t ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem partition_laplace_log_tendsto :
    Tendsto (fun t : ℝ =>
      t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t))
      (𝓝[>] 0) (𝓝 (fermionIntegral / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (Real.log 2)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hzero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Real.norm_eq_abs] using partition_laplace_log_error t ht

theorem partition_cumulative_log_tendsto :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight (fun k => (partitionDimension k : ℝ)) H) /
        Real.sqrt (H : ℝ)) atTop (𝓝 (2 * Real.sqrt (fermionIntegral / 2))) := by
  have hI : 0 < fermionIntegral / 2 := div_pos fermionIntegral_pos (by norm_num)
  apply log_cumulativeWeight_tendsto (fun k => (partitionDimension k : ℝ))
    (Real.sqrt (fermionIntegral / 2)) (fun k => Nat.cast_nonneg _) (by simp)
    (Real.sqrt_pos.mpr hI) summable_partition_laplace
  simpa only [Real.sq_sqrt hI.le] using partition_laplace_log_tendsto

end Lemmata.FockCircuits

end

-- OAI.Computability.RationalHitting.StackLanguage
section

namespace OAI

namespace RationalHitting.TMTime
open Turing

lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

end OneToZero
end RationalHitting.TMTime

namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

/-- Exact big-step correctness in real TM2 steps, with no unbounded internal
state or alphabet. -/
theorem eval_compiles {p : Program K} {s v : Store K} {t : ℕ}
    (h : Eval p s v t) (main : Program K) (ps : List (Program K)) :
    exec (TM2.step (machine main)) t (cfg (p::ps) s) = some (cfg ps v) := by
  induction h generalizing ps with
  | skip s => rfl
  | push k b s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | drop k s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | transfer a b s =>
    cases hh : s a with
    | nil => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
    | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
  | @seq p q s u v t w hp hq ihp ihq =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.seq p q::ps) s) =
        some (cfg (p::q::ps) s) := by rfl
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (q::ps)) (ihq ps))
  | @branchNone k p q r s v t hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (p::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchFalse k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (q::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchTrue k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (r::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @whileNil k p s hh =>
    simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
  | @whileCons k p s u v t w hh hp hw ihp ihw =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.loop k p::ps) s) =
        some (cfg (p::.loop k p::ps) s) := by
      cases hv : s k with
      | nil => exact (hh hv).elim
      | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hv]
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (.loop k p::ps)) (ihw ps))

/-- Entry and halting are one actual macrostep apiece. -/
theorem complete_run {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t) :
    exec (TM2.step (machine p)) (t+2) ⟨some none,none,s⟩ = some ⟨none,none,v⟩ := by
  have he : exec (TM2.step (machine p)) 1 ⟨some none,none,s⟩ = some (cfg [p] s) := rfl
  have hf : exec (TM2.step (machine p)) 1 (cfg [] v) = some ⟨none,none,v⟩ := rfl
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    exec_trans he (exec_trans (eval_compiles h p []) hf)

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.VPVNP.CompressionParameters
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Number of compressor blocks used in §12. -/
noncomputable def blockCount (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * Real.logb 2 n⌋₊

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralLocalizationRational
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A commutative ring in which positive natural numbers are units is a
rational algebra by the universal property of the localization of `ℤ`. -/
@[instance_reducible]
noncomputable def ratAlgebraOfUnits (A : Type*) [CommRing A]
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) : Algebra ℚ A := by
  refine (IsLocalization.lift (S := ℚ) (M := Submonoid.pos ℤ)
    (g := Int.castRingHom A) ?_).toAlgebra
  intro x
  have hx : 0 < x.val := x.property
  have hnat := hunit x.val.toNat (by omega)
  change IsUnit (x.val : A)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hx.le] at hnat

/-- Clearing the positive denominator of a nonnegative rational in any
rational algebra gives its natural numerator. -/
theorem den_mul_algebraMap_eq_num_toNat (A : Type*) [CommRing A] [Algebra ℚ A]
    (q : ℚ) (hq : 0 ≤ q) :
    (q.den : A) * algebraMap ℚ A q = (q.num.toNat : A) := by
  have h := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
  simp only [map_mul, map_natCast, map_intCast] at h
  rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact h

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.Procedures
section

namespace OAI

namespace RationalHitting

namespace TimeBound

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

attribute [instance] Procedure.finite Procedure.decEq

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Epochs in the shortening and packing procedure. -/
noncomputable def epochs (τ : ℝ) (n : ℕ) : ℕ := VPVNP.Compression.blockCount τ n

/-- Equation (7.1), with pack multiplicity `K` and initial batch `⌊n^α⌋`. -/
noncomputable def teams (α τ : ℝ) (K n : ℕ) : ℕ := width n α * K ^ epochs τ n

/-- Allowed bit-network volume in (7.2). -/
noncomputable def volume (τ : ℝ) (r n : ℕ) : ℝ := r * (n : ℝ) ^ (1 + τ / 20)

/-- External communication budget in (7.2), with `ξ = τ/5`. -/
noncomputable def exterior (ξ : ℝ) (r n : ℕ) : ℕ := r * width n (1 - ξ)

/-- A bound for any multiplicative growth factor after the rounded number of epochs. -/
theorem epoch_growth_le {k τ e : ℝ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (he : τ * Real.logb 2 k ≤ e) : k ^ epochs τ n ≤ (n : ℝ) ^ e := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  rw [epochs, VPVNP.Compression.blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ k ^ (τ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hk
      (Nat.floor_le (mul_nonneg hτ (Real.logb_nonneg (by norm_num) hn')))
    _ = (n : ℝ) ^ (τ * Real.logb 2 k) := by
      nth_rw 1 [← Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (zero_lt_one.trans_le hk)]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        show Real.logb 2 k * (τ * Real.logb 2 n) = Real.logb 2 n * (τ * Real.logb 2 k) by ring,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' he

/-- The number of teams is at most `n^(2α)` even with the integer roundings. -/
theorem teams_le {α τ : ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (hα : τ * Real.logb 2 K ≤ α) :
    (teams α τ K n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  rw [teams, width, Nat.cast_mul, Nat.cast_pow, two_mul, Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))]
  exact mul_le_mul (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    (epoch_growth_le (by exact_mod_cast hK) hn hτ hα) (by positivity) (by positivity)

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireTensor
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

/-- A scalar for every simultaneous choice of one basis index at each party. -/
abbrev Array (k : Type u) {J : Type v} (B : J → Type w) := ((j : J) → B j) → k

/-- A tensor given by its entries in a finite basis at each party. -/
structure Tensor (k : Type u) (J : Type v) where
  /-- The basis-index type for the tensor factor at each party. -/
  Basis : J → Type w
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- The coefficients of the tensor in the specified product basis. -/
  coeff : Array k Basis

attribute [instance] Tensor.finiteBasis

variable {k : Type u} {J : Type v}

/-- Apply a linear map at each party, contracting its old index against the
corresponding column of the matrix. -/
noncomputable def applyLocal [Fintype J] [CommSemiring k] {B : J → Type*} {C : J → Type*}
    [∀ j, Fintype (B j)] (L : ∀ j, C j → B j → k) (T : Array k B) : Array k C := by
  classical exact fun c ↦ ∑ b, (∏ j, L j (c j) (b j)) * T b

/-- The tensor restriction preorder, oriented from supply to demand. -/
def Restricts [Fintype J] [CommSemiring k] (Y : Tensor.{u,v,w} k J) (X : Tensor.{u,v,w'} k J) : Prop :=
  ∃ L : ∀ j, X.Basis j → Y.Basis j → k, applyLocal L Y.coeff = X.coeff

/-- Product with parallel factors regrouped at each party. -/
def tensorProduct [Mul k] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j × U.Basis j
  finiteBasis _ := inferInstance
  coeff p := T.coeff (fun j ↦ (p j).1) * U.coeff (fun j ↦ (p j).2)

/-- The simple unit tensor with singleton bases. -/
def unit [One k] : Tensor.{u,v,w} k J where
  Basis _ := PUnit
  finiteBasis _ := inferInstance
  coeff _ := 1

/-- The all-parties equality tensor. -/
noncomputable def diagonal [Zero k] [One k] (I : Type w) [Fintype I] : Tensor k J where
  Basis _ := I
  finiteBasis _ := inferInstance
  coeff x := by classical exact if ∃ i, ∀ j, x j = i then 1 else 0

/-- The direct sum includes the first array in the left block and the second
array in the right block. The coefficient vanishes on every mixed block. -/
noncomputable def directSum [Fintype J] [CommSemiring k]
    (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j ⊕ U.Basis j
  finiteBasis _ := inferInstance
  coeff := by
    classical
    exact applyLocal (fun _ i b ↦ if i = Sum.inl b then 1 else 0) T.coeff +
      applyLocal (fun _ i b ↦ if i = Sum.inr b then 1 else 0) U.coeff

/-- A wire has one endpoint index at `a`, one at `b`, and trivial factors at
other parties. The proof-indexed functions keep both local factors even when
the two endpoints coincide. -/
noncomputable def wire [Zero k] [One k] (a b : J) (I : Type w) [Fintype I] : Tensor k J where
  Basis j := (j = a → I) × (j = b → I)
  finiteBasis j := by classical exact inferInstance
  coeff x := by classical exact if (x a).1 rfl = (x b).2 rfl then 1 else 0

section Restrictions

variable [Fintype J] [CommSemiring k]

/-- Selecting one old coordinate at each party pulls back the coefficient array. -/
theorem applyLocal_pullback {B C : J → Type*} [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] (f : ∀ j, C j → B j) (T : Array k B) :
    applyLocal (fun j c b ↦ if f j c = b then 1 else 0) T =
      fun c ↦ T (fun j ↦ f j (c j)) := by
  classical
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

theorem applyLocal_id {B : J → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (T : Array k B) :
    applyLocal (fun _ c b ↦ if c = b then 1 else 0) T = T :=
  applyLocal_pullback (fun _ ↦ id) T

/-- Composing two local restrictions multiplies the matrices at each party. -/
theorem applyLocal_comp {A B C : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (M : ∀ j, C j → B j → k) (L : ∀ j, B j → A j → k) (T : Array k A) :
    applyLocal M (applyLocal L T) =
      applyLocal (fun j c a ↦ ∑ b, M j c b * L j b a) T := by
  classical
  funext c
  simp only [applyLocal, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restricts.refl (T : Tensor k J) : Restricts T T := by
  classical
  exact ⟨_, applyLocal_id T.coeff⟩

theorem Restricts.trans {T U V : Tensor k J} (hTU : Restricts T U) (hUV : Restricts U V) :
    Restricts T V := by
  obtain ⟨L, hL⟩ := hTU
  obtain ⟨M, hM⟩ := hUV
  exact ⟨_, (applyLocal_comp M L T.coeff).symm.trans (by rw [hL, hM])⟩

/-- Relabeling the finite bases at every party gives mutual local restrictions. -/
theorem restricts_of_reindex {T U : Tensor k J} (e : ∀ j, U.Basis j ≃ T.Basis j)
    (h : ∀ c, U.coeff c = T.coeff (fun j ↦ e j (c j))) :
    Restricts T U ∧ Restricts U T := by
  classical
  constructor
  · exact ⟨_, (applyLocal_pullback (fun j ↦ e j) T.coeff).trans (funext h).symm⟩
  · refine ⟨_, (applyLocal_pullback (fun j ↦ (e j).symm) U.coeff).trans ?_⟩
    funext b
    simp [h]

end Restrictions

section Products

variable [Fintype J] [CommSemiring k]

/-- Independent restrictions of two tensors combine after the parallel local
factors are regrouped, by taking their Kronecker products at each party. -/
theorem Restricts.tensorProduct {T T' U U' : Tensor k J} (hT : Restricts T T')
    (hU : Restricts U U') : Restricts (tensorProduct T U) (tensorProduct T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  refine ⟨fun j p q ↦ L j p.1 q.1 * M j p.2 q.2, ?_⟩
  funext c
  let f (b : ∀ j, T.Basis j) := (∏ j, L j (c j).1 (b j)) * T.coeff b
  let g (b : ∀ j, U.Basis j) := (∏ j, M j (c j).2 (b j)) * U.coeff b
  change (∑ b : ∀ j, T.Basis j × U.Basis j,
    (∏ j, L j (c j).1 (b j).1 * M j (c j).2 (b j).2) *
      (T.coeff (fun j ↦ (b j).1) * U.coeff (fun j ↦ (b j).2))) =
    T'.coeff (fun j ↦ (c j).1) * U'.coeff (fun j ↦ (c j).2)
  rw [← hL, ← hM]
  change _ = (∑ b, f b) * ∑ b, g b
  calc
    _ = ∑ p : (∀ j, T.Basis j) × (∀ j, U.Basis j), f p.1 * g p.2 := by
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J T.Basis U.Basis)
      intro b
      rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Products

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Coefficients on the first block of the direct sum. -/
theorem directSum_coeff_inl [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inl (x j)) = T.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Coefficients on the second block of the direct sum. -/
theorem directSum_coeff_inr [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → U.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inr (x j)) = U.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- An entry using the left block at one party and the right block at another is zero. -/
theorem directSum_coeff_mixed (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j ⊕ U.Basis j) {a b : J} {i : T.Basis a} {l : U.Basis b}
    (ha : x a = Sum.inl i) (hb : x b = Sum.inr l) :
    (directSum T U).coeff x = 0 := by
  classical
  have hleft (y : (j : J) → T.Basis j) : ¬ ∀ j, x j = Sum.inl (y j) := by
    intro h
    simpa [hb] using h b
  have hright (y : (j : J) → U.Basis j) : ¬ ∀ j, x j = Sum.inr (y j) := by
    intro h
    simpa [ha] using h a
  simp [directSum, applyLocal, Fintype.prod_boole, hleft, hright]

/-- A local map on a direct sum acts separately on the two blocks, after which
the resulting arrays are added in the ordinary sense. -/
theorem applyLocal_directSum {C : J → Type*} (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k J) (L : ∀ j, C j → (T.Basis j ⊕ U.Basis j) → k) :
    applyLocal L (directSum T U).coeff =
      applyLocal (fun j c b ↦ L j c (.inl b)) T.coeff +
      applyLocal (fun j c b ↦ L j c (.inr b)) U.coeff := by
  classical
  funext c
  simp only [directSum, applyLocal, Pi.add_apply, Fintype.prod_boole, ite_mul,
    one_mul, zero_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro x hx <;>
    simp [← funext_iff]

end DirectSum

/-- Local restrictions on the two summands act independently on the corresponding
blocks at each party. -/
theorem directSum_restricts [Fintype J] [CommSemiring k]
    {T : Tensor k J} {U : Tensor k J} {T' : Tensor k J} {U' : Tensor k J} (hT : Restricts T T') (hU : Restricts U U') :
    Restricts (directSum T U) (directSum T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  let K (j : J) (c : T'.Basis j ⊕ U'.Basis j) (b : T.Basis j ⊕ U.Basis j) : k :=
    match c, b with
    | .inl x, .inl y => L j x y
    | .inr x, .inr y => M j x y
    | _, _ => 0
  refine ⟨K, (applyLocal_directSum (C := fun j ↦ T'.Basis j ⊕ U'.Basis j) T U K).trans ?_⟩
  simp only [directSum, ← hL, ← hM, applyLocal_comp]
  congr 1
  · apply congrArg (fun m ↦ applyLocal m T.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]
  · apply congrArg (fun m ↦ applyLocal m U.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]

section Summand
variable [Fintype J] [CommSemiring k] [Nonempty J]

/-- Projection onto the first coordinate block restricts a direct sum to its first summand. -/
theorem directSum_restricts_left (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) T := by
  classical
  let L (j : J) (c : T.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun b ↦ if c = b then 1 else 0) (fun _ ↦ 0)
  refine ⟨L, (applyLocal_directSum (C := T.Basis) T U L).trans ?_⟩
  change applyLocal (fun j (c x : T.Basis j) ↦ if c = x then 1 else 0) T.coeff +
      applyLocal (fun _ _ _ ↦ 0) U.coeff = T.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end Summand

/-- Move the factors indexed by `R` to the prescribed parties, grouping all
factors at the same party into one local basis. -/
noncomputable def placedTensor {R : Type*} [Fintype R] (place : R → J) (B : R → Type w)
    [∀ r, Fintype (B r)] (T : Array k B) : Tensor k J where
  Basis j := (r : R) → j = place r → B r
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun r ↦ x (place r) r rfl)

/-- The tensor enforcing equality of the indices at both ends of every edge.
The local basis lists its incoming and outgoing endpoint indices separately. -/
noncomputable def wireNetwork [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] : Tensor k J where
  Basis j := ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)
  finiteBasis _ := by classical exact inferInstance
  coeff x := by classical exact ∏ e, if (x (a e)).1 e rfl = (x (b e)).2 e rfl then 1 else 0

/-- Encode a global assignment of indices to edges as the local half-wire
assignments at a party. This is the point on the diagonal of the wire tensor. -/
def edgeAssignment {E : Type*} (a b : E → J) {I : E → Type w} (x : (e : E) → I e) (j : J) :
    ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e) :=
  ⟨fun e _ ↦ x e, fun e _ ↦ x e⟩

def endpointEquiv {E : Type*} (a b : E → J) (I : E → Type w) :
    (((e : E) → I e) × ((e : E) → I e)) ≃
      ((j : J) → ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)) where
  toFun xy _ := ⟨fun e _ ↦ xy.1 e, fun e _ ↦ xy.2 e⟩
  invFun x := ⟨fun e ↦ (x (a e)).1 e rfl, fun e ↦ (x (b e)).2 e rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext
    · funext e h
      subst j
      rfl
    · funext e h
      subst j
      rfl

end WireTensor

namespace WireTensor

variable {k : Type u} {J : Type v} [Fintype J] [Nonempty J]

/-- A nonzero coefficient gives a restriction to the unit tensor. Each party
selects its coordinate, and one party divides by the selected coefficient. -/
theorem restricts_unit_of_ne_zero [Field k] (T : Tensor.{u,v,w} k J) (hT : T.coeff ≠ 0) :
    Restricts T (unit.{u,v,0} (k := k) (J := J)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, T.coeff p ≠ 0 :=
    Classical.not_forall.mp (fun h ↦ hT (funext h))
  let a : J := Classical.choice inferInstance
  let L (j : J) (_ : PUnit) (i : T.Basis j) : k :=
    if i = p j then (if j = a then (T.coeff p)⁻¹ else 1) else 0
  refine ⟨L, ?_⟩
  funext c
  change (∑ b : (j : J) → T.Basis j, (∏ j, L j (c j) (b j)) * T.coeff b) = 1
  rw [Finset.sum_eq_single p]
  · simpa [L, Finset.prod_ite_eq'] using inv_mul_cancel₀ hp
  · intro b _ hbp
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ p j := Classical.not_forall.mp (fun h ↦ hbp (funext h))
    have hprod : (∏ j, L j (c j) (b j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj])
    rw [hprod, zero_mul]
  · simp

/-- The diagonal indexed by all tuples of basis coordinates restricts to
the tensor, giving the product of the local dimensions as a rank bound.
One party contributes the selected coefficient, and all parties check their
component of the tuple. -/
theorem diagonal_restricts_of_card [CommSemiring k] (T : Tensor.{u,v,w} k J) :
    Restricts (diagonal (Fin (∏ j, Fintype.card (T.Basis j)))) T := by
  classical
  let I := Fin (∏ j, Fintype.card (T.Basis j))
  let e : ((j : J) → T.Basis j) ≃ I := Fintype.equivFinOfCardEq Fintype.card_pi
  let a : J := Classical.choice inferInstance
  let L (j : J) (i : T.Basis j) (s : I) : k :=
    if i = e.symm s j then (if j = a then T.coeff (e.symm s) else 1) else 0
  refine ⟨L, ?_⟩
  funext p
  simp only [applyLocal, diagonal]
  rw [Finset.sum_eq_single (fun _ ↦ e p)]
  · simp [L, Finset.prod_ite_eq']
  · intro x _ hx
    split_ifs with hdiag
    · obtain ⟨s, hs⟩ := hdiag
      obtain ⟨j, hj⟩ : ∃ j, p j ≠ e.symm s j := by
        apply Classical.not_forall.mp
        intro he
        have hep : e p = s := by rw [funext he, e.apply_symm_apply]
        exact hx (funext (fun i ↦ (hs i).trans hep.symm))
      have hprod : (∏ j, L j (p j) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hs j, hj])
      rw [hprod, zero_mul]
    · simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

namespace WireTensor

theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ m : ℕ, (m : ℝ) * x ≤ C) :
    x ≤ 0 := by
  by_contra! hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / x)
  exact (not_lt_of_ge (h m)) ((div_lt_iff₀ hx).mp hm)

/-- In Section 2.1, the monotonicity and multiplicativity of the value on
integer-dimensional wires force the power law. For each power of `q`, compare
the adjacent powers of two and then apply the same comparison to their images. -/
theorem monotone_dimension_power_law (f : ℕ →* ℝ) (hf : Monotone f) {q : ℕ} (hq : 0 < q) :
    f q = (q : ℝ) ^ (Real.log (f 2) / Real.log 2) := by
  have hf_one (i : ℕ) (hi : 0 < i) : 1 ≤ f i := by
    simpa using hf (show 1 ≤ i from hi)
  have hf_pos (i : ℕ) (hi : 0 < i) : 0 < f i := zero_lt_one.trans_le (hf_one i hi)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ Real.log (f 2) := Real.log_nonneg (hf_one _ (by decide))
  have hlog {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : Real.log i ≤ Real.log j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hbounds (m : ℕ) :
      (m : ℝ) * (Real.log (f q) * Real.log 2 - Real.log q * Real.log (f 2)) ≤
          Real.log (f 2) * Real.log 2 ∧
      (m : ℝ) * (Real.log q * Real.log (f 2) - Real.log (f q) * Real.log 2) ≤
          Real.log (f 2) * Real.log 2 := by
    let r := Nat.log 2 (q ^ m)
    have hlo : 2 ^ r ≤ q ^ m := Nat.pow_log_le_self 2 (pow_ne_zero _ hq.ne')
    have hhi : q ^ m ≤ 2 ^ r.succ := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hlo_log := hlog (by positivity) hlo
    have hhi_log := hlog (pow_pos hq _) hhi
    have hlo_image := Real.log_le_log (hf_pos _ (by positivity)) (hf hlo)
    have hhi_image := Real.log_le_log (hf_pos _ (pow_pos hq _)) (hf hhi)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ] at hlo_log hhi_log
    simp only [map_pow, Real.log_pow, Nat.cast_succ] at hlo_image hhi_image
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hhi_image hb.le,
        mul_le_mul_of_nonneg_right hlo_log hd]
    · linarith only [mul_le_mul_of_nonneg_right hlo_image hb.le,
        mul_le_mul_of_nonneg_right hhi_log hd]
  have hcross : Real.log (f q) * Real.log 2 = Real.log q * Real.log (f 2) :=
    le_antisymm (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).1))
      (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).2))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hq), ← Real.exp_log (hf_pos q hq)]
  congr 1
  calc
    Real.log (f q) = (Real.log q * Real.log (f 2)) / Real.log 2 :=
      (eq_div_iff hb.ne').mpr hcross
    _ = _ := by ring

section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Swapping the endpoints of a wire permutes the local bases. -/
theorem wire_swap (a b : J) (I : Type*) [Fintype I] :
    Restricts (wire (k := k) a b I) (wire b a I) ∧
      Restricts (wire (k := k) b a I) (wire a b I) := by
  classical
  apply restricts_of_reindex (fun _ ↦ Equiv.prodComm _ _)
  intro z
  change (if (z b).1 rfl = (z a).2 rfl then (1 : k) else 0) =
    if (z a).2 rfl = (z b).1 rfl then 1 else 0
  rw [@eq_comm _ ((z b).1 rfl) ((z a).2 rfl)]

/-- A wire on a smaller index set is obtained by coordinate selection at its endpoints. -/
theorem wire_restricts_of_embedding (a b : J) {I K : Type*} [Fintype I] [Fintype K]
    (e : I ↪ K) : Restricts (wire (k := k) a b K) (wire a b I) := by
  classical
  let f (j : J) (z : (j = a → I) × (j = b → I)) :
      (j = a → K) × (j = b → K) := (e ∘ z.1, e ∘ z.2)
  refine ⟨_, (applyLocal_pullback f (wire (k := k) a b K).coeff).trans ?_⟩
  funext z
  simp [wire, f]

theorem wire_restricts_of_le (a b : J) {m n : ℕ} (h : m ≤ n) :
    Restricts (wire (k := k) a b (Fin n)) (wire a b (Fin m)) :=
  wire_restricts_of_embedding a b (Fin.castLEEmb h)

/-- The two coordinate components of an ordered pair give the two parallel wires. -/
theorem wire_tensorProduct (a b : J) (I K : Type*) [Fintype I] [Fintype K] :
    Restricts (wire (k := k) a b (I × K)) (tensorProduct (wire a b I) (wire a b K)) ∧
      Restricts (tensorProduct (wire (k := k) a b I) (wire a b K)) (wire a b (I × K)) := by
  classical
  let e (j : J) :
      ((j = a → I) × (j = b → I)) × ((j = a → K) × (j = b → K)) ≃
        ((j = a → I × K) × (j = b → I × K)) :=
    { toFun := fun z ↦ (fun h ↦ (z.1.1 h, z.2.1 h), fun h ↦ (z.1.2 h, z.2.2 h))
      invFun := fun z ↦ ((fun h ↦ (z.1 h).1, fun h ↦ (z.2 h).1),
                         (fun h ↦ (z.1 h).2, fun h ↦ (z.2 h).2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro z
  have he : (e a (z a)).1 rfl = (e b (z b)).2 rfl ↔
      (z a).1.1 rfl = (z b).1.2 rfl ∧ (z a).2.1 rfl = (z b).2.2 rfl :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  simp only [wire, tensorProduct]
  split_ifs <;> simp_all <;> contradiction

end Wires

section UnitWires

variable [Fintype J] [CommSemiring k]

/-- A one-dimensional wire is the simple unit, including when its endpoints coincide. -/
theorem wire_one (a b : J) :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a b (Fin 1)) ∧
      Restricts (wire (k := k) a b (Fin 1)) unit.{u,v,0} := by
  classical
  let (j : J) : Unique ((j = a → Fin 1) × (j = b → Fin 1)) :=
    uniqueOfSubsingleton (fun _ ↦ 0, fun _ ↦ 0)
  apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((j = a → Fin 1) × (j = b → Fin 1)))
  intro z
  simp [wire, unit, Subsingleton.elim ((z a).1 rfl) ((z b).2 rfl)]

/-- A loop carries both endpoint indices at a single party, so its Kronecker
delta can be created by a linear map from that party's one-dimensional leg. -/
theorem unit_restricts_loop (a : J) (I : Type*) [Fintype I] :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a a I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = a → I)) (_ : PUnit) : k :=
    if ∀ h, z.1 h = z.2 h then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  have he : (∀ j, ∀ h : j = a, (z j).1 h = (z j).2 h) ↔ (z a).1 rfl = (z a).2 rfl :=
    ⟨fun h ↦ h a rfl, fun h _ eq ↦ by subst eq; exact h⟩
  change (∑ x : J → PUnit, (∏ j, L j (z j) (x j)) * 1) = _
  rw [Fintype.sum_unique]
  simp [wire, L, Fintype.prod_boole, he]

end UnitWires

/-- Contracting the common endpoint of two wires produces the wire between
their outside endpoints. This works even when some of the three parties coincide. -/
theorem restricts_wire_triangle [Fintype J] [CommSemiring k] (a b c : J)
    (I : Type w) [Fintype I] :
    Restricts (tensorProduct (wire (k := k) a b I) (wire b c I)) (wire a c I) := by
  classical
  let ok (j : J) (z : (wire (k := k) a c I).Basis j)
      (y : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) : Prop :=
    (∀ h : j = a, z.1 h = y.1.1 h) ∧ (∀ h : j = b, y.1.2 h = y.2.1 h) ∧
      (∀ h : j = c, z.2 h = y.2.2 h)
  refine ⟨fun j z y ↦ if ok j z y then 1 else 0, ?_⟩
  funext z
  let y₀ (j : J) : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j :=
    ((fun _ ↦ (z a).1 rfl, fun _ ↦ (z a).1 rfl),
     (fun _ ↦ (z c).2 rfl, fun _ ↦ (z c).2 rfl))
  have hok : (∀ j, ok j (z j) (y₀ j)) ↔ (z a).1 rfl = (z c).2 rfl := by
    refine ⟨fun h ↦ (h b).2.1 rfl, fun h j ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      rfl
    · rintro rfl
      exact h
    · rintro rfl
      rfl
  have uniqueY (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j)
      (h : ∀ j, ok j (z j) (y j))
      (hl : (y a).1.1 rfl = (y b).1.2 rfl) (hr : (y b).2.1 rfl = (y c).2.2 rfl) :
      y = y₀ := by
    funext j
    apply Prod.ext
    · apply Prod.ext
      · funext hj
        subst j
        exact ((h a).1 rfl).symm
      · funext hj
        subst j
        exact hl.symm.trans ((h a).1 rfl).symm
    · apply Prod.ext
      · funext hj
        subst j
        exact hr.trans ((h c).2.2 rfl).symm
      · funext hj
        subst j
        exact ((h c).2.2 rfl).symm
  have product (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) :
      (∏ j, if ok j (z j) (y j) then (1 : k) else 0) =
        if ∀ j, ok j (z j) (y j) then 1 else 0 := Fintype.prod_boole (p := fun j ↦ ok j (z j) (y j))
  rw [applyLocal, Finset.sum_eq_single y₀]
  · rw [product, if_congr hok (rfl : (1 : k) = 1) (rfl : (0 : k) = 0)]
    simp [tensorProduct, wire, y₀]
  · intro y _ hy
    rw [product]
    simp only [tensorProduct, wire]
    split_ifs with h hl hr <;> simp only [zero_mul, mul_zero, one_mul]
    exact (hy (uniqueY y h hl hr)).elim
  · simp

end WireArithmetic

end WireTensor

universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

/-- The extra edge in `Option R` carries the factorization index. -/
def cutBasis (B : R → Type z) (K : Type z) : Option R → Type z
  | none => K
  | some r => B r

instance cutBasisFintype (B : R → Type z) (K : Type z) [∀ r, Fintype (B r)] [Fintype K]
    (e : Option R) : Fintype (cutBasis B K e) := by
  cases e with
  | none => exact inferInstanceAs (Fintype K)
  | some r => exact inferInstanceAs (Fintype (B r))

/-- The terminals feed into the center on their own side. The remaining edge
carries the common matrix-factorization index from the first center to the second. -/
def cutSource (place : R → J) (center : Bool → J) : Option R → J
  | none => center false
  | some r => place r

/-- Send each routed wire to the center on its selected side of the cut, and the auxiliary wire
to the true-side center. -/
def cutTarget (side : R → Bool) (center : Bool → J) : Option R → J
  | none => center true
  | some r => center (side r)

def cutBasisEquiv (B : R → Type z) (K : Type z) :
    K × ((r : R) → B r) ≃ ((e : Option R) → cutBasis B K e) where
  toFun p | none => p.1 | some r => p.2 r
  invFun x := (x none, fun r ↦ x (some r))
  left_inv _ := rfl
  right_inv x := by funext e; cases e <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireSpectrum
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor

/-- A spectral point on finite multipartite tensors over `k`. -/
structure SpectralPoint (k : Type u) (J : Type v) [Field k] [Fintype J] where
  /-- The nonnegative real value assigned to each tensor by this point of the asymptotic
  spectrum. -/
  value : Tensor.{u,v,0} k J → ℝ≥0
  monotone {Y X} : Restricts Y X → value X ≤ value Y
  value_unit : value unit = 1
  value_zero (T) : T.coeff = 0 → value T = 0
  value_directSum (T U) : value (directSum T U) = value T + value U
  value_tensorProduct (T U) : value (tensorProduct T U) = value T * value U

section Diagonals

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- A bijection of labels gives mutual restrictions between the diagonals. -/
theorem diagonal_reindex_mutual {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    Restricts (diagonal (k := k) (J := J) I) (diagonal K) ∧
      Restricts (diagonal (k := k) (J := J) K) (diagonal I) := by
  apply restricts_of_reindex (fun _ ↦ e.symm)
  intro x
  change J → K at x
  have h : (∃ i : K, ∀ j, x j = i) ↔ (∃ i : I, ∀ j, e.symm (x j) = i) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, fun j ↦ congrArg e.symm (hi j)⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, fun j ↦ (e.apply_symm_apply (x j)).symm.trans (congrArg e (hi j))⟩
  simp only [diagonal]
  split_ifs <;> tauto

theorem diagonal_sum_coeff [Nonempty J] {I K : Type} [Fintype I] [Fintype K]
    (x : J → I ⊕ K) :
    (directSum (diagonal I) (diagonal K)).coeff x = (diagonal (k := k) (I ⊕ K)).coeff x := by
  classical
  by_cases h : ∃ i, ∀ j, x j = i
  · obtain ⟨i | i, hi⟩ := h
    · have hx : x = fun _ ↦ Sum.inl i := funext hi
      rw [hx]
      exact (directSum_coeff_inl (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
    · have hx : x = fun _ ↦ Sum.inr i := funext hi
      rw [hx]
      exact (directSum_coeff_inr (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
  · simp only [directSum, Pi.add_apply, applyLocal, diagonal, Fintype.prod_boole, h, ↓reduceIte]
    calc
      _ = (0 : k) + 0 := by
        apply congrArg₂ (· + ·)
        all_goals
          apply Finset.sum_eq_zero
          intro y _
          split_ifs with hy ha
          · obtain ⟨a, ha⟩ := ha
            exact False.elim (h ⟨_, fun j ↦ by rw [hy j, ha j]⟩)
          all_goals simp
      _ = _ := by simp

/-- The diagonal on a disjoint union and the direct sum of the diagonals have
the same coefficients in the sum basis. -/
theorem diagonal_sum_mutual [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    Restricts (diagonal (k := k) (J := J) (I ⊕ K)) (directSum (diagonal I) (diagonal K)) ∧
      Restricts (directSum (diagonal (k := k) (J := J) I) (diagonal K)) (diagonal (I ⊕ K)) :=
  restricts_of_reindex (fun _ ↦ Equiv.refl _) diagonal_sum_coeff

/-- A one-dimensional diagonal is mutually restrictable with the unit. -/
theorem diagonal_unit_mutual :
    Restricts (diagonal (k := k) (J := J) (Fin 1)) unit.{u,v,0} ∧
      Restricts (unit.{u,v,0} (k := k) (J := J)) (diagonal (Fin 1)) := by
  apply restricts_of_reindex (fun _ ↦ Equiv.ofUnique PUnit (Fin 1))
  intro x
  have h : ∃ i : Fin 1, ∀ j : J, Equiv.ofUnique PUnit (Fin 1) (x j) = i :=
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  simp only [unit, diagonal]
  split_ifs <;> tauto

end Diagonals

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Mutual restrictions give equal spectral values. -/
theorem value_eq_of_mutual {T U : Tensor.{u,v,0} k J} (h : Restricts T U ∧ Restricts U T) :
    F.value T = F.value U := le_antisymm (F.monotone h.2) (F.monotone h.1)

/-- Changing the finite index set of a diagonal by a bijection preserves its value. -/
theorem value_diagonal_congr {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (diagonal I) = F.value (diagonal K) :=
  F.value_eq_of_mutual (diagonal_reindex_mutual e)

/-- The diagonal indexed by a disjoint union is the direct sum of its two diagonals. -/
theorem value_diagonal_sum [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    F.value (diagonal (I ⊕ K)) = F.value (diagonal I) + F.value (diagonal K) :=
  (F.value_eq_of_mutual (diagonal_sum_mutual I K)).trans (F.value_directSum _ _)

theorem value_diagonal_one : F.value (diagonal (Fin 1)) = 1 :=
  (F.value_eq_of_mutual diagonal_unit_mutual).trans F.value_unit

/-- Every spectral point has value `n` on the `n`-dimensional all-parties diagonal. -/
theorem value_diagonal_fin [Nonempty J] (n : ℕ) : F.value (diagonal (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    apply F.value_zero
    funext x
    simp [diagonal]
  | succ n ih =>
    calc
      F.value (diagonal (Fin (n + 1))) = F.value (diagonal (Fin n ⊕ Fin 1)) :=
        (F.value_diagonal_congr finSumFinEquiv).symm
      _ = F.value (diagonal (Fin n)) + F.value (diagonal (Fin 1)) := F.value_diagonal_sum _ _
      _ = _ := by rw [ih, F.value_diagonal_one, Nat.cast_succ]

/-- The coordinate rank bound controls the spectral value of every tensor. -/
theorem value_le_basis_product [Nonempty J] (T : Tensor.{u,v,0} k J) :
    F.value T ≤ (∏ j, Fintype.card (T.Basis j) : ℕ) :=
  (F.monotone (diagonal_restricts_of_card T)).trans_eq (F.value_diagonal_fin _)

end SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- Product of a finite family of tensors, regrouping all factors at each party. -/
noncomputable def tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    Tensor.{u,v,0} k J where
  Basis j := (e : E) → (T e).Basis j
  finiteBasis _ := by classical exact inferInstance
  coeff x := ∏ e, (T e).coeff (fun j ↦ x j e)

namespace SpectralPoint

variable (F : SpectralPoint k J)

end SpectralPoint

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Equal wire index cardinalities give equal spectral values. -/
theorem value_wire_equiv (a b : J) {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (wire a b I) = F.value (wire a b K) :=
  F.value_eq_of_mutual ⟨wire_restricts_of_embedding _ _ e.symm.toEmbedding,
    wire_restricts_of_embedding _ _ e.toEmbedding⟩

/-- The spectral value of a wire as a multiplicative function of its dimension. -/
noncomputable def wireDimension (a b : J) : ℕ →* ℝ where
  toFun q := F.value (wire a b (Fin q))
  map_one' := by
    exact_mod_cast (F.value_eq_of_mutual (wire_one a b)).symm.trans F.value_unit
  map_mul' m n := by
    have h := F.value_wire_equiv a b (finProdFinEquiv (m := m) (n := n))
    rw [F.value_eq_of_mutual (wire_tensorProduct a b (Fin m) (Fin n)),
      F.value_tensorProduct] at h
    exact_mod_cast h.symm

theorem wireDimension_monotone (a b : J) : Monotone (F.wireDimension a b) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (F.monotone (wire_restricts_of_le a b h))

theorem one_le_wireDimension (a b : J) {q : ℕ} (hq : 0 < q) : 1 ≤ F.wireDimension a b q := by
  simpa using F.wireDimension_monotone a b (show 1 ≤ q from hq)

/-- Base-two logarithm of the two-dimensional wire value, as in Section 2.1. -/
noncomputable def wireDistance (a b : J) : ℝ :=
  Real.log (F.wireDimension a b 2) / Real.log 2

theorem wireDistance_nonneg (a b : J) : 0 ≤ F.wireDistance a b :=
  div_nonneg (Real.log_nonneg (F.one_le_wireDimension a b (by decide))) (Real.log_pos (by norm_num)).le

theorem wireDistance_self (a : J) : F.wireDistance a a = 0 := by
  have hle := (F.monotone (unit_restricts_loop a (Fin 2))).trans_eq F.value_unit
  have heq := le_antisymm (show F.wireDimension a a 2 ≤ 1 by exact_mod_cast hle)
    (F.one_le_wireDimension a a (by decide))
  simp [wireDistance, heq]

theorem wireDistance_comm (a b : J) : F.wireDistance a b = F.wireDistance b a := by
  exact congrArg (fun x : ℝ≥0 ↦ Real.log x / Real.log 2)
    (F.value_eq_of_mutual (wire_swap a b (Fin 2)))

theorem wireDistance_triangle (a b c : J) :
    F.wireDistance a c ≤ F.wireDistance a b + F.wireDistance b c := by
  have h := F.monotone (restricts_wire_triangle a b c (Fin 2))
  rw [F.value_tensorProduct] at h
  have hval : F.wireDimension a c 2 ≤ F.wireDimension a b 2 * F.wireDimension b c 2 := by
    exact_mod_cast h
  have hp (i j : J) : 0 < F.wireDimension i j 2 := zero_lt_one.trans_le
    (F.one_le_wireDimension i j (by decide))
  have hlog := Real.log_le_log (hp a c) hval
  rw [Real.log_mul (hp a b).ne' (hp b c).ne'] at hlog
  simpa only [wireDistance, ← add_div] using
    div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The wire pseudometric induced by a spectral point on the party set. -/
@[instance_reducible] noncomputable def wirePseudoMetric : PseudoMetricSpace J where
  dist := F.wireDistance
  dist_self := F.wireDistance_self
  dist_comm := F.wireDistance_comm
  dist_triangle := F.wireDistance_triangle

/-- Every positive-dimensional wire follows the same power law at this spectral point. -/
theorem value_wire_eq_rpow (a b : J) {q : ℕ} (hq : 0 < q) :
    (F.value (wire a b (Fin q)) : ℝ) = (q : ℝ) ^ F.wireDistance a b :=
  monotone_dimension_power_law (F.wireDimension a b) (F.wireDimension_monotone a b) hq

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedTensor
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- A table on the background bases and additional marked indices. -/
abbrev MarkedArray (k : Type*) (B : J → Type*) (I : R → Type*) :=
  ((j : J) → B j) → ((r : R) → I r) → k

/-- Place all marked indices while retaining the original background basis at
 each party. This applies when multiple roles have the same party. -/
noncomputable def placedWith [Fintype R] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : R → Type*) [∀ r, Fintype (I r)] (place : R → J) (T : MarkedArray k B I) : Tensor k J where
  Basis j := B j × ((r : R) → j = place r → I r)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) (fun r ↦ (x (place r)).2 r rfl)

/-- One marked index, keeping the background bases unchanged. -/
noncomputable def marked (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) : Tensor k J where
  Basis j := B j × (j = a → I)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2 rfl)

/-- Move one extra factor into party `a`'s local basis, carrying it there as a function on the
equality witness. -/
def markedEquiv (B : J → Type*) (I : Type*) (a : J) :
    (((j : J) → B j) × I) ≃ ((j : J) → B j × (j = a → I)) where
  toFun xy j := (xy.1 j, fun _ ↦ xy.2)
  invFun x := (fun j ↦ (x j).1, (x a).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext h
    subst j
    rfl

/-- Regroup role-indexed factors by their assigned parties, with one factor for each role
placed at a given party. -/
def placedEquiv (I : R → Type*) (place : R → J) :
    ((r : R) → I r) ≃ ((j : J) → (r : R) → j = place r → I r) where
  toFun x _ r _ := x r
  invFun x r := x (place r) r rfl
  left_inv _ := rfl
  right_inv x := by
    funext j r h
    subst j
    rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedSplitIdentity
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

/-- The new marked index, the exterior column, and the exterior row. -/
abbrev tripleBasis (I H : Type w) := cutBasis (fun _ : Bool ↦ H) I

/-- Place the new index at `x`, the column at `a`, and the row at `b`. -/
def triplePlace (x a b : J) : Option Bool → J
  | none => x
  | some false => a
  | some true => b

/-- Place the table indexed by the new index, row, and column, in that order. -/
noncomputable abbrev threeMarked (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (S : ((j : J) → B j) → I → H → H → k) : Tensor k J :=
  placedWith B (tripleBasis I H) (triplePlace x a b)
    (fun bg y ↦ S bg (y none) (y (some true)) (y (some false)))

/-- Contract the old marked index against one of the two exterior-operator orders. -/
noncomputable abbrev splitMarkedTerm [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k) : Tensor k J :=
  threeMarked B I H x a b (fun bg i β α ↦ ∑ j, T bg j * M i j β α)

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedSplitBound
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

def operatorSide (reverse : Bool) : Option (Option Bool) → Bool
  | none => !reverse
  | some none => reverse
  | some (some side) => side

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralRealizable
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- The data realizing a matrix of distances by finitely many tensor parties.
The ambient party set has at least two members, as in Section 2. -/
structure WireRealization (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) where
  /-- Finite ambient party set, with at least two members, carrying the wire metric of the
  realization. -/
  Parties : Type
  [finiteParties : Fintype Parties]
  [nontrivialParties : Nontrivial Parties]
  /-- Spectral point that assigns the wire distance between ambient tensor parties. -/
  spectrum : SpectralPoint k Parties
  /-- Party representing each label of the given configuration. Labels may share a party. -/
  label : ι → Parties
  /-- Positive factor multiplying the spectral wire distances to recover the given labelled
  distances. -/
  scale : ℝ
  scale_pos : 0 < scale
  distances : ∀ i j, d i j = scale * spectrum.wireDistance (label i) (label j)

attribute [instance] WireRealization.finiteParties WireRealization.nontrivialParties

/-- Realizability up to a common positive scale, in the sense of Section 2.2. -/
def RealizableUpToScale (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) : Prop :=
  Nonempty (WireRealization k d)

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorDistributivity
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- An assignment to disjoint local bases lies in one block at every party, or uses both. -/
theorem sum_assignment_cases {A : J → Type*} {B : J → Type*} (x : ∀ j, A j ⊕ B j) :
    (∃ a : ∀ j, A j, x = fun j ↦ Sum.inl (a j)) ∨
      (∃ b : ∀ j, B j, x = fun j ↦ Sum.inr (b j)) ∨
      (∃ (i j : J) (a : A i) (b : B j), x i = Sum.inl a ∧ x j = Sum.inr b) := by
  classical
  by_cases hl : ∀ j, ∃ a, x j = Sum.inl a
  · choose a ha using hl
    exact Or.inl ⟨a, funext ha⟩
  by_cases hr : ∀ j, ∃ b, x j = Sum.inr b
  · choose b hb using hr
    exact Or.inr (Or.inl ⟨b, funext hb⟩)
  push Not at hl hr
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hl
  cases hai : x i with
  | inr b => exact (hi b hai).elim
  | inl a =>
    cases hbj : x j with
    | inl b => exact (hj b hbj).elim
    | inr b => exact Or.inr (Or.inr ⟨i, j, a, b, hai, hbj⟩)

/-- Regrouping the three coordinate blocks at every party preserves the tensor. -/
theorem directSum_assoc_mutual [Fintype J] [CommSemiring k] (T U V : Tensor k J) :
    Restricts (directSum (directSum T U) V) (directSum T (directSum U V)) ∧
      Restricts (directSum T (directSum U V)) (directSum (directSum T U) V) := by
  classical
  let e (j : J) := Equiv.sumAssoc (T.Basis j) (U.Basis j) (V.Basis j)
  let M (j : J) (c b : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j)) : k := if c = b then 1 else 0
  let L (j : J) (c : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j))
      (b : (T.Basis j ⊕ U.Basis j) ⊕ V.Basis j) := M j c (e j b)
  have h :
      applyLocal L (directSum (directSum T U) V).coeff =
      applyLocal M (directSum T (directSum U V)).coeff := by
    erw [applyLocal_directSum (directSum T U) V L, applyLocal_directSum T (directSum U V) M,
      applyLocal_directSum T U, applyLocal_directSum U V, add_assoc]
    rfl
  have hL : L = fun j c b ↦ if (e j).symm c = b then 1 else 0 := by
    funext j c b
    simp [L, M, Equiv.symm_apply_eq]
  dsimp only [M] at h
  erw [hL, applyLocal_pullback (fun j c ↦ (e j).symm c), applyLocal_id] at h
  apply restricts_of_reindex (fun j ↦ (e j).symm)
  exact fun c ↦ (congrFun h c).symm

variable [CommSemiring k] [Fintype J] [Nonempty J]

/-- Swapping the left and right local blocks interchanges the summands. -/
theorem directSum_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (directSum T U) (directSum U T) ∧ Restricts (directSum U T) (directSum T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.sumComm (U.Basis j) (T.Basis j))
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · exact (directSum_coeff_inl U T a).trans (directSum_coeff_inr T U a).symm
  · exact (directSum_coeff_inr U T b).trans (directSum_coeff_inl T U b).symm
  · rw [directSum_coeff_mixed U T x hi hj]
    symm
    apply directSum_coeff_mixed T U _ (a := j) (b := i) (i := b) (l := a)
    · rw [hj]
      rfl
    · rw [hi]
      rfl

/-- Local distribution of product coordinates over a disjoint union gives
mutual restrictions for the distributive law. -/
theorem tensorProduct_directSum_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (directSum U V))
      (directSum (tensorProduct T U) (tensorProduct T V)) ∧
    Restricts (directSum (tensorProduct T U) (tensorProduct T V))
      (tensorProduct T (directSum U V)) := by
  let e (j : J) := (Equiv.prodSumDistrib (T.Basis j) (U.Basis j) (V.Basis j)).symm
  apply restricts_of_reindex e
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · rw [directSum_coeff_inl]
    change _ = T.coeff (fun j ↦ (a j).1) * (directSum U V).coeff (fun j ↦ Sum.inl (a j).2)
    rw [directSum_coeff_inl]
    rfl
  · rw [directSum_coeff_inr]
    change _ = T.coeff (fun j ↦ (b j).1) * (directSum U V).coeff (fun j ↦ Sum.inr (b j).2)
    rw [directSum_coeff_inr]
    rfl
  · rw [directSum_coeff_mixed _ _ x hi hj]
    change 0 = T.coeff _ * (directSum U V).coeff (fun l ↦ (e l (x l)).2)
    have hl : (e i (x i)).2 = Sum.inl a.2 := by rw [hi]; rfl
    have hr : (e j (x j)).2 = Sum.inr b.2 := by rw [hj]; rfl
    rw [directSum_coeff_mixed U V _ hl hr, mul_zero]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorRestriction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v

variable (k : Type u) (J : Type v) [Field k] [Fintype J]

/-- Identifying exactly those tensors that restrict to each other. -/
def restrictionSetoid : Setoid (Tensor.{u,v,0} k J) where
  r T U := Restricts T U ∧ Restricts U T
  iseqv := ⟨fun T => ⟨.refl T, .refl T⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- The restriction classes used to form the semiring of Section 2. -/
def RestrictionClass := Quotient (restrictionSetoid k J)

namespace RestrictionClass

variable {k J}

/-- Map a concrete tensor to its equivalence class under mutual restriction by local linear
maps. -/
def ofTensor (T : Tensor.{u,v,0} k J) : RestrictionClass k J :=
  Quotient.mk (restrictionSetoid k J) T

theorem ofTensor_eq_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T = ofTensor U ↔ Restricts T U ∧ Restricts U T :=
  Quotient.eq

theorem ofTensor_surjective : Function.Surjective (ofTensor (k := k) (J := J)) :=
  Quotient.exists_rep

instance : LE (RestrictionClass k J) where
  le x y := Quotient.liftOn₂ x y (fun T U => Restricts U T) <| by
    intro a b c d hab hcd
    exact propext ⟨fun h => hcd.2.trans (h.trans hab.1), fun h => hcd.1.trans (h.trans hab.2)⟩

theorem ofTensor_le_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T ≤ ofTensor U ↔ Restricts U T := Iff.rfl

instance : PartialOrder (RestrictionClass k J) where
  le_refl x := Quotient.inductionOn x Restricts.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h g => Restricts.trans g h
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound ⟨g, h⟩

noncomputable instance : Add (RestrictionClass k J) where
  add := Quotient.map₂ directSum fun _ _ h _ _ g =>
    ⟨directSum_restricts h.1 g.1, directSum_restricts h.2 g.2⟩

instance : Mul (RestrictionClass k J) where
  mul := Quotient.map₂ tensorProduct fun _ _ h _ _ g =>
    ⟨h.1.tensorProduct g.1, h.2.tensorProduct g.2⟩

noncomputable instance : Zero (RestrictionClass k J) := ⟨ofTensor (diagonal (Fin 0))⟩

instance : One (RestrictionClass k J) := ⟨ofTensor unit⟩

@[simp] theorem ofTensor_directSum (T U : Tensor.{u,v,0} k J) :
    ofTensor (directSum T U) = ofTensor T + ofTensor U := rfl

@[simp] theorem ofTensor_tensorProduct (T U : Tensor.{u,v,0} k J) :
    ofTensor (tensorProduct T U) = ofTensor T * ofTensor U := rfl

@[simp] theorem ofTensor_diagonal_zero : ofTensor (diagonal (Fin 0)) = (0 : RestrictionClass k J) :=
  rfl

@[simp] theorem ofTensor_unit : ofTensor unit = (1 : RestrictionClass k J) := rfl

end RestrictionClass
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCoverScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Ratio of consecutive product-cover volumes in the stable range. -/
def factor : ℕ := (7 ^ 3) ^ Fintype.card I

/-- Product tile count at the depth used by a placed pack. -/
noncomputable def sites (depth : ℕ) : ℕ := Fintype.card (I → Deck (depth + 1))

/-- With a nonempty factor set, product-cover volume strictly increases. -/
theorem one_lt_factor [Nonempty I] : 1 < factor I :=
  one_lt_pow₀ (by decide : 1 < (7 ^ 3 : ℕ)) Fintype.card_pos.ne'

/-- Largest stable depth whose tile count is at most the target, provided
the target reaches the first stable level. -/
noncomputable def initialDepth (r n : ℕ) : ℕ :=
  Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ + 1

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Congruence levels in the real matrix group are nested. -/
theorem lattice_antitone : Antitone lattice := by
  intro i j hij x hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨u.val,Cover.gamma_antitone hij u.property⟩,rfl⟩

/-- The correction at output depth `d` is determined by the input residue at `d+2a`. -/
theorem correction_residue {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (x y : lattice 1) (h : tile (d+2*a) x = tile (d+2*a) y) :
    tile d (correction hg x) = tile d (correction hg y) := by
  have hr := (tile_eq_iff _ _ _).mp h
  have hl : lowRepresentative a x = lowRepresentative a y :=
    congrArg Quotient.out ((tile_eq_iff _ _ _).mpr (lattice_antitone (by omega) hr))
  apply (tile_eq_iff _ _ _).mpr
  change (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹ ∈ lattice d
  rw [hl, show (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹ =
      g*((y:SL)*(x:SL)⁻¹)*g⁻¹ from by group]
  exact conjugate_lattice hg d hr

/-- A motion implemented on addresses alone. The output is the address of the
integral correction, to be composed with the finite precomputed low-residue table. -/
noncomputable def motionAddress {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Tile (d+2*a) → Tile d :=
  Quotient.lift (fun x => tile d (correction hg x)) (fun x y h =>
    correction_residue hg hd x y (Quotient.sound h))

/-- Computing on the finite address agrees with the full representative. -/
theorem motionAddress_tile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : lattice 1) :
    motionAddress hg hd (tile (d+2*a) x) = tile d (correction hg x) := rfl

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The correspondence on representatives has the same orientation as the
matrix motion in the manuscript. -/
theorem deckTileEquiv_rep (d : ℕ) (x : gamma 1) :
    deckTileEquiv d (x : Deck d) = tile d (baseFrame x) := rfl

/-- The finite correction table acts directly on deck labels. -/
noncomputable def motionDeck {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Deck (d+2*a) → Deck d :=
  (deckTileEquiv d).symm ∘ motionAddress hg hd ∘ deckTileEquiv (d+2*a)

/-- On an integral representative the transported correction has exactly the
geometric output address produced by the full frame formula. -/
theorem motionDeck_rep {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    deckTileEquiv d (motionDeck hg hd (x : Deck (d+2*a))) =
      tile d (correction hg (baseFrame x)) := by
  simp only [motionDeck,Function.comp_apply,Equiv.apply_symm_apply,deckTileEquiv_rep,
    motionAddress_tile]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckEnumeration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Reduce an integral quaternion unit to the four coordinates at the given level. -/
def coordinates (l : ℕ) : Orderˣ →* Address l :=
  (reduce l).toMonoidHom.comp (Units.coeHom Order)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.SignedArithmetic
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure
namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

def negativePart (z : ℤ) : ℕ := if decide (z<0) then z.natAbs else 0

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    nlinarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckBitArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

attribute [local fun_prop] modularRemainder_poly

@[local fun_prop] theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionNumerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The quaternion inverse representative stored for a fixed low tile. -/
noncomputable def inverseRepresentative (a : ℕ) (t : Deck (1+2*a)) : Order :=
  ((baseFrame.symm ((deckTileEquiv (1+2*a) t).out)).val⁻¹ : Orderˣ).val

/-- The integral representative of the matrix correction in the base group. -/
noncomputable def correctedUnit {g : SL} {a : ℕ} (hg : Clears g a) (x : gamma 1) : gamma 1 :=
  baseFrame.symm (correction hg (baseFrame x))

/-- The numerator formula before reduction to a finite address. Both cleared
quaternions belong to a fixed motion table. -/
theorem cleared_numerator {g : SL} {a : ℕ} (hg : Clears g a) (u v : Order)
    (hu : (7:ℝ)^a • (g : Mat) = split u) (hv : (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split v)
    (x : gamma 1) :
    u * x.val.val * inverseRepresentative a (x : Deck (1+2*a)) * v =
      (7:ℤ)^(2*a) • (correctedUnit hg x).val.val := by
  let y : gamma 1 := baseFrame.symm (lowRepresentative a (baseFrame x))
  let z := correctedUnit hg x
  have he : baseFrame y = lowRepresentative a (baseFrame x) := baseFrame.apply_symm_apply _
  have hy : split ((y.val⁻¹ : Orderˣ).val) = (((lowRepresentative a (baseFrame x))⁻¹ : lattice 1) : Mat) := by
    change ((baseFrame y⁻¹ : lattice 1) : Mat) = _
    rw [map_inv,he]
  have hz : split z.val.val = ((correction hg (baseFrame x) : lattice 1) : Mat) := by
    change ((baseFrame z : lattice 1) : Mat) = _
    rw [show baseFrame z = correction hg (baseFrame x) from baseFrame.apply_symm_apply _]
  apply split_injective
  change split (u*x.val.val*(y.val⁻¹ : Orderˣ).val*v) = split ((7:ℤ)^(2*a) • z.val.val)
  rw [map_mul,map_mul,map_mul,← hu,← hv,hy,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hz]
  change (((7:ℝ)^a • (g:Mat)) * split x.val.val * _ * ((7:ℝ)^a • ((g⁻¹:SL):Mat))) =
    (((7:ℤ)^(2*a) : ℤ) : ℝ) • ((g:Mat)*(split x.val.val * _)*((g⁻¹:SL):Mat))
  push_cast
  rw [two_mul,pow_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  simp only [mul_assoc]

/-- Recover a signed integral coefficient at the smaller modulus by division
of the nonnegative canonical representative at the larger modulus. -/
theorem divide_scaled_residue (d e : ℕ) (z : ℤ) :
    (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val / 7^e = (z : ZMod (7^d)).val := by
  have h : (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val = 7^e*(z : ZMod (7^d)).val := by
    apply Int.ofNat_inj.mp
    rw [ZMod.val_intCast,Int.natCast_mul,ZMod.val_intCast]
    push_cast
    rw [pow_add,mul_comm ((7:ℤ)^d) _,Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

/-- Divide each of the four canonical numerator residues by the known
positive denominator. -/
def divideCoords (k : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1/k,z.2.1/k,z.2.2.1/k,z.2.2.2/k)

/-- The computed output consists of the exact four coordinates of the
geometric correction at level `d`. -/
theorem divided_numerator {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (u v : Order) (hu : (7:ℝ)^a • (g : Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL) : Mat) = split v) (x : gamma 1) :
    let l := d+2*a
    divideCoords (7^(2*a)) (binaryCoords l
      (reduce l u * coordinates l x.val * reduce l (inverseRepresentative a (x : Deck (1+2*a))) *
        reduce l v)) = binaryCoords d (coordinates d (correctedUnit hg x).val) := by
  dsimp only
  change divideCoords _ (binaryCoords _ (reduce _ _ * reduce _ _ * reduce _ _ * reduce _ _)) = _
  rw [← map_mul,← map_mul,← map_mul]
  change divideCoords _ (binaryCoords _ (reduce _
    (u*x.val.val*inverseRepresentative a (x : Deck (1+2*a))*v))) = _
  rw [cleared_numerator hg u v hu hv x]
  unfold divideCoords binaryCoords
  exact Prod.ext (divide_scaled_residue ..)
    (Prod.ext (divide_scaled_residue ..) (Prod.ext (divide_scaled_residue ..) (divide_scaled_residue ..)))

/-- Reading the correction coordinates gives the same label as the geometric
motion table, for every valid input tile. -/
theorem correctedUnit_address {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    motionDeck hg hd (x : Deck (d+2*a)) = ((correctedUnit hg x) : Deck d) := by
  apply (deckTileEquiv d).injective
  rw [motionDeck_rep,deckTileEquiv_rep]
  exact congrArg (tile d) (baseFrame.apply_symm_apply _).symm

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Canonical nonnegative residue of a signed fixed-table entry. -/
def storedInt (m : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (m - z.natAbs % m) % m else z.natAbs % m

theorem storedInt_correct (m : ℕ) (hm : 0 < m) (z : ℤ) :
    storedInt m z = (z : ZMod m).val := by
  let : NeZero m := ⟨hm.ne'⟩
  cases z with
  | ofNat n =>
    simp [storedInt,ZMod.val_natCast]
  | negSucc n =>
    have hh := Nat.mod_lt (n+1) hm
    have hneg : (Int.negSucc n : ℤ) < 0 := by omega
    simp only [storedInt,hneg,↓reduceIte,Int.natAbs_negSucc,Int.cast_negSucc]
    rw [← ZMod.val_natCast,Nat.cast_sub hh.le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Canonical binary encoding of a fixed signed quaternion at the modulus
specified by the running instance. -/
def storedCoords (m : ℕ) (z : Order) : BinaryCoords :=
  (storedInt m z.re, storedInt m z.imI, storedInt m z.imJ, storedInt m z.imK)

/-- Stored constants reduce to the genuine quaternion residue coordinates. -/
theorem storedCoords_correct (l : ℕ) (z : Order) :
    storedCoords (7^l) z = binaryCoords l (reduce l z) := by
  simp only [storedCoords,storedInt_correct _ (show 0 < 7^l by positivity),binaryCoords,reduce,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]

/-- Restrict a four-residue address to a lower modulus. -/
def lowCoords (m : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1%m,z.2.1%m,z.2.2.1%m,z.2.2.2%m)

theorem low_word {l k : ℕ} (hk : k ≤ l) (z : ℤ) :
    (z : ZMod (7^l)).val % 7^k = (z : ZMod (7^k)).val := by
  let f := ZMod.castHom (Nat.pow_dvd_pow 7 hk) (ZMod (7^k))
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  calc
    _ = f (((z : ZMod (7^l)).val : ℕ) : ZMod (7^l)) := (map_natCast f _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val,map_intCast]

/-- Reducing the four modular coordinates recovers the coordinates at every shallower level. -/
theorem lowCoords_correct {k l : ℕ} (hk : k ≤ l) (x : Order) :
    lowCoords (7^k) (binaryCoords l (reduce l x)) = binaryCoords k (reduce k x) :=
  Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (low_word hk _)))

def key (l : ℕ) (v : Deck l) : BinaryCoords := binaryCoords l (deckAddress l v).val

theorem key_injective (l : ℕ) : Function.Injective (key l) := by
  intro x y h
  apply deckAddress_injective l
  apply Units.ext
  apply QuaternionAlgebra.ext
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.2) h)

/-- The complete fixed inverse-representative table for one denominator
exponent. Its keys are canonical four-coordinate low addresses. -/
noncomputable def inverseTable (a : ℕ) : List (BinaryCoords × Order) :=
  (Finset.univ : Finset (Deck (1+2*a))).toList.map
    (fun v => (key (1+2*a) v, inverseRepresentative a v))

/-- Scan the fixed table. The fallback makes the operation total on malformed
addresses as well as on the valid quaternion tiles. -/
def lookupInverse (k : BinaryCoords) : List (BinaryCoords × Order) → Order
  | [] => 1
  | (v,g) :: tail => if k = v then g else lookupInverse k tail

theorem lookup_map {S : Type*} (idx : S → BinaryCoords) (hidx : Function.Injective idx)
    (value : S → Order) (xs : List S) {x : S} (hx : x ∈ xs) :
    lookupInverse (idx x) (xs.map fun s => (idx s,value s)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons s xs ih =>
    simp only [List.map_cons,lookupInverse]
    by_cases h : x = s
    · simp [h]
    · have hn : idx x ≠ idx s := fun he => h (hidx he)
      simpa only [hn,↓reduceIte] using ih ((List.mem_cons.mp hx).resolve_left h)

/-- Every valid tile retrieves its assigned integral low representative. -/
theorem lookupInverse_correct (a : ℕ) (v : Deck (1+2*a)) :
    lookupInverse (key (1+2*a) v) (inverseTable a) = inverseRepresentative a v :=
  lookup_map _ (key_injective _) _ _ (by simp)

/-- The four-coordinate procedure. The table and the two signed quaternions
are fixed for each motion. The varying inputs are the modulus and address. -/
def tableCorrection (a : ℕ) (u v : Order) (table : List (BinaryCoords × Order))
    (m : {n : ℕ // 0 < n}) (x : BinaryCoords) : BinaryCoords :=
  let δ := lookupInverse (lowCoords (7^(1+2*a)) x) table
  let t := binaryProduct (m, storedCoords m.val u, x)
  let r := binaryProduct (m, t, storedCoords m.val δ)
  divideCoords (7^(2*a)) (binaryProduct (m, r, storedCoords m.val v))

/-- The table calculation agrees with the matrix action for every valid input
tile and every output level of positive depth. -/
theorem tableCorrection_exact {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (u v : Order) (hu : (7:ℝ)^a • (g:Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL):Mat) = split v) (input : Deck (d+2*a)) :
    tableCorrection a u v (inverseTable a) ⟨7^(d+2*a), by positivity⟩
      (binaryCoords _ (deckAddress _ input).val) =
      binaryCoords d (deckAddress d (motionDeck hg hd input)).val := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2*a)).subgroupOf (gamma 1)) input
  change _ = binaryCoords d (deckAddress d (motionDeck hg hd (x : Deck (d+2*a)))).val
  rw [correctedUnit_address hg hd x]
  change tableCorrection _ _ _ _ _ (binaryCoords _ (reduce _ x.val.val)) =
    binaryCoords d (coordinates d (correctedUnit hg x).val)
  unfold tableCorrection
  rw [lowCoords_correct (show 1+2*a ≤ d+2*a by omega) x.val.val]
  change divideCoords _ (binaryProduct (_, binaryProduct (_, binaryProduct
    (_, storedCoords _ u, binaryCoords _ (reduce _ x.val.val)),
    storedCoords _ (lookupInverse (key _ (x : Deck (1+2*a))) (inverseTable a))), storedCoords _ v)) = _
  rw [lookupInverse_correct,storedCoords_correct,storedCoords_correct,storedCoords_correct,
    binaryProduct_correct,binaryProduct_correct,binaryProduct_correct]
  exact divided_numerator hg d u v hu hv x

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionFibers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Output tile of one fixed relative pattern. The fixed table determines
the displacement from the correction tile. -/
noncomputable def placedTile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x : Deck (d+2*a+2*a)) : Deck (d+2*a) :=
  motionDeck hg (show 1 ≤ d+2*a by omega) x *
    offset (deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverRelativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Carries transform by the same integral translation as the full frame. -/
theorem frameCarry_translate (b : gamma 1) (x : SL) :
    frameCarry (gammaSL 1 b * x) = b * frameCarry x := by
  simp [frameCarry, mul_smul, toBaseTile_smul]

/-- The low table supplies a finite displacement; the modular correction accounts for
the remaining high digits. Together they give the actual output tile of every frame. -/
theorem moved_carry_eq {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (b : gamma 1) (frame : SL) :
    (frameCarry (g * (gammaSL 1 b * frame)) : Deck (d+2*a)) =
      placedTile hg hd (fun low => (frameCarry (movedLowFrame g low frame) : Deck (d+2*a)))
        (b : Deck (d+2*a+2*a)) := by
  rw [moved_low_factor hg b frame, frameCarry_translate, QuotientGroup.mk_mul, placedTile]
  congr 1

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open RationalHitting RationalHitting.StackLanguage Function

abbrev Modulus := {n : ℕ // 0 < n}

def quotientRoutine : Program (Fin 10) := .seq divide (.seq (clear 0) (clear 5))

theorem eval_quotient (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval quotientRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 7 (a/m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 0 []
  have hc := Eval.seq he (Eval.seq (eval_clear 0 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 7 (a/m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.mod_le a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division by a positive denominator is polynomial-time on the stack machine. -/
theorem quotient_poly : Poly (fun p : ℕ × Modulus => p.1/p.2.val) := by
  refine ⟨Procedure.fromBinary quotientRoutine 0 5 7 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval quotientRoutine (both 0 5 a.bits b.val.bits) (single 7 (a/b.val).bits) t
    exact eval_quotient a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.div_le_self a b.val)
    change (a/b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

theorem positive_remainder {A : Type} [Coding A] {f : A → ℕ} {m : A → Modulus}
    (hf : Poly f) (hm : Poly m) : Poly (fun a => f a % (m a).val) :=
  modularRemainder_poly.comp (hf.pair hm)

theorem storedInt_poly (z : ℤ) : Poly (fun m : Modulus => storedInt m.val z) := by
  have hr : Poly (fun m : Modulus => z.natAbs%m.val) :=
    positive_remainder (StackLanguage.Poly.const _) Poly.id
  by_cases hz : z < 0
  · have hd := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _).pair hr)
    have hs : Poly (fun m : Modulus => m.val - z.natAbs%m.val) := hd.of_eq (by
      intro m
      have h := Nat.mod_lt z.natAbs m.2
      have he : ((m.val - z.natAbs%m.val : ℕ) : ℤ) = (m.val:ℤ) - (z.natAbs%m.val:ℕ) :=
        Nat.cast_sub h.le
      rw [← he,Int.natAbs_natCast])
    simpa only [storedInt,hz,↓reduceIte] using positive_remainder hs Poly.id
  · simpa only [storedInt,hz,↓reduceIte] using hr

theorem storedCoords_poly (z : Order) : Poly (fun m : Modulus => storedCoords m.val z) :=
  (storedInt_poly _).pair ((storedInt_poly _).pair ((storedInt_poly _).pair (storedInt_poly _)))

theorem lowCoords_poly (m : Modulus) : Poly (lowCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z % m.val) :=
    positive_remainder hf (StackLanguage.Poly.const m)
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

theorem coord_eq_poly (v : BinaryCoords) : Poly (fun z : BinaryCoords => decide (z = v)) := by
  have bit {f : BinaryCoords → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun z => decide (f z = n)) :=
    (Poly.natZero.comp (Poly.natDifferenceAbs.comp (hf.pair (StackLanguage.Poly.const n)))).of_eq (by intro z; simp [sub_eq_zero])
  have conj {f g : BinaryCoords → Bool} (hf : Poly f) (hg : Poly g) :
      Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
  have h := conj (bit Poly.fst v.1) (conj (bit (f := fun x => x.2.1) (by fun_prop) v.2.1)
    (conj (bit (f := fun x => x.2.2.1) (by fun_prop) v.2.2.1)
      (bit (f := fun x => x.2.2.2) (by fun_prop) v.2.2.2)))
  apply h.of_eq
  rintro ⟨a,b,c,d⟩
  rcases v with ⟨u,v,w,z⟩
  by_cases ha : a=u <;> by_cases hb : b=v <;> by_cases hc : c=w <;> by_cases hd : d=z <;> simp [ha,hb,hc,hd]

theorem lookup_poly (table : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => storedCoords p.1.val (lookupInverse p.2 table)) := by
  induction table with
  | nil => exact (storedCoords_poly 1).comp Poly.fst
  | cons e t ih =>
    apply (Poly.cond ((coord_eq_poly e.1).comp Poly.snd) ((storedCoords_poly e.2).comp Poly.fst)
      ih).of_eq
    intro p
    by_cases h : p.2 = e.1 <;> simp [lookupInverse,h]

theorem divideCoords_poly (m : Modulus) : Poly (divideCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z / m.val) :=
    quotient_poly.comp (hf.pair (StackLanguage.Poly.const m))
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

/-- A binary polynomial-time stack procedure evaluates the entire fixed table,
including signed constant reduction, lookup, multiplication and division. -/
theorem tableCorrection_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => tableCorrection a u v t p.1 p.2) := by
  have prod {f h : Modulus × BinaryCoords → BinaryCoords} (hf : Poly f) (hh : Poly h) :
      Poly (fun p => binaryProduct (p.1, f p, h p)) :=
    binaryProduct_poly.comp (Poly.fst.pair (hf.pair hh))
  have hi := (lookup_poly t).comp (Poly.fst.pair ((lowCoords_poly ⟨7^(1+2*a),by positivity⟩).comp Poly.snd))
  exact (divideCoords_poly ⟨7^(2*a),by positivity⟩).comp
    (prod (prod (prod ((storedCoords_poly u).comp Poly.fst) Poly.snd) hi)
      ((storedCoords_poly v).comp Poly.fst))

theorem high_modulus_poly (a : ℕ) :
    Poly (fun d : Unary => (⟨7^(d.val+2*a), by positivity⟩ : Modulus)) := by
  have hp : Poly (fun d : Unary => (7:ℤ)^d.val) := Poly.intPow.comp ((StackLanguage.Poly.const 7).pair Poly.id)
  have hn : Poly (fun d : Unary => (7:ℕ)^d.val) :=
    (Poly.intAbs.comp hp).of_eq (by intro d; simp)
  have h := Poly.natMul.comp (hn.pair (StackLanguage.Poly.const (7^(2*a))))
  exact (h.of_eq (by intro d; exact (pow_add 7 d.val (2*a)).symm)).subtypeMk
    (fun _ => by positivity)

/-- Input to the running machine consists solely of the output depth and the
four binary coordinates of the input tile. -/
def correctionAt (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order))
    (input : Unary × BinaryCoords) : BinaryCoords :=
  tableCorrection a u v t ⟨7^(input.1.val+2*a), by positivity⟩ input.2

theorem correctionAt_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (correctionAt a u v t) := by
  let next (i : Unary × BinaryCoords) : Modulus × BinaryCoords :=
    (⟨7^(i.1.val+2*a),by positivity⟩,i.2)
  have step : Poly next := Poly.pair ((high_modulus_poly a).comp Poly.fst) Poly.snd
  have h := (tableCorrection_poly a u v t).comp step
  exact h.of_eq (fun _ => rfl)

/-- The unary depth and the four modular coordinates fit in the linear motion-input budget. -/
theorem motionDeck_input_length (d a : ℕ) (x : Address (d+2*a)) :
    (code ((⟨d⟩,binaryCoords (d+2*a) x) : Unary × BinaryCoords)).length+1 ≤
      30*(d+2*a+1) := by
  have bits (z : ZMod (7^(d+2*a))) : z.val.bits.length ≤ 3*(d+2*a) := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ z
  simp only [binaryCoords,prod_code_length,unary_code_length,nat_code_length]
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  omega

/-- For a fixed finite motion, one finite stack program computes the exact
deck correction from the varying depth and modular input address in a
polynomial number of bit steps. -/
theorem motionDeck_bit_steps {g : SL} {a : ℕ} (hg : Clears g a) :
    ∃ (u v : Order) (p : Procedure code code (correctionAt a u v (inverseTable a))),
      ∀ (d : ℕ) (hd : 1 ≤ d) (x : Deck (d+2*a)), ∃ n ≤ p.bound.eval (30*(d+2*a+1)),
        Eval p.program
          (single p.input (code ((⟨d⟩,binaryCoords _ (deckAddress _ x).val) : Unary × BinaryCoords)))
          (single p.output (code (binaryCoords d (deckAddress d (motionDeck hg hd x)).val))) n := by
  obtain ⟨u,hu⟩ := hg.1
  obtain ⟨v,hv⟩ := hg.2
  obtain ⟨p⟩ := correctionAt_poly a u v (inverseTable a)
  refine ⟨u,v,p,?_⟩
  intro d hd x
  obtain ⟨n,hn,he⟩ := p.correct (⟨d⟩,binaryCoords _ (deckAddress _ x).val)
  rw [show correctionAt a u v (inverseTable a) (⟨d⟩,binaryCoords _ (deckAddress _ x).val) =
    binaryCoords _ (deckAddress _ (motionDeck hg hd x)).val from
      tableCorrection_exact hg hd u v hu hv x] at he
  exact ⟨n,hn.trans (p.bound.monotone (motionDeck_input_length d a _)),he⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorUnitLaws
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k] [Fintype J]

/-- The simple tensor is the multiplicative unit up to local restriction. -/
theorem tensorProduct_unit_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (unit.{u,v,0})) T ∧
      Restricts T (tensorProduct T (unit.{u,v,0})) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodPUnit (T.Basis j)).symm)
  intro x
  exact (mul_one (T.coeff x)).symm

/-- Reassociating three tensor factors preserves the local restriction class. -/
theorem tensorProduct_assoc_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct (tensorProduct T U) V) (tensorProduct T (tensorProduct U V)) ∧
      Restricts (tensorProduct T (tensorProduct U V)) (tensorProduct (tensorProduct T U) V) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodAssoc (T.Basis j) (U.Basis j) (V.Basis j)).symm)
  intro x
  exact (mul_assoc _ _ _).symm

/-- Swapping the two factors preserves the local restriction class. -/
theorem tensorProduct_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T U) (tensorProduct U T) ∧
      Restricts (tensorProduct U T) (tensorProduct T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.prodComm (U.Basis j) (T.Basis j))
  intro x
  exact mul_comm _ _

variable [Nonempty J]

/-- The empty diagonal is the additive unit up to local restriction. -/
theorem directSum_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (directSum T (diagonal (Fin 0))) T ∧
      Restricts T (directSum T (diagonal (Fin 0))) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.sumEmpty (T.Basis j) (Fin 0)).symm)
  intro x
  exact (directSum_coeff_inl T (diagonal (Fin 0)) x).symm

/-- Every tensor restricts to the empty diagonal. -/
theorem restricts_zero (T : Tensor.{u,v,0} k J) : Restricts T (diagonal (Fin 0)) := by
  refine ⟨fun _ _ _ ↦ 0, ?_⟩
  funext c
  exact Fin.elim0 (c (Classical.choice ‹Nonempty J›))

/-- The empty diagonal restricts exactly to tensors with zero coefficient array. -/
theorem zero_restricts_iff (T : Tensor.{u,v,0} k J) :
    Restricts (diagonal (Fin 0)) T ↔ T.coeff = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    funext x
    simp [applyLocal, diagonal]
  · intro hT
    refine ⟨fun _ _ _ ↦ 0, ?_⟩
    rw [hT]
    funext x
    simp [applyLocal, diagonal]

/-- The tensor product with the empty diagonal has zero coefficient array. -/
theorem tensorProduct_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (diagonal (Fin 0))) (diagonal (Fin 0)) ∧
      Restricts (diagonal (Fin 0)) (tensorProduct T (diagonal (Fin 0))) := by
  refine ⟨restricts_zero _, (zero_restricts_iff _).2 ?_⟩
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›)).2

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedReadout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

/-- Retain the entries of an operator that change the energy by exactly `q`. -/
def energyMode (energy : ι → ℤ) (A : Matrix ι ι R) (q : ℤ) : Matrix ι ι R :=
  fun i j => if energy i - energy j = q then A i j else 0

/-- Record the energy change of an operator entry as a Laurent monomial. -/
noncomputable def energyField (energy : ι → ℤ) (h : ℤ) (A : Matrix ι ι R) :
    Matrix ι ι (LaurentPolynomial R) :=
  fun i j => C (A i j) * T (energy i - energy j - h)

variable [Fintype ι]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedFactorization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

/-- An exterior basis state specified by the occupied modes among the first `N` modes. -/
abbrev Occupation (N : ℕ) := Finset (Fin N)

/-- Twice the energy of an occupation state, obtained by summing `2 * r + 1` over its occupied
modes. -/
def doubledEnergy (input : Occupation N) : ℤ := ∑ r ∈ input, (2 * (r.val : ℤ) + 1)

namespace FieldTerm

end FieldTerm

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

/-- A coefficient of exponent `b` for a block of doubled energy `h` changes doubled
energy by `2*b+h`. -/
def ModeHomogeneous (h : ℤ) (Y : ℤ → Matrix S S ℤ) : Prop :=
  ∀ b out input, Y b out input ≠ 0 → energy out = energy input + 2 * b + h

/-- The states whose specified energy is at most `E`. -/
abbrev Cutoff (E : ℤ) := {p : S // energy p ≤ E}

/-- The coefficient of `z^(L-a) w^a` in `(z-w)^L`. -/
def multiplier (L a : ℕ) : ℤ := (-1) ^ a * L.choose a

/-- The power `-s - 1 - L + a` required from the first field after choosing `z^(L-a) * w^a` in
the multiplier. -/
def firstExponent (L : ℕ) (s : ℤ) (a : Fin (L+1)) : ℤ := -s - 1 - L + a.val

/-- The power `s - a` required from the second field after choosing the term of degree `a` in
`w` in the multiplier. -/
def secondExponent (s : ℤ) {L : ℕ} (a : Fin (L+1)) : ℤ := s - a.val

/-- Two factorizations of the signed coefficient, with an integral factor on each side
of the two respective cuts. The finite coordinate types include the binomial index
and the intermediate occupation state. -/
def HasShiftedFactorizations (H E s : ℤ) (m L : ℕ)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ) : Prop :=
    ∃ (p : Fin (L+1) × Cutoff energy (E+H+2*s) → I → Cutoff energy E → ℤ)
      (q : Fin (L+1) × Cutoff energy (E+H+2*s) → J → Cutoff energy E → ℤ)
      (r : Fin (L+1) × Cutoff energy (E+H-2*s) → I → Cutoff energy E → ℤ)
      (t : Fin (L+1) × Cutoff energy (E+H-2*s) → J → Cutoff energy E → ℤ),
    ∀ (i : I) (j : J) (out input : Cutoff energy E),
      (∑ a : Fin (L+1), multiplier L a.val *
        ((X i (firstExponent L s a) * Y j (secondExponent s a)) out.val input.val -
          (-1 : ℤ)^(m*m) *
            (Y j (secondExponent s a) * X i (firstExponent L s a)) out.val input.val)) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedPairing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable [Fintype I] [Fintype J] [Fintype K]

end

open scoped BigOperators Matrix
open Set.powersetCard

/-- The matrix of binomial coefficients before taking exterior powers. -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (i.val.choose j.val : ℤ)

/-- Pascal minors on the energy downset of a fixed occupation number. -/
noncomputable def sectorPascal (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  (compound m (pascalMatrix n)).submatrix Subtype.val Subtype.val

/-- The sign of a full matching in the order of the fermionic fields of Appendix B. -/
def crossingRowSign {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℤ :=
  (-1) ^ (m.choose 2 + ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val)

/-- The signed determinant of the full-contraction coefficients in equation (B.1),
restricted to an energy sector. -/
noncomputable def sectorPairing (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  fun I J => crossingRowSign I.val *
    (compound m (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ))) I.val J.val

/-- The pairing on all nonempty states uses the positive particle-number sectors as blocks. -/
noncomputable def crossingPairing (n bound : ℕ) :
    Matrix (Σ m : Fin n, EnergySector n (m.val + 1) bound)
      (Σ m : Fin n, EnergySector n (m.val + 1) bound) ℤ :=
  Matrix.blockDiagonal' fun m => sectorPairing n (m.val + 1) bound

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ExteriorLevelRates
section

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

/-- The rounded level, capped to leave room for one more generator. -/
noncomputable def level (Q : ℕ) (x : ℝ) : ℕ :=
  min ⌊((Q : ℝ) + 1) / (1 + x)⌋₊ (Q - 1)

/-- The exterior level at tensor power `n` for a marked index of dimension `q`. -/
noncomputable def powerLevel (q : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  level (q ^ n) ((q : ℝ) ^ (s * n))

end ExteriorLevelRates

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedPowers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

/-- The product of `n` copies of the coefficient table, with their marked indices
grouped separately from the background coordinates. -/
def markedPowerTable [CommMonoid k] {B : J → Type} {I : Type} (n : ℕ)
    (T : ((j : J) → B j) → I → k) (b : (j : J) → Fin n → B j) (i : Fin n → I) : k :=
  ∏ t, T (fun j ↦ b j t) (i t)

variable [Field k] [Fintype J]

/-- The index set used for the exterior operators on the powered tensor. -/
noncomputable def markedPowerIndex (I : Type) [Fintype I] (n : ℕ) :
    (Fin n → I) ≃ Fin (Fintype.card I ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

open VPVNP.ExteriorLevelRates

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralLocalizationCone
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- The order properties of restriction that enter the localization argument. -/
structure OrderBounds (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  zero_le (a : S) : 0 ≤ a
  one_le {s : S} (hs : s ≠ 0) : 1 ≤ s
  bounded (a : S) : ∃ n : ℕ, a ≤ (n : S)
  add_mono {a b c d : S} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono (t : S) {a b : S} : a ≤ b → t * a ≤ t * b

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- An ordered difference with a common nonzero denominator. -/
def FractionPositive (f : S →+* A) (x : A) : Prop :=
  ∃ a b s : S, b ≤ a ∧ s ≠ 0 ∧ x * f s = f a - f b

/-- Addition collects the two denominators and retains the numerator comparison. -/
theorem fractionPositive_add [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (hy : FractionPositive f y) :
    FractionPositive f (x + y) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  obtain ⟨c,d,t,hcd,ht,hy⟩ := hy
  refine ⟨t*a+s*c, t*b+s*d, s*t, H.add_mono (H.mul_mono t hab) (H.mul_mono s hcd),
    mul_ne_zero hs ht, ?_⟩
  simp only [map_mul, map_add]
  linear_combination f t * hx + f s * hy

/-- Multiplication by a tensor fraction preserves the cone. -/
theorem fractionPositive_mul [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (t u : S) (hu : u ≠ 0) (hy : y * f u = f t) :
    FractionPositive f (y * x) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  refine ⟨t*a, t*b, s*u, H.mul_mono t hab, mul_ne_zero hs hu, ?_⟩
  simp only [map_mul]
  calc
    _ = (y * f u) * (x * f s) := by ring
    _ = _ := by rw [hy, hx, mul_sub]

theorem fractionPositive_difference [Nontrivial S] {f : S →+* A} {a b : S} (hab : b ≤ a) :
    FractionPositive f (f a - f b) :=
  ⟨a, b, 1, hab, one_ne_zero, by simp⟩

theorem fractionPositive_one [Nontrivial S] (f : S →+* A) (H : OrderBounds S) :
    FractionPositive f 1 := by
  simpa using fractionPositive_difference (f := f) (H.zero_le 1)

theorem fractionPositive_bound (f : S →+* A) (H : OrderBounds S) (x : A)
    (hx : ∃ a b s : S, s ≠ 0 ∧ x * f s = f a - f b) :
    ∃ n : ℕ, FractionPositive f (n • (1 : A) + x) := by
  obtain ⟨a,b,s,hs,hx⟩ := hx
  obtain ⟨n,hn⟩ := H.bounded b
  have hn' : (n : S) ≤ (n : S)*s := by simpa using H.mul_mono (n : S) (H.one_le hs)
  refine ⟨n, (n : S)*s+a, b, s, ?_, hs, ?_⟩
  · exact (hn.trans hn').trans (by simpa using H.add_mono (le_refl ((n:S)*s)) (H.zero_le a))
  · simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast, add_mul, hx]
    ring

variable [Nontrivial S] [NoZeroDivisors S] [CharZero S] [Algebra ℚ A]

/-- The order cone in the rational algebra. Positive rational multiples use
the positive denominator of the scalar and its nonnegative integer numerator. -/
def orderCone (f : S →+* A) (H : OrderBounds S) : PointedCone ℚ A where
  carrier := FractionPositive f
  zero_mem' := by
    change FractionPositive f 0
    simpa using fractionPositive_difference (f := f) (le_refl (0 : S))
  add_mem' := fractionPositive_add H
  smul_mem' q x hx := by
    obtain ⟨a,b,s,hab,hs,hx⟩ := hx
    let k := q.val.num.toNat
    have hden : (q.val.den : S) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_nz
    have hrat := den_mul_algebraMap_eq_num_toNat A q.val q.property
    refine ⟨(k:S)*a, (k:S)*b, (q.val.den:S)*s, H.mul_mono _ hab, mul_ne_zero hden hs, ?_⟩
    change (q.val • x) * _ = _
    simp only [Algebra.smul_def, map_mul, map_natCast]
    calc
      _ = ((q.val.den : A) * algebraMap ℚ A q.val) * (x * f s) := by ring
      _ = _ := by rw [hrat, hx, mul_sub]

@[simp] theorem mem_orderCone (f : S →+* A) (H : OrderBounds S) (x : A) :
    x ∈ orderCone f H ↔ FractionPositive f x := Iff.rfl

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorRestrictionSemiring
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

theorem add_swap (a b : RestrictionClass k J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (directSum_comm_mutual T U)

omit [Nonempty J] in
theorem mul_swap (a b : RestrictionClass k J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (tensorProduct_comm_mutual T U)

theorem mul_distrib (a b c : RestrictionClass k J) :
    a * (b + c) = a*b + a*c :=
  Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_directSum_mutual T U V)

theorem diagonal_succ (n : ℕ) :
    (ofTensor (diagonal (Fin (n+1))) : RestrictionClass k J) = ofTensor (diagonal (Fin n)) + 1 := by
  calc
    _ = ofTensor (diagonal (Fin n ⊕ Fin 1)) :=
      (ofTensor_eq_iff _ _).2 (diagonal_reindex_mutual finSumFinEquiv.symm)
    _ = ofTensor (directSum (diagonal (Fin n)) (diagonal (Fin 1))) :=
      (ofTensor_eq_iff _ _).2 (diagonal_sum_mutual _ _)
    _ = _ := congrArg (ofTensor (diagonal (Fin n)) + ·) ((ofTensor_eq_iff _ _).2 diagonal_unit_mutual)

noncomputable instance : CommSemiring (RestrictionClass k J) where
  nsmul := nsmulRec
  natCast n := ofTensor (diagonal (Fin n))
  natCast_zero := rfl
  natCast_succ := diagonal_succ
  add_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (directSum_assoc_mutual T U V)
  add_comm := add_swap
  add_zero a := Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T)
  zero_add a := (add_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_assoc_mutual T U V)
  mul_comm := mul_swap
  mul_one a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T)
  one_mul a := (mul_swap 1 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T))
  mul_zero a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T)
  zero_mul a := (mul_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T))
  left_distrib := mul_distrib
  right_distrib a b c := by rw [mul_swap (a+b), mul_distrib, mul_swap c a, mul_swap c b]

@[simp] theorem ofTensor_diagonal_fin (n : ℕ) :
    ofTensor (diagonal (Fin n)) = (n : RestrictionClass k J) := rfl

@[simp] theorem ofTensor_eq_zero_iff (T : Tensor.{u,v,0} k J) :
    ofTensor T = 0 ↔ T.coeff = 0 := by
  change ofTensor T = ofTensor (diagonal (Fin 0)) ↔ _
  rw [ofTensor_eq_iff, zero_restricts_iff, and_iff_right (restricts_zero T)]

instance : Nontrivial (RestrictionClass k J) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hz := (ofTensor_eq_zero_iff (k := k) (J := J) unit).1 h
  exact one_ne_zero (α := k) (congrFun hz (fun _ => PUnit.unit))

/-- Nonzero coefficient witnesses in the two factors combine into one in their product. -/
instance : NoZeroDivisors (RestrictionClass k J) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    rw [← ofTensor_tensorProduct, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff]
    contrapose!
    rintro ⟨hT, hU⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
    exact Function.ne_iff.mpr ⟨fun j => (x j, y j), mul_ne_zero hx hy⟩

/-- Rank bounds and monotonicity under independent restrictions supply all
the order hypotheses of strict spectral comparison. -/
theorem orderBounds : Spectral.OrderBounds (RestrictionClass k J) where
  zero_le a := Quotient.inductionOn a restricts_zero
  one_le {a} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact fun h => restricts_unit_of_ne_zero T (fun hT => h ((ofTensor_eq_zero_iff T).2 hT))
  bounded a := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact ⟨_, diagonal_restricts_of_card T⟩
  add_mono {a b c d} := by
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    obtain ⟨C, rfl⟩ := ofTensor_surjective c
    obtain ⟨D, rfl⟩ := ofTensor_surjective d
    exact fun h g => directSum_restricts h g
  mul_mono t {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective t
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    exact fun h => (Restricts.refl T).tensorProduct h

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralCatalyst
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] (H : OrderBounds S)
include H

theorem copy_trade {u v w : S} (h : u + w ≤ v + w) (q : ℕ) :
    (q : S) * u + w ≤ (q : S) * v + w := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = (q : S) * u + (u + w) := by push_cast; ring
      _ ≤ (q : S) * u + (v + w) := H.add_mono le_rfl h
      _ = v + ((q : S) * u + w) := by ring
      _ ≤ v + ((q : S) * v + w) := H.add_mono le_rfl ih
      _ = _ := by push_cast; ring

theorem one_le_product {u v : S} (hu : 1 ≤ u) (hv : 1 ≤ v) : 1 ≤ u * v :=
  hu.trans (by simpa using H.mul_mono u hv)

theorem one_le_succ (n : ℕ) : (1 : S) ≤ (n : S) + 1 := by
  simpa using H.add_mono (H.zero_le (n : S)) (le_rfl (a := (1 : S)))

/-- A common summand in the comparison between `(b+1)cX` and `bcY` can
be traded away by taking `q` copies, with `q c Y` large enough to cover it. -/
theorem remove_additive_slack {x y c w : S} (hc : c ≠ 0) (hy : y ≠ 0) (b : ℕ)
    (h : c * (((b : S) + 1) * x) + w ≤ c * ((b : S) * y) + w) :
    ∃ D : S, 1 ≤ D ∧ D * x ≤ D * y := by
  obtain ⟨r, hr⟩ := H.bounded w
  let q := r + 1
  have hq : (1 : S) ≤ q := by simpa [q] using one_le_succ H r
  have hcy := one_le_product H (H.one_le hc) (H.one_le hy)
  have hw : w ≤ (q : S) * (c * y) := calc
    w ≤ (r : S) := hr
    _ ≤ (q : S) := by simpa [q] using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
    _ ≤ _ := by simpa using H.mul_mono (q : S) hcy
  let D := (q : S) * ((b : S) + 1) * c
  refine ⟨D, one_le_product H (one_le_product H hq (one_le_succ H b)) (H.one_le hc), ?_⟩
  calc
    D * x = (q : S) * (c * (((b : S) + 1) * x)) := by dsimp [D]; ring
    _ ≤ (q : S) * (c * (((b : S) + 1) * x)) + w := by
      simpa using H.add_mono (le_rfl (a := (q : S) * (c * (((b : S) + 1) * x)))) (H.zero_le w)
    _ ≤ (q : S) * (c * ((b : S) * y)) + w := copy_trade H h q
    _ ≤ (q : S) * (c * ((b : S) * y)) + (q : S) * (c * y) := H.add_mono le_rfl hw
    _ = D * y := by dsimp [D]; ring

/-- The same catalyst can be reused once per factor of a tensor power. -/
theorem catalyst_powers {x y D : S} (h : D * x ≤ D * y) (m : ℕ) :
    D * x ^ m ≤ D * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      D * x ^ (m + 1) = x ^ m * (D * x) := by rw [pow_succ]; ring
      _ ≤ x ^ m * (D * y) := H.mul_mono _ h
      _ = y * (D * x ^ m) := by ring
      _ ≤ y * (D * y ^ m) := H.mul_mono _ ih
      _ = D * y ^ (m + 1) := by rw [pow_succ]; ring

/-- The catalyst is bounded by a natural number independent of the power. -/
theorem catalyst_uniform_bound {x y D : S} (hD : 1 ≤ D) (h : D * x ≤ D * y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  obtain ⟨r, hr⟩ := H.bounded D
  refine ⟨r + 1, by omega, ?_⟩
  intro m
  calc
    x ^ m ≤ D * x ^ m := by simpa [mul_comm] using H.mul_mono (x ^ m) hD
    _ ≤ D * y ^ m := catalyst_powers H h m
    _ ≤ (r : S) * y ^ m := by simpa [mul_comm] using H.mul_mono (y ^ m) hr
    _ ≤ _ := by
      have hsucc : (r : S) ≤ (r : S) + 1 := by
        simpa using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
      simpa [mul_comm] using H.mul_mono (y ^ m) hsucc

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralCompactGap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

/-- Monotone semiring homomorphisms, viewed in the ambient space of
real-valued functions on the restriction semiring. -/
def spectrumValues (S : Type*) [CommSemiring S] [Preorder S] : Set (S → ℝ) :=
  {g | ∃ F : S →+* ℝ, Monotone F ∧ ⇑F = g}

theorem spectrumValues_isClosed (S : Type*) [CommSemiring S] [Preorder S] :
    IsClosed (spectrumValues S) := by
  have heq : spectrumValues S = {g : S → ℝ | g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x y, g (x+y) = g x + g y) ∧ (∀ x y, g (x*y) = g x * g y) ∧
      (∀ x y, x ≤ y → g x ≤ g y)} := by
    ext g
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F.map_zero, F.map_one, F.map_add, F.map_mul, fun _ _ h => hF h⟩
    · rintro ⟨h₀, h₁, hAdd, hMul, hOrder⟩
      let F : S →+* ℝ :=
        { toFun := g
          map_zero' := h₀
          map_one' := h₁
          map_add' := hAdd
          map_mul' := hMul }
      exact ⟨F, fun _ _ h => hOrder _ _ h, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y))).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x*y)) ((continuous_apply x).mul (continuous_apply y))).inter <|
    isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun (_ : x ≤ y) =>
      isClosed_le (continuous_apply x) (continuous_apply y)

/-- Tychonoff compactness for the spectral points of Section 2. Each tensor
coordinate lies between zero and an integer rank bound. -/
theorem spectrumValues_isCompact {S : Type*} [CommSemiring S] [Preorder S]
    (H : OrderBounds S) : IsCompact (spectrumValues S) := by
  choose bound hb using H.bounded
  refine (isCompact_univ_pi fun x : S => isCompact_Icc (a := (0 : ℝ)) (b := bound x)).of_isClosed_subset
    (spectrumValues_isClosed S) ?_
  rintro _ ⟨F, hF, rfl⟩ x _
  exact ⟨by simpa using hF (H.zero_le x), by simpa using hF (hb x)⟩

/-- A uniform integer margin for strict comparison over a compact spectrum,
with the topology of pointwise convergence. -/
theorem compact_strict_comparison_margin {S : Type*} {K : Set (S → ℝ)}
    (hK : IsCompact K) {X Y : S} (h : ∀ F ∈ K, F X < F Y) :
    ∃ b : ℕ, ∀ F ∈ K, ((b : ℝ) + 1) * F X < (b : ℝ) * F Y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  let r (F : S → ℝ) := F X / (F Y - F X)
  have hc : ContinuousOn r K := (continuous_apply X).continuousOn.div
    ((continuous_apply Y).sub (continuous_apply X)).continuousOn
    (fun F hF => (sub_pos.mpr (h F hF)).ne')
  obtain ⟨G, _, hG⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨b, hb⟩ := exists_nat_gt (r G)
  refine ⟨b, fun F hF => ?_⟩
  have hlt : r F < b := (hG hF).trans_lt hb
  have hb' := (div_lt_iff₀ (sub_pos.mpr (h F hF))).mp hlt
  linarith

/-- A finite set of generators detects every failure to match the target
values with a uniform relative gap. It can include any specified generators. -/
theorem compact_finite_generator_gap {ι Ω : Type*} [TopologicalSpace Ω] {K : Set Ω}
    (hK : IsCompact K) (value : ι → Ω → ℝ) (target : ι → ℝ)
    (hc : ∀ i, Continuous (value i)) (ht : ∀ i, 0 < target i)
    (hv : ∀ x ∈ K, ∀ i, 0 < value i x)
    (hmismatch : ∀ x ∈ K, ∃ i, value i x ≠ target i)
    (required : Finset ι) :
    ∃ G : Finset ι, required ⊆ G ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∃ i ∈ G, 1 + δ ≤ value i x / target i ∨ 1 + δ ≤ target i / value i x := by
  classical
  let I := ι × {δ : ℝ // 0 < δ}
  let U (p : I) := {x | (1 + p.2.val) * target p.1 < value p.1 x} ∪
    {x | (1 + p.2.val) * value p.1 x < target p.1}
  have hopen (p : I) : IsOpen (U p) :=
    (isOpen_lt continuous_const (hc p.1)).union
      (isOpen_lt (continuous_const.mul (hc p.1)) continuous_const)
  have hcover : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, hi⟩ := hmismatch x hx
    rcases lt_or_gt_of_ne hi with h | h
    · have hr : 1 < target i / value i x := (one_lt_div (hv x hx i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inr ?_⟩
      change (1 + (c - 1)) * value i x < target i
      simpa using (lt_div_iff₀ (hv x hx i)).mp hc₂
    · have hr : 1 < value i x / target i := (one_lt_div (ht i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inl ?_⟩
      change (1 + (c - 1)) * target i < value i x
      simpa using (lt_div_iff₀ (ht i)).mp hc₂
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : K = ∅ := by simpa using hs
    exact ⟨required, Finset.Subset.refl _, 1, by norm_num, by simp [this]⟩
  let δ := s.inf' hne fun p => p.2.val
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p _ => p.2.property
  refine ⟨required ∪ s.image Prod.fst, Finset.subset_union_left, δ, hδ, fun x hx => ?_⟩
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (hs hx)
  have hδp : δ ≤ p.2.val := Finset.inf'_le _ hp
  refine ⟨p.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_⟩
  rcases hxU with h | h
  · exact Or.inl ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (ht p.1)).mpr h).le)
  · exact Or.inr ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (hv x hx p.1)).mpr h).le)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorRestrictionSpectrum
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Real-valued evaluation of a spectral point on restriction classes. -/
noncomputable def ofSpectralPoint (F : SpectralPoint k J) : RestrictionClass k J →+* ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value T : ℝ))
    (fun _ _ h ↦ congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (F.value_eq_of_mutual h))
  map_zero' := by
    change (F.value (diagonal (Fin 0)) : ℝ) = 0
    simp [F.value_diagonal_fin]
  map_one' := by
    change (F.value unit : ℝ) = 1
    simp [F.value_unit]
  map_add' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (directSum T U) : ℝ) = (F.value T : ℝ) + F.value U
    rw [F.value_directSum, NNReal.coe_add]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (tensorProduct T U) : ℝ) = (F.value T : ℝ) * F.value U
    rw [F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem ofSpectralPoint_ofTensor (F : SpectralPoint k J) (T : Tensor.{u,v,0} k J) :
    ofSpectralPoint F (ofTensor T) = (F.value T : ℝ) := rfl

theorem ofSpectralPoint_monotone (F : SpectralPoint k J) : Monotone (ofSpectralPoint F) := by
  intro a b hab
  obtain ⟨T, rfl⟩ := ofTensor_surjective a
  obtain ⟨U, rfl⟩ := ofTensor_surjective b
  exact F.monotone ((ofTensor_le_iff T U).1 hab)

/-- Evaluate a monotone real-valued semiring homomorphism on tensor representatives. -/
noncomputable def toSpectralPoint (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) :
    SpectralPoint k J where
  value T := ⟨f (ofTensor T), by simpa using hf (orderBounds.zero_le (ofTensor T))⟩
  monotone h := hf ((ofTensor_le_iff _ _).2 h)
  value_unit := NNReal.eq f.map_one
  value_zero T hT := NNReal.eq (show f (ofTensor T) = 0 by rw [(ofTensor_eq_zero_iff T).2 hT, map_zero])
  value_directSum T U := NNReal.eq (f.map_add (ofTensor T) (ofTensor U))
  value_tensorProduct T U := NNReal.eq (f.map_mul (ofTensor T) (ofTensor U))

@[simp] theorem coe_toSpectralPoint_value (f : RestrictionClass k J →+* ℝ) (hf : Monotone f)
    (T : Tensor.{u,v,0} k J) : ((toSpectralPoint f hf).value T : ℝ) = f (ofTensor T) := rfl

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralLocalizationRing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The additive Grothendieck group of a semiring, equipped below with the induced ring structure. -/
def G (S : Type*) [CommSemiring S] := Algebra.GrothendieckAddGroup S
deriving AddCommGroup

variable {S : Type*} [CommSemiring S]

abbrev incl : S →+ G S := Algebra.GrothendieckAddGroup.of

theorem exists_sub_incl (z : G S) : ∃ a b : S, z = incl a - incl b := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).surj z
  exact ⟨a, b, eq_sub_iff_add_eq.mpr h⟩

def lift {A : Type*} [AddCommGroup A] (f : S →+ A) : G S →+ A :=
  Algebra.GrothendieckAddGroup.lift f

theorem lift_incl {A : Type*} [AddCommGroup A] (f : S →+ A) (x : S) :
    lift f (incl x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

def product : G S →+ G S →+ G S :=
  lift (lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl)).flip

theorem product_incl (a b : S) : product (incl a) (incl b) = incl (a * b) := by
  unfold product
  rw [lift_incl]
  change lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl) (incl b) a = _
  rw [lift_incl]
  exact congrArg incl (mul_comm b a)

instance : CommRing (G S) where
  __ := (inferInstance : AddCommGroup (G S))
  mul := fun a b => product a b
  one := incl 1
  zero_mul a := DFunLike.congr_fun (map_zero product) a
  mul_zero a := map_zero (product a)
  left_distrib a b c := map_add (product a) b c
  right_distrib a b c := DFunLike.congr_fun (map_add product a b) c
  one_mul x := by
    change product (incl (1 : S)) x = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, product_incl, one_mul]
  mul_one x := by
    change product x (incl (1 : S)) = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_one]
  mul_comm x y := by
    change product x y = product y x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_comm a, mul_comm b]
    abel
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    obtain ⟨e, f, rfl⟩ := exists_sub_incl z
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_assoc]

/-- The canonical semiring homomorphism to the ring of differences. -/
def toG : S →+* G S where
  __ := incl
  map_one' := rfl
  map_mul' a b := (product_incl a b).symm

/-- Two generators agree exactly when adding a common semiring element makes them equal. -/
theorem toG_eq_iff (a b : S) : toG a = toG b ↔ ∃ w : S, a + w = b + w := by
  change AddLocalization.addMonoidOf ⊤ a = AddLocalization.addMonoidOf ⊤ b ↔ _
  rw [AddSubmonoid.LocalizationMap.eq_iff_exists]
  simp [add_comm a, add_comm b]

/-- Every element of the completion is a difference of two generators. -/
theorem exists_sub (z : G S) : ∃ a b : S, z = toG a - toG b := exists_sub_incl z

instance [Countable S] : Countable (G S) := by
  apply Function.Surjective.countable (f := fun p : S × S => toG p.1 - toG p.2)
  intro z
  obtain ⟨a, b, h⟩ := exists_sub z
  exact ⟨(a, b), h.symm⟩

end

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGreedy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- Find the first minimum by scanning the finite indices in their natural order. -/
def firstMinimum {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β) : Fin (n+1) :=
  ((List.finRange (n+1)).argmin f).getD 0

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

end Balancing
end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Position of a bin cut within one cable's interval. -/
def cutOffset (start width cut : ℕ) : ℕ := min width (cut - start)

/-- Width selected from an interval for one matched direction pool. -/
def overlapWidth (start width lo hi : ℕ) : ℕ := cutOffset start width hi - cutOffset start width lo

/-- Reindexing a bit of the selected piece gives exactly the old interval positions between the cuts. -/
theorem in_overlap_iff (start width lo hi i : ℕ) (hiw : i < width) :
    (cutOffset start width lo ≤ i ∧ i < cutOffset start width hi) ↔
      lo ≤ start + i ∧ start + i < hi := by
  unfold cutOffset
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsPools
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open scoped Classical

variable {D : ℕ}

/-- Every part of a pool after its matched prefix belongs to its residual band. -/
theorem poolLabel_residual {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,false) ↔ i.val * p + take i ≤ k ∧
      k < (i.val + 1) * p := by
  simpa [inside, start, stop, Nat.add_mul] using label_iff h (i,false) k

/-- The tail begins just after the last direction pool. -/
theorem poolLabel_tail {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (k : ℕ) :
    poolLabel p take k = none ↔ D * p ≤ k := by
  constructor
  · intro hnone
    by_contra! hlt
    have hp : 0 < p := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlt
    let i : Fin D := ⟨k / p, (Nat.div_lt_iff_lt_mul hp).mpr hlt⟩
    have hlo : i.val * p ≤ k := Nat.div_mul_le_self k p
    have hhi : k < (i.val + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    by_cases hm : k < i.val * p + take i
    · have := (poolLabel_prefix h i k).mpr ⟨hlo,hm⟩
      simp_all
    · have := (poolLabel_residual h i k).mpr ⟨Nat.le_of_not_gt hm,hhi⟩
      simp_all
  · intro hk
    unfold poolLabel
    rw [dite_eq_right]
    rintro ⟨z,hz⟩
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right p z.1.isLt).trans hk)) (bounds h hz).2

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.Barycenter
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

/-- The squared-distance form (4.2) of the CAT(0) geodesic inequality. The
point at fraction `t` along `xy` satisfies the bound for every test point. -/
def HasCATZeroSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrassmannFourPoint
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open VPVNP.SpectralGeometry

variable {V : Type*}

/-- The squared-distance upper bound from the midpoint of `ac` to `b`. -/
noncomputable def midpointUpper (D : V → V → ℝ) (a b c : V) : ℝ :=
  (D a b + D b c) / 2 - D a c / 4

/-- Closed four-point conditions inherited from CAT(0) squared distances. -/
def catZeroArrays (V : Type*) : Set (V → V → ℝ) :=
  {D | (∀ a b, 0 ≤ D a b) ∧ (∀ a b, D a b = D b a) ∧ (∀ a, D a a = 0) ∧
    (∀ a b c, 0 ≤ midpointUpper D a b c) ∧
    (∀ a b c d, √(D b d) ≤ √(midpointUpper D a b c) + √(midpointUpper D a d c))}

/-- The four-point properties used by the averaging and rigidity arguments
on the binary Grassmannian. At equality both pairs of opposite sides agree. -/
structure QuadBounds (D : V → V → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  symm : ∀ a b, D a b = D b a
  diag : ∀ a, D a a = 0
  quad : ∀ a b c d, D a c + D b d ≤ D a b + D b c + D c d + D d a
  opposite : ∀ a b c d, D a c + D b d = D a b + D b c + D c d + D d a →
    D a b = D c d ∧ D b c = D d a

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GeneratorProducts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A B ι E : Type*} [CommMonoid A] [CommMonoid B]

/-- Separate the finite product into its old factors and its added factors.
The two groups can have different, individually prescribed exponents. -/
theorem fold_generatorProduct (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (p : ι ⊕ E → ℕ) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ p i =
      φ (∏ j ∈ s.toLeft, old j ^ p (.inl j)) * ∏ j ∈ s.toRight, extra j ^ p (.inr j) := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Function.comp_apply, Sum.elim_inr, map_prod, map_pow]

/-- A monomial of finite support contains every extra generator to its
prescribed power. Exponents outside its support contribute units. -/
theorem fold_generatorMonomial [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (d : (ι ⊕ E) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) extra i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * ∏ j, extra j ^ d (.inr j) := by
  classical
  rw [Finsupp.prod, fold_generatorProduct]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h : d (.inr j) = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hj (Finset.mem_toRight.mpr h))
  simp [h]

/-- If all extra generators are required, each appears exactly `e` times
in the reference monomial. -/
theorem fold_generatorBalanced [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (e : ℕ) (hs : ∀ j, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * ∏ j, extra j ^ e := by
  have hall : s.toRight = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ Finset.mem_toRight.mpr (hs j))
  simpa only [hall] using fold_generatorProduct φ old extra s (fun _ ↦ e)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.Normalization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The number of binomial groups has exponential growth rate one. -/
theorem tendsto_binomialGroupCount_root :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have lim := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, one_div] using lim

/-- A factor `m + 1` in a comparison of all powers disappears in the growth rate. -/
theorem le_of_binomialGroupCount_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m → x ^ m ≤ ((m : ℝ) + 1) * y ^ m) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹ * y) atTop (𝓝 y) := by
    simpa only [one_mul] using tendsto_binomialGroupCount_root.mul_const y
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have := Real.rpow_le_rpow (pow_nonneg hx m) (h m hm) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  simpa only [Real.mul_rpow (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg hy m),
    Real.pow_rpow_inv_natCast hx hm.ne', Real.pow_rpow_inv_natCast hy hm.ne'] using this

/-- Lemma 2.3's binomial-group bounds imply additivity of the normalized
value. `h` is the positive exponent of the embedded local diagonal, `a` and
`b` are the normalized values of two tensors, and `z` is the normalized
value of their direct sum. -/
theorem normalizedAdditivity_of_binomialBounds {a b z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 < h)
    (group_le : ∀ m j : ℕ, 0 < m → j ≤ m →
      (a ^ j * b ^ (m - j) * m.choose j) ^ h ≤ (z ^ m) ^ h)
    (expansion_le : ∀ m : ℕ, 0 < m → (z ^ m) ^ h ≤
      ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * m.choose j) ^ h) :
    z = a + b := by
  let A (m j : ℕ) := a ^ j * b ^ (m - j) * m.choose j
  have hA (m j : ℕ) : 0 ≤ A m j := by dsimp [A]; positivity
  have sumA (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A m j = (a + b)^m := (add_pow a b m).symm
  have constSum (m : ℕ) (c : ℝ) :
      ∑ _j ∈ Finset.range (m + 1), c = ((m : ℝ) + 1) * c := by simp
  apply le_antisymm
  · apply (Real.rpow_le_rpow_iff hz (add_nonneg ha hb) hh).mp
    apply le_of_binomialGroupCount_pow_le (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
    intro m hm
    calc
      (z ^ h) ^ m = (z ^ m) ^ h := by
        rw [← Real.rpow_natCast_mul hz, mul_comm (m : ℝ), Real.rpow_mul_natCast hz]
      _ ≤ ∑ j ∈ Finset.range (m + 1), A m j ^ h := expansion_le m hm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ((a + b)^m) ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.rpow_le_rpow (hA m j) _ hh.le
        rw [← sumA m]
        exact Finset.single_le_sum (fun k _ ↦ hA m k) hj
      _ = ((m : ℝ) + 1) * ((a + b) ^ h) ^ m := by
        rw [constSum, ← Real.rpow_natCast_mul (add_nonneg ha hb), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (add_nonneg ha hb)]
  · apply le_of_binomialGroupCount_pow_le (add_nonneg ha hb) hz
    intro m hm
    rw [← sumA, ← constSum]
    apply Finset.sum_le_sum
    intro j hj
    exact (Real.rpow_le_rpow_iff (hA m j) (pow_nonneg hz _) hh).mp
      (group_le m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem subadditive_sum_le {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {ι : Type*} (s : Finset ι) (t : ι → S) :
    f (∑ i ∈ s, t i) ≤ ∑ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The numerical bounds of Lemma 2.3 follow from the semiring binomial
expansion. The embedded tensor value is multiplicative, subadditive on
direct sums, and monotone under projection onto either direct summand. -/
theorem normalized_multiplicative_value_add {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsummand : ∀ x y, f x ≤ f (x + y))
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {h : ℝ} (hh : 0 < h)
    (hdiag : ∀ n : ℕ, f n = (n : ℝ) ^ h) (x y : S) :
    f (x + y) ^ h⁻¹ = f x ^ h⁻¹ + f y ^ h⁻¹ := by
  let term (m j : ℕ) := x ^ j * y ^ (m - j) * m.choose j
  have hx := hf x
  have hy := hf y
  have groupValue (m j : ℕ) :
      ((f x ^ h⁻¹) ^ j * (f y ^ h⁻¹) ^ (m - j) * m.choose j) ^ h = f (term m j) := by
    dsimp only [term]
    rw [map_mul, map_mul, map_pow, map_pow, hdiag]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_mul (hf x), ← Real.rpow_mul (hf y)]
    have cancel (n : ℕ) : h⁻¹ * ((n : ℝ) * h) = n := by field_simp
    rw [cancel, cancel, Real.rpow_natCast, Real.rpow_natCast]
  have totalValue (m : ℕ) : ((f (x + y) ^ h⁻¹) ^ m) ^ h = f ((x + y) ^ m) := by
    rw [map_pow, ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _), ← Real.rpow_mul (hf _),
      show h⁻¹ * ((m : ℝ) * h) = m by field_simp, Real.rpow_natCast]
  apply normalizedAdditivity_of_binomialBounds (Real.rpow_nonneg (hf x) _)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (hf _) _) hh
  · intro m j _ hj
    rw [groupValue, totalValue, add_pow]
    change f (term m j) ≤ f (∑ i ∈ Finset.range (m + 1), term m i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact hsummand _ _
  · intro m _
    simp only [groupValue, totalValue, add_pow]
    exact subadditive_sum_le f hadd _ _

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ConfigurationLimits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A matrix of labeled wire distances realized at one spectral point and one
positive common scale. -/
def Realizes (k : Type u) [Field k] {J : Type v} [Fintype J] {ι : Type*}
    (label : ι → J) (d : ι × ι → ℝ) : Prop :=
  ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
    t * G.wireDistance (label i.1) (label i.2) = d i

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralLocalization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The multiplicative system in the ring of formal differences. For a tensor
semiring without zero divisors it is exactly the image of the nonzero tensors. -/
def denominators (S : Type*) [CommSemiring S] : Submonoid (G S) :=
  (nonZeroDivisors S).map toG.toMonoidHom

/-- Ring of formal differences localized at the images of the non-zero-divisors of the
semiring. -/
abbrev A (S : Type*) [CommSemiring S] := Localization (denominators S)

variable {S : Type*} [CommSemiring S]

/-- The canonical map to the ring in which every nonzero tensor is invertible. -/
def toA : S →+* A S := (algebraMap (G S) (A S)).comp toG

instance [Countable S] : Countable (A S) :=
  (IsLocalization.mk'_surjective (denominators S) (S := A S)).countable

variable [NoZeroDivisors S]

theorem toA_isUnit {s : S} (hs : s ≠ 0) : IsUnit (toA s) :=
  IsLocalization.map_units (M := denominators S) (A S)
    ⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩

instance [CharZero S] : Algebra ℚ (A S) :=
  ratAlgebraOfUnits _ fun n hn => by
    simpa only [map_natCast] using toA_isUnit (S := S) (Nat.cast_ne_zero.mpr hn)

/-- The inverse of the image of a nonzero tensor, chosen as the fraction with
numerator one. -/
def fractionInverse (s : S) (hs : s ≠ 0) : A S :=
  IsLocalization.mk' (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

theorem fraction_inverse_spec (s : S) (hs : s ≠ 0) :
    fractionInverse s hs * toA s = 1 := by
  unfold fractionInverse toA
  rw [RingHom.comp_apply]
  simpa only [map_one] using IsLocalization.mk'_spec (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

omit [NoZeroDivisors S] in
theorem one_add_ne_zero_of_rank (rank : S →+* ℕ) (s : S) : 1 + s ≠ 0 := by
  intro he
  have h := congrArg rank he
  simp only [map_add, map_one, map_zero] at h
  omega

variable [Nontrivial S]

/-- A localized element has one denominator and a difference of two original
semiring elements as numerator. -/
theorem exists_fraction (x : A S) :
    ∃ a b s : S, s ≠ 0 ∧ x * toA s = toA a - toA b := by
  obtain ⟨⟨g, ⟨m, hm⟩⟩, h⟩ := IsLocalization.surj (denominators S) x
  obtain ⟨s, hs, rfl⟩ : ∃ s : S, s ∈ nonZeroDivisors S ∧ toG s = m := hm
  obtain ⟨a,b,rfl⟩ := exists_sub g
  exact ⟨a,b,s, mem_nonZeroDivisors_iff_ne_zero.mp hs, by simpa only [toA, RingHom.comp_apply,
    map_sub] using h⟩

/-- Clearing an equality of images in the localized completion produces both
a common nonzero factor and a common summand in the original semiring. -/
theorem toA_eq_iff (a b : S) : toA a = toA b ↔
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*a + w = c*b + w := by
  change algebraMap (G S) (A S) (toG a) = algebraMap (G S) (A S) (toG b) ↔ _
  rw [IsLocalization.eq_iff_exists (denominators S)]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨c,hc,rfl⟩ : ∃ c : S, c ∈ nonZeroDivisors S ∧ toG c = m := hm
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, (toG_eq_iff _ _).mp ?_⟩
    simpa only [map_mul] using h
  · rintro ⟨c,hc,w,hw⟩
    refine ⟨⟨toG c, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hc)⟩, ?_⟩
    simpa only [map_mul] using (toG_eq_iff _ _).mpr ⟨w,hw⟩

variable [Preorder S]

/-- Membership of a difference in the order cone clears to a single
restriction with a multiplicative catalyst and a common additive term. -/
theorem clear_comparison (H : OrderBounds S) {x y : S}
    (h : FractionPositive toA (toA y - toA x)) :
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*x+w ≤ c*y+w := by
  obtain ⟨a,b,s,hab,hs,h⟩ := h
  have he : toA (s*y + b) = toA (s*x + a) := by
    simp only [map_mul, map_add]
    linear_combination h
  obtain ⟨c,hc,w,hw⟩ := (toA_eq_iff _ _).mp he
  refine ⟨c*s, mul_ne_zero hc hs, c*b+w, ?_⟩
  calc
    _ = c*(s*x+b)+w := by ring
    _ ≤ c*(s*x+a)+w := H.add_mono (H.mul_mono c (H.add_mono (le_refl _) hab)) (le_refl _)
    _ = c*(s*y+b)+w := hw.symm
    _ = _ := by ring

variable [CharZero S]

theorem orderCone_bound (H : OrderBounds S) (x : A S) :
    ∃ n : ℕ, n • (1 : A S) + x ∈ orderCone toA H :=
  fractionPositive_bound toA H x (exists_fraction x)

theorem one_mem_orderCone (H : OrderBounds S) : (1 : A S) ∈ orderCone toA H :=
  fractionPositive_one toA H

/-- A monotone flattening rank excludes minus the unit from the order cone. -/
theorem neg_one_notMem_orderCone (H : OrderBounds S) (rank : S →+* ℕ)
    (hmono : Monotone rank) : (-1 : A S) ∉ orderCone toA H := by
  intro h
  have hp : FractionPositive toA (toA (0:S) - toA (1:S)) := by
    simpa only [map_zero, map_one, zero_sub, mem_orderCone] using h
  obtain ⟨c,hc,w,hw⟩ := clear_comparison H hp
  have hr := hmono hw
  have hrc := hmono (H.one_le hc)
  simp only [mul_zero, zero_add, mul_one, map_add, map_one] at hr hrc
  omega

/-- All tensor fractions, including the two multipliers in the extreme-state
argument, preserve the order cone. -/
theorem orderCone_mul_of_fraction (H : OrderBounds S) {x y : A S}
    (hx : x ∈ orderCone toA H) (t u : S) (hu : u ≠ 0) (hy : y * toA u = toA t) :
    y*x ∈ orderCone toA H :=
  fractionPositive_mul H hx t u hu hy

theorem orderCone_mul_tensor (H : OrderBounds S) (s : S) {x : A S}
    (hx : x ∈ orderCone toA H) : toA s * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx s 1 one_ne_zero (by simp)

theorem orderCone_mul_inv (H : OrderBounds S) (s : S) (hs : s ≠ 0) {x : A S}
    (hx : x ∈ orderCone toA H) : fractionInverse s hs * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx 1 s hs (by simpa using fraction_inverse_spec s hs)

end

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSeparation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set Submodule

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a positive rational-linear functional in one new direction. -/
theorem rational_extension_step (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  let lows : Set ℝ := {u | ∃ a : f.domain, (a : E) + y ∈ s ∧ u = -f a}
  have compat (a b : f.domain) (ha : (a : E) + y ∈ s) (hb : (b : E) - y ∈ s) :
      -f a ≤ f b := by
    have hab : ((a + b : f.domain) : E) ∈ s := by
      have h := s.add_mem ha hb
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at h
      exact h
    exact neg_le_iff_add_nonneg.mpr (by simpa only [f.map_add, add_comm] using nonneg _ hab)
  have upper (b : f.domain) (hb : (b : E) - y ∈ s) : f b ∈ upperBounds lows := by
    rintro _ ⟨a, ha, rfl⟩
    exact compat a b ha hb
  obtain ⟨b, hb⟩ := dense (-y)
  have bound : BddAbove lows := ⟨f b, upper b (by simpa only [sub_eq_add_neg] using hb)⟩
  obtain ⟨a, ha⟩ := dense y
  have inhabited : lows.Nonempty := ⟨-f a, a, ha, rfl⟩
  let c := sSup lows
  have lower_value (x : f.domain) (hx : (x : E) + y ∈ s) : 0 ≤ f x + c :=
    neg_le_iff_add_nonneg'.mp (le_csSup bound ⟨x, hx, rfl⟩)
  have upper_value (x : f.domain) (hx : (x : E) - y ∈ s) : 0 ≤ f x - c :=
    sub_nonneg.mpr (csSup_le inhabited (upper x hx))
  refine ⟨f.supSpanSingleton y c hy, lt_of_le_of_ne (f.left_le_sup _ _) ?_, ?_⟩
  · intro heq
    apply hy
    rw [heq, LinearPMap.domain_supSpanSingleton]
    exact mem_sup_right (mem_span_singleton_self _)
  · rintro ⟨z, hz⟩ hcone
    obtain ⟨x, hx, z', hz', rfl⟩ := mem_sup.mp hz
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz'
    change x + r • y ∈ s at hcone
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    let u : f.domain := ⟨x, hx⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t := -r
      have ht : 0 < t := neg_pos.mpr hr
      have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      have hnorm : ((t⁻¹ • u : f.domain) : E) - y ∈ s := by
        apply (s.smul_mem_iff ht).mp
        simpa only [Submodule.coe_smul, smul_sub, smul_smul, ht', one_smul, t, neg_smul,
          sub_neg_eq_add] using hcone
      have hval := smul_nonneg ht.le (upper_value (t⁻¹ • u) hnorm)
      simpa only [smul_sub, f.map_smul, RingHom.id_apply, smul_smul, ht', one_smul, t, neg_smul,
        sub_neg_eq_add] using hval
    · simpa only [zero_smul, add_zero] using
        (nonneg u (by simpa only [zero_smul, add_zero] using hcone))
    · have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hnorm : ((r⁻¹ • u : f.domain) : E) + y ∈ s := by
        apply (s.smul_mem_iff hr).mp
        simpa only [Submodule.coe_smul, smul_add, smul_smul, hr', one_smul] using hcone
      have hval := smul_nonneg hr.le (lower_value (r⁻¹ • u) hnorm)
      simpa only [smul_add, f.map_smul, RingHom.id_apply, smul_smul, hr', one_smul] using hval

/-- An increasing chain of positive partial functionals is positive on the union
of its domains. -/
theorem chain_positive (P : PointedCone ℚ E) (c : Set (E →ₗ.[ℚ] ℝ))
    (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (hpos : ∀ p ∈ c, ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x) :
    ∀ x : (LinearPMap.sSup c hc).domain, (x : E) ∈ P → 0 ≤ LinearPMap.sSup c hc x := by
  rintro ⟨x, hx⟩ hPx
  obtain ⟨p, hpc, hpx⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).mp hx
  rw [LinearPMap.sSup_apply hc hpc ⟨x, hpx⟩]
  exact hpos p hpc ⟨x, hpx⟩ hPx

/-- A real-valued positive functional on a rational subspace extends whenever
the subspace contains a translate of every vector into the cone. -/
theorem rational_riesz_extension (P : PointedCone ℚ E) (p : E →ₗ.[ℚ] ℝ)
    (hp : ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x)
    (hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ P) :
    ∃ f : E →ₗ[ℚ] ℝ, (∀ x : p.domain, f x = p x) ∧ ∀ x ∈ P, 0 ≤ f x := by
  let positive := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, (x : E) ∈ P → 0 ≤ q x}
  have hub : ∀ c ⊆ positive, IsChain (· ≤ ·) c → ∀ q ∈ c,
      ∃ b ∈ positive, ∀ r ∈ c, r ≤ b := by
    intro c hsub hchain q hqc
    refine ⟨LinearPMap.sSup c hchain.directedOn, ?_, fun _ hr => LinearPMap.le_sSup _ hr⟩
    exact chain_positive P c ⟨q, hqc⟩ hchain.directedOn fun _ hr => hsub hr
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ positive hub p hp
  have htop : q.domain = ⊤ := by
    by_contra hproper
    have hcofinal (y : E) : ∃ x : q.domain, (x : E) + y ∈ P := by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, hpq.1 x.property⟩, hx⟩
    obtain ⟨r, hqr, hr⟩ := rational_extension_step P q hq hcofinal hproper
    exact hqr.not_ge (hmax hr hqr.le)
  let inc : E →ₗ[ℚ] q.domain := LinearMap.id.codRestrict q.domain (fun x => htop ▸ trivial)
  refine ⟨q.toFun.comp inc, ?_, ?_⟩
  · intro x
    exact (hpq.2 (y := inc (x : E)) rfl).symm
  · intro x hx
    exact hq (inc x) hx

/-- The cone obtained by adjoining the ray generated by `-z` to `P`. -/
def augmentCone (P : PointedCone ℚ E) (z : E) : PointedCone ℚ E :=
  P ⊔ PointedCone.hull ℚ {-z}

theorem le_augmentCone (P : PointedCone ℚ E) (z : E) : P ≤ augmentCone P z :=
  le_sup_left

theorem neg_mem_augmentCone (P : PointedCone ℚ E) (z : E) : -z ∈ augmentCone P z :=
  (show PointedCone.hull ℚ {-z} ≤ augmentCone P z from le_sup_right)
    (PointedCone.subset_hull (Set.mem_singleton (-z)))

theorem mem_augmentCone_iff {P : PointedCone ℚ E} {z x : E} :
    x ∈ augmentCone P z ↔ ∃ p ∈ P, ∃ r : ℚ, 0 ≤ r ∧ p - r • z = x := by
  rw [augmentCone, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨⟨r, hr⟩, hyr⟩ := Submodule.mem_span_singleton.mp hy
    change r • (-z) = y at hyr
    subst y
    exact ⟨p, hp, r, hr, by simpa [sub_eq_add_neg] using h⟩
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact ⟨p, hp, r • (-z), Submodule.mem_span_singleton.mpr ⟨⟨r, hr⟩, rfl⟩,
      by simp [sub_eq_add_neg]⟩

/-- If `z` lies outside the cone, adjoining `-z` still excludes the negative order unit. -/
theorem neg_notMem_augmentCone {P : PointedCone ℚ E} {e z : E}
    (he : e ∈ P) (hne : -e ∉ P) (hz : z ∉ P) : -e ∉ augmentCone P z := by
  intro h
  obtain ⟨p, hp, r, hr, hrepr⟩ := mem_augmentCone_iff.mp h
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_smul, sub_zero] at hrepr
    exact hne (hrepr ▸ hp)
  · have hrz : r • z = p + e := by
      rw [sub_eq_iff_eq_add] at hrepr
      rw [hrepr]
      simp [add_comm]
    apply hz
    apply (PointedCone.smul_mem_iff P hpos).mp
    exact hrz ▸ P.add_mem hp he

/-- The functional on the order-unit line sends a rational multiple of the unit
to its coefficient. Cone positivity and the order-unit property make this line
a suitable initial domain for positive extension. -/
theorem exists_orderUnitLine (P : PointedCone ℚ E) (e : E)
    (hne : -e ∉ P) (horder : ∀ y : E, ∃ n : ℕ, n • e + y ∈ P) :
    ∃ f : E →ₗ.[ℚ] ℝ, ∃ he : e ∈ f.domain,
      f ⟨e, he⟩ = 1 ∧
      (∀ x : f.domain, (x : E) ∈ P → 0 ≤ f x) ∧
      ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ P := by
  have h0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [neg_zero] using P.zero_mem)
  let f : E →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton e 1 h0
  have he : e ∈ f.domain := Submodule.mem_span_singleton_self e
  refine ⟨f, he, LinearPMap.mkSpanSingleton_apply ℚ ℚ h0 1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hP
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : 0 ≤ r := by
      by_contra! hneg
      apply hne
      have hsc : 0 ≤ -r⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
      have hs := P.smul_mem hsc hP
      simpa [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne] using hs
    change 0 ≤ LinearPMap.mkSpanSingleton' e (1 : ℝ) _ ⟨r • e, hx⟩
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, Rat.smul_def, mul_one]
    exact_mod_cast hr
  · intro y
    obtain ⟨n, hn⟩ := horder y
    exact ⟨⟨n • e, f.domain.nsmul_mem he n⟩, hn⟩

/-- A vector outside the rational order-unit cone admits a normalized
nonnegative functional whose value on the vector is at most zero. -/
theorem separate_order_unit (P : PointedCone ℚ E) (e z : E) (he : e ∈ P)
    (hneg : -e ∉ P) (horder : ∀ x : E, ∃ n : ℕ, n • e + x ∈ P) (hz : z ∉ P) :
    ∃ f : E →ₗ[ℚ] ℝ, f e = 1 ∧ (∀ x ∈ P, 0 ≤ f x) ∧ f z ≤ 0 := by
  let Q := augmentCone P z
  have hQneg : -e ∉ Q := neg_notMem_augmentCone he hneg hz
  have hQorder (x : E) : ∃ n : ℕ, n • e + x ∈ Q := by
    obtain ⟨n, hn⟩ := horder x
    exact ⟨n, le_augmentCone P z hn⟩
  obtain ⟨p, hep, hpone, hppos, hpdense⟩ := exists_orderUnitLine Q e hQneg hQorder
  obtain ⟨f, hfp, hfpos⟩ := rational_riesz_extension Q p hppos hpdense
  have hfe : f e = 1 := (hfp ⟨e, hep⟩).trans hpone
  refine ⟨f, hfe, fun x hx => hfpos x (le_augmentCone P z hx), ?_⟩
  simpa only [map_neg, neg_nonneg] using hfpos (-z) (neg_mem_augmentCone P z)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralStates
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Real-valued rational-linear functionals normalized to one at the unit and nonnegative on
the specified cone. -/
def states (P : PointedCone ℚ A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

/-- The rational-linear map underlying a normalized positive state on the cone. -/
def stateLinearMap {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P) : A →ₗ[ℚ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

theorem states_isClosed (P : PointedCone ℚ A) : IsClosed (states P) := by
  unfold states
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) (by fun_prop)).inter ?_
  refine (isClosed_iInter fun (r : ℚ) => isClosed_iInter fun (x : A) =>
    isClosed_eq (continuous_apply (r • x)) (by fun_prop)).inter ?_
  exact isClosed_iInter fun (x : A) => isClosed_iInter fun (_ : x ∈ P) =>
    isClosed_le continuous_const (continuous_apply x)

theorem states_isCompact (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P) : IsCompact (states P) := by
  choose bound hb using orderUnit
  refine (isCompact_univ_pi fun (x : A) =>
    isCompact_Icc (a := -(bound x : ℝ)) (b := (bound (-x) : ℝ))).of_isClosed_subset
    (states_isClosed P) ?_
  intro f hf x _
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hpos (a : A) : 0 ≤ L (bound a • (1 : A) + a) := hf.2.2.2 _ (hb a)
  have hlo := hpos x
  have hhi := hpos (-x)
  simp only [map_add, map_neg] at hlo hhi
  rw [map_nsmul L, h1, nsmul_eq_mul, mul_one] at hlo hhi
  change -(bound x : ℝ) ≤ L x ∧ L x ≤ bound (-x)
  constructor <;> linarith

/-- A minimizing face contains a state extreme in the original set. -/
theorem exists_extreme_state_le (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    (z : A) {f₀ : A → ℝ} (hf₀ : f₀ ∈ states P) :
    ∃ f ∈ (states P).extremePoints ℝ, f z ≤ f₀ z := by
  let s := states P
  let face := {f ∈ s | ∀ g ∈ s, -g z ≤ -f z}
  have exposed : IsExposed ℝ s face := fun _ => ⟨-ContinuousLinearMap.proj z, rfl⟩
  have comp := states_isCompact P orderUnit
  obtain ⟨g, hg, hmax⟩ := comp.exists_isMaxOn ⟨f₀, hf₀⟩ (continuous_apply z).neg.continuousOn
  obtain ⟨f, h⟩ := (exposed.isCompact comp).extremePoints_nonempty ⟨g, hg, hmax⟩
  exact ⟨f, exposed.isExtreme.extremePoints_subset_extremePoints h,
    neg_le_neg_iff.mp (h.1.2 _ hf₀)⟩

theorem reweighted_state {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P)
    (u : A) (hu : 0 < f u) (hstable : ∀ x ∈ P, u * x ∈ P) :
    (fun x => f (u * x) / f u) ∈ states P := by
  refine ⟨by simp [hu.ne'], fun x y => ?_, fun r x => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [mul_add, hf.2.1, add_div]
  · dsimp only
    rw [mul_smul_comm, hf.2.2.1]
    simp [Rat.smul_def, mul_div_assoc]
  · exact div_nonneg (hf.2.2.2 _ (hstable x hx)) hu.le

/-- Splitting the unit into two positive multipliers makes both reweighted
states coincide with an extreme state. This is the multiplicativity step of A.1. -/
theorem extreme_state_mul_of_split {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {u v : A} (huv : u + v = 1)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) :
    (∀ x, f (u*x) = f u * f x) ∧ ∀ x, f (v*x) = f v * f x := by
  let g := fun x => f (u*x) / f u
  let h := fun x => f (v*x) / f v
  have hf := he.1
  have hg : g ∈ states P := reweighted_state hf u hu su
  have hh : h ∈ states P := reweighted_state hf v hv sv
  have hseg : f ∈ openSegment ℝ g h := by
    refine ⟨f u, f v, hu, hv, by rw [← hf.2.1, huv, hf.1], ?_⟩
    funext x
    change f u * (f (u*x) / f u) + f v * (f (v*x) / f v) = f x
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← hf.2.1, ← add_mul, huv, one_mul]
  have fg := (mem_extremePoints_iff_left.mp he).2 _ hg _ hh hseg
  have fh := (mem_extremePoints_iff_left.mp he).2 _ hh _ hg ((openSegment_symm ℝ g h) ▸ hseg)
  constructor
  · intro x
    have hx : f (u*x) / f u = f x := congrFun fg x
    exact (div_eq_iff hu.ne').mp hx |>.trans (mul_comm _ _)
  · intro x
    have hx : f (v*x) / f v = f x := congrFun fh x
    exact (div_eq_iff hv.ne').mp hx |>.trans (mul_comm _ _)

/-- If `v*s=u`, the split proves multiplicativity on the original element `s`. -/
theorem extreme_state_mul_generator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {s u v : A} (huv : u+v=1) (hs : v*s=u)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u*x ∈ P) (sv : ∀ x ∈ P, v*x ∈ P) (x : A) :
    f (s*x) = f s * f x := by
  obtain ⟨hmulu, hmulv⟩ := extreme_state_mul_of_split he huv hu hv su sv
  apply mul_left_cancel₀ hv.ne'
  rw [← hmulv, ← mul_assoc v s x, hs, hmulu, ← mul_assoc, ← hmulv, hs]

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralStateHom
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A unit whose multiplication preserves an order-unit cone has strictly
positive value at every normalized positive state. -/
theorem state_pos_of_unit_multiplier {P : PointedCone ℚ A} {f : A → ℝ}
    (hf : f ∈ states P) (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {v : A} (hv : IsUnit v) (hstable : ∀ x ∈ P, v * x ∈ P) : 0 < f v := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  obtain ⟨n, hn⟩ := orderUnit (-w)
  have hp := hstable _ hn
  simp only [mul_add, mul_smul_comm, mul_one, mul_neg, hw] at hp
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hval : 0 ≤ L (n • v + -(1 : A)) := hf.2.2.2 _ hp
  simp only [map_add, map_neg, map_nsmul, h1] at hval
  rw [nsmul_eq_mul] at hval
  change 0 < L v
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h
  linarith

/-- A tensor unit acts multiplicatively on every extreme state when it and
the reciprocal of its sum with the unit preserve the cone. -/
theorem extreme_state_mul_of_unit_denominator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {s v : A} (hs : IsUnit s) (hden : v * (1 + s) = 1)
    (ss : ∀ x ∈ P, s * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) (x : A) :
    f (s * x) = f s * f x := by
  have hv : IsUnit v := .of_mul_eq_one _ hden
  have su (y : A) (hy : y ∈ P) : (v * s) * y ∈ P := by
    rw [mul_assoc]
    exact sv _ (ss _ hy)
  apply extreme_state_mul_generator he (u := v * s) (v := v) _ rfl
    (state_pos_of_unit_multiplier he.1 orderUnit (hv.mul hs) su)
    (state_pos_of_unit_multiplier he.1 orderUnit hv sv) su sv x
  simpa only [mul_add, mul_one, add_comm v] using hden

section Tensor

variable {S : Type*} [CommSemiring S] [NoZeroDivisors S] [Nontrivial S] [Preorder S] [CharZero S]
variable {H : OrderBounds S} {f : Spectral.A S → ℝ}

/-- Extreme states multiply by every tensor in the localization. -/
theorem extreme_state_mul_tensor
    (he : f ∈ (states (orderCone toA H)).extremePoints ℝ) (rank : S →+* ℕ)
    (s : S) (x : Spectral.A S) : f (toA s * x) = f (toA s) * f x := by
  by_cases hs : s = 0
  · subst s
    have hzero : f 0 = 0 := map_zero (stateLinearMap he.1)
    simp only [map_zero, zero_mul, hzero]
  · let hn := one_add_ne_zero_of_rank rank s
    let v := fractionInverse (1 + s) hn
    have hden : v * (1 + toA s) = 1 := by
      simpa only [v, map_add, map_one] using fraction_inverse_spec (1 + s) hn
    exact extreme_state_mul_of_unit_denominator he (orderCone_bound H) (toA_isUnit hs) hden
      (fun _ => orderCone_mul_tensor H s) (fun _ => orderCone_mul_inv H _ hn) x

/-- Restriction of an extreme state to the original tensor semiring. -/
noncomputable def extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : S →+* ℝ where
  toFun s := f (toA s)
  map_zero' := by rw [map_zero]; exact map_zero (stateLinearMap he.1)
  map_one' := by rw [map_one]; exact he.1.1
  map_add' a b := by rw [map_add]; exact he.1.2.1 _ _
  map_mul' a b := by rw [map_mul]; exact extreme_state_mul_tensor he rank _ _

@[simp] theorem extremeStateHom_apply (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) (s : S) : extremeStateHom he rank s = f (toA s) := rfl

theorem monotone_extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : Monotone (extremeStateHom he rank) := by
  intro a b hab
  let L := stateLinearMap he.1
  have hp : toA b - toA a ∈ orderCone toA H := fractionPositive_difference hab
  have h : 0 ≤ L (toA b - toA a) := he.1.2.2.2 _ hp
  exact sub_nonneg.mp (by rwa [map_sub] at h)

/-- Strict comparison at every spectral point places the corresponding
difference inside the order cone of the localization. -/
theorem fractionPositive_of_spectrum_lt (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank) (x y : S)
    (hlt : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    FractionPositive toA (toA y - toA x) := by
  let P := orderCone toA H
  let z := toA y - toA x
  change z ∈ P
  by_contra hz
  obtain ⟨L, hL1, hLp, hLz⟩ := separate_order_unit P 1 z (one_mem_orderCone H)
    (neg_one_notMem_orderCone H rank hmono) (orderCone_bound H) hz
  have hL : (⇑L : Spectral.A S → ℝ) ∈ states P :=
    ⟨hL1, L.map_add, L.map_smul, hLp⟩
  obtain ⟨f, he, hfle⟩ := exists_extreme_state_le P (orderCone_bound H) z hL
  have hneg : f z ≤ 0 := hfle.trans hLz
  have hpos := hlt (extremeStateHom he rank) (monotone_extremeStateHom he rank)
  let g := stateLinearMap he.1
  have hpos' : 0 < g (toA y) - g (toA x) := sub_pos.mpr hpos
  rw [← map_sub] at hpos'
  exact hpos'.not_ge hneg

end Tensor

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralStrictComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] [NoZeroDivisors S] [Nontrivial S]

/-- Lemma 2.1 in the ordered-semiring setting of Appendix A.1. A monotone
natural-valued rank is a witness that the negative unit is outside the
localized order cone. Strict comparison at every spectral point gives the
same finite copy bound for all powers. -/
theorem strict_spectral_comparison [CharZero S] (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank)
    {x y : S} (hy : y ≠ 0)
    (h : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  have hs : ∀ F ∈ spectrumValues S, F x < F y := by
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  obtain ⟨b, hb⟩ := compact_strict_comparison_margin (spectrumValues_isCompact H) hs
  have hm : ∀ F : S →+* ℝ, Monotone F →
      F (((b : S) + 1) * x) < F ((b : S) * y) := by
    intro F hF
    simpa only [map_add, map_mul, map_one, map_natCast] using hb F ⟨F, hF, rfl⟩
  obtain ⟨c, hc, w, hw⟩ := clear_comparison H (fractionPositive_of_spectrum_lt H rank hmono _ _ hm)
  obtain ⟨D, hD, htrade⟩ := remove_additive_slack H hc hy b hw
  exact catalyst_uniform_bound H hD htrade

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StarTensor
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Extend an old tuple of indices by an index for the additional party. -/
def withCenter {B : Option J → Type w} (c : B none) (x : (j : J) → B (some j)) :
    (t : Option J) → B t
  | none => c
  | some j => x j

/-- Embed an old tensor by using a one-dimensional factor at the center. -/
def embedOld (T : Tensor.{u,v,w} k J) : Tensor.{u,v,w} k (Option J) where
  Basis
    | none => PUnit
    | some j => T.Basis j
  finiteBasis
    | none => inferInstance
    | some j => T.finiteBasis j
  coeff x := T.coeff (fun j ↦ x (some j))

/-- Evaluate a covector on the center leg while keeping all the old legs. -/
def contractCenter [CommSemiring k] (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (some j)
  finiteBasis j := T.finiteBasis (some j)
  coeff x := ∑ c, ξ c * T.coeff (withCenter c x)

/-- A tensor power with its copies indexed by `Fin n` and their local legs
grouped at each party. -/
def tensorPowerFin [CommMonoid k] (n : ℕ) (T : Tensor.{u,v,w} k J) :
    Tensor.{u,v,w} k J where
  Basis j := Fin n → T.Basis j
  finiteBasis j := inferInstanceAs (Fintype (Fin n → T.Basis j))
  coeff x := ∏ a, T.coeff (fun j ↦ x j a)

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StarContraction
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

section Local

variable [Fintype J]

/-- The center covector pulled back through a local restriction matrix. -/
def pullCovector {A B : Type*} [Fintype B] (L : B → A → k) (ξ : B → k) (a : A) : k :=
  ∑ b, ξ b * L b a

open scoped Classical in
/-- Split the center index out of a sum over all local basis tuples. -/
theorem sum_withCenter {A : Option J → Type*} [∀ j, Fintype (A j)]
    (f : ((j : Option J) → A j) → k) :
    ∑ a, f a = ∑ t, ∑ b : (j : J) → A (some j), f (withCenter t b) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine ((Equiv.piOptionEquivProd (β := A)).symm.sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg f
  funext j
  cases j <;> rfl

/-- The matrix at the center acts on its covector, and all other matrices act
on the resulting old-party array. -/
theorem contractCenter_applyLocal {A : Option J → Type w} {B : Option J → Type w'}
    [a : ∀ j, Fintype (A j)] [b : ∀ j, Fintype (B j)]
    (L : ∀ j, B j → A j → k) (T : Array k A) (ξ : B none → k) :
    (contractCenter (.mk B b (applyLocal L T)) ξ).coeff =
      applyLocal (fun j ↦ L (some j))
        (contractCenter (.mk A a T) (pullCovector (L none) ξ)).coeff := by
  classical
  funext x
  change (j : J) → B (some j) at x
  simp only [contractCenter, applyLocal, pullCovector]
  have split (c : B none) := sum_withCenter (A := A)
    (fun z ↦ (∏ j, L j (withCenter c x j) (z j)) * T z)
  calc
    _ = ∑ c, ξ c * ∑ t, ∑ y : (j : J) → A (some j),
          (∏ j, L j (withCenter c x j) (withCenter t y j)) * T (withCenter t y) := by
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (ξ c * ·)
      convert! split c using 2
      ext z
      simp
    _ = _ := ?_
  simp_rw [Fintype.prod_option]
  simp only [withCenter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y t ↦
    ∑ c, (∏ j, L (some j) (x j) (y j)) * (ξ c * L none c t * T (withCenter t y)))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

/-- Every contraction of the demand tensor is obtained by restricting a
contraction of the supply tensor. The pulled-back covector can be entangled
across all factors at the center. -/
theorem contractCenter_restricts {Y : Tensor.{u,v,w} k (Option J)}
    {X : Tensor.{u,v,w'} k (Option J)} (h : Restricts Y X) (ξ : X.Basis none → k) :
    ∃ η, Restricts (contractCenter Y η) (contractCenter X ξ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨pullCovector (L none) ξ, fun j ↦ L (some j), ?_⟩
  have hcoeff := (contractCenter_applyLocal L Y.coeff ξ).symm
  rw [hL] at hcoeff
  exact hcoeff

/-- Each coordinate block of the center covector contracts its own summand.
The old-party bases still form a direct sum. -/
theorem contractCenter_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (directSum T U).Basis none → k) :
    contractCenter (directSum T U) ξ =
      directSum (contractCenter T (fun x ↦ ξ (.inl x))) (contractCenter U (fun y ↦ ξ (.inr y))) := by
  classical
  let B (j : Option J) := T.Basis j ⊕ U.Basis j
  let l (j : Option J) (c : B j) (x : T.Basis j) : k := if c = Sum.inl x then 1 else 0
  let r (j : Option J) (c : B j) (x : U.Basis j) : k := if c = Sum.inr x then 1 else 0
  have hl : pullCovector (l none) ξ = fun x ↦ ξ (.inl x) := by
    funext x
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inl x)]
    · simp [l]
    · intro z _ hz
      simp [l, hz]
    · simp
  have hr : pullCovector (r none) ξ = fun y ↦ ξ (.inr y) := by
    funext y
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inr y)]
    · simp [r]
    · intro z _ hz
      simp [r, hz]
    · simp
  have hlt := contractCenter_applyLocal l T.coeff ξ
  have hrt := contractCenter_applyLocal r U.coeff ξ
  rw [hl] at hlt
  rw [hr] at hrt
  unfold contractCenter directSum
  congr 1
  funext x
  change (j : J) → B (some j) at x
  change (∑ c, ξ c * ((applyLocal l T.coeff) (withCenter c x) +
      (applyLocal r U.coeff) (withCenter c x))) = _
  simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  exact congrArg₂ (· + ·) (congrFun hlt x) (congrFun hrt x)

/-- Adding a trivial party preserves local restriction. -/
theorem embedOld_restricts {T : Tensor.{u,v,w} k J} {U : Tensor.{u,v,w'} k J}
    (h : Restricts T U) : Restricts (embedOld T) (embedOld U) := by
  classical
  obtain ⟨L, hL⟩ := h
  let M (j : Option J) : (embedOld U).Basis j → (embedOld T).Basis j → k :=
    match j with
    | none => fun _ _ ↦ 1
    | some i => L i
  refine ⟨M, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → (embedOld T).Basis (some j),
          (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y) := by
      convert! sum_withCenter (A := (embedOld T).Basis)
        (fun z ↦ (∏ j, M j (x j) (z j)) * (embedOld T).coeff z) using 2
      ext z
      simp
    _ = _ := by
      change (∑ t : PUnit, ∑ y : (j : J) → T.Basis j,
        (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y)) = _
      simpa only [Fintype.sum_unique, Fintype.prod_option, M, withCenter, embedOld, one_mul, applyLocal] using
        congrFun hL (fun j ↦ x (some j))

/-- Parallel products of embedded old tensors differ from the embedded
product only by the canonical bijection of their singleton center bases. -/
theorem embedOld_product_mutual (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (embedOld (tensorProduct T U)) (tensorProduct (embedOld T) (embedOld U)) ∧
      Restricts (tensorProduct (embedOld T) (embedOld U)) (embedOld (tensorProduct T U)) := by
  let e (j : Option J) : (tensorProduct (embedOld T) (embedOld U)).Basis j ≃
      (embedOld (tensorProduct T U)).Basis j :=
    match j with
    | none => (⟨fun _ ↦ .unit, fun _ ↦ (.unit, .unit), fun p ↦ by cases p; rfl,
        fun _ ↦ rfl⟩ : (PUnit × PUnit) ≃ PUnit)
    | some _ => Equiv.refl _
  exact restricts_of_reindex e (fun _ ↦ rfl)

end Local

/-- Evaluating the embedded singleton leg at one returns the old tensor. -/
theorem contractCenter_embedOld_one (T : Tensor.{u,v,w} k J) :
    contractCenter (embedOld T) (fun _ ↦ 1) = T := by
  cases T with
  | mk A a T =>
    unfold contractCenter embedOld
    congr 1
    funext x
    change (∑ _ : PUnit.{w+1}, 1 * T x) = T x
    rw [Fintype.sum_unique, one_mul]

/-- A scalar multiple of an old tensor is a local restriction: one old
party absorbs the scalar into its identity matrix. -/
theorem restricts_contractCenter_embedOld [Fintype J] [Nonempty J]
    (T : Tensor.{u,v,w} k J) (ξ : (embedOld T).Basis none → k) :
    Restricts T (contractCenter (embedOld T) ξ) := by
  classical
  let p : J := Classical.choice inferInstance
  let L (j : J) (c b : T.Basis j) : k :=
    if c = b then (if j = p then ξ PUnit.unit else 1) else 0
  refine ⟨L, ?_⟩
  funext x
  change (j : J) → T.Basis j at x
  change (∑ b, (∏ j, L j (x j) (b j)) * T.coeff b) =
    ∑ t : PUnit.{w+1}, ξ t * T.coeff x
  rw [Finset.sum_eq_single x, Fintype.sum_unique]
  · simp [L, Finset.prod_ite_eq']
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ b j := Classical.not_forall.mp (fun he ↦ hb (funext he).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj]), zero_mul]
  · simp

/-- A general covector on the center leg of an old tensor times an extended
tensor leaves the old tensor intact. -/
theorem contractCenter_old_product (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (tensorProduct (embedOld T) U).Basis none → k) :
    contractCenter (tensorProduct (embedOld T) U) ξ =
      tensorProduct T (contractCenter U (fun y ↦ ξ (PUnit.unit, y))) := by
  classical
  unfold contractCenter tensorProduct embedOld
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Finset.mul_sum, withCenter, mul_left_comm]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply congrArg U.coeff
  funext j
  cases j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ContractionValue
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Supremum over all covectors on the center, before acting at the old parties. -/
noncomputable def contractionValue (T : Tensor.{u,v,0} k (Option J)) : ℝ≥0 :=
  ⨆ ξ, F.value (contractCenter T ξ)

/-- A common bound for all contractions depends only on the dimensions at the old parties. -/
theorem contractionValues_bddAbove [Nonempty J] (T : Tensor.{u,v,0} k (Option J)) :
    BddAbove (Set.range (fun ξ ↦ F.value (contractCenter T ξ))) := by
  refine ⟨((∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) : ℝ≥0), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact F.value_le_basis_product (contractCenter T ξ)

variable [Nonempty J]

theorem value_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (ξ : T.Basis none → k) :
    F.value (contractCenter T ξ) ≤ F.contractionValue T :=
  le_ciSup (F.contractionValues_bddAbove T) ξ

theorem contractionValue_le_basis_product (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue T ≤ (∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) :=
  ciSup_le fun ξ ↦ F.value_le_basis_product (contractCenter T ξ)

/-- The real least upper bound used in the root-limit estimates. -/
theorem isLUB_contractionValue (T : Tensor.{u,v,0} k (Option J)) :
    IsLUB (Set.range (fun ξ ↦ (F.value (contractCenter T ξ) : ℝ))) (F.contractionValue T : ℝ) := by
  rw [contractionValue, NNReal.coe_iSup]
  apply isLUB_ciSup
  refine ⟨(F.contractionValue T : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue T ξ)

/-- A restriction can only decrease the supremal contraction value. -/
theorem contractionValue_mono {Y X : Tensor.{u,v,0} k (Option J)} (h : Restricts Y X) :
    F.contractionValue X ≤ F.contractionValue Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := contractCenter_restricts h ξ
  exact (F.monotone hη).trans (F.value_le_contractionValue Y η)

omit [Nonempty J] in
/-- Each contraction of a zero array is zero. -/
theorem contractionValue_zero (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff = 0) :
    F.contractionValue T = 0 := by
  apply le_antisymm _ bot_le
  apply ciSup_le
  intro ξ
  apply (F.value_zero _ ?_).le
  funext x
  simp [contractCenter, hT]

/-- Contracting the unit by the all-ones covector attains the dimensional upper bound. -/
theorem contractionValue_unit : F.contractionValue unit = 1 := by
  apply le_antisymm
  · refine (F.contractionValue_le_basis_product _).trans_eq ?_
    change ((∏ _ : J, Fintype.card PUnit.{1} : ℕ) : ℝ≥0) = 1
    simp
  · have hu : contractCenter (unit.{u,v,0} (k := k) (J := Option J)) (fun _ ↦ 1) = unit := by
      unfold contractCenter unit
      congr 1
      funext x
      simp
    rw [← F.value_unit, ← hu]
    exact F.value_le_contractionValue _ _

/-- The two blocks of the center admit independent covectors, so the
supremum of contractions is additive on direct sums. -/
theorem contractionValue_directSum (T U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (directSum T U) = F.contractionValue T + F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_directSum, F.value_directSum]
    exact add_le_add (F.value_le_contractionValue T _) (F.value_le_contractionValue U _)
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, contractionValue, NNReal.coe_iSup]
    apply ciSup_add_ciSup_le
    intro ξ η
    have h := F.value_le_contractionValue (directSum T U) (Sum.elim ξ η)
    rw [contractCenter_directSum T U (Sum.elim ξ η), F.value_directSum] at h
    change F.value (contractCenter T ξ) + F.value (contractCenter U η) ≤ F.contractionValue _ at h
    simpa only [contractionValue, NNReal.coe_iSup, NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)

/-- Embedded old tensors multiply the contraction value by their spectral value. -/
theorem contractionValue_old_product (T : Tensor.{u,v,0} k J) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (tensorProduct (embedOld T) U) = F.value T * F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_old_product, F.value_tensorProduct]
    exact mul_le_mul_right (F.value_le_contractionValue U _) _
  · apply NNReal.mul_iSup_le
    intro η
    have h := F.value_le_contractionValue (tensorProduct (embedOld T) U) (fun z ↦ η z.2)
    rwa [contractCenter_old_product, F.value_tensorProduct] at h

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StarEmbedding
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Embedding an old tensor induces a multiplicative map on restriction
classes which also preserves zero. -/
noncomputable def embedOldClass : RestrictionClass k J →*₀ RestrictionClass k (Option J) where
  toFun := Quotient.map embedOld fun _ _ h ↦ ⟨embedOld_restricts h.1, embedOld_restricts h.2⟩
  map_zero' := by
    change ofTensor (embedOld (diagonal (Fin 0))) = 0
    apply (ofTensor_eq_zero_iff _).2
    funext x
    simp [embedOld, diagonal]
  map_one' := by
    change ofTensor (embedOld unit) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    let e (j : Option J) : (unit (k := k) (J := Option J)).Basis j ≃ (embedOld (unit.{u,v,0} (k := k) (J := J))).Basis j :=
      match j with
      | none => Equiv.refl _
      | some _ => Equiv.refl _
    exact restricts_of_reindex e (fun _ ↦ rfl)
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    exact (ofTensor_eq_iff _ _).2 (embedOld_product_mutual T U)

@[simp] theorem embedOldClass_ofTensor (T : Tensor.{u,v,0} k J) :
    embedOldClass (ofTensor T) = ofTensor (embedOld T) := rfl

/-- Embedding a trivial center leg preserves and reflects restriction. To
reflect a restriction, contract the demand with the unit covector and pull
it back to the singleton center basis of the supply. -/
@[simp] theorem embedOldClass_le_iff (x y : RestrictionClass k J) :
    embedOldClass x ≤ embedOldClass y ↔ x ≤ y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  change Restricts (embedOld U) (embedOld T) ↔ Restricts U T
  refine ⟨?_, embedOld_restricts⟩
  intro h
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts h (fun _ ↦ 1)
  rw [contractCenter_embedOld_one] at hξ
  exact (restricts_contractCenter_embedOld U ξ).trans hξ

/-- Adjoining a trivial leg is faithful on tensor restriction classes. -/
theorem embedOldClass_injective : Function.Injective (embedOldClass (k := k) (J := J)) := by
  intro x y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

/-- The concrete product indexed by `Fin n` represents the `n`-th power
in the semiring of restriction classes. -/
@[simp] theorem ofTensor_tensorPowerFin (n : ℕ) (T : Tensor.{u,v,0} k J) :
    ofTensor (tensorPowerFin n T) = ofTensor T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (tensorPowerFin 0 T) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Equiv.ofUnique PUnit (Fin 0 → T.Basis j))
    intro x
    simp [tensorPowerFin, unit]
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofTensor_tensorProduct]
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Fin.consEquiv (fun _ : Fin (n + 1) ↦ T.Basis j))
    intro x
    change (j : J) → T.Basis j × (Fin n → T.Basis j) at x
    change T.coeff (fun j ↦ (x j).1) * (∏ i, T.coeff (fun j ↦ (x j).2 i)) = _
    change _ = ∏ i, T.coeff (fun j ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ T.Basis j) (x j).1 (x j).2 i)
    rw [Fin.prod_univ_succ]
    simp

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ContractionClass
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J] (F : SpectralPoint k J)

/-- Real-valued supremal contraction on classes, preserving finite direct sums. -/
noncomputable def contractionClassValue : RestrictionClass k (Option J) →+ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.contractionValue T : ℝ)) (fun _ _ h ↦
    congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (le_antisymm (F.contractionValue_mono h.2)
      (F.contractionValue_mono h.1)))
  map_zero' := by
    change (F.contractionValue (diagonal (Fin 0)) : ℝ) = 0
    rw [F.contractionValue_zero]
    · rfl
    · funext x
      exact Fin.elim0 (x none)
  map_add' x y := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    obtain ⟨U, rfl⟩ := ofTensor_surjective y
    change (F.contractionValue (directSum T U) : ℝ) = F.contractionValue T + F.contractionValue U
    rw [F.contractionValue_directSum, NNReal.coe_add]

@[simp] theorem contractionClassValue_ofTensor (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionClassValue (ofTensor T) = (F.contractionValue T : ℝ) := rfl

theorem contractionClassValue_monotone : Monotone F.contractionClassValue := by
  intro x y h
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact NNReal.coe_le_coe.mpr (F.contractionValue_mono ((ofTensor_le_iff T U).mp h))

@[simp] theorem contractionClassValue_one : F.contractionClassValue 1 = 1 := by
  change (F.contractionValue unit : ℝ) = 1
  rw [F.contractionValue_unit, NNReal.coe_one]

theorem contractionClassValue_nonneg (x : RestrictionClass k (Option J)) :
    0 ≤ F.contractionClassValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact NNReal.coe_nonneg _

/-- A natural-number copy factor gives that many times the single value. -/
@[simp] theorem contractionClassValue_copies (n : ℕ) (x : RestrictionClass k (Option J)) :
    F.contractionClassValue ((n : RestrictionClass k (Option J)) * x) = n * F.contractionClassValue x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Evaluating a class with an embedded old factor leaves only the
contraction value of the remaining extended-party class. -/
theorem contractionClassValue_old_product (x : RestrictionClass k J) (y : RestrictionClass k (Option J)) :
    F.contractionClassValue (embedOldClass x * y) = ofSpectralPoint F x * F.contractionClassValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  rw [embedOldClass_ofTensor, ← ofTensor_tensorProduct, contractionClassValue_ofTensor,
    F.contractionValue_old_product, NNReal.coe_mul, contractionClassValue_ofTensor, ofSpectralPoint_ofTensor]

/-- A center leg of dimension one preserves the old spectral point on classes. -/
@[simp] theorem contractionClassValue_embedOldClass (x : RestrictionClass k J) :
    F.contractionClassValue (embedOldClass x) = ofSpectralPoint F x := by
  simpa only [mul_one, F.contractionClassValue_one] using F.contractionClassValue_old_product x 1

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SubpartyEmbedding
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {I : Type v} {O : Type w}

/-- Extend a tensor to the disjoint union of its parties with a new set, giving each new party
a one-dimensional leg. -/
def trivialExtension (O : Type w) (T : Tensor.{u, v, 0} k I) :
    Tensor.{u, max v w, 0} k (I ⊕ O) where
  Basis
    | .inl i => T.Basis i
    | .inr _ => PUnit
  finiteBasis
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  coeff x := T.coeff (fun i ↦ x (.inl i))

def extendTuple (T : Tensor.{u, v, 0} k I) (x : ∀ i, T.Basis i) :
    (j : I ⊕ O) → (trivialExtension O T).Basis j
  | .inl i => x i
  | .inr _ => .unit

def tupleEquiv (T : Tensor.{u, v, 0} k I) :
    ((j : I ⊕ O) → (trivialExtension O T).Basis j) ≃ ((i : I) → T.Basis i) where
  toFun x i := x (.inl i)
  invFun := extendTuple T
  left_inv x := by
    funext j
    cases j with
    | inl i => rfl
    | inr o => exact Subsingleton.elim (α := PUnit) _ _
  right_inv _ := rfl

variable [Fintype I] [Fintype O] [Field k]

/-- Local maps supported on the old parties act on the original tensor. -/
theorem applyLocal_trivialExtension (T : Tensor.{u, v, 0} k I) {C : I ⊕ O → Type}
    (L : ∀ j, C j → (trivialExtension O T).Basis j → k)
    (hout : ∀ (o : O) c b, L (.inr o) c b = 1) (c : ∀ j, C j) :
    applyLocal L (trivialExtension O T).coeff c =
      applyLocal (fun i ↦ L (.inl i)) T.coeff (fun i ↦ c (.inl i)) := by
  classical
  let : DecidableEq (I ⊕ O) := Classical.decEq _
  unfold applyLocal
  apply Fintype.sum_equiv (tupleEquiv T)
  intro x
  rw [Fintype.prod_sum_type]
  simp [hout, tupleEquiv, trivialExtension]
  rfl

/-- Local restrictions extend to the larger set of parties. -/
theorem trivialExtension_restricts {T U : Tensor.{u, v, 0} k I} (h : Restricts T U) :
    Restricts (trivialExtension O T) (trivialExtension O U) := by
  obtain ⟨L, hL⟩ := h
  let K : ∀ j, (trivialExtension O U).Basis j → (trivialExtension O T).Basis j → k :=
    fun j ↦ match j with
    | .inl i => L i
    | .inr _ => fun _ _ ↦ 1
  refine ⟨K, ?_⟩
  funext c
  exact (applyLocal_trivialExtension T K (fun _ _ _ ↦ rfl) c).trans (congrFun hL _)

/-- Extension commutes with the tensor product after identifying singleton factors. -/
theorem trivialExtension_product (T U : Tensor.{u, v, 0} k I) :
    Restricts (trivialExtension O (tensorProduct T U))
      (tensorProduct (trivialExtension O T) (trivialExtension O U)) ∧
    Restricts (tensorProduct (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (tensorProduct T U)) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.prodPUnit PUnit)
  intro c
  rfl

theorem trivialExtension_unit :
    Restricts (trivialExtension O (unit (k := k) (J := I))) (unit.{u, max v w, 0}) ∧
    Restricts (unit.{u, max v w, 0}) (trivialExtension O (unit (k := k) (J := I))) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _)
  intro c
  rfl

/-- Merging the two singleton blocks at each outside party produces the
embedded direct sum on the old parties. -/
theorem trivialExtension_directSum (T U : Tensor.{u, v, 0} k I) :
    Restricts (directSum (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (directSum T U)) := by
  classical
  let L : ∀ j, (trivialExtension O (directSum T U)).Basis j →
      ((trivialExtension O T).Basis j ⊕ (trivialExtension O U).Basis j) → k :=
    fun j ↦ match j with
    | .inl _ => fun c b ↦ if c = b then 1 else 0
    | .inr _ => fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (trivialExtension O T) (trivialExtension O U) L).trans ?_
  funext c
  rw [Pi.add_apply, applyLocal_trivialExtension T _ (fun _ _ _ ↦ rfl),
    applyLocal_trivialExtension U _ (fun _ _ _ ↦ rfl)]
  simp only [L, trivialExtension, directSum, Pi.add_apply]
  congr 1 <;> congr 2 <;> funext i c b <;> split_ifs with hb <;> simp [hb]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SubpartyNormalization
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

/-- The old value on trivial extensions descends to the restriction classes
on the smaller party set. -/
noncomputable def embeddedValue : RestrictionClass k I →*₀ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value (trivialExtension O T) : ℝ))
    (fun _ _ h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) <| F.value_eq_of_mutual
      ⟨trivialExtension_restricts h.1, trivialExtension_restricts h.2⟩)
  map_one' := by
    change (F.value (trivialExtension O unit) : ℝ) = 1
    rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.coe_one]
  map_zero' := by
    change (F.value (trivialExtension O (diagonal (Fin 0))) : ℝ) = 0
    rw [F.value_zero, NNReal.coe_zero]
    funext c
    simp [trivialExtension, diagonal]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (trivialExtension O (tensorProduct T U)) : ℝ) =
      (F.value (trivialExtension O T) : ℝ) * (F.value (trivialExtension O U) : ℝ)
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem embeddedValue_ofTensor (T : Tensor.{u, v, 0} k I) :
    F.embeddedValue (ofTensor T) = F.value (trivialExtension O T) := rfl

theorem embeddedValue_nonneg (x : RestrictionClass k I) : 0 ≤ F.embeddedValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact (F.value _).coe_nonneg

theorem embeddedValue_summand (x y : RestrictionClass k I) :
    F.embeddedValue x ≤ F.embeddedValue (x + y) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact F.monotone (trivialExtension_restricts (directSum_restricts_left T U))

theorem embeddedValue_add_le (x y : RestrictionClass k I) :
    F.embeddedValue (x + y) ≤ F.embeddedValue x + F.embeddedValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact_mod_cast (F.monotone (trivialExtension_directSum T U)).trans_eq (F.value_directSum _ _)

/-- Base-two logarithm of the value of the embedded two-dimensional diagonal. -/
noncomputable def subpartyExponent : ℝ := Real.log (F.embeddedValue 2) / Real.log 2

/-- The power law for local diagonal tensors on the used parties. -/
theorem embeddedValue_natCast {q : ℕ} (hq : 0 < q) :
    F.embeddedValue q = (q : ℝ) ^ F.subpartyExponent := by
  let g := F.embeddedValue.toMonoidHom.comp (Nat.castRingHom (RestrictionClass k I)).toMonoidHom
  have hg : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    change F.embeddedValue a ≤ F.embeddedValue (↑(a+c))
    simpa only [Nat.cast_add] using F.embeddedValue_summand a c
  exact monotone_dimension_power_law g hg hq

/-- The smaller-party spectral point, with the local diagonal normalized to
dimension. Its evaluations include every tensor supported on the used parties. -/
noncomputable def subpartyNormalization (hpos : 0 < F.subpartyExponent) : SpectralPoint k I where
  value T := F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹
  monotone h :=
    NNReal.rpow_le_rpow (F.monotone (trivialExtension_restricts h)) (inv_nonneg.mpr hpos.le)
  value_unit := by rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.one_rpow]
  value_zero T hT := by
    rw [F.value_zero, NNReal.zero_rpow (inv_pos.mpr hpos).ne']
    funext c
    exact congrFun hT _
  value_tensorProduct T U := by
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.mul_rpow]
  value_directSum T U := by
    apply NNReal.eq
    simp only [NNReal.coe_rpow, NNReal.coe_add]
    apply Spectral.normalized_multiplicative_value_add F.embeddedValue F.embeddedValue_nonneg
      F.embeddedValue_summand F.embeddedValue_add_le hpos _ (ofTensor T) (ofTensor U)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hpos.ne']
    · exact F.embeddedValue_natCast hn

@[simp] theorem subpartyNormalization_value (hpos : 0 < F.subpartyExponent)
    (T : Tensor.{u, v, 0} k I) :
    (F.subpartyNormalization hpos).value T =
      F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹ := rfl

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireGeodesic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

/-- The two endpoint distances specifying a fractional point. -/
def AtFraction (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t * dist x y ∧ dist z y = (1-t) * dist x y

/-- Every pair admits an interpolating point at each fraction. -/
def HasFractions (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ z, AtFraction x y t z

/-- Equation (2.2), controlling interpolation along two segments. -/
def FractionTransport (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {a b c d x y : X} {t : ℝ}, 0 ≤ t → t ≤ 1 → AtFraction a b t x → AtFraction c d t y →
    dist x y ≤ (1-t) * dist a c + t * dist b d

/-- Every finite list of points is jointly realized up to one scale in a
spectral wire pseudometric. -/
def RealizableConfigurations (k X : Type*) [Field k] [PseudoMetricSpace X] : Prop :=
  ∀ n (p : Fin n → X), RealizableUpToScale k (fun i j ↦ dist (p i) (p j))

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SectorSpeeds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

def RadialSpeedAt (D : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → X) (p v : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → p + t • v ∈ D → dist (H p) (H (p + t • v)) = t * a

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralSectorMap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Coordinates in the nonnegative quadrant with radius in `S`. -/
def sectorDomain (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ S}

theorem sectorRatio_mem (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    0 ≤ p.2 / (p.1 + p.2) ∧ p.2 / (p.1 + p.2) ≤ 1 :=
  ⟨div_nonneg hp₂ (add_nonneg hp₁ hp₂), div_le_one_of_le₀ (by linarith) (add_nonneg hp₁ hp₂)⟩

/-- The point at fraction `v / (u + v)` on the chord joining the two rays at radius `u + v`.
The total function is used only on its sector domain. -/
noncomputable def sectorPoint (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  if hp : 0 ≤ p.1 ∧ 0 ≤ p.2 then
    (hf (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))
      (sectorRatio_mem p hp.1 hp.2).1 (sectorRatio_mem p hp.1 hp.2).2).choose
  else a 0

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralRelabel
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

/-- Use a bijection to rename every party of a tensor. The finite local bases
are the same bases, indexed by the new party names. -/
def relabelTensor (e : J ≃ R) (T : Tensor.{u,v',w} k R) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (e j)
  finiteBasis j := T.finiteBasis (e j)
  coeff x := T.coeff (Equiv.piCongrLeft T.Basis e x)

theorem relabelTensor_coeff (e : J ≃ R) (T : Tensor.{u,v',w} k R)
    (x : (r : R) → T.Basis r) :
    (relabelTensor e T).coeff (fun j ↦ x (e j)) = T.coeff x :=
  congrArg T.coeff ((Equiv.piCongrLeft T.Basis e).apply_symm_apply x)

section
variable [CommSemiring k] [Fintype J] [Fintype R]

/-- Local contractions agree after reindexing the sum of basis assignments and
the product of local matrix entries. -/
theorem applyLocal_relabel (e : J ≃ R) {B C : R → Type*} [∀ r, Fintype (B r)]
    (L : ∀ r, C r → B r → k) (f : Array k B) (c : (r : R) → C r) :
    applyLocal (B := fun j ↦ B (e j)) (C := fun j ↦ C (e j))
      (fun j ↦ L (e j)) (fun b ↦ f (Equiv.piCongrLeft B e b)) (fun j ↦ c (e j)) =
      applyLocal L f c := by
  classical
  unfold applyLocal
  symm
  apply Fintype.sum_equiv (Equiv.piCongrLeft B e).symm
  intro b
  simp only [Equiv.apply_symm_apply, Equiv.piCongrLeft_symm_apply]
  exact congrArg (· * f b) (e.prod_comp (fun r ↦ L r (c r) (b r))).symm

theorem Restricts.relabelTensor {T U : Tensor.{u,v',w} k R} (h : Restricts T U) (e : J ≃ R) :
    Restricts (relabelTensor e T) (relabelTensor e U) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun j ↦ L (e j), ?_⟩
  funext x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft U.Basis e).symm.surjective x
  exact (applyLocal_relabel e L T.coeff c).trans ((congrFun hL c).trans (relabelTensor_coeff e U c).symm)

theorem relabelTensor_directSum (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (directSum T U)) (directSum (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (directSum (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (directSum T U)) := by
  classical
  apply restricts_of_reindex (T := relabelTensor e (directSum T U))
    (U := directSum (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r ⊕ U.Basis r) e).symm.surjective x
  have h₁ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inl b then 1 else 0) T.coeff c
  have h₂ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inr b then 1 else 0) U.coeff c
  exact (congrArg₂ (· + ·) h₁ h₂).trans (relabelTensor_coeff e (directSum T U) c).symm

omit [Fintype R] in
theorem relabelTensor_tensorProduct (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (tensorProduct T U)) (tensorProduct (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (tensorProduct (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (tensorProduct T U)) := by
  apply restricts_of_reindex (T := relabelTensor e (tensorProduct T U))
    (U := tensorProduct (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r × U.Basis r) e).symm.surjective x
  exact (congrArg₂ (· * ·) (relabelTensor_coeff e T (fun r ↦ (c r).1))
    (relabelTensor_coeff e U (fun r ↦ (c r).2))).trans (relabelTensor_coeff e (tensorProduct T U) c).symm

end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Pull a spectral point back along a bijection of its party labels. -/
noncomputable def relabel (F : SpectralPoint k J) (e : R ≃ J) : SpectralPoint k R where
  value T := F.value (relabelTensor e.symm T)
  monotone h := F.monotone (h.relabelTensor e.symm)
  value_unit := F.value_unit
  value_zero T h := F.value_zero _ (funext fun x ↦ congrFun h (Equiv.piCongrLeft T.Basis e.symm x))
  value_directSum T U := (F.value_eq_of_mutual (relabelTensor_directSum e.symm T U)).trans
    (F.value_directSum _ _)
  value_tensorProduct T U := (F.value_eq_of_mutual (relabelTensor_tensorProduct e.symm T U)).trans
    (F.value_tensorProduct _ _)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ConfigurationClosure
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

abbrev PartyPattern (ι : Type*) [Fintype ι] :=
  (n : Fin (Fintype.card ι + 1)) × {f : ι → Fin n.val // Function.Surjective f}

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.FlatteningBlockRank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks add under direct sums of rectangular matrices over any field. -/
theorem rank_fromBlocks_zero {k m n i j : Type*} [Field k]
    [Fintype n] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow m i k k
  let d := LinearEquiv.sumArrowLequivProdArrow n j k k
  have h : e.toLinearMap.comp f = g.comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inl y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inr y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
  have he : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h, d.range_comp]
  calc
    _ = Module.finrank k g.range := (e.ofSubmodules f.range g.range he).finrank_eq
    _ = Module.finrank k (A.mulVecLin.range × B.mulVecLin.range) := by
      rw [show g.range = A.mulVecLin.range.prod B.mulVecLin.range from LinearMap.range_prodMap _ _]
      let E : ↥(A.mulVecLin.range.prod B.mulVecLin.range) ≃ₗ[k]
          (A.mulVecLin.range × B.mulVecLin.range) :=
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact E.finrank_eq
    _ = _ := Module.finrank_prod

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralPolynomialBound
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A subadditive function with a bound on copies respects the target
bound for every natural-coefficient polynomial in the generators, provided
it respects the bound on each coefficient-one monomial. -/
theorem polynomial_target_bound {ι S : Type*} [CommSemiring S]
    (Φ : S → ℝ) (G : ι → S) (target : ι → ℝ)
    (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hcopies : ∀ (n : ℕ) (x : S), Φ ((n : S) * x) ≤ (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ,
      Φ (d.prod fun i k => G i ^ k) ≤ d.prod fun i k => target i ^ k)
    (p : MvPolynomial ι ℕ) :
    Φ (MvPolynomial.aeval G p) ≤ MvPolynomial.aeval target p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d n =>
    simp only [MvPolynomial.aeval_monomial]
    exact (hcopies n _).trans (mul_le_mul_of_nonneg_left (hmonomial d) n.cast_nonneg)
  | add p q hp hq =>
    simp only [map_add]
    exact (hadd _ _).trans (add_le_add hp hq)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingSelectorProfile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

variable {X R : Type*} [CommSemiring R]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StateCount
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

/-- Number of fermionic states of doubled energy at most `H`. Each occupied
mode `i` contributes `2*i+1`. -/
def cutoffCount (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (H+1), partitionDimension k

/-- Base-two growth constant for a cutoff measured in doubled energy. -/
noncomputable def stateExponent : ℝ :=
  2 * Real.sqrt (fermionIntegral / 2) / Real.log 2

def partitionCutoff (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (k+1)).biUnion partitionSlice

theorem mem_partitionCutoff {k : ℕ} {s : Finset ℕ} :
    s ∈ partitionCutoff k ↔ Lemmata.FockCircuits.doubledEnergy s ≤ k := by
  simp only [partitionCutoff, Finset.mem_biUnion, Finset.mem_range, mem_partitionSlice]
  constructor
  · rintro ⟨e, he, rfl⟩
    omega
  · intro hs
    exact ⟨_, by omega, rfl⟩

theorem doubledEnergy_map_val {N : ℕ} (s : Occupation N) :
    (Lemmata.FockCircuits.doubledEnergy (s.map Fin.valEmbedding) : ℤ) = doubledEnergy s := by
  simp [Lemmata.FockCircuits.doubledEnergy, doubledEnergy, Fin.valEmbedding]

def forgetModeBound (N k : ℕ) :
    {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ↪ partitionCutoff k where
  toFun s := ⟨s.val.map Fin.valEmbedding, mem_partitionCutoff.mpr (by
    exact_mod_cast ((doubledEnergy_map_val s.val).le.trans s.property))⟩
  inj' := fun _ _ h => Subtype.ext <| Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)

/-- A signed integer cut at quadratic scale. In particular the displacement may be negative. -/
noncomputable def roundedQuadratic (a : ℝ) (n : ℕ) : ℤ :=
  ⌊(n : ℝ) ^ 2 * a⌋

/-- A nonnegative integer energy, obtained from the signed cut by truncation at zero. -/
noncomputable def quadraticEnergy (a : ℝ) (n : ℕ) : ℕ :=
  (roundedQuadratic a n).toNat

/-- Both shifted energies use the same integer displacement. -/
noncomputable def shiftedEnergy (v w δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let base : ℤ := quadraticEnergy v n + (quadraticEnergy w n : ℤ)
  let displacement := 2 * roundedQuadratic δ n
  (if positive then base + displacement else base - displacement).toNat

/-- Doubled-energy cutoff of a wire with prescribed base-two logarithmic rate. -/
noncomputable def crossingEnergy (t : ℝ) (n : ℕ) : ℕ :=
  quadraticEnergy ((t / stateExponent)^2) n

/-- The integer shift shared by the two crossing factorizations. -/
noncomputable def crossingShift (δ : ℝ) (n : ℕ) : ℤ :=
  roundedQuadratic (δ / (2 * stateExponent^2)) n

/-- The number of available factor coordinates on one of the two cuts, including
the polynomial cost of summing over cardinalities, energies, and monomials. -/
noncomputable def crossingFactorBound (t u δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let H := crossingEnergy t n
  let E := crossingEnergy u n
  let s := crossingShift δ n
  let B : ℤ := if positive then H + (E : ℤ) + 2*s else H + (E : ℤ) - 2*s
  (H+1)^4 * cutoffCount B.toNat

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CrossingCard
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

abbrev OccupationsBelow (H : ℕ) :=
  {s : Occupation H // doubledEnergy s ≤ (H : ℤ)}

def emptyOccupation (H : ℕ) : OccupationsBelow H :=
  ⟨∅, by simp [doubledEnergy]⟩

def nonvacuumEquiv (H : ℕ) :
    {s : OccupationsBelow H // s ≠ emptyOccupation H} ≃ BoundedState H where
  toFun s := ⟨s.val.val.map Fin.valEmbedding, by
    have hn : s.val.val ≠ ∅ := fun hz => s.prop (Subtype.ext hz)
    exact (Finset.nonempty_iff_ne_empty.mpr hn).map, by
    change Lemmata.FockCircuits.doubledEnergy _ ≤ H
    exact_mod_cast (doubledEnergy_map_val s.val.val).le.trans s.val.prop⟩
  invFun s := by
    have hbound (i : ℕ) (hi : i ∈ s.val) : i < H := by
      have := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun _ _ => Nat.zero_le _) hi
      have := s.prop.2
      omega
    refine ⟨⟨s.val.attachFin hbound, ?_⟩, ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact_mod_cast s.prop.2
    · intro he
      have hc := congrArg (fun p : OccupationsBelow H => p.val.card) he
      simp [emptyOccupation] at hc
      exact s.prop.1.ne_empty hc
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.map_injective Fin.valEmbedding
    exact Finset.map_valEmbedding_attachFin _
  right_inv s := Subtype.ext (Finset.map_valEmbedding_attachFin _)

open Lemmata.FockCircuits.FiniteIdentity (Index)

abbrev indexEnergy {N : ℕ} (p : Index N) : ℤ :=
  Lemmata.FockCircuits.doubledEnergy p.val

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fields fixed in the public placement frame. `fields` is one for ordinary literal
pins and two when the additional pinned field is also present. -/
structure Layout where
  /-- Number of teams. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Width of a processor's literal field. -/
  literal : ℕ
  /-- Width of one exterior field in a processor's slots. -/
  link : ℕ
  /-- Number of initial sites per copy of the batch network. -/
  sites : ℕ
  /-- Number of raw slots in a site block. -/
  block : ℕ
  /-- Padded length of one private site description. -/
  description : ℕ
  /-- Number of bottom bundle/site pairs. -/
  entries : ℕ
  /-- Literal and optional extra pin fields per processor. -/
  fields : ℕ

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifWidths
section

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

/-- The least number of bits for a base selector, indexing a direct-sum
copy and the `h` independent choices of supply grid point. -/
def selectorBits (K n h : ℕ) : ℕ := Nat.clog 2 (K * n ^ h)

variable {I : Type*} [Fintype I]

variable {D S : Type*} [Fintype D] [Fintype S]
variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

end MotifWidths

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedResidue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

def mapTerm {α β : Type*} (f : α → β) (t : Matching.Term α) : Matching.Term β :=
  ⟨t.sign, t.pairs.map (Prod.map f f), t.remaining.map f⟩

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

end

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedBlockCuts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

/-- An integral four-index tensor written as the sum of two cut factorizations,
with the source block's binomial index included in each coordinate set. -/
def ShiftedBlockCuts (energy : S → ℤ) (H E s : ℤ) (d : ℕ)
    (C : I → J → ℤ) [DecidableEq S] : Prop :=
  ∃ (p : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → I → Cutoff energy E → ℤ)
    (q : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → J → Cutoff energy E → ℤ)
    (r : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → I → Cutoff energy E → ℤ)
    (t : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → J → Cutoff energy E → ℤ),
    ∀ i j (out input : Cutoff energy E),
      C i j * (if out = input then 1 else 0) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

open Lemmata.FockCircuits.FiniteIdentity

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralGeometry
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centroid of the standard basis vertices indexed by a subset. -/
def subsetCentroid (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0)

end

/-- A table on the endpoint choices of two intervals. `false` denotes the first endpoint. -/
abbrev EndpointTable := Bool → Bool → ℝ

/-- The difference between the two rows in column `j`. -/
def columnGap (M : EndpointTable) (j : Bool) : ℝ := M false j - M true j

/-- With two columns the midpoint between the maximum and minimum gap is their average. -/
noncomputable def gapMidpoint (M : EndpointTable) : ℝ := (columnGap M false + columnGap M true) / 2

/-- The `true` branch is the positive split and lowers entries of row zero. The negative
split lowers entries of row one. -/
noncomputable def splitTable (M : EndpointTable) : Bool → EndpointTable
  | true, false, j => min (M false j) (M true j + gapMidpoint M)
  | true, true, j => M true j
  | false, false, j => M false j
  | false, true, j => min (M true j) (M false j - gapMidpoint M)

/-- Follow the specified sequence of positive and negative splits from the root table. -/
noncomputable def leafTable (M : EndpointTable) : List Bool → EndpointTable
  | [] => M
  | branch :: rest => leafTable (splitTable M branch) rest

/-- A joint distribution with endpoint marginals `(1-u,u)` and `(1-v,v)`. -/
structure EndpointCoupling (u v : ℝ) where
  /-- Joint mass at each pair of endpoints, with row and column sums prescribed by the two
  interpolation parameters. -/
  mass : EndpointTable
  nonneg : ∀ i j, 0 ≤ mass i j
  row₀ : mass false false + mass false true = 1 - u
  row₁ : mass true false + mass true true = u
  col₀ : mass false false + mass true false = 1 - v
  col₁ : mass false true + mass true true = v

/-- Independent choices of the two endpoints. -/
noncomputable def independentCoupling {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    EndpointCoupling u v where
  mass i j := (if i then u else 1 - u) * (if j then v else 1 - v)
  nonneg i j := by
    cases i <;> cases j <;> simp <;> exact mul_nonneg (by linarith) (by linarith)
  row₀ := by simp; ring
  row₁ := by simp; ring
  col₀ := by simp; ring
  col₁ := by simp; ring

/-- Expected value of the four entries under the coupling. -/
noncomputable def EndpointCoupling.cost {u v : ℝ} (π : EndpointCoupling u v) (M : EndpointTable) : ℝ :=
  π.mass false false * M false false + π.mass false true * M false true +
  π.mass true false * M true false + π.mass true true * M true true

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CouplingAmplification
section

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- Exterior level used for a split with wire length `t` and current endpoint exponents `N`. -/
noncomputable def couplingLevel (q : ℕ) (t : ℝ) (N : EndpointTable) : ℕ :=
  ExteriorLevelRates.level q ((q : ℝ) ^ (gapMidpoint N / t))

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VacuumPairing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- The same occupied modes in the larger mode cutoff used for the Wick identity. -/
def sectorIndex {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) : Index L :=
  ⟨I.val.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_range.mpr (j.isLt.trans_le hn))⟩

@[simp] theorem sectorIndex_card {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : (sectorIndex hn I).val.card = m := by
  change (I.val.map Fin.valEmbedding).card = m
  rw [Finset.card_map, I.prop]

/-- Embedding into a larger cutoff preserves the increasing enumeration of the modes. -/
theorem sectorIndex_order {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) :
    (fun i => ((ofFinEmbEquiv.symm I i).val)) =
      (sectorIndex hn I).val.orderEmbOfFin (sectorIndex_card hn I) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_, I.val.orderEmbOfFin_mem I.prop i, rfl⟩
  · exact (Fin.valOrderEmb n).strictMono.comp (ofFinEmbEquiv.symm I).strictMono

@[simp] theorem sectorIndex_energy {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : Lemmata.FockCircuits.doubledEnergy (sectorIndex hn I).val =
      doubledSectorEnergy I := by
  unfold Lemmata.FockCircuits.doubledEnergy doubledSectorEnergy
  rw [← Finset.map_orderEmbOfFin_univ (sectorIndex hn I).val (sectorIndex_card hn I),
    Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, ← sectorIndex_order]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorFlattening
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*}

/-- Column indices for the flattening at party `a`. -/
abbrev OtherBasis (a : J) (B : J → Type*) := (j : {j : J // j ≠ a}) → B j

/-- Combine one row index and one column index into a full tensor index. -/
def joinBasis [DecidableEq J] (a : J) {B : J → Type*} (x : B a) (y : OtherBasis a B) :
    (j : J) → B j := (Equiv.piSplitAt a B).symm (x, y)

@[simp] theorem joinBasis_self [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) : joinBasis a x y a = x := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply]

@[simp] theorem joinBasis_other [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) (j : {j : J // j ≠ a}) : joinBasis a x y j = y j := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply, j.property]

/-- The matrix of a tensor across one party and its complement. -/
def flattening [DecidableEq J] (a : J) (T : Tensor k J) :
    Matrix (T.Basis a) (OtherBasis a T.Basis) k :=
  .of fun x y => T.coeff (joinBasis a x y)

section Rank

variable [DecidableEq J] [Fintype J] [Field k]

theorem prod_separate (a : J) (f : J → k) :
    ∏ j, f j = f a * ∏ j : {j : J // j ≠ a}, f j := by
  rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_subtype _ (by simp : ∀ j, j ∈ ({a}ᶜ : Finset J) ↔ j ≠ a)]

/-- Applying local maps multiplies the flattening on the left and the right.
The right-hand matrix combines the local maps on the complementary parties. -/
theorem flattening_rank_mono (a : J) {T U : Tensor k J} (h : Restricts T U) :
    (flattening a U).rank ≤ (flattening a T).rank := by
  obtain ⟨L, hL⟩ := h
  let A : Matrix (U.Basis a) (T.Basis a) k := .of (L a)
  let B : Matrix (OtherBasis a T.Basis) (OtherBasis a U.Basis) k :=
    .of fun y z => ∏ j : {j : J // j ≠ a}, L j (z j) (y j)
  have heq : flattening a U = A * (flattening a T * B) := by
    ext x z
    change U.coeff (joinBasis a x z) = _
    rw [← hL]
    let f (b : (j : J) → T.Basis j) :=
      (∏ j, L j (joinBasis a x z j) (b j)) * T.coeff b
    unfold applyLocal
    convert_to! ∑ b, f b = _ using 2
    · ext
      simp
    rw [← (Equiv.piSplitAt a T.Basis).symm.sum_comp f, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    change (∏ j, L j (joinBasis a x z j) (joinBasis a i y j)) *
      T.coeff (joinBasis a i y) =
      L a x i * (T.coeff (joinBasis a i y) * ∏ j : {j : J // j ≠ a}, L j (z j) (y j))
    rw [prod_separate a]
    simp [mul_left_comm, mul_comm]
  rw [heq]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Parallel tensor factors flatten to the Kronecker product after regrouping
the two column index tuples. -/
theorem flattening_product_rank (a : J) (T U : Tensor k J) :
    (flattening a (tensorProduct T U)).rank =
      (Matrix.kronecker (flattening a T) (flattening a U)).rank := by
  let e := Equiv.arrowProdEquivProdArrow {j : J // j ≠ a}
    (fun j => T.Basis j) (fun j => U.Basis j)
  have heq : flattening a (tensorProduct T U) =
      (Matrix.kronecker (flattening a T) (flattening a U)).submatrix (Equiv.refl _) e := by
    ext x y
    change T.coeff (fun j => (joinBasis a x y j).1) * U.coeff (fun j => (joinBasis a x y j).2) =
      T.coeff (joinBasis a x.1 (fun j => (y j).1)) * U.coeff (joinBasis a x.2 (fun j => (y j).2))
    congr 2 <;> funext j <;> by_cases hj : j = a
    all_goals first | subst j; simp | simp [joinBasis, Equiv.piSplitAt_symm_apply, hj]
  rw [heq]
  exact Matrix.rank_submatrix _ _ _

/-- A zero coefficient array has zero flattening rank. -/
theorem flattening_zero_rank (a : J) (T : Tensor k J) (h : T.coeff = 0) :
    (flattening a T).rank = 0 := by
  have hz : flattening a T = 0 := by
    ext
    simp [flattening, h]
  rw [hz, Matrix.rank_zero]

/-- Flattening the simple unit gives a one-by-one matrix of rank one. -/
theorem flattening_unit_rank (a : J) : (flattening a (unit (k := k) (J := J))).rank = 1 := by
  let e := Equiv.equivPUnit (OtherBasis a (fun _ => PUnit))
  let M := (1 : Matrix PUnit PUnit k)
  have heq : flattening a (unit (k := k) (J := J)) = M.submatrix (Equiv.refl _) e := by
    ext x y
    change PUnit at x
    change 1 = M x (e y)
    simp [M]
  rw [heq]
  exact (Matrix.rank_submatrix M (Equiv.refl _) e).trans (by simp [M])

end Rank

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorFlatteningSum
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Fintype J] [Nontrivial J] in
theorem joinBasis_map {B C : J → Type*} (f : ∀ j, B j → C j)
    (a : J) (x : B a) (y : OtherBasis a B) :
    joinBasis a (f a x) (fun j ↦ f j (y j)) = fun j ↦ f j (joinBasis a x y j) := by
  funext j
  by_cases hj : j = a
  · subst j
    simp
  · exact (joinBasis_other a _ _ ⟨j, hj⟩).trans
      (congrArg (f j) (joinBasis_other a x y ⟨j, hj⟩)).symm

theorem flattening_directSum_pureColumn (a : J) (T U : Tensor k J)
    (y : OtherBasis a T.Basis ⊕ OtherBasis a U.Basis) :
    (flattening a (directSum T U)).col
        (y.elim (fun l j ↦ Sum.inl (l j)) (fun r j ↦ Sum.inr (r j))) =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).col y := by
  obtain ⟨b, hb⟩ := exists_ne a
  funext x
  rcases x with l | r <;> rcases y with l' | r'
  · change (directSum T U).coeff (joinBasis a (.inl l) (fun j ↦ .inl (l' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inl) a l l')).trans (directSum_coeff_inl T U _)
  · apply directSum_coeff_mixed T U _ (a := a) (b := b) (i := l) (l := r' ⟨b, hb⟩)
    · exact joinBasis_self a _ _
    · exact joinBasis_other a _ _ ⟨b, hb⟩
  · apply directSum_coeff_mixed T U _ (a := b) (b := a) (i := l' ⟨b, hb⟩) (l := r)
    · exact joinBasis_other a _ _ ⟨b, hb⟩
    · exact joinBasis_self a _ _
  · change (directSum T U).coeff (joinBasis a (.inr r) (fun j ↦ .inr (r' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inr) a r r')).trans (directSum_coeff_inr T U _)

/-- Mixed columns are zero, so deleting them from the direct-sum flattening
preserves its rank. -/
theorem flattening_directSum_rank_block (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun p : Submodule k ((T.Basis a ⊕ U.Basis a) → k) ↦ Module.finrank k p)
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨y, rfl⟩
  · rcases sum_assignment_cases (A := fun j : {j : J // j ≠ a} ↦ T.Basis j)
        (B := fun j ↦ U.Basis j) y with ⟨l, rfl⟩ | ⟨r, rfl⟩ | ⟨i, j, l, r, hi, hj⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inl l, (flattening_directSum_pureColumn a T U (.inl l)).symm⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inr r, (flattening_directSum_pureColumn a T U (.inr r)).symm⟩
    · have hz : (flattening a (directSum T U)).col y = 0 := by
        funext x
        apply directSum_coeff_mixed T U _ (a := i.1) (b := j.1) (i := l) (l := r)
        · exact (joinBasis_other a x y i).trans hi
        · exact (joinBasis_other a x y j).trans hj
      rw [hz]
      exact Submodule.zero_mem _
  · exact Submodule.subset_span (R := k) (M := (directSum T U).Basis a → k)
      ⟨_, flattening_directSum_pureColumn a T U y⟩

/-- Flattening rank is additive under direct sum when there are at least two parties. -/
theorem flattening_directSum_rank (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank = (flattening a T).rank + (flattening a U).rank :=
  (flattening_directSum_rank_block a T U).trans (rank_fromBlocks_zero _ _)

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ExteriorLevels
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

open Lemmata.FockCircuits

/-- The coordinate indices for the degree-`b` exterior power on `Q` generators. -/
def Level (Q b : ℕ) := {s : Finset (Fin Q) // s.card = b}

instance (Q b : ℕ) : DecidableEq (Level Q b) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin Q) // s.card = b})

instance (Q b : ℕ) : Fintype (Level Q b) :=
  inferInstanceAs (Fintype {s : Finset (Fin Q) // s.card = b})

@[simp] theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  calc
    Fintype.card (Level Q b) = Fintype.card {s : Finset (Fin Q) // s.card = b} :=
      Fintype.card_congr (Equiv.refl _)
    _ = Q.choose b := by
      simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin Q) b

/-- Realize bounded generator indices as natural-number indices. -/
def indexSet {Q b : ℕ} (s : Level Q b) : Finset ℕ := s.val.map Fin.valEmbedding

@[simp] theorem card_indexSet {Q b : ℕ} (s : Level Q b) : (indexSet s).card = b :=
  (Finset.card_map _).trans s.property

@[simp] theorem mem_indexSet {Q b : ℕ} (s : Level Q b) (i : Fin Q) :
    i.val ∈ indexSet s ↔ i ∈ s.val :=
  Finset.mem_map' _

variable (R : Type*) [CommRing R]

/-- Rectangular matrix of an exterior operator between two finite levels. -/
noncomputable def entry {Q a b : ℕ} (f : Fock R →ₗ[R] Fock R)
    (β : Level Q b) (α : Level Q a) : R :=
  (Fock.basis R).repr (f (Fock.basis R (indexSet α))) (indexSet β)

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ExtensionAmplification
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Either double or remove one exponent of the balanced product. -/
def amplificationExponent {ι : Type*} [DecidableEq ι] (e : ℕ) (j : ι × Bool) (i : ι) : ℕ :=
  if i = j.1 then (if j.2 then 2 * e else 0) else e

noncomputable def variantFactor {ι : Type*} (e : ℕ) (j : ι × Bool) (f : ι → ℝ) : ℝ :=
  if j.2 then f j.1 ^ e else (f j.1 ^ e)⁻¹

theorem variantFactor_pos {ι : Type*} (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 < variantFactor e j f := by
  dsimp [variantFactor]
  split
  · exact pow_pos (hf _) _
  · exact inv_pos.mpr (pow_pos (hf _) _)

theorem variantProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i ^ amplificationExponent e j i) = (∏ i, f i ^ e) * variantFactor e j f := by
  calc
    _ = ∏ i, f i ^ e * (if i = j.1 then variantFactor e j f else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j.1
      · subst i
        cases hj : j.2 <;> simp [amplificationExponent, variantFactor, hj, two_mul, pow_add,
          (hf j.1).ne']
      · simp [amplificationExponent, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

theorem variantFactor_gap {ι : Type*} (f v : ι → ℝ)
    (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) (e : ℕ) (B : ℝ) (he : B < (1 + δ) ^ e)
    (i : ι) (hi : 1 + δ ≤ v i / f i ∨ 1 + δ ≤ f i / v i) :
    ∃ j : ι × Bool, B * variantFactor e j f < variantFactor e j v := by
  rcases hi with hi | hi
  · refine ⟨(i, true), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos (hf i) e)).mp h
  · refine ⟨(i, false), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    change B * (f i ^ e)⁻¹ < (v i ^ e)⁻¹
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos (hf i) e), inv_mul_eq_div]
    exact h

/-- Integer amplification multiplicities with a common scale for finitely many positive weights. -/
theorem amplificationWeights {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : ℕ, ∃ c : J → ℕ, 0 < L ∧ (∀ j, 0 < c j) ∧
      ∀ j, (L : ℝ) * t < (c j : ℝ) * a j ∧ (c j : ℝ) * a j < (L : ℝ) * (2 * t) := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ j, a j) / t)
  have hsum : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have hLpos : 0 < (L : ℝ) := (div_nonneg hsum ht.le).trans_lt hL
  have hscale : ∑ j, a j < (L : ℝ) * t := (div_lt_iff₀ ht).mp hL
  refine ⟨L, fun j => ⌊(L : ℝ) * t / a j⌋₊ + 1, by exact_mod_cast hLpos,
    fun j => Nat.succ_pos _, fun j => ?_⟩
  push_cast
  have hj : a j < (L : ℝ) * t :=
    (Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ j)).trans_lt hscale
  constructor
  · exact (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one _)
  · have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hLpos.le ht.le) (ha j).le)
    have hprod := (le_div_iff₀ (ha j)).mp hfloor
    linarith

/-- A single balanced monomial and positive integer multiples of its variants
separate the target profile from every profile with a uniform multiplicative gap. -/
theorem finiteProfileAmplification {ι H : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : ι → ℝ) (v : H → ι → ℝ) (hf : ∀ i, 0 < f i) (hv : ∀ h i, 0 < v h i)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ h, ∃ i, 1 + δ ≤ v h i / f i ∨ 1 + δ ≤ f i / v h i) :
    ∃ e L : ℕ, ∃ c : ι × Bool → ℕ, 0 < e ∧ 0 < L ∧ (∀ j, 0 < c j) ∧
      (∀ h, ∃ j, (L : ℝ) * (∏ i, v h i ^ e) <
        (c j : ℝ) * (∏ i, v h i ^ amplificationExponent e j i)) ∧
      (∑ j, (c j : ℝ) * (∏ i, f i ^ amplificationExponent e j i)) <
        (L : ℝ) * (∏ i, f i ^ e) / 2 := by
  let B : ℝ := 8 * Fintype.card ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hs : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1 + δ)
  have hep : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst e
    exact (not_lt_of_ge hB) (by simpa using he)
  obtain ⟨L, c, hL, hc, hscale⟩ := amplificationWeights (fun j : ι × Bool => variantFactor e j f)
    (fun j => variantFactor_pos e j f hf) B⁻¹ (inv_pos.mpr hBpos)
  refine ⟨e, L, c, hep, hL, hc, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hgap h
    obtain ⟨j, hj⟩ := variantFactor_gap f (v h) hf δ hδ e B he i hi
    refine ⟨j, ?_⟩
    have hcj : (0 : ℝ) < c j := by exact_mod_cast hc j
    have hfactor : (L : ℝ) < (c j : ℝ) * variantFactor e j (v h) :=
      calc
        (L : ℝ) = ((L : ℝ) * B⁻¹) * B := by simp [hBpos.ne']
        _ < ((c j : ℝ) * variantFactor e j f) * B := mul_lt_mul_of_pos_right (hscale j).1 hBpos
        _ = (c j : ℝ) * (B * variantFactor e j f) := by ring
        _ < _ := mul_lt_mul_of_pos_left hj hcj
    rw [variantProduct e j (v h) (hv h), mul_left_comm (c j : ℝ)]
    simpa only [mul_comm (L : ℝ)] using
      mul_lt_mul_of_pos_left hfactor (Finset.prod_pos fun i _ => pow_pos (hv h i) e)
  · have hsum : (∑ j, (c j : ℝ) * variantFactor e j f) < (L : ℝ) / 2 := calc
      _ < ∑ _j : ι × Bool, (L : ℝ) * (2 * B⁻¹) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hscale j).2
      _ = (L : ℝ) / 2 := by
        simp [Fintype.card_prod, B, nsmul_eq_mul]
        field_simp
        norm_num
    calc
      _ = (∑ j, (c j : ℝ) * variantFactor e j f) * (∏ i, f i ^ e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [variantProduct e j f hf]
        ring
      _ < ((L : ℝ) / 2) * (∏ i, f i ^ e) :=
        mul_lt_mul_of_pos_right hsum (Finset.prod_pos fun i _ => pow_pos (hf i) e)
      _ = _ := by ring

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StarGrowth
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- Any fixed multiplicative loss disappears after taking the `m`-th root. It is
sufficient for the power estimate to hold on an unbounded set of integers. -/
theorem limit_le_of_half_power_bound {C : ℕ → ℝ} {L B K f : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 < K)
    (hC : ∀ᶠ m in atTop, 0 ≤ C m)
    (hlim : Tendsto (fun m : ℕ ↦ C m ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hbound : ∃ᶠ m in atTop, L ^ m * (C m / 2) ≤ K * B ^ m) : L * f ≤ B := by
  have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2K : 0 < 2 * K := by positivity
  have hscale : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hrec (Or.inl h2K.ne')
  have hright : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using hscale.mul_const B
  apply le_of_tendsto_of_tendsto_of_frequently (hlim.const_mul L) hright
  apply (hbound.and_eventually (hC.and (eventually_gt_atTop (0 : ℕ)))).mono
  rintro m ⟨hm, hCm, hpos⟩
  have hprod : L ^ m * C m ≤ (2 * K) * B ^ m := by linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hL m) hCm) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  simpa only [Real.mul_rpow (pow_nonneg hL m) hCm,
    Real.mul_rpow h2K.le (pow_nonneg hB m), Real.pow_rpow_inv_natCast hL hpos.ne',
    Real.pow_rpow_inv_natCast hB hpos.ne'] using hroot

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MatrixWire
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z]

/-- Place the row and column indices of a matrix at the indicated parties. -/
noncomputable def matrixTensor (a b : J) (M : Matrix I K k) : Tensor k J where
  Basis j := (j = a → I) × (j = b → K)
  finiteBasis _ := by classical exact inferInstance
  coeff x := M ((x a).1 rfl) ((x b).2 rfl)

theorem matrixTensor_one [DecidableEq I] [Zero k] [One k] (a b : J) :
    matrixTensor a b (1 : Matrix I I k) = wire a b I := by
  unfold matrixTensor wire
  congr 1
  funext x
  simp [Matrix.one_apply]

def wireEndpoints (a b : J) (Z : Type*) :
    (Z × Z) ≃ ((j : J) → (j = a → Z) × (j = b → Z)) where
  toFun p _ := (fun _ ↦ p.1, fun _ ↦ p.2)
  invFun x := ((x a).1 rfl, (x b).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

variable [Fintype J] [CommSemiring k]

/-- An exact factorization with inner index `Z` is obtained by acting with
its two factors at the respective ends of a `Z`-dimensional wire. -/
theorem wire_restricts_matrixTensor_of_factorization (a b : J) (M : Matrix I K k)
    (A : Matrix I Z k) (B : Matrix Z K k) (h : ∀ i j, M i j = ∑ z, A i z * B z j) :
    Restricts (wire (k := k) a b Z) (matrixTensor a b M) := by
  classical
  let L (j : J) (x : (j = a → I) × (j = b → K)) (y : (j = a → Z) × (j = b → Z)) :=
    (if e : j = a then A (x.1 e) (y.1 e) else 1) *
    (if e : j = b then B (y.2 e) (x.2 e) else 1)
  refine ⟨L, ?_⟩
  funext x
  let f (y : ∀ j, (j = a → Z) × (j = b → Z)) :=
    (∏ j, L j (x j) (y j)) * (wire (k := k) a b Z).coeff y
  change (∑ y, f y) = M ((x a).1 rfl) ((x b).2 rfl)
  rw [← (wireEndpoints a b Z).sum_comp f, Fintype.sum_prod_type, h]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [f, L, wireEndpoints, wire, Equiv.coe_fn_mk]
  simp only [Finset.prod_mul_distrib, Fintype.prod_dite_eq']
  simp [mul_ite]

/-- Use the row index as the wire index and put the whole matrix at the column endpoint. -/
theorem wire_restricts_matrixTensor_left (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b I) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M (1 : Matrix I I k) M
  intro i j
  simp [Matrix.one_apply, ite_mul]

/-- Use the column index as the wire index and put the whole matrix at the row endpoint. -/
theorem wire_restricts_matrixTensor_right (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b K) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M M (1 : Matrix K K k)
  intro i j
  simp [Matrix.one_apply, mul_ite]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MidpointUnion
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- Read a distance at the first stage containing both arguments. -/
def unionDist (birth : X → ℕ) (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  d (max (birth x) (birth y)) x y

/-- Each stage containing both points gives the distance in the union. -/
theorem unionDist_eq_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {n : ℕ} {x y : X} (hx : birth x ≤ n) (hy : birth y ≤ n) :
    unionDist birth d x y = d n x y := by
  have hn := max_le hx hy
  clear hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (stable _ x y (by omega) (by omega)).symm

/-- The stage distances give a pseudometric on the union. The triangle
inequality can be checked in any stage containing the three points. -/
@[instance_reducible] noncomputable def unionPseudoMetric (birth : X → ℕ) (d : ℕ → X → X → ℝ)
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    (self : ∀ n x, d n x x = 0) (comm : ∀ n x y, d n x y = d n y x)
    (triangle : ∀ n x y z, d n x z ≤ d n x y + d n y z) : PseudoMetricSpace X where
  dist := unionDist birth d
  dist_self x := self _ x
  dist_comm x y := by
    simp only [unionDist, max_comm (birth y) (birth x)]
    exact comm _ _ _
  dist_triangle x y z := by
    let n := max (birth x) (max (birth y) (birth z))
    have hx : birth x ≤ n := le_max_left _ _
    have hy : birth y ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hz : birth z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [unionDist_eq_stage stable hx hz, unionDist_eq_stage stable hx hy, unionDist_eq_stage stable hy hz]
    exact triangle n x y z

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.FlatteningKronecker
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks multiply under Kronecker products of rectangular matrices over any field. -/
theorem rank_kronecker {k m n i j : Type*} [Field k]
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun k m
  let bn := Pi.basisFun k n
  let bi := Pi.basisFun k i
  let bj := Pi.basisFun k j
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bi) (bn.tensorProduct bj),
    Matrix.kronecker, Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A bm bn,
    Matrix.rank_eq_finrank_range_toLin B bi bj, TensorProduct.range_map,
    ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact Module.Flat.tensorProduct_mapIncl_injective_of_right _ _

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedBlocks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

/-- The nonempty source states of doubled energy at most `H`. -/
abbrev CrossingState (n H : ℕ) := Σ m : Fin n, EnergySector n (m.val + 1) H

/-- The first coordinate is the particle number minus one. The other coordinates
are the doubled energies of the two operator indices. -/
abbrev CrossingBlock (n H : ℕ) := Fin n × Fin (H + 1) × Fin (H + 1)

/-- The doubled energy of a crossing source state, viewed as a grade between zero and the
cutoff. -/
def sourceGrade {n H : ℕ} (i : CrossingState n H) : Fin (H + 1) :=
  ⟨doubledSectorEnergy i.2.val, Nat.lt_succ_of_le i.2.property⟩

/-- The exponent of the multiplier `(z - w)^L` for this block. For an inhabited block it is the
sum of the two source energies minus one. -/
def blockPoleDegree {n H : ℕ} (t : CrossingBlock n H) : ℕ :=
  (t.2.1.val + t.2.2.val) / 2 - 1

/-- A source state belongs to the row block when its particle number and doubled energy agree
with the first source index of the block. -/
def isBlockRow {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.1) = (i.1, sourceGrade i)

/-- A source state belongs to the column block when its particle number and doubled energy
agree with the second source index of the block. -/
def isBlockColumn {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.2) = (i.1, sourceGrade i)

/-- The source states with the particle number and row energy specified by the crossing block. -/
abbrev BlockRows {n H : ℕ} (t : CrossingBlock n H) := {i // isBlockRow t i}
/-- The source states with the particle number and column energy specified by the crossing
block. -/
abbrev BlockColumns {n H : ℕ} (t : CrossingBlock n H) := {j // isBlockColumn t j}

/-- Each intermediate coordinate retains its block and its binomial index. -/
abbrev BlockCoordinates (n H : ℕ) (M : Type*) :=
  Σ t : CrossingBlock n H, Fin (blockPoleDegree t + 1) × M

/-- The local decomposition on the block tagged by `t`. It uses the two opposite
orders of the input and output state, with the binomial index ranging to its
actual pole degree. -/
def BlockDecomposition {n H : ℕ} (t : CrossingBlock n H)
    (Y K L : Type*) [Fintype K] [Fintype L] [DecidableEq Y] : Prop :=
  ∃ (a : Fin (blockPoleDegree t + 1) × K → BlockRows t → Y → ℤ)
    (b : Fin (blockPoleDegree t + 1) × K → BlockColumns t → Y → ℤ)
    (c : Fin (blockPoleDegree t + 1) × L → BlockRows t → Y → ℤ)
    (d : Fin (blockPoleDegree t + 1) × L → BlockColumns t → Y → ℤ),
    ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
      crossingPairing n H i.val j.val * (if α = β then 1 else 0)

noncomputable def extendByZero {X Y : Type*} {p : X → Prop}
    (f : {x // p x} → Y → ℤ) (x : X) (y : Y) : ℤ := by
  classical
  exact if h : p x then f ⟨x, h⟩ y else 0

open Lemmata.FockCircuits.FiniteIdentity

/-- Finite-mode states of doubled energy at most `B`. -/
abbrev CrossingCutoff (N : ℕ) (B : ℤ) :=
  Cutoff (fun i : Index N => (Lemmata.FockCircuits.doubledEnergy i.val : ℤ)) B

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedCrossing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Two integral matrix factorizations, one on each of the two cuts of the
product of the two identity wires. -/
structure IntegralCrossing (x y plus minus : ℕ) where
  /-- The integer factor indexed by the first operator index `i` and output state `α` on the
  forward cut. -/
  leftPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and input state `β` on the
  forward cut. -/
  rightPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the first operator index `i` and input state `β` on the
  reversed cut. -/
  leftMinus : Fin minus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and output state `α` on the
  reversed cut. -/
  rightMinus : Fin minus → Fin x → Fin y → ℤ
  identity : ∀ i j α β,
    ∑ k, leftPlus k i α * rightPlus k j β + ∑ k, leftMinus k i β * rightMinus k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)

noncomputable def padded {K X Y : Type*} [Fintype K] (r : ℕ)
    (f : K → X → Y → ℤ) (k : Fin r) (x : X) (y : Y) : ℤ :=
  if h : k.val < Fintype.card K then f ((Fintype.equivFin K).symm ⟨k.val, h⟩) x y else 0

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CrossingPlacement
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

/-- The two copies of `Bool` label the two wires. On either wire, `false` is
the positive endpoint and `true` is the negative endpoint. -/
abbrev Terminal := Bool ⊕ Bool

/-- Basis label carried by each terminal. -/
abbrev terminalBasis (x y : ℕ) : Terminal → Type
  | .inl _ => Fin x
  | .inr _ => Fin y

instance (x y : ℕ) (r : Terminal) : Fintype (terminalBasis x y r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

variable {x y plus minus : ℕ} {J k : Type*}

/-- The first ordinary summand uses the cut pairing equal endpoint signs. -/
def plusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftPlus a (z (.inl false)) (z (.inr false)) : k) *
    (f.rightPlus a (z (.inl true)) (z (.inr true)) : k)

/-- The second ordinary summand pairs opposite endpoint signs. -/
def minusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftMinus a (z (.inl false)) (z (.inr true)) : k) *
    (f.rightMinus a (z (.inl true)) (z (.inr false)) : k)

variable [Fintype J] [CommRing k]

/-- Product of the two identity wires at the designated parties. -/
noncomputable def terminalWires (p : Terminal → J) (x y : ℕ) : Tensor k J :=
  tensorProduct (wire (p (.inl false)) (p (.inl true)) (Fin x))
    (wire (p (.inr false)) (p (.inr true)) (Fin y))

def terminalEquiv (p : Terminal → J) (x y : ℕ) (j : J) :
    (terminalWires (k := k) p x y).Basis j ≃
      ((r : Terminal) → j = p r → terminalBasis x y r) where
  toFun w
    | .inl false => w.1.1
    | .inl true => w.1.2
    | .inr false => w.2.1
    | .inr true => w.2.2
  invFun z := ((z (.inl false), z (.inl true)), z (.inr false), z (.inr true))
  left_inv _ := rfl
  right_inv z := by funext r; rcases r with (_ | _) | (_ | _) <;> rfl

/-- Side of the two-center cut. The second cut reverses the ends of the Y wire. -/
def cutSide (flipY : Bool) : Terminal → Bool
  | .inl b => b
  | .inr b => b.xor flipY

/-- The four terminal wires to their respective centers and the wire carrying
the factorization index between the two centers. -/
noncomputable def crossingNetwork (p : Terminal → J) (center : Bool → J)
    (flipY : Bool) (x y rank : ℕ) : Tensor k J :=
  wireNetwork (cutSource p center) (cutTarget (cutSide flipY) center)
    (cutBasis (terminalBasis x y) (Fin rank))

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SplitWires
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- Two wire bundles with a common new endpoint and outside endpoints `a` and `b`. -/
noncomputable def splitWires (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    Tensor k (Option J) :=
  tensorProduct (wire none (some a) I) (wire none (some b) K)

/-- The center keeps one independent index for each bundle. -/
def splitCenterEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    I × K ≃ (splitWires (k := k) a b I K).Basis none where
  toFun z := ((fun _ ↦ z.1, fun h ↦ nomatch h), (fun _ ↦ z.2, fun h ↦ nomatch h))
  invFun z := (z.1.1 rfl, z.2.1 rfl)
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- The old legs keep just the corresponding outside endpoint indices. -/
def splitLeafEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] (j : J) :
    (j = a → I) × (j = b → K) ≃ (splitWires (k := k) a b I K).Basis (some j) where
  toFun z := (((fun h : some j = none ↦ nomatch h), fun h ↦ z.1 (Option.some.inj h)),
              ((fun h : some j = none ↦ nomatch h), fun h ↦ z.2 (Option.some.inj h)))
  invFun z := (fun h ↦ z.1.2 (congrArg some h), fun h ↦ z.2.2 (congrArg some h))
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- In endpoint bases a covector is a rectangular matrix of independent entries. -/
def splitMatrix (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) : Matrix I K k :=
  fun i j ↦ ξ (splitCenterEquiv a b I K (i, j))

/-- Exact readout of the matrix supplied by the center covector. -/
theorem contractCenter_splitWires_coeff (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k)
    (x : (j : J) → (splitWires (k := k) a b I K).Basis (some j)) :
    (contractCenter (splitWires a b I K) ξ).coeff x =
      splitMatrix a b I K ξ ((x a).1.2 rfl) ((x b).2.2 rfl) := by
  classical
  let f (c : (splitWires (k := k) a b I K).Basis none) :=
    ξ c * (splitWires (k := k) a b I K).coeff (withCenter c x)
  change (∑ c, f c) = _
  rw [← (splitCenterEquiv (k := k) a b I K).sum_comp f, Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : K, ξ (splitCenterEquiv a b I K (i, j)) *
    ((if i = (x a).1.2 rfl then 1 else 0) * if j = (x b).2.2 rfl then 1 else 0)) = _
  simp [mul_ite, splitMatrix]

/-- A tensor power of an equality wire is one wire whose index is the tuple
of the individual edge indices. -/
theorem wire_power_mutual [Fintype J] (a b : J) (I : Type w) [Fintype I] (n : ℕ) :
    Restricts (wire (k := k) a b (Fin n → I)) (tensorPowerFin n (wire a b I)) ∧
      Restricts (tensorPowerFin n (wire (k := k) a b I)) (wire a b (Fin n → I)) := by
  classical
  let e (j : J) : (Fin n → (j = a → I) × (j = b → I)) ≃
      (j = a → Fin n → I) × (j = b → Fin n → I) :=
    { toFun := fun z ↦ (fun h i ↦ (z i).1 h, fun h i ↦ (z i).2 h)
      invFun := fun z i ↦ (fun h ↦ z.1 h i, fun h ↦ z.2 h i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  simp only [tensorPowerFin, wire, Fintype.prod_boole, funext_iff]
  split_ifs <;> first | rfl | contradiction

/-- The split monomial before regrouping the parallel binary factors. -/
noncomputable def binarySplit (a b : J) (u v : ℕ) : Tensor.{u,v,0} k (Option J) :=
  tensorProduct (tensorPowerFin u (wire none (some a) (Fin 2)))
    (tensorPowerFin v (wire none (some b) (Fin 2)))

/-- Regrouping powers of two binary wires into the two dyadic bundles. -/
theorem binary_splitWires_mutual [Fintype J] (a b : J) (u v : ℕ) :
    let M := binarySplit (k := k) a b u v
    let S := splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))
    Restricts S M ∧ Restricts M S := by
  classical
  have bundle (j : J) (n : ℕ) :
      let W := wire (k := k) none (some j) (Fin (2 ^ n))
      let P := tensorPowerFin n (wire (k := k) none (some j) (Fin 2))
      Restricts W P ∧ Restricts P W := by
    let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
    have h := wire_power_mutual (k := k) none (some j) (Fin 2) n
    exact ⟨(wire_restricts_of_embedding _ _ e.toEmbedding).trans h.1,
      h.2.trans (wire_restricts_of_embedding _ _ e.symm.toEmbedding)⟩
  exact ⟨(bundle a u).1.tensorProduct (bundle b v).1, (bundle a u).2.tensorProduct (bundle b v).2⟩

/-- Contraction gives exactly the matrix tensor after local basis changes at the leaves. -/
theorem splitWires_matrix_mutual [Fintype J] (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) :
    let T := contractCenter (splitWires a b I K) ξ
    let M := matrixTensor a b (splitMatrix a b I K ξ)
    Restricts T M ∧ Restricts M T := by
  apply restricts_of_reindex (splitLeafEquiv a b I K)
  intro x
  exact (contractCenter_splitWires_coeff a b I K ξ (fun j ↦ splitLeafEquiv a b I K j (x j))).symm

/-- Conversely every matrix on the two outside endpoints occurs as a center contraction. -/
theorem exists_splitWires_matrix [Fintype J] (a b : J) {I K : Type w} [Fintype I] [Fintype K]
    (M : Matrix I K k) :
    ∃ ξ, Restricts (contractCenter (splitWires a b I K) ξ) (matrixTensor a b M) ∧
      Restricts (matrixTensor a b M) (contractCenter (splitWires a b I K) ξ) := by
  let e := splitCenterEquiv (k := k) a b I K
  let ξ := fun c ↦ M (e.symm c).1 (e.symm c).2
  have hM : splitMatrix a b I K ξ = M := by
    ext i j
    change M (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 = M i j
    rw [e.symm_apply_apply]
  exact ⟨ξ, by simpa only [hM] using splitWires_matrix_mutual a b I K ξ⟩

section Field

variable {k : Type u} [Field k]

namespace SpectralPoint

variable [Fintype J]
variable (F : SpectralPoint k J)

theorem dyadic_wire_value (a b : J) (n : ℕ) :
    (F.value (wire a b (Fin (2 ^ n))) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * F.wireDistance a b) := by
  rw [F.value_wire_eq_rpow a b (by positivity), Real.rpow_natCast_mul (by norm_num)]
  norm_cast

/-- The contracted value is bounded by the wire with the smaller dimension. -/
theorem value_splitWires_le_min (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((min u v : ℕ) * F.wireDistance a b) := by
  let M := splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ
  have hm := (splitWires_matrix_mutual a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).2
  rcases le_total u v with h | h
  · rw [min_eq_left h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_left a b M).trans hm)
  · rw [min_eq_right h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_right a b M).trans hm)

/-- Every joint center covector obeys the split target for arbitrary prescribed
nonnegative lengths whose sum equals the old wire distance. -/
theorem value_splitWires_le (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.value_splitWires_le_min a b u v ξ).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← hs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left u v) h₁)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right u v) h₂)

/-- With equal bundle widths the identity covector attains the split target. -/
theorem exists_splitWires_value_eq (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (splitWires a b (Fin (2 ^ n)) (Fin (2 ^ n))) ξ) : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨ξ, h⟩ := exists_splitWires_matrix a b (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k)
  rw [matrixTensor_one] at h
  rw [← mul_add, hs, ← F.dyadic_wire_value]
  exact ⟨ξ, congrArg (fun z : NNReal ↦ (z : ℝ)) (F.value_eq_of_mutual h)⟩

/-- The same bound for a monomial in the original binary wire generators times any
embedded old tensor. The covector can couple all binary indices. -/
theorem value_binarySplit_monomial_le (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (tensorProduct (embedOld T) (binarySplit a b u v)).Basis none → k) :
    (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b u v)) ξ) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul]
  apply mul_le_mul_of_nonneg_left _ (F.value T).coe_nonneg
  obtain ⟨η, hη⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b u v).1
    (fun y ↦ ξ (PUnit.unit, y))
  exact (NNReal.coe_le_coe.mpr (F.monotone hη)).trans (F.value_splitWires_le a b u v h₁ h₂ hs η)

/-- Equal multiplicities attain the monomial target, with the embedded old factor
passing through the contraction. -/
theorem exists_binarySplit_monomial_eq (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b n n)) ξ) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨η, hη⟩ := F.exists_splitWires_value_eq a b n hs
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b n n).2 η
  refine ⟨fun y ↦ ξ y.2, le_antisymm (F.value_binarySplit_monomial_le T a b n n h₁ h₂ hs _) ?_⟩
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul, ← hη]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (F.monotone hξ)) (F.value T).coe_nonneg

/-- The upper bound holds for the supremum of all joint contractions. -/
theorem contractionValue_binarySplit_monomial_le [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b u v)) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.isLUB_contractionValue _).2
  rintro _ ⟨ξ, rfl⟩
  exact F.value_binarySplit_monomial_le T a b u v h₁ h₂ hs ξ

/-- The supremum for equal multiplicities is the target itself. -/
theorem contractionValue_binarySplit_monomial_eq [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b n n)) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  apply le_antisymm (F.contractionValue_binarySplit_monomial_le T a b n n h₁ h₂ hs)
  obtain ⟨ξ, hξ⟩ := F.exists_binarySplit_monomial_eq T a b n h₁ h₂ hs
  rw [← hξ]
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue _ ξ)

end SpectralPoint

namespace RestrictionClass

variable [Fintype J]

/-- On restriction classes the two bundles are the corresponding monomial
in the two added generators. -/
@[simp] theorem ofTensor_binarySplit (a b : J) (u v : ℕ) :
    ofTensor (binarySplit (k := k) a b u v) =
      (ofTensor (wire none (some a) (Fin 2))) ^ u * (ofTensor (wire none (some b) (Fin 2))) ^ v := by
  simp only [binarySplit, ofTensor_tensorProduct, ofTensor_tensorPowerFin]

end RestrictionClass

end Field

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifWirePowers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} {E : Type} [Field k] [Fintype J] [Fintype E]

/-- The restriction class of a graph with an integer bit width at each edge. -/
noncomputable def binaryNetworkClass (a b : E → J) (w : E → ℕ) : RestrictionClass k J :=
  ofTensor (wireNetwork a b (fun e ↦ Fin (2 ^ w e)))

def joinBasis (a b : E → J) {I U R : E → Type}
    [∀ e, Fintype (I e)] [∀ e, Fintype (U e)] [∀ e, Fintype (R e)]
    (f : ∀ e, I e × U e ≃ R e) (j : J) :
    (tensorProduct (wireNetwork (k := k) a b I) (wireNetwork a b U)).Basis j ≃
      (wireNetwork (k := k) a b R).Basis j where
  toFun x := ⟨fun e h ↦ f e (x.1.1 e h, x.2.1 e h), fun e h ↦ f e (x.1.2 e h, x.2.2 e h)⟩
  invFun x :=
    (⟨fun e h ↦ ((f e).symm (x.1 e h)).1, fun e h ↦ ((f e).symm (x.2 e h)).1⟩,
     ⟨fun e h ↦ ((f e).symm (x.1 e h)).2, fun e h ↦ ((f e).symm (x.2 e h)).2⟩)
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    rfl
  right_inv x := by
    rcases x with ⟨_, _⟩
    simp
    rfl

variable [Nonempty J]

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Cost of a full ordered history tree with the specified costs at leaves and internal nodes. -/
def historyTreeCost (k leaf node : ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => k * historyTreeCost k leaf node d + node

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

/-- The number of labels in the product alphabet of §8.1, with its integer ceiling. -/
noncomputable def labelCount (a : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (3 * α)⌉₊ ^ a

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralMatching
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

variable {S ι : Type*} [CommSemiring S] [Preorder S]

/-- A comparison between all powers bounds their contracted growth. The supply
is evaluated as a polynomial in the chosen generators, so its monomial bounds
apply even to covectors acting jointly on all factors. -/
theorem contraction_budget_of_power_comparison
    (G : ι → S) (target : ι → ℝ) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hpoly : ∀ P : MvPolynomial ι ℕ,
      Φ (P.eval₂ (Nat.castRingHom S) G) ≤ P.eval₂ (Nat.castRingHom ℝ) target)
    (M : S) (f : ℝ) (L K : ℕ) (hK : 0 < K) (P : MvPolynomial ι ℕ)
    (hlim : Tendsto (fun m : ℕ => (Φ (M ^ m)) ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hcompare : ∀ m : ℕ, ((L : S) * M) ^ m ≤ (K : S) * (P.eval₂ (Nat.castRingHom S) G) ^ m) :
    (L : ℝ) * f ≤ P.eval₂ (Nat.castRingHom ℝ) target := by
  have hbudget : 0 ≤ P.eval₂ (Nat.castRingHom ℝ) target :=
    (hnonneg _).trans (hpoly P)
  apply limit_le_of_half_power_bound (Nat.cast_nonneg L) hbudget
    (Nat.cast_pos.mpr hK) (Filter.Eventually.of_forall fun m => hnonneg (M ^ m)) hlim
  apply Filter.Frequently.of_forall
  intro m
  have hp : Φ (P.eval₂ (Nat.castRingHom S) G ^ m) ≤ P.eval₂ (Nat.castRingHom ℝ) target ^ m := by
    simpa only [MvPolynomial.eval₂_pow] using hpoly (P ^ m)
  have h := hmono (hcompare m)
  rw [mul_pow, ← Nat.cast_pow, hcopies, hcopies, Nat.cast_pow] at h
  calc
    (L : ℝ) ^ m * (Φ (M ^ m) / 2) ≤ (L : ℝ) ^ m * Φ (M ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith [hnonneg (M ^ m)]) (by positivity)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))

noncomputable def variantSupply {ι : Type*} (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    MvPolynomial ι ℕ :=
  ∑ j, (c j : MvPolynomial ι ℕ) * ∏ i : s, MvPolynomial.X (i : ι) ^ amplificationExponent e j i

theorem eval_variantSupply {ι R : Type*} [CommSemiring R] (g : ι → R)
    (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    (variantSupply s e c).eval₂ (Nat.castRingHom R) g =
      ∑ j, (c j : R) * ∏ i : s, g i ^ amplificationExponent e j i := by
  simp [variantSupply]

variable [NoZeroDivisors S] [Nontrivial S] [CharZero S]

/-- Finite-generator matching in the proof of Theorem 2.4. A contraction
functional bounds all monomials by their target products. If the bound is
asymptotically attained on each balanced reference monomial, some spectral
point realizes every generator target simultaneously. -/
theorem exists_matching_spectral_point
    (H : OrderBounds S) (rank : S →+* ℕ) (hrank : Monotone rank)
    (G : ι → S) (hG : ∀ i, G i ≠ 0) (target : ι → ℝ) (ht : ∀ i, 0 < target i)
    (required : Finset ι) (hreq : required.Nonempty) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hadd : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ, Φ (d.prod fun i n => G i ^ n) ≤ d.prod fun i n => target i ^ n)
    (hbalanced : ∀ s : Finset ι, required ⊆ s → ∀ e : ℕ, 0 < e →
      Tendsto (fun m : ℕ => Φ ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e))) :
    ∃ F : S →+* ℝ, Monotone F ∧ ∀ i, F (G i) = target i := by
  classical
  by_contra hnone
  have miss : ∀ f ∈ spectrumValues S, ∃ i, f (G i) ≠ target i := by
    rintro _ ⟨F, hF, rfl⟩
    by_contra! h
    exact hnone ⟨F, hF, h⟩
  have hpos (F : S →+* ℝ) (hF : Monotone F) (i : ι) : 0 < F (G i) := by
    have h := hF (H.one_le (hG i))
    rw [map_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨s, hs, δ, hδ, hgap⟩ := compact_finite_generator_gap (spectrumValues_isCompact H)
    (fun i f => f (G i)) target (fun i => continuous_apply (G i)) ht
    (fun _ ⟨F, hF, eq⟩ i => eq ▸ hpos F hF i) miss required
  let : Nonempty s := (hreq.mono hs).coe_sort
  let Ω := { F : S →+* ℝ // Monotone F }
  let v (F : Ω) (i : s) : ℝ := F.val (G i)
  have hgap' (F : Ω) : ∃ i : s, 1 + δ ≤ v F i / target i ∨ 1 + δ ≤ target i / v F i := by
    obtain ⟨i, hi, h⟩ := hgap F.val ⟨F.val, F.property, rfl⟩
    exact ⟨⟨i, hi⟩, h⟩
  obtain ⟨e, L, c, he, hL, _, hdom, hbudget⟩ :=
    finiteProfileAmplification (H := Ω) (fun i : s => target i) v (fun i => ht i) (fun (F : Ω) i => hpos F.val F.property i)
      δ hδ hgap'
  let M : S := ∏ i : s, G i ^ e
  let P := variantSupply s e c
  let Y := P.eval₂ (Nat.castRingHom S) G
  have hyStrict (F : S →+* ℝ) (hF : Monotone F) : F ((L : S) * M) < F Y := by
    obtain ⟨j, hj⟩ := hdom (⟨F, hF⟩ : Ω)
    have hterm (l : s × Bool) :
        0 ≤ (c l : ℝ) * ∏ i : s, F (G i) ^ amplificationExponent e l i :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hpos F hF i).le _)
    have hle := Finset.single_le_sum (fun l _ => hterm l) (Finset.mem_univ j)
    simpa only [M, Y, P, eval_variantSupply, map_sum, map_prod, map_mul, map_natCast, map_pow, v]
      using hj.trans_le hle
  have hY : Y ≠ 0 := by
    intro hz
    let R := (Nat.castRingHom ℝ).comp rank
    have hm : Monotone R := by
      intro a b hab
      change (rank a : ℝ) ≤ (rank b : ℝ)
      exact_mod_cast hrank hab
    have hy := hyStrict R hm
    rw [hz, map_zero] at hy
    have hzero := hm (H.zero_le ((L : S) * M))
    rw [map_zero] at hzero
    exact hy.not_ge hzero
  obtain ⟨K, hK, hrestrict⟩ := strict_spectral_comparison H rank hrank hY hyStrict
  have hpoly (p : MvPolynomial ι ℕ) : Φ (p.eval₂ (Nat.castRingHom S) G) ≤ p.eval₂ (Nat.castRingHom ℝ) target :=
    polynomial_target_bound Φ G target hadd (fun n a => (hcopies n a).le) hmonomial p
  have h := contraction_budget_of_power_comparison G target Φ hmono hnonneg hcopies hpoly
    M (∏ i : s, target i ^ e) L K hK P (hbalanced s hs e he) hrestrict
  rw [show P = variantSupply s e c by rfl, eval_variantSupply] at h
  have hM : 0 < (∏ i : s, target i ^ e) :=
    Finset.prod_pos fun i _ => pow_pos (ht i) _
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  linarith [mul_pos hLp hM]

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeEnergy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.SpectralGeometry

/-- The binary cube with coordinatewise addition modulo two. -/
abbrev Vertex (a : ℕ) := Fin a → ZMod 2

/-- Toggle just the given coordinate. -/
def step {a : ℕ} (i : Fin a) : Vertex a := Pi.single i 1

/-- The endpoint of an antipodal pair whose first bit is zero. -/
def start {n : ℕ} (x : Vertex n) : Vertex (n + 1) := Fin.cons 0 x

/-- The other endpoint of the same pair. -/
def stop {n : ℕ} (x : Vertex n) : Vertex (n + 1) := start x + 1

variable {X : Type*} [PseudoMetricSpace X]

/-- The sum of squared distances at displacement `u`. -/
noncomputable def energy {a : ℕ} (f : Vertex a → X) (u : Vertex a) : ℝ :=
  ∑ x, dist (f x) (f (x + u)) ^ 2

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorFlatteningPoint
section

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- The matrix rank across a single-party cut, on mutual restriction classes. -/
noncomputable def flatteningRankHom (a : J) : RestrictionClass k J →+* ℕ where
  toFun := Quotient.lift (fun T => (flattening a T).rank)
    (fun _ _ h => le_antisymm (flattening_rank_mono a h.2) (flattening_rank_mono a h.1))
  map_zero' := by
    change (flattening a (diagonal (k := k) (Fin 0))).rank = 0
    apply flattening_zero_rank
    funext x
    exact (x a).elim0
  map_one' := flattening_unit_rank a
  map_add' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact flattening_directSum_rank a T U
  map_mul' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact (flattening_product_rank a T U).trans (rank_kronecker _ _)

@[simp] theorem flatteningRankHom_ofTensor (a : J) (T : Tensor.{u,v,0} k J) :
    flatteningRankHom a (RestrictionClass.ofTensor T) = (flattening a T).rank := rfl

theorem flatteningRankHom_monotone (a : J) : Monotone (flatteningRankHom (k := k) a) := by
  intro x y h
  obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
  obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
  exact flattening_rank_mono a ((RestrictionClass.ofTensor_le_iff T U).1 h)

/-- The spectral point measuring the rank across the chosen cut. -/
noncomputable def flatteningPoint (a : J) : SpectralPoint k J :=
  RestrictionClass.toSpectralPoint ((Nat.castRingHom ℝ).comp (flatteningRankHom a))
    (fun _ _ h => Nat.cast_le.mpr (flatteningRankHom_monotone a h))

@[simp] theorem coe_flatteningPoint_value (a : J) (T : Tensor.{u,v,0} k J) :
    ((flatteningPoint a).value T : ℝ) = (flattening a T).rank := rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Computation.PoweringMachineRow
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

theorem maxLabelPushes_ge {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) (labels : List Λ) (label : Λ)
    (member : label ∈ labels) :
    statementPushBound (program label) ≤ maxLabelPushes program labels := by
  induction labels with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

theorem statement_le_programPushBound (tm : Turing.FinTM2) (label : tm.Λ) :
    statementPushBound (tm.m label) ≤ programPushBound tm := by
  apply maxLabelPushes_ge
  simpa using tm.ΛFin.complete label

theorem stepAuxStackLength {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt state tapes).stk k).length ≤
      (tapes k).length + statementPushBound stmt := by
  induction stmt generalizing state tapes with
  | push j f next ih =>
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih state (Function.update tapes j (f state :: tapes j))
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | peek j f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using
        ih (f state (tapes j).head?) tapes
  | pop j f next ih =>
      have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
          (tapes k).length := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih (f state (tapes j).head?) (Function.update tapes j (tapes j).tail)
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | load f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using ih (f state) tapes
  | branch condition yes no ihYes ihNo =>
      cases decision : condition state with
      | false =>
          have h := ihNo state tapes
          have hm := Nat.le_max_right (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_false]
          omega
      | true =>
          have h := ihYes state tapes
          have hm := Nat.le_max_left (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_true]
          omega
  | goto f => simp [Turing.TM2.stepAux, statementPushBound]
  | halt => simp [Turing.TM2.stepAux, statementPushBound]

theorem iterateSizeBound {α : Type} (f : α → α) (size : α → Nat) (C : Nat)
    (oneStep : ∀ x, size (f x) ≤ size x + C) (n : Nat) (x : α) :
    size ((f^[n]) x) ≤ size x + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := oneStep ((f^[n]) x)
      have bound : size (f ((f^[n]) x)) ≤ size x + (n + 1) * C := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [Function.iterate_succ_apply'] using bound

theorem executionSizeBound {σ : Type} (step : σ → Option σ) (size : σ → Nat) (C : Nat)
    (oneStep : ∀ a b, step a = some b → size b ≤ size a + C)
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime step start (some finish) budget) :
    size finish ≤ size start + budget * C := by
  let liftedSize : Option σ → Nat := fun state => (state.map size).getD 0
  have liftedStep : ∀ state : Option σ,
      liftedSize (state.bind step) ≤ liftedSize state + C := by
    intro state
    cases state with
    | none => simp [liftedSize]
    | some a =>
        cases transition : step a with
        | none => simp [liftedSize, transition]
        | some b => simpa [liftedSize, transition] using oneStep a b transition
  have bound := iterateSizeBound (fun state : Option σ => state.bind step)
    liftedSize C liftedStep execution.steps (some start)
  change liftedSize ((flip bind step)^[execution.steps] (some start)) ≤ _ at bound
  rw [execution.evals_in_steps] at bound
  simp only [liftedSize, Option.map_some, Option.getD_some] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left
    (Nat.mul_le_mul_right C execution.steps_le_m) _)

theorem stepStackLength (tm : Turing.FinTM2) (k : tm.K) (a b : tm.Cfg)
    (transition : tm.step a = some b) :
    (b.stk k).length ≤ (a.stk k).length + programPushBound tm := by
  cases a with
  | mk label state tapes =>
      cases label with
      | none => simp [Turing.FinTM2.step, Turing.TM2.step] at transition
      | some label =>
          have result := Option.some.inj transition
          rw [← result]
          exact Nat.le_trans (stepAuxStackLength _ _ _ _)
            (Nat.add_le_add_left (statement_le_programPushBound tm label) _)

theorem initialStackLength (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤ input.length := by
  simp only [Turing.initList]
  split
  next same => subst k; exact Nat.le_refl _
  next _ => simp

end BinPackingGames.Foundations.Complexity.Runtime

namespace BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

open Turing

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

namespace BinPackingGames.Foundations.Complexity.PoweringMachineRow

open Turing
open MachineFixedBlockMap
open BinPackingGames.Foundations.PCP

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.PoweringMachineRow

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.BoundedExecution
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

section Transition
variable {C : Type*}

end Transition

theorem run_succ (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (n : Nat) :
    run tm input (n + 1) = stickyNext tm (run tm input n) := by
  simp only [run, Function.iterate_succ_apply']

theorem run_stack_bound (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (n : Nat) (k : tm.K) :
    ((run tm input n).stk k).length ≤ input.length + n * Runtime.programPushBound tm := by
  have h := Runtime.executionSizeBound tm.step (fun c => (c.stk k).length)
    (Runtime.programPushBound tm) (Runtime.stepStackLength tm k)
    (executionToAbsorbing tm.step (Turing.initList tm input) n)
  exact h.trans (Nat.add_le_add_right (Runtime.initialStackLength tm input k) _)

theorem statement_budget (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) (k : tm.K) :
    ((run tm input n).stk k).length + Runtime.statementPushBound (tm.m label) ≤
      stackCapacity tm input T := by
  have hlen := run_stack_bound tm input n k
  have hstmt := Runtime.statement_le_programPushBound tm label
  have htime := Nat.mul_le_mul_right (Runtime.programPushBound tm) (show n + 1 ≤ T by omega)
  rw [Nat.add_mul, Nat.one_mul] at htime
  unfold stackCapacity
  omega

section Statement
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

theorem StatementSafe.mono {S S' : Nat} {stmt : Turing.TM2.Stmt Γ Λ σ}
    {state : σ} {tapes : ∀ k, List (Γ k)} (h : StatementSafe S stmt state tapes)
    (hSS' : S ≤ S') : StatementSafe S' stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    exact ⟨fun k => (h.1 k).trans hSS', lt_of_lt_of_le h.2.1 hSS', ih h.2.2⟩
  | peek j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | pop j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | load f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨fun k => (h.1 k).trans hSS', ?_⟩
    cases decision : f state with
    | false =>
      have hs : StatementSafe S no state tapes := by simpa [decision] using h.2
      simpa [decision] using ihNo hs
    | true =>
      have hs : StatementSafe S yes state tapes := by simpa [decision] using h.2
      simpa [decision] using ihYes hs
  | goto f => exact fun k => (h k).trans hSS'
  | halt => exact fun k => (h k).trans hSS'

omit [DecidableEq K] in
theorem stackBound_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) : StackBound S tapes := by
  intro k
  have hk := h k
  omega

theorem statementSafe_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) :
    StatementSafe S stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_, ?_⟩
    · have hj := h j
      simp only [Runtime.statementPushBound] at hj
      omega
    · apply ih
      intro k
      have hk := h k
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      simp only [Runtime.statementPushBound] at hk
      omega
  | peek j f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | pop j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    apply ih
    intro k
    have hk := h k
    have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
        (tapes k).length := by
      by_cases same : k = j
      · subst k; simp
      · simp [Function.update, same]
    simp only [Runtime.statementPushBound] at hk
    omega
  | load f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    cases decision : f state with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ihNo
      intro k
      have hk := h k
      have hm := Nat.le_max_right (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
    | true =>
      simp only [↓reduceIte]
      apply ihYes
      intro k
      have hk := h k
      have hm := Nat.le_max_left (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
  | goto f => exact stackBound_of_budget S _ tapes h
  | halt => exact stackBound_of_budget S _ tapes h

end Statement

theorem run_statement_safe (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) :
    StatementSafe (stackCapacity tm input T) (tm.m label)
      (run tm input n).var (run tm input n).stk :=
  statementSafe_of_budget _ _ _ _ (statement_budget tm input T n hn label)

end BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.ConfigIndex
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

variable {K : Type} {Alphabet : K → Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding BoundedExecution

namespace Expr

variable {ι : Type*}

end Expr

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem eval_table {ι A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (input : ι → Bool) (f : A → B) (x : A → Expr ι) (a : A)
    (hx : ∀ z, (x z).eval input = decide (a = z)) (b : B) :
    (table f x b).eval input = decide (f a = b) := by
  apply bool_ext
  simp only [table, Expr.eval_disjoin_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨z, _, rfl⟩, hz⟩
    simp only [Expr.eval, hx, Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with ⟨rfl, hz⟩
    exact decide_eq_true hz
  · intro h
    refine ⟨.and (x a) (.const (decide (f a = b))), ?_, ?_⟩
    · exact ⟨a, by simp, rfl⟩
    · simp [Expr.eval, hx, h]

theorem eval_table₂ {ι A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (input : ι → Bool) (f : A → B → C) (x : A → Expr ι) (y : B → Expr ι)
    (a : A) (b : B) (hx : ∀ z, (x z).eval input = decide (a = z))
    (hy : ∀ z, (y z).eval input = decide (b = z)) (c : C) :
    (table₂ f x y c).eval input = decide (f a b = c) := by
  apply eval_table input _ _ (a, b)
  rintro ⟨za, zb⟩
  simp [Expr.eval, hx, hy, Prod.mk.injEq]

theorem size_table_le {ι A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Expr ι) (b : B) (C : Nat) (h : ∀ a, (x a).size ≤ C) :
    (table f x b).size ≤ Fintype.card A * (C + 3) + 1 := by
  unfold table
  have hb : ∀ e ∈ Finset.univ.toList.map (fun a => Expr.and (x a)
      (.const (decide (f a = b)))), e.size ≤ C + 2 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simpa only [Expr.size, Nat.add_assoc] using Nat.add_le_add_right (h a) 2
  simpa [Nat.add_assoc] using Expr.size_disjoin_le _ (C + 2) hb

theorem size_table₂_le {ι A B D : Type*} [Fintype A] [Fintype B] [DecidableEq D]
    (f : A → B → D) (x : A → Expr ι) (y : B → Expr ι) (d : D) (C : Nat)
    (hx : ∀ a, (x a).size ≤ C) (hy : ∀ b, (y b).size ≤ C) :
    (table₂ f x y d).size ≤ (Fintype.card A * Fintype.card B) * (2 * C + 4) + 1 := by
  have h := size_table_le (fun p : A × B => f p.1 p.2)
    (fun p => Expr.and (x p.1) (y p.2)) d (2 * C + 1) (fun p => by
      have := hx p.1
      have := hy p.2
      simp only [Expr.size]
      omega)
  simpa only [table₂, Fintype.card_prod, Nat.add_assoc] using h

section Statements

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

theorem eval_readBits {A : Type} [DecidableEq A] {S : Nat}
    (input : ι → Bool) (bits : Fin S → Option A → Expr ι) (xs : List A)
    (hlen : xs.length ≤ S)
    (hbits : ∀ i a, (bits i a).eval input = decide (encode S xs i = a))
    (n : Nat) (a : Option A) :
    (readBits bits n a).eval input = decide (xs[n]? = a) := by
  by_cases hn : n < S
  · simp only [readBits, dite_eq_left hn]
    exact hbits ⟨n, hn⟩ a
  · have hx : xs[n]? = none := List.getElem?_eq_none (by omega)
    simp only [readBits, dite_eq_right hn, Expr.eval, hx]

omit [∀ stack, Fintype (Γ stack)] in
theorem realizes_pushBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Realizes input v (Function.update tapes k (f v :: tapes k)) := by
  refine ⟨h.1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi, eval_table input _ _ v h.1]
      simp [encode, hi]
    · rw [dite_eq_right hi, h.2]
      apply bool_ext
      simp [encode, List.getElem?_cons, hi]
      exact ⟨of_decide_eq_true, decide_eq_true⟩
  · simpa only [pushBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] in
theorem realizes_peekBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (peekBits bits k f).Realizes input (f v (tapes k).head?) tapes := by
  refine ⟨?_, h.2⟩
  intro w
  apply eval_table₂ input _ _ _ v (tapes k).head? h.1
  intro a
  simpa [List.head?_eq_getElem?] using
    eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k) 0 a

theorem realizes_popBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (popBits bits k f).Realizes input (f v (tapes k).head?)
      (Function.update tapes k (tapes k).tail) := by
  refine ⟨(realizes_peekBits bits input v tapes h k f hlen).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [popBits, Function.update_self]
    rw [eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k)]
    simp [encode, List.getElem?_tail]
  · simpa only [popBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] in
theorem realizes_loadBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (f : σ → σ) : (loadBits bits f).Realizes input (f v) tapes := by
  exact ⟨fun w => eval_table input f bits.state v h.1 w, h.2⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem realizes_muxResult {S : Nat} (input : ι → Bool) (condition : Expr ι)
    (yes no : ResultBits ι Γ Λ σ S) (decision : Bool) (hc : condition.eval input = decision)
    (yesCfg noCfg : TM2.Cfg Γ Λ σ)
    (hy : decision = true → yes.Realizes input yesCfg)
    (hn : decision = false → no.Realizes input noCfg) :
    (muxResult condition yes no).Realizes input (if decision then yesCfg else noCfg) := by
  cases decision with
  | false =>
    rcases hn rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l
  | true =>
    rcases hy rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l

theorem compileAux_correct {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (input : ι → Bool) (v : σ) (tapes : ∀ k, List (Γ k))
    (safe : StatementSafe S stmt v tapes) (h : bits.Realizes input v tapes) :
    (compileAux stmt bits).Realizes input (TM2.stepAux stmt v tapes) := by
  induction stmt generalizing bits v tapes with
  | push k f next ih =>
    exact ih _ _ _ safe.2.2 (realizes_pushBits bits input v tapes h k f)
  | peek k f next ih =>
    exact ih _ _ _ safe.2 (realizes_peekBits bits input v tapes h k f (safe.1 k))
  | pop k f next ih =>
    exact ih _ _ _ safe.2 (realizes_popBits bits input v tapes h k f (safe.1 k))
  | load f next ih =>
    exact ih _ _ _ safe.2 (realizes_loadBits bits input v tapes h f)
  | branch guard yes no ihy ihn =>
    have hc : (table guard bits.state true).eval input = guard v := by
      rw [eval_table input guard bits.state v h.1]
      cases guard v <;> rfl
    have hy : guard v = true → (compileAux yes bits).Realizes input (TM2.stepAux yes v tapes) := by
      intro hg
      apply ihy bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hn : guard v = false → (compileAux no bits).Realizes input (TM2.stepAux no v tapes) := by
      intro hg
      apply ihn bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hm := realizes_muxResult input _ _ _ (guard v) hc _ _ hy hn
    cases hg : guard v <;> simpa [compileAux, TM2.stepAux, hg] using hm
  | goto label =>
    exact ⟨h, fun l => eval_table input _ bits.state v h.1 l⟩
  | halt => exact ⟨h, fun _ => rfl⟩

end Statements

section Encoding

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem inputBits_realizes (S : Nat) (v : σ) (tapes : ∀ k, List (Γ k)) :
    (inputBits S).Realizes (inputEncoding S v tapes) v tapes := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem resultExpr_eval {ι : Type} {S : Nat} (bits : ResultBits ι Γ Λ σ S)
    (input : ι → Bool) (cfg : TM2.Cfg Γ Λ σ) (h : bits.Realizes input cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (resultExpr bits bit).eval input = configEncoding S cfg bit := by
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

theorem transitionExpr_eval (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (v : σ) (tapes : ∀ k, List (Γ k)) (safe : StatementSafe S stmt v tapes)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).eval (inputEncoding S v tapes) =
      configEncoding S (TM2.stepAux stmt v tapes) bit :=
  resultExpr_eval _ _ _ (compileAux_correct stmt _ _ v tapes safe
    (inputBits_realizes S v tapes)) bit

end Encoding

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

theorem size_readBits_le {A : Type} [DecidableEq A] {S : Nat}
    (bits : Fin S → Option A → Expr ι) (C : Nat) (hC : 1 ≤ C)
    (h : ∀ i a, (bits i a).size ≤ C) (n : Nat) (a : Option A) :
    (readBits bits n a).size ≤ C := by
  unfold readBits
  split
  · exact h _ _
  · exact hC

omit [DecidableEq σ] [∀ stack, Fintype (Γ stack)] in
theorem pushBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Bounded (max C (unaryCost σ C)) := by
  refine ⟨fun v => (h.1 v).trans (Nat.le_max_left _ _), ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    split
    · exact (size_table_le _ _ _ C h.1).trans (Nat.le_max_right _ _)
    · exact (h.2 _ _ _).trans (Nat.le_max_left _ _)
  · simpa only [pushBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (unaryCost σ C))

omit [DecidableEq K] in
theorem peekBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (peekBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨?_, fun j i a => (h.2 j i a).trans (Nat.le_max_left _ _)⟩
  intro v
  exact (size_table₂_le _ _ _ v C h.1
    (fun a => size_readBits_le _ C hC (h.2 k) 0 a)).trans (Nat.le_max_right _ _)

theorem popBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (popBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨(peekBits_bounded bits C hC h k f).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simpa only [popBits, Function.update_self] using
      (size_readBits_le _ C hC (h.2 k) (i.val + 1) a).trans
        (Nat.le_max_left C (headCost σ (Γ k) C))
  · simpa only [popBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (headCost σ (Γ k) C))

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem loadBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (f : σ → σ) :
    (loadBits bits f).Bounded (max C (unaryCost σ C)) := by
  exact ⟨fun v => (size_table_le f bits.state v C h.1).trans (Nat.le_max_right _ _),
    fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [∀ stack, Fintype (Γ stack)]
  [∀ stack, DecidableEq (Γ stack)] [DecidableEq Λ] in
theorem muxResult_bounded {S : Nat} (condition : Expr ι) (yes no : ResultBits ι Γ Λ σ S)
    (G Y N : Nat) (hc : condition.size ≤ G) (hy : yes.Bounded Y) (hn : no.Bounded N) :
    (muxResult condition yes no).Bounded (2 * G + Y + N + 4) := by
  have hm (x y : Expr ι) (hx : x.size ≤ Y) (hy : y.size ≤ N) :
      (Expr.mux condition x y).size ≤ 2 * G + Y + N + 4 := by
    simp only [Expr.mux, Expr.size]
    omega
  exact ⟨⟨fun v => hm _ _ (hy.1.1 v) (hn.1.1 v),
    fun k i a => hm _ _ (hy.1.2 k i a) (hn.1.2 k i a)⟩,
    fun l => hm _ _ (hy.2 l) (hn.2 l)⟩

theorem compileAux_bounded {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C) (h : bits.Bounded C) :
    (compileAux stmt bits).Bounded (statementCost stmt C) := by
  induction stmt generalizing bits C with
  | push k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (pushBits_bounded bits C h k f)
  | peek k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (peekBits_bounded bits C hC h k f)
  | pop k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (popBits_bounded bits C hC h k f)
  | load f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (loadBits_bounded bits C h f)
  | branch guard yes no ihy ihn =>
    exact muxResult_bounded _ _ _ _ _ _ (size_table_le guard bits.state true C h.1)
      (ihy bits C hC h) (ihn bits C hC h)
  | goto label =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun l => (size_table_le _ _ l C h.1).trans (Nat.le_max_right _ _)⟩
  | halt =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun _ => Nat.le_max_right _ _⟩

theorem transitionExpr_size_le (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).size ≤ statementCost stmt 1 := by
  have h := compileAux_bounded stmt (inputBits S) 1 (by decide)
    ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

namespace BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

open StatementCircuit

variable {K : Type} (Γ : K → Type) (Λ σ : Type)

variable {Γ Λ σ}

end BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- Incident cable bundles of one local tensor, including its terminal feeders. -/
abbrev Bundle {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {u : N.Edge // N.src u = v ∨ N.dst u = v} ⊕ {u : P // N.attach u = v}

def bundleWidth {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Bundle N v → ℕ := Sum.elim (fun u => N.width u.val) (fun u => bits u.val)

/-- Fixed one-copy widths in the public site's cable order. -/
noncomputable def widths {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) (r : Fin (Fintype.card (Bundle N v))) : ℕ :=
  bundleWidth N v ((Fintype.equivFin (Bundle N v)).symm r)

variable {n : ℕ} (w : Fin n → ℕ)

/-- Fixed one-copy offset of a bundle, before scaling by the histogram multiplicity. -/
def start (r : Fin n) : ℕ := ∑ t : Fin r.val, w (Fin.castLE r.isLt.le t)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.NormRigidity
section

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end

/-- The two crossing cuts use opposite partners at the terminal marked by `y`.
The central-wire costs are the two square roots in Theorem 3.1. -/
def CrossingPlacement (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y zp zm : E) (t u δ : ℝ), 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 →
    t * ‖x‖ + u * ‖y‖ ≤ max
      (t * ‖x - zp‖ + u * ‖y - zp‖ + Real.sqrt (t^2 + u^2 + δ) * ‖zp‖)
      (t * ‖x - zm‖ + u * ‖-y - zm‖ + Real.sqrt (t^2 + u^2 - δ) * ‖zm‖)

section

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

end

/-- The spectral inequality for the two placements of a finite, integer crossing.
The shared scale belongs to the realization of the eight points. -/
def FiniteCrossingCost (x y zp zm : E) (σ : ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M →
    Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(2*σ*‖x‖) * (Y : ℝ)^(2*σ*‖y‖) ≤
      (X : ℝ)^(2*σ*‖x-zp‖) * (Y : ℝ)^(2*σ*‖y-zp‖) * (P : ℝ)^(2*σ*‖zp‖) +
      (X : ℝ)^(2*σ*‖x-zm‖) * (Y : ℝ)^(2*σ*‖-y-zm‖) * (M : ℝ)^(2*σ*‖zm‖)

/-- The two possible placements use eight roles. Roles 0 and 1 are the endpoints
of the first wire, 2 and 3 those of the second wire, and the last four are the
two pairs of auxiliary centers. The distances may vanish between distinct roles. -/
def EightPointCrossingCost (d : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M → Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(d 0 1) * (Y : ℝ)^(d 2 3) ≤
      (X : ℝ)^(d 0 4 + d 1 5) * (Y : ℝ)^(d 2 4 + d 3 5) * (P : ℝ)^(d 4 5) +
      (X : ℝ)^(d 0 6 + d 1 7) * (Y : ℝ)^(d 3 6 + d 2 7) * (M : ℝ)^(d 6 7)

end NormRigidity

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralTangent
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The rescaling factors at the successive terms of a marked sequence. -/
def tangentScale (n : ℕ) : ℝ := n + 1

theorem tangentScale_pos (n : ℕ) : 0 < tangentScale n := by unfold tangentScale; positivity

/-- The filter used for simultaneous convergence of all marked distances. -/
noncomputable def tangentFilter : Ultrafilter ℕ := Ultrafilter.of atTop

/-- Sequences at uniformly bounded rescaled distance from the basepoint. -/
structure Tangent (o : X) where
  /-- Sequence of marked points whose rescaled distances to the basepoint have a common upper
  bound. -/
  point : ℕ → X
  bounded : ∃ C : ℝ, ∀ n, tangentScale n * dist o (point n) ≤ C

variable {o : X}

theorem bounded_pair (a b : Tangent o) :
    ∃ C : ℝ, ∀ n, tangentScale n * dist (a.point n) (b.point n) ≤ C := by
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨B, hB⟩ := b.bounded
  refine ⟨A+B, fun n ↦ ?_⟩
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (a.point n) o (b.point n))
    (tangentScale_pos n).le
  rw [dist_comm (a.point n) o, mul_add] at ht
  exact ht.trans (add_le_add (hA n) (hB n))

noncomputable def tangentDist (a b : Tangent o) : ℝ :=
  limUnder tangentFilter (fun n ↦ tangentScale n * dist (a.point n) (b.point n))

theorem tangentDist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter
      (𝓝 (tangentDist a b)) := by
  obtain ⟨C, hC⟩ := bounded_pair a b
  let d (n : ℕ) := tangentScale n * dist (a.point n) (b.point n)
  have hI : Icc (0 : ℝ) C ∈ tangentFilter.map d := by
    change ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ), d n ∈ Icc 0 C
    exact Eventually.of_forall fun n ↦ ⟨mul_nonneg (tangentScale_pos n).le dist_nonneg, hC n⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (tangentFilter.map d) hI
  exact tendsto_nhds_limUnder ⟨v, hv⟩

noncomputable instance (o : X) : PseudoMetricSpace (Tangent o) where
  dist := tangentDist
  dist_self a := (tendsto_nhds_unique (tangentDist_tendsto a a) (by simp))
  dist_comm a b := by simp only [tangentDist, dist_comm (a.point _) (b.point _)]
  dist_triangle a b c := le_of_tendsto_of_tendsto (tangentDist_tendsto a c)
    ((tangentDist_tendsto a b).add (tangentDist_tendsto b c)) <| Eventually.of_forall fun n ↦ by
      simpa only [Pi.add_apply, ← mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (a.point n) (b.point n) (c.point n))
          (tangentScale_pos n).le

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SpectralTangentRay
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

/-- A constant-speed geodesic on the unit interval, represented by a total
function on the real line for the coordinate sector constructions. -/
structure RadialSegment (o x : X) where
  /-- Parametrized path that runs at constant speed from the basepoint at zero to its endpoint
  at one. -/
  path : ℝ → X
  start : path 0 = o
  finish : path 1 = x
  speed : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    dist (path r) (path s) = dist o x * |r-s|

variable {o x y : X}

theorem RadialSegment.origin_dist (a : RadialSegment o x) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dist o (a.path r) = r * dist o x := by
  simpa only [zero_sub, abs_neg, abs_of_nonneg hr.1, a.start, mul_comm] using a.speed 0 (by simp) r hr

/-- The speed of separation in the tangent cone. -/
noncomputable def radialSlope (a : RadialSegment o x) (b : RadialSegment o y) : ℝ :=
  sInf ((fun t ↦ dist (a.path t) (b.path t)/t) '' Ioc 0 1)

noncomputable def rayValue (a : RadialSegment o x) (r : ℝ) (n : ℕ) : X :=
  if r / tangentScale n ∈ Icc 0 1 then a.path (r / tangentScale n) else o

/-- Rescaling a segment produces a ray defined at every nonnegative time. -/
noncomputable def tangentRay (a : RadialSegment o x) (r : ℝ) : Tangent o := by
  refine ⟨rayValue a r, max 0 r * dist o x, fun n ↦ ?_⟩
  unfold rayValue
  split_ifs with ht
  · rw [a.origin_dist _ ht, ← mul_assoc, mul_div_cancel₀ r (tangentScale_pos n).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · simp only [dist_self, mul_zero]
    exact mul_nonneg (le_max_left _ _) dist_nonneg

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TensorExtensionMatching
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open Filter Topology
namespace WireTensor.SpectralPoint

open RestrictionClass
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

/-- The contraction estimates for a finite family of added tensors imply
that one spectral point matches their prescribed values and extends the
original point on all old tensors. -/
theorem exists_extension_matching_of_rank {E : Type*} [Fintype E] [Nonempty E]
    (rank : RestrictionClass k (Option J) →+* ℕ) (hrank : Monotone rank)
    (extra : E → RestrictionClass k (Option J)) (cost : E → ℝ)
    (hExtra : ∀ i, extra i ≠ 0) (hcost : ∀ i, 0 < cost i)
    (upper : ∀ (x : RestrictionClass k J) (n : E → ℕ),
      F.contractionClassValue (embedOldClass x * ∏ i, extra i ^ n i) ≤
        ofSpectralPoint F x * ∏ i, cost i ^ n i)
    (balanced : ∀ (x : RestrictionClass k J) (e : ℕ), 0 < e →
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((embedOldClass x * ∏ i, extra i ^ e) ^ m)
        ^ (m : ℝ)⁻¹) atTop (𝓝 (ofSpectralPoint F x * ∏ i, cost i ^ e))) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      ∀ i, ofSpectralPoint H (extra i) = cost i := by
  classical
  let : CharZero (RestrictionClass k (Option J)) := rank.charZero
  let Old := {x : RestrictionClass k J // x ≠ 0}
  let old : Old → RestrictionClass k J := Subtype.val
  let emb := (embedOldClass (k := k) (J := J)).toMonoidHom
  let eval := (ofSpectralPoint F).toMonoidHom
  let G : Old ⊕ E → RestrictionClass k (Option J) := Sum.elim (emb ∘ old) extra
  let target : Old ⊕ E → ℝ := Sum.elim (eval ∘ old) cost
  let required : Finset (Old ⊕ E) := Finset.univ.image Sum.inr
  have hG : ∀ i, G i ≠ 0 := by
    rintro (i | i)
    · change embedOldClass i.val ≠ 0
      exact fun h ↦ i.property (embedOldClass_injective (h.trans (map_zero _).symm))
    · exact hExtra i
  have ht : ∀ i, 0 < target i := by
    rintro (i | i)
    · have h := ofSpectralPoint_monotone F (orderBounds.one_le i.property)
      rw [map_one] at h
      exact zero_lt_one.trans_le h
    · exact hcost i
  have hmonomial (d : (Old ⊕ E) →₀ ℕ) :
      F.contractionClassValue (d.prod fun i n ↦ G i ^ n) ≤ d.prod fun i n ↦ target i ^ n := by
    dsimp only [G, target]
    rw [Spectral.fold_generatorMonomial emb old extra, Spectral.fold_generatorMonomial eval old cost]
    exact upper (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) (fun i ↦ d (.inr i))
  have hbalanced (s : Finset (Old ⊕ E)) (hs : required ⊆ s) (e : ℕ) (he : 0 < e) :
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e)) := by
    have hall (i : E) : Sum.inr i ∈ s := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hGfold := (Finset.prod_coe_sort s (fun i ↦ G i ^ e)).trans
      (Spectral.fold_generatorBalanced emb old extra s e hall)
    have htargetfold := (Finset.prod_coe_sort s (fun i ↦ target i ^ e)).trans
      (Spectral.fold_generatorBalanced eval old cost s e hall)
    rw [hGfold, htargetfold]
    exact balanced _ e he
  obtain ⟨H, hH, hmatch⟩ := Spectral.exists_matching_spectral_point orderBounds rank hrank G hG
    target ht required (Finset.univ_nonempty.image _) F.contractionClassValue
    F.contractionClassValue_monotone F.contractionClassValue_nonneg (fun x y ↦ (map_add _ x y).le)
    F.contractionClassValue_copies hmonomial hbalanced
  refine ⟨toSpectralPoint H hH, ?_, fun i ↦ ?_⟩
  · intro T
    apply NNReal.coe_injective
    change H (embedOldClass (ofTensor T)) = ofSpectralPoint F (ofTensor T)
    by_cases hz : ofTensor T = 0
    · rw [hz, map_zero, map_zero, map_zero]
    · exact hmatch (.inl ⟨ofTensor T, hz⟩)
  · obtain ⟨T, hT⟩ := ofTensor_surjective (extra i)
    rw [← hT, ofSpectralPoint_ofTensor, coe_toSpectralPoint_value, hT]
    exact hmatch (.inr i)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TwoMarkedTransport
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

/-- An array with a marked row at `a` and a marked column at `b`. -/
noncomputable def twoMarked (a b : J) : Tensor k J where
  Basis j := B j × (j = a → I) × (j = b → K)
  finiteBasis _ := inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2.1 rfl) ((x b).2.2 rfl)

/-- View the second marked leg as part of the background. -/
def holdSecond (b : J) (x : (j : J) → B j × (j = b → K)) (i : I) : k :=
  T (fun j ↦ (x j).1) i ((x b).2 rfl)

/-- View the first marked leg as part of the background. -/
def holdFirst (a : J) (x : (j : J) → B j × (j = a → I)) (j : K) : k :=
  T (fun t ↦ (x t).1) ((x a).2 rfl) j

variable [Fintype J] [Field k]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TwoMarkedSplit
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v

/-- A coefficient table with two movable indices and a finite background
basis at each party. The background may grow at successive splits. -/
structure TwoMarkedNode (k : Type u) (J : Type v) (I K : Type) where
  /-- Finite background basis at each party, separate from the two movable indices of the node. -/
  Basis : J → Type
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- Tensor coefficients indexed by a background basis assignment and the two independently
  marked indices. -/
  coeff : ((j : J) → Basis j) → I → K → k

attribute [instance] TwoMarkedNode.finiteBasis

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

/-- Place the two indices without moving any background index. -/
noncomputable def place (W : TwoMarkedNode k J I K) (a b : J) : Tensor k J :=
  twoMarked W.Basis I K W.coeff a b

/-- The root table is the identity on a pair of marked indices. -/
noncomputable def wire [Zero k] [One k] (q : ℕ) : TwoMarkedNode k J (Fin q) (Fin q) where
  Basis _ := Unit
  finiteBasis _ := inferInstance
  coeff _ i j := @ite k (i = j) (Classical.propDecidable _) 1 0

/-- Contract the old first index against the last argument of the operator.
Its column lives at `a₀`, its row at `a₁`, and the new first index can be
placed anywhere. -/
noncomputable def child [CommSemiring k] (W : TwoMarkedNode k J I K) (a₀ a₁ : J)
    {H : Type} [Fintype H] (operator : H → H → I → I → k) : TwoMarkedNode k J I K where
  Basis j := W.Basis j × (j = a₀ → H) × (j = a₁ → H)
  finiteBasis _ := inferInstance
  coeff x i l := ∑ j, W.coeff (fun p => (x p).1) j l *
    operator ((x a₁).2.2 rfl) ((x a₀).2.1 rfl) i j

/-- `true` chooses contraction after creation. The intermediate level is
one higher on that branch and one lower on the `false` branch. -/
noncomputable def exteriorOperator [CommRing k] {q : ℕ} (b : ℕ) (branch : Bool)
    (β α : Level q b) (i j : Fin q) : k :=
  if branch then
    ∑ γ : Level q (b+1), entry k (Fock.contract k j) β γ * entry k (Fock.create k i) γ α
  else
    ∑ γ : Level q (b-1), entry k (Fock.create k i) β γ * entry k (Fock.contract k j) γ α

/-- One exterior split in the binary tree of Appendix A.3. -/
noncomputable def exteriorChild [CommRing k] {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ : J) (b : ℕ) (branch : Bool) : TwoMarkedNode k J (Fin q) K :=
  W.child a₀ a₁ (exteriorOperator b branch)

variable [Fintype J] [Field k]

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The public channel alphabet is fixed by the number of surface factors and the finite
symmetric list of quaternion routing generators, independently of the cover level. -/
abbrev Direction (q : ℕ) := Fin q × {a : Orderˣ // a ∈ routingGenerators}

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MotifBase
section

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The ordinary tensor of binary equality wires with a given integer width profile. -/
noncomputable abbrev binaryWires {k : Type u} [CommSemiring k] {E : Type} [Fintype E]
    (a b : E → J) (width : E → ℕ) :
    Tensor.{u,v,0} k J := wireNetwork a b (fun e ↦ Fin (2 ^ width e))

/-- The supply widths of a selector are the totals of the selected grid profiles. -/
def payload {h : ℕ} (w : W → S → ℕ) (σ : Fin h → W) (e : S) : ℕ := ∑ i, w (σ i) e

/-- The base identity (6.2) before grouping repeated copies by payload. -/
def BaseIdentity (k : Type u) [CommSemiring k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) (K h : ℕ) : Prop :=
  let X := binaryWires (k := k) a b (fun e ↦ h * z e)
  let T (σ : Fin K × (Fin h → W)) := binaryWires (k := k) c d (payload w σ.2)
  ∃ L : ∀ σ j, X.Basis j → (T σ).Basis j → k, X.coeff = ∑ σ, applyLocal (L σ) (T σ).coeff

/-- The supply profile in the strict width comparison can vary with the spectral point. -/
def StrictAtSpectrum (k : Type u) [Field k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) : Prop :=
  ∀ F : SpectralPoint k J, ∃ i : W,
    (∑ e, (z e : ℝ) * F.wireDistance (a e) (b e)) <
      ∑ e, (w i e : ℝ) * F.wireDistance (c e) (d e)

open MotifGrid

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

end MotifBase

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- Public guess pins of a node: disjoint child transcripts and the local count words. -/
def Slot (k : ℕ) (G : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n+1 => (Fin k × Slot k G n) ⊕ G n

instance (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d : ℕ) : Fintype (Slot k G d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Fin k × Slot k G n) ⊕ G n))

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

/-- An injective, fixed-slot encoding of the actual local choice at each child tuple. -/
structure Codec (S : System k b A) (G : ℕ → Type) where
  /-- The bits written for the local term selected from the child-dependent sum. -/
  word : ∀ j (h : j<b) (c : Fin k → A j), (S.choose j h c).Index → G j → Bool
  /-- Local words uniquely identify each summand in that dependent profile enumeration. -/
  injective : ∀ j h c, Function.Injective (word j h c)

variable {S : System k b A} (C : Codec S G)

/-- The true physical output state for one indexed history of a fixed input leaf tuple. -/
def state (n : ℕ) (h : n ≤ b) (a : Leaves k (A 0) n) (q : (S.histories n h a).Index) : A n :=
  (S.layer n).state ((S.histories n h a).term q)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressReplacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- The matched prefix of an actual old cable, regarded as a selected interval in this direction. -/
noncomputable def prefixEdge (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)}) :
    {z : ↥((partition N bin perm m).part a) // direction z.val.2 = d} :=
  selectedEquiv N bin perm m a d e

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Public finite name used in the allocator's cable sort. -/
noncomputable def cableName (e : N.Edge) : ℕ := (Fintype.equivFin N.Edge e).val

/-- Prefix sum of all earlier cable widths in the same bin. -/
noncomputable def cableOffset (a : A) (e : N.Edge) : ℕ :=
  ∑ c : {c : N.Edge // bin c = some a},
    if cableName N c.val < cableName N e then N.width c.val else 0

theorem count_below {n : ℕ} (k : Fin n) : (∑ i : Fin n, if i < k then 1 else 0) = k.val := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

theorem rank_lt_iff (a : A) (u v : BinBits N bin a) :
    rank N bin a u < rank N bin a v ↔ cableName N u.1.val < cableName N v.1.val ∨
      ∃ h : u.1 = v.1, h ▸ u.2 < v.2 := by
  let : LinearOrder N.Edge := LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective
  let iso := (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm
  exact iso.lt_iff_lt.trans Sigma.Lex.lt_def

/-- The sorted global ordinal equals the segmented prefix sum plus the original local ordinal. -/
theorem rank_eq_offset (a : A) (e : {e : N.Edge // bin e = some a}) (k : Fin (N.width e.val)) :
    (rank N bin a ⟨e,k⟩).val = cableOffset N bin a e.val + k.val := by
  let r := rank N bin a
  let x : BinBits N bin a := ⟨e,k⟩
  rw [← count_below (r x), ← r.sum_comp (fun i => if i < r x then 1 else 0), Fintype.sum_sigma]
  have hf (c : {c : N.Edge // bin c = some a}) :
      (∑ t : Fin (N.width c.val), if r ⟨c,t⟩ < r x then 1 else 0) =
        (if cableName N c.val < cableName N e.val then N.width c.val else 0) +
          (if c = e then k.val else 0) := by
    by_cases he : c = e
    · subst c
      simp only [lt_irrefl, ite_false, ite_true, zero_add]
      have h (t : Fin (N.width e.val)) : r ⟨e,t⟩ < r x ↔ t < k := by
        rw [rank_lt_iff]
        simp [x]
      simp_rw [h]
      exact count_below k
    · have h (t : Fin (N.width c.val)) :
          r ⟨c,t⟩ < r x ↔ cableName N c.val < cableName N e.val := by
        rw [rank_lt_iff]
        simp [x, he]
      simp_rw [h]
      by_cases hl : cableName N c.val < cableName N e.val <;> simp [hl, he]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp [cableOffset]

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- The number of one-copy lanes at this site. -/
noncomputable abbrev arity := ∑ r, widths (e.net a) v r

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MarkedEndpointOperation
section

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

def markedPairEquiv (B : J → Type) (I K : Type) (p y : J) :
    ((∀ j, B j) × I × K) ≃ ((j : J) → B j × (j = p → I) × (j = y → K)) where
  toFun v j := (v.1 j, fun _ ↦ v.2.1, fun _ ↦ v.2.2)
  invFun z := (fun j ↦ (z j).1, (z p).2.1 rfl, (z y).2.2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    all_goals funext h; subst j; rfl

def wirePairEquiv (H : Type) (s p : J) :
    (H × H) ≃ ((j : J) → (j = s → H) × (j = p → H)) where
  toFun v _ := (fun _ ↦ v.1, fun _ ↦ v.2)
  invFun z := ((z s).1 rfl, (z p).2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

namespace TwoMarkedNode

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  (W : TwoMarkedNode k J I K) (op : H → H → I → I → k)

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.WireCoupling
section

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- The four pairwise distances between the endpoint choices. -/
noncomputable def wireEndpointTable (A B : Bool → J) : EndpointTable :=
  fun i j => F.wireDistance (A i) (B j)

/-- The two-mark tensor at a path in the exterior split tree. Each level is
chosen from the endpoint table *before* the new branch is taken. -/
noncomputable def couplingNode (q : ℕ) (t : ℝ) (A : Bool → J) (M : EndpointTable)
    (p : List Bool) : TwoMarkedNode k J (Fin q) (Fin q) :=
  p.reverseRecOn (TwoMarkedNode.wire q) fun pre branch W =>
    W.exteriorChild (A false) (A true) (couplingLevel q t (leafTable M pre)) branch

/-- Product of the values of the exterior-level wires along the ancestry. -/
noncomputable def ancestry (q : ℕ) (t : ℝ) (M : EndpointTable) (p : List Bool) : ℝ :=
  p.reverseRecOn 1 fun pre _ D => D * (q.choose (couplingLevel q t (leafTable M pre)) : ℝ) ^ t

/-- Pair the first endpoints and the second endpoints with equal interval parameter. -/
def diagonalCoupling {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : EndpointCoupling u u where
  mass i j := if i = j then (if i then u else 1-u) else 0
  nonneg i j := by cases i <;> cases j <;> simp [hu.1, hu.2]
  row₀ := by simp
  row₁ := by simp
  col₀ := by simp
  col₁ := by simp

end WireTensor.SpectralPoint

namespace WireGeometry

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.MachineCircuit
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

open Turing StatementCircuit BoundedExecution
open scoped BigOperators

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
variable [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_live (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (label : Λ) (live : cfg.l = some label) :
    absorbingNext (TM2.step program) cfg = TM2.stepAux (program label) cfg.var cfg.stk := by
  cases cfg with
  | mk l v tapes =>
    change l = some label at live
    subst l
    rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_halted (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (halted : cfg.l = none) : absorbingNext (TM2.step program) cfg = cfg := by
  apply absorbingNext_of_none
  cases cfg with
  | mk l v tapes =>
    change l = none at halted
    subst l
    rfl

omit [Fintype Λ] in
theorem liveCase_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) (label : Λ) :
    (liveCase S program bit label).eval (configEncoding S cfg) =
      (decide (cfg.l = some label) &&
        configEncoding S (absorbingNext (TM2.step program) cfg) bit) := by
  by_cases live : cfg.l = some label
  · simp only [liveCase, Expr.eval, Expr.eval_rename, configEncoding, live,
      decide_true, Bool.true_and]
    rw [transitionExpr_eval S (program label) cfg.var cfg.stk (safe label live),
      absorbing_live program cfg label live]
    rfl
  · simp [liveCase, Expr.eval, configEncoding, live]

theorem stickyExpr_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).eval (configEncoding S cfg) =
      configEncoding S (absorbingNext (TM2.step program) cfg) bit := by
  have hactive :
      (Expr.disjoin (Finset.univ.toList.map (liveCase S program bit))).eval
        (configEncoding S cfg) = true ↔
      ∃ label, cfg.l = some label ∧
        configEncoding S (absorbingNext (TM2.step program) cfg) bit = true := by
    rw [Expr.eval_disjoin_true]
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, ⟨label, _, rfl⟩, he⟩
      rw [liveCase_eval S program cfg safe] at he
      exact ⟨label, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using he⟩
    · rintro ⟨label, hl, hb⟩
      refine ⟨liveCase S program bit label, ?_, ?_⟩
      · exact ⟨label, by simp, rfl⟩
      · rw [liveCase_eval S program cfg safe]
        simp [hl, hb]
  apply bool_ext
  simp only [stickyExpr, Expr.eval, Bool.or_eq_true, Bool.and_eq_true, hactive]
  cases hl : cfg.l with
  | none =>
    rw [absorbing_halted program cfg hl]
    simp [configEncoding, hl]
  | some label => simp [configEncoding, hl]

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ]
  [∀ stack, DecidableEq (Γ stack)] in
theorem statementCost_le_programCost (program : Λ → TM2.Stmt Γ Λ σ) (label : Λ) :
    statementCost (program label) 1 ≤ programCost program := by
  unfold programCost
  exact Finset.single_le_sum (f := fun i : Λ => statementCost (program i) 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)

theorem stickyExpr_size_le (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).size ≤ expressionCost program := by
  have hc : ∀ e ∈ Finset.univ.toList.map (liveCase S program bit),
      e.size ≤ programCost program + 2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨label, _, rfl⟩
    have h := (transitionExpr_size_le S (program label) bit).trans
      (statementCost_le_programCost program label)
    simp only [liveCase, Expr.size, Expr.size_rename]
    omega
  have hd := Expr.size_disjoin_le
    (Finset.univ.toList.map (liveCase S program bit)) (programCost program + 2) hc
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hd
  simp only [Nat.add_assoc] at hd
  rw [show (2 : Nat) + 1 = 3 by decide] at hd
  simp only [stickyExpr, Expr.size, expressionCost]
  omega

end BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

def appendRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X ⊕ Y ↪ Fin (n+m) := (x.sumMap y).trans finSumFinEquiv.toEmbedding

def rectRows {X Y : Type} {n m : ℕ} (x : X ↪ Fin n) (y : Y ↪ Fin m) :
    X × Y ↪ Fin (n*m) := (x.prodMap y).trans finProdFinEquiv.toEmbedding

/-- Static band number: tail zero, then a residual and a matched prefix per axis. -/
def bandRow (D : ℕ) : Band D ↪ Fin (2*D+1) where
  toFun
    | none => ⟨0,by omega⟩
    | some (d,false) => ⟨2*d.val+1,by omega⟩
    | some (d,true) => ⟨2*d.val+2,by omega⟩
  inj' := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · cases c <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> have he := congrArg Fin.val h <;> dsimp at he <;> omega
    · cases b <;> cases c <;> have he := congrArg Fin.val h <;> dsimp at he
      all_goals first | omega | (congr 3; apply Fin.ext; omega)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed site template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateSite := Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- Fixed cable template shared by all multiplicities and all histogram tuples. -/
abbrev TemplateEdge := (Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Site tags in a sewn output, independent of any chosen histogram. -/
abbrev SiteShape (A : Type) := p.layout.Site ⊕ Σ _ : A, TemplateSite e

/-- Cable tags in a sewn output, including both old cut slots and the retained old bands. -/
noncomputable abbrev EdgeShape :=
  let L := layout p.layout bin perm m
  let t := partition p.layout bin perm m
  L.CutPorts t.selected ⊕ {c : L.Edge // c ∉ t.selected} ⊕ Σ _ : A, TemplateEdge e

variable {nSites nEdges nSeeds : ℕ}

/-- Site-row capacity: one row per old site plus the fixed bank template for each seed. -/
abbrev siteCapacity (old seeds : ℕ) := old + seeds * Fintype.card (TemplateSite e)

/-- Cable-row capacity: three band rectangles plus a fixed cable template for each seed. -/
abbrev edgeCapacity (old seeds : ℕ) :=
  let r := old * (2*D+1)
  (r+r) + (r+seeds * Fintype.card (TemplateEdge e))

/-- Injective static site-row names. Only the fixed paid-identity template is enumerated. -/
noncomputable def siteRows (old : p.layout.Site ↪ Fin nSites) (seed : A ↪ Fin nSeeds) :
    SiteShape e p A ↪ Fin (siteCapacity e nSites nSeeds) :=
  appendRows old ((Equiv.sigmaEquivProd A (TemplateSite e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateSite e)).toEmbedding))

/-- Injective static cable-row names. Choosing new multiplicities never renumbers old or new records. -/
noncomputable def edgeRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    EdgeShape e p bin perm ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  let t := partition p.layout bin perm m
  let r := rectRows old (bandRow D)
  let selected := (Function.Embedding.subtype (fun c => c ∈ t.selected)).trans r
  let retained := (Function.Embedding.subtype (fun c => c ∉ t.selected)).trans r
  let bank := (Equiv.sigmaEquivProd A (TemplateEdge e)).toEmbedding.trans
    (rectRows seed (Fintype.equivFin (TemplateEdge e)).toEmbedding)
  appendRows (appendRows selected selected) (appendRows retained bank)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Static public edge rows supplied directly to the padded stable-name adapter. -/
noncomputable abbrev outputRows (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (output e p bin perm positive first q).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  edgeRows e p bin perm old seed

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

/-- Six public integer fields locating a cable interval inside one direction pool. -/
structure CutDescriptor where
  /-- The old cable name. -/
  cableId : ℕ
  /-- The bin number in the public ordering. -/
  binId : ℕ
  /-- Sum of earlier cable widths in this bin. -/
  start : ℕ
  /-- Original cable width. -/
  width : ℕ
  /-- Left cut position in the bin. -/
  lo : ℕ
  /-- Right cut position in the bin. -/
  hi : ℕ

namespace CutDescriptor

/-- First retained position in the original cable. -/
def localStart (d : CutDescriptor) := cutOffset d.start d.width d.lo

/-- Number of retained bits. -/
def span (d : CutDescriptor) := overlapWidth d.start d.width d.lo d.hi

/-- First retained position in the pool interval. -/
def ordinal (d : CutDescriptor) := d.start + d.localStart - d.lo

/-- Read one bit of the original word by adding its relative offset. -/
def oldBit (d : CutDescriptor) (i : ℕ) := d.localStart + i

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- Endpoints of a prefix, a pool residue, or the final tail in the sorted bin. -/
def bandCuts (count pool : ℕ) (take : Fin D → ℕ) : Band D → ℕ × ℕ
  | none => (D * pool, count)
  | some (d,true) => (d.val * pool, d.val * pool + take d)
  | some (d,false) => (d.val * pool + take d, (d.val + 1) * pool)

/-- The public arithmetic record for one labelled cable of the actual split network. -/
noncomputable def descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    CutDescriptor :=
  let n := count N bin c
  let cuts := bandCuts n (n / D) (take N bin perm m c) b
  ⟨cableName N e.val, binName c, cableOffset N bin c e.val, N.width e.val, cuts.1, cuts.2⟩

theorem global_mem {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = b ↔
      (descriptor N bin perm m binName e b).lo ≤ cableOffset N bin c e.val + k.val ∧
        cableOffset N bin c e.val + k.val < (descriptor N bin perm m binName e b).hi := by
  rw [label_at]
  have hr := rank_eq_offset N bin c e k
  cases b with
  | none =>
    rw [poolLabel_tail (take_le N bin perm m c), hr]
    exact (and_iff_left (hr ▸ (rank N bin c ⟨e,k⟩).isLt)).symm
  | some z =>
    rcases z with ⟨d,b⟩
    cases b
    · rw [poolLabel_residual (take_le N bin perm m c), hr]
      rfl
    · rw [poolLabel_prefix (take_le N bin perm m c), hr]
      rfl

/-- Membership in the allocated physical band is exactly the interval test on word offsets. -/
theorem label_iff_descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) : label N bin perm m e.val k = b ↔
      let d := descriptor N bin perm m binName e b
      d.localStart ≤ k.val ∧ k.val < cutOffset d.start d.width d.hi := by
  exact (global_mem N bin perm m binName e b k).trans (in_overlap_iff _ _ _ _ k.val k.isLt).symm

noncomputable def offsetOrder {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    Fin (descriptor N bin perm m binName e b).span ≃o N.BandBits (label N bin perm m) e.val b := by
  let d := descriptor N bin perm m binName e b
  let last := cutOffset d.start d.width d.hi
  have hend : last ≤ N.width e.val := min_le_left _ _
  have hspan : d.span = last - d.localStart := rfl
  refine {
    toFun := fun i => ⟨⟨d.oldBit i.val, ?_⟩, ?_⟩
    invFun := fun k => ⟨k.val.val - d.localStart, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · change d.localStart + i.val < _
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · apply (label_iff_descriptor N bin perm m binName e b _).mpr
    change d.localStart ≤ d.localStart + i.val ∧ d.localStart + i.val < last
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · have hk := (label_iff_descriptor N bin perm m binName e b k.val).mp k.property
    change d.localStart ≤ k.val.val ∧ k.val.val < last at hk
    change k.val.val - d.localStart < d.span
    omega
  · intro i; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  · intro k
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((label_iff_descriptor N bin perm m binName e b k.val).mp k.property).1
  · intro i j
    change d.localStart + i.val ≤ d.localStart + j.val ↔ i.val ≤ j.val
    omega

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Frozen cable record: the tail spans the old width and all direction pieces have width zero. -/
noncomputable def frozenDescriptor (unusedBin : ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  ⟨cableName N e, unusedBin, 0, N.width e, 0, if b.isNone then N.width e else 0⟩

theorem frozen_label (e : N.Edge) (he : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i c hc
    cases he.symm.trans hc

noncomputable def frozenOrder (e : N.Edge) (he : bin e = none) :
    Fin (N.width e) ≃o N.BandBits (label N bin perm m) e none where
  toFun k := ⟨k, frozen_label N bin perm m e he k⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool)

/-- The actual cut slot to which one public endpoint record refers. -/
noncomputable def cutSlot (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)})
    (source : Bool) : (layout N bin perm m).CutPorts ((partition N bin perm m).part a) :=
  if source then .inl (prefixEdge N bin perm m a d e).val else .inr (prefixEdge N bin perm m a d e).val

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

/-- A directed cube edge. The corresponding equality wire can be used in either orientation. -/
abbrev Edge (a : ℕ) := Vertex a × Fin a

/-- The head of a directed edge at its toggled coordinate. -/
def head {a : ℕ} (e : Edge a) := e.1 + step e.2

/-- The width profile that assigns all its bits to one edge. -/
def onEdge {a : ℕ} (s : ℕ) (e j : Edge a) : ℕ := if j = e then s else 0

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an interval in the old-band rectangle. -/
def bandAddress (c : p.layout.Edge × Band D) : ℕ := (bandRow D c.2).val + (2*D+1)*(oldEdge c.1).val

/-- Fixed initial site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateSrc : TemplateEdge e → TemplateSite e
  | .inl _ => .inl ()
  | .inr (.inl (_,u)) => .inr (.inl u)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).src z⟩)

/-- Fixed destination site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateDst : TemplateEdge e → TemplateSite e
  | .inl u => .inr (.inl u)
  | .inr (.inl (a,u)) => .inr (.inr ⟨a,(e.net a).attach u⟩)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).dst z⟩)

/-- The exact width formula for the three cable kinds in a bank template. -/
def templateWidth (j : ℕ) (histogram : Fin e.count → ℕ) : TemplateEdge e → ℕ
  | .inl _ => j * Nat.clog 2 e.count
  | .inr (.inl (a,_)) => histogram a * m
  | .inr (.inr ⟨a,z⟩) => histogram a * (e.net a).width z

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The global hook name of one concrete selected cable endpoint. -/
noncomputable def seedHook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) : EdgeShape e p bin perm :=
  .inl ((partition p.layout bin perm m).includePort a (cutSlot p.layout bin perm m a d c source))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowHoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

def withinBand (row : Fin nEdges) (b : Band D) : Fin (nEdges*(2*D+1)) :=
  finProdFinEquiv (row, bandRow D b)

/-- Candidate public row for an old band. Kinds zero and one name its two
hooks, and kind two names its retained cable. -/
def bandCandidate (nSeeds : ℕ) (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    Fin (edgeCapacity e nEdges nSeeds) :=
  ⟨kind.val*(nEdges*(2*D+1)) + (withinBand row b).val, by
    have h := (withinBand row b).isLt
    have hk : kind.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) hk
    dsimp only [edgeCapacity]
    omega⟩

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePackets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The two distinct symbols in one coordinate of a binary subcube, in increasing order. -/
abbrev Symbols (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A label in a product of equal alphabets. -/
abbrev Label (a d : ℕ) := Fin a → Fin d

/-- The ordered label pairs that belong to a binary cube packet. -/
abbrev FullPair (a d : ℕ) := {p : Label a d × Label a d // ∀ i, p.1 i ≠ p.2 i}

def ordered {d : ℕ} (u v : Fin d) (h : u ≠ v) : Symbols d :=
  if hlt : u < v then ⟨(u,v), hlt⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- Full pairs correspond to one unique binary subcube and one corner of it. -/
def fullPairEquiv (a d : ℕ) : FullPair a d ≃ (Fin a → Symbols d) × (Fin a → Bool) where
  toFun p := (fun i ↦ ordered (p.val.1 i) (p.val.2 i) (p.property i),
    fun i ↦ decide (p.val.2 i < p.val.1 i))
  invFun q :=
    ⟨(fun i ↦ if q.2 i then (q.1 i).val.2 else (q.1 i).val.1,
      fun i ↦ if q.2 i then (q.1 i).val.1 else (q.1 i).val.2),
      fun i ↦ by
        cases hi : q.2 i
        · simpa [hi] using (q.1 i).property.ne
        · simpa [hi] using (q.1 i).property.ne'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> rcases lt_or_gt_of_ne (p.property i) with h | h <;>
      simp [ordered, h, h.not_gt]
  right_inv q := by
    rcases q with ⟨box,corner⟩
    apply Prod.ext <;> funext i <;> cases hi : corner i <;>
      simp [ordered, hi, (box i).property, (box i).property.not_gt]

/-- Every block of full-pair wires is enumerated by packet (cube, orientation, block),
antipodal pair within that packet, and bit position. -/
def packetEquiv (n d blocks b : ℕ) :
    FullPair (n+1) d × (Fin blocks × Fin b) ≃
      (((Fin (n+1) → Symbols d) × Bool) × Fin blocks) × ((Fin n → Bool) × Fin b) :=
  calc
    _ ≃ ((Fin (n+1) → Symbols d) × (Fin (n+1) → Bool)) × (Fin blocks × Fin b) :=
      (fullPairEquiv _ _).prodCongr (Equiv.refl _)
    _ ≃ ((Fin (n+1) → Symbols d) × (Bool × (Fin n → Bool))) × (Fin blocks × Fin b) :=
      ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ ↦ Bool)).symm).prodCongr (Equiv.refl _)
    _ ≃ _ := Equiv.prodAssoc .. |>.trans (by
      exact
        { toFun := fun ⟨box,⟨o,c⟩,k,j⟩ ↦ (((box,o),k),c,j)
          invFun := fun ⟨⟨⟨box,o⟩,k⟩,c,j⟩ ↦ (box,⟨o,c⟩,k,j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })

/-- The labels sharing a coordinate with a specified source are precisely the
possible singleton destinations. -/
def singletons {a d : ℕ} (u : Label a d) : Finset (Label a d) :=
  Finset.univ.filter fun v ↦ ∃ i, v i = u i

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- A packet's subcube, orientation, and consecutive block number. -/
abbrev Packet (n d blocks : ℕ) :=
  (((Fin (n+1) → Symbols d) × Bool) × Fin blocks)

/-- The number of padded slots over all ordered pairs of product labels. -/
def padded (n d blocks b : ℕ) := (blocks*b) * (d^(n+1))^2

/-- Total selected cube-edge width across one coordinate cut. -/
noncomputable def edgeLoad {n d blocks : ℕ} (w : Packet n d blocks → Edge (n+1) → ℝ)
    (i : Fin (n+1)) := ∑ p, ∑ x : Vertex (n+1), w p (x,i)

/-- The contribution of the singleton wires to a coordinate's crossing width. -/
def singletonLoad (n d blocks b : ℕ) (i : Fin (n+1)) : ℕ :=
  ∑ u : Label (n+1) d, (blocks*b) * ((singletons u).filter fun v ↦ u i ≠ v i).card

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalEnds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- Wires whose ordered labels share a symbol stay as singletons. -/
abbrev SingleSlot (n d blocks width : ℕ) :=
  {p : Label (n+1) d × Label (n+1) d // ¬∀ i, p.1 i ≠ p.2 i} × Fin (blocks * width)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTableSpecialization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

/-- The copy and ordered sequence of cube edges selecting an ordinary summand. -/
abbrev Selector (n K h : ℕ) := Fin K × (Fin h → Edge (n+1))

/-- Endpoint words incident to one site of a binary wire topology. -/
abbrev PortWords {I V : Type} (a b : I → V) (w : I → ℕ) (v : V) :=
  ((i : I) → v = a i → Fin (2 ^ w i)) × ((i : I) → v = b i → Fin (2 ^ w i))

/-- The local input basis of the antipodal binary-wire tensor. -/
abbrev DemandBasis (n b h : ℕ) := PortWords (@start n) (@stop n) (fun _ => h*b)

/-- The local basis for the supply edges of one ordinary summand. -/
abbrev SupplyBasis {n K h : ℕ} (s : ℕ) (u : Selector n K h) :=
  PortWords (@Prod.fst (Vertex (n+1)) (Fin (n+1))) head (payload (onEdge s) u.2)

/-- An address in one of the actual local matrices chosen for Lemma 8.1. -/
abbrev TableEntry (n b h K s : ℕ) :=
  Σ u : Selector n K h, Σ v : Vertex (n+1), DemandBasis n b h v × SupplyBasis s u v

/-- All local matrix positions form a fixed finite alphabet of gadget labels. -/
noncomputable instance tableEntryFintype (n b h K s : ℕ) : Fintype (TableEntry n b h K s) := by
  let (v : Vertex (n+1)) : Fintype (DemandBasis n b h v) :=
    (binaryWires (k := ℤ) (@start n) (@stop n) (fun _ => h*b)).finiteBasis v
  let (u : Selector n K h) (v : Vertex (n+1)) : Fintype (SupplyBasis s u v) :=
    (binaryWires (k := ℤ) Prod.fst head (payload (onEdge s) u.2)).finiteBasis v
  unfold TableEntry
  infer_instance

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- The product of all old wire equalities is a zero-one integer tensor. -/
noncomputable def targetCoeff (a : ∀ v, DemandBasis n b h v) : ℤ :=
  ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then 1 else 0

/-- Evaluation of one ordinary summand uses one shared index per supply edge. -/
noncomputable def term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) : R := by
  letI : DecidableEq (Edge (n+1)) := Classical.decEq _
  exact ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
    ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩

/-- The fixed entry tuple satisfies the base identity coordinate by coordinate. -/
def ValidTables (x : TableEntry n b h K s → R) : Prop :=
  ∀ a : ∀ v, DemandBasis n b h v, (Int.castRingHom R) (targetCoeff a) = ∑ u, term x u a

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Numbers of reserved site and cable identifiers in one stable pack. -/
structure Shape where
  /-- Number of reserved site records. -/
  sites : ℕ
  /-- Number of reserved cable records, including unused band names. -/
  edges : ℕ

/-- Global array length, counting a single query lane per available tile. -/
def Shape.volume (s : Shape) (tiles : ℕ) : ℕ := s.sites+s.edges+tiles+1

/-- Row-major disjoint union of complete child tables. -/
def Shape.parallel (s : Shape) (fan : ℕ) : Shape := ⟨fan*s.sites,fan*s.edges⟩

/-- An epoch's initial subdivision reserves up to `extra` interior sites per
old cable and up to `extra+1` resulting hop cables, including holes. -/
def Shape.subdivide (s : Shape) (extra : ℕ) : Shape :=
  ⟨s.sites+extra*s.edges,(extra+1)*s.edges⟩

/-- Actual capacity of one sparse successor serialization, including all
retained and cut band slots regardless of which histogram selects them. -/
noncomputable def Shape.sew {D m : ℕ} {K : Type*} [Field K] (s : Shape)
    (e : PaidIdentity K D m) (seeds : ℕ) : Shape :=
  ⟨StaticRows.siteCapacity e s.sites seeds,StaticRows.edgeCapacity e s.edges seeds⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed factor covering every rectangular old-band and seed allocation. -/
noncomputable def sewFactor (bins : ℕ) :=
  3*(2*D+1)+bins*(Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e))+1

/-- State after `j` combining subrounds of one epoch. -/
noncomputable def combineRows (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) : ℕ → Shape
  | 0 => base
  | j+1 => ((combineRows fan seeds base j).parallel fan).sew e (seeds j)

/-- The static pack at each epoch boundary. Rounding changes physical sites
and charge flags, while the row and cable shapes are those of the sewn layout. -/
noncomputable def epochRows (fan rounds extra : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape) : ℕ → Shape
  | 0 => initial
  | t+1 => combineRows e fan (seeds t) ((epochRows fan rounds extra seeds initial t).subdivide extra) rounds

/-- Total fixed row multiplier in one epoch, including subdivision and all pack copies. -/
noncomputable def epochFactor (fan rounds extra bins : ℕ) :=
  (sewFactor e bins*fan)^rounds*(2*extra+1)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclaration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Each entity to which one public declaration row is assigned. -/
abbrev Item (n d blocks width : ℕ) := Packet n d blocks ⊕ SingleSlot n d blocks width

/-- A selected packet contributes precisely its internal edges in the cut
direction. A retained singleton contributes its one bit if its symbols differ. -/
def crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Item n d blocks (h*b) → Fin (n+1) → ℕ
  | .inl p, j => ∑ v : Vertex (n+1), payload (onEdge s) (select p).2 (v,j)
  | .inr z, j => (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat

/-- Total actual width crossing a candidate coordinate. -/
def cutWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) : ℕ :=
  ∑ a : Item n d blocks (h*b), crossCount b s select a j

/-- The public tie-breaking choice of the first minimum directional width. -/
def chosen (b s : ℕ) (select : Packet n d blocks → Selector n K h) : Fin (n+1) :=
  firstMinimum (cutWidth b s select)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_le (es : List (Expr ι)) (D : Nat)
    (h : ∀ e ∈ es, e.size ≤ D) : cost es ≤ es.length * D := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [cost_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cost_ofFn_le {n : Nat} (es : Fin n → Expr ι) (D : Nat)
    (h : ∀ i, (es i).size ≤ D) : cost (List.ofFn es) ≤ n * D := by
  have hc := cost_le (List.ofFn es) D (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact h i)
  simpa only [List.length_ofFn] using hc

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_le (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) (D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.step es).fragment.gates.length ≤ f.fragment.gates.length + newWidth * D := by
  rw [step_gate_count]
  exact Nat.add_le_add_left (Batch.cost_ofFn_le es D h) _

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedCube
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The one fixed cube used in every length of the stretch argument. Its table
positions, packet widths, selection cost and budget for every product alphabet
are all chosen over the original prime field. -/
structure FixedCube (K : Type*) [Field K] where
  /-- Logarithm of the fixed cube dimension. -/
  power : ℕ
  /-- Predecessor of the cube dimension, used to index its antipodal pairs. -/
  pred : ℕ
  dimension : pred+1 = 2^power
  /-- Selector fraction allowed in the physical cut budget. -/
  tolerance : ℝ
  positive : 0 < tolerance
  scale : 100*(2*((2 : ℝ)^power)^(-1/2 : ℝ)+tolerance) < 1/10^6
  /-- Number of target bits per wire in one copy. -/
  b : ℕ
  /-- Number of selected profiles per block. -/
  h : ℕ
  /-- Multiplicity of the ordinary tensor sum. -/
  copies : ℕ
  /-- Width assigned to one selected oriented edge. -/
  width : ℕ
  block_pos : 0 < h*b
  copies_pos : 1 ≤ copies
  /-- Scalar at each local matrix position of the fixed cube. -/
  table : TableEntry pred b h copies width → K
  valid : ValidTables table
  cost : ∀ d blocks : ℕ, 0 < d → ∀ select : Packet pred d blocks → Selector pred copies h,
    (cutWidth b width select (chosen b width select) : ℝ) +
      ∑ _p : Packet pred d blocks, (MotifWidths.selectorBits copies (Fintype.card (Edge (pred+1))) h : ℝ) ≤
      padded pred d blocks (h*b) * (2/Real.sqrt (pred+1) + (pred+1)/d + tolerance)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

variable [Fintype σ]

def offsetBits (width : ℕ → Fin w → σ) (rows : ℕ) (i : Fin rows × Fin w) :
    Expr (Previous σ rows w) :=
  subWord (fun b => .input (.inr (i.1,b))) (fun b => .input (.inl (width i.1 b))) i.2

/-- Compile the first wire offset of each bundle within its key bucket. -/
noncomputable def offsetScan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    Frame σ (Fin rows × Fin w) :=
  (scan key width rows).withInput.step (offsetBits width rows)

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Runtime locations and public sizes of the striped advice. -/
structure Stripe where
  /-- Offset of the geometry bits within each processor's literal. -/
  offset : ℕ
  /-- Bits reserved per processor. -/
  width : ℕ
  /-- First dense scratch address. -/
  dense : ℕ
  /-- Total number of native words in the encoded advice. -/
  words : ℕ

/-- Decode the source processor and bit offset, copy the actual word, and advance. -/
def copyStripeBit : Code := .block [
  .binary .div 14 13 7,.binary .mul 14 14 11,.binary .add 14 14 6,
  .binary .mod 15 13 7,.binary .add 14 14 15,.load 16 14,
  .binary .add 15 8 13,.store 15 16,.binary .add 13 13 1]

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- A finite family of verifier frames with potentially different output arities
has one combined frame. Only a single shared initialization gate is needed. -/
theorem exists_parallelFrames {ι : Type*} [Fintype ι] {out : ι → Type*} [∀ i, Fintype (out i)]
    (f : ∀ i, Frame σ (out i)) :
    ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i, (f i).size ∧
      ∀ x i j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
  classical
  have partials (s : Finset ι) :
      ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i ∈ s, (f i).size ∧
        ∀ i ∈ s, ∀ x j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
    induction s using Finset.induction_on with
    | empty =>
      let start : Frame σ Empty := Frame.initial Empty.elim
      let init : Frame σ Unit := start.step fun _ => .const false
      have h := Frame.step_size_le start (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
      exact ⟨init.select (fun _ => ()), by simpa [init, start] using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hsize, h⟩ := ih
      let pick (a : Σ j, out j) : (Σ j, out j) ⊕ out i :=
        if h : a.1 = i then .inr (h ▸ a.2) else .inl a
      refine ⟨(parallelFrame p (f i)).select pick, ?_, ?_⟩
      · simp only [Frame.select_size, parallelFrame_size, Finset.sum_insert hi]
        omega
      · intro j hj x v
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [pick]
        · have hne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [pick, hne] using h j hj x v
  obtain ⟨p, hp, he⟩ := partials Finset.univ
  exact ⟨p, hp, fun x i j => he i (Finset.mem_univ _) x j⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedWordCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Width operations used to delimit the selected prefix and retain both unused pieces. -/
inductive Op where
  | add | sub | minimum | maximum
  deriving DecidableEq

/-- Numerical semantics; subtraction saturates at zero. -/
def Op.apply : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .minimum => min
  | .maximum => max

def formula (w : ℕ) (op : Op) (j : Fin w) : Expr (Fin w ⊕ Fin w) :=
  let a := fun i => StatementCircuit.Expr.input (.inl i)
  let b := fun i => StatementCircuit.Expr.input (.inr i)
  match op with
  | .add => addWord a b j
  | .sub => mux (leExpr Sum.inr Sum.inl) (subWord a b j) (.const false)
  | .minimum => mux (leExpr Sum.inl Sum.inr) (a j) (b j)
  | .maximum => mux (leExpr Sum.inl Sum.inr) (b j) (a j)

/-- A straight-line formula on binary descriptor fields. -/
inductive WidthExpr (I : Type*) where
  | field (i : I)
  | const (n : ℕ)
  | binary (op : Op) (a b : WidthExpr I)

namespace WidthExpr

variable {I : Type*}

/-- Unbounded natural-number value of a descriptor expression. -/
def eval (x : I → ℕ) : WidthExpr I → ℕ
  | .field i => x i
  | .const n => n
  | .binary op a b => op.apply (a.eval x) (b.eval x)

/-- Every intermediate result fits the installed binary word width. -/
def Fits (w : ℕ) (x : I → ℕ) : WidthExpr I → Prop
  | .field i => x i < 2^w
  | .const n => n < 2^w
  | .binary op a b => a.Fits w x ∧ b.Fits w x ∧ op.apply (a.eval x) (b.eval x) < 2^w

/-- Number of nodes of the descriptor expression. -/
def nodes : WidthExpr I → ℕ
  | .field _ | .const _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

variable [Fintype I]

/-- Actual AND/OR/NOT gate fragment exposing the word at its output pins. -/
noncomputable def frame (w : ℕ) : WidthExpr I → Frame (I × Fin w) (Fin w)
  | .field i => Frame.initial (fun j => (i,j))
  | .const n => (Frame.initial (id : I × Fin w → _)).step (fun j =>
      .const ((ParseBatchCounts.numberWords w).symm ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
  | .binary op a b => (Crossing.parallelFrame (frame w a) (frame w b)).step (formula w op)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCutCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

/-- Four word operands after the sorting and bin-prefix scans. -/
inductive Input where | start | width | lo | hi
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.start, .width, .lo, .hi}, by intro i; cases i <;> simp⟩

/-- Three quantities needed at each endpoint when writing the sparse terminal plan. -/
inductive Result where | start | span | ordinal
  deriving DecidableEq

instance : Fintype Result :=
  ⟨{.start, .span, .ordinal}, by intro i; cases i <;> simp⟩

/-- Public input words of the actual split-network descriptor. -/
def Input.read (d : CutDescriptor) : Input → ℕ
  | .start => d.start | .width => d.width | .lo => d.lo | .hi => d.hi

/-- The actual start, width and terminal ordinal used by the chosen band. -/
def Result.read (d : CutDescriptor) : Result → ℕ
  | .start => d.localStart | .span => d.span | .ordinal => d.ordinal

def offset (side : Input) : WidthExpr Input :=
  .binary .minimum (.field .width) (.binary .sub (.field side) (.field .start))

def expression : Result → WidthExpr Input
  | .start => offset .lo
  | .span => .binary .sub (offset .hi) (offset .lo)
  | .ordinal => .binary .sub (.binary .add (.field .start) (offset .lo)) (.field .lo)

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

def letters {A j : ℕ} (p : Fin A → ℕ) (hj : ∑ a, p a = j) :
    ((a : Fin A) × Fin (p a)) ≃ Fin j := finSigmaFinEquiv.trans (finCongr hj)

def totalExpr {A : ℕ} : List (Fin A) → WidthExpr (Option (Fin A))
  | [] => .const 0
  | a :: «as» => .binary .add (.field (some a)) (totalExpr «as»)

def extend {α : Type*} {w : ℕ} (blank : α) (x : Fin w → α) :
    (h : ℕ) → Fin (w+h) → α
  | 0 => x
  | h+1 => Fin.cons blank (extend blank x h)

def widen {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : Expr (Option (Fin A) × Fin w) :=
  extend (.const false) (fun j => .input (i.1,j)) h i.2

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

/-- Every compiled state carries its subtree validity wire. -/
abbrev Result (U : Type) := U ⊕ Unit

/-- Actual child state pins and static local profile guesses. -/
abbrev LocalPins (k : ℕ) (U G : Type) := (Fin k × U) ⊕ G

abbrev NodePins (k : ℕ) (U G : Type) := (Fin k × Result U) ⊕ G

def statePin : LocalPins k U G → NodePins k U G :=
  Sum.elim (fun j => .inl (j.1,.inl j.2)) Sum.inr

def validExpr : Expr (NodePins k U G ⊕ Result V) :=
  .and (.input (.inr (.inr ()))) (every (fun i : Fin k => .input (.inl (.inl (i,.inr ())))))

noncomputable def post : Frame (NodePins k U G ⊕ Result V) (Result V) :=
  (((Frame.initial id).step (fun _ : Unit => validExpr)).withInput).select
    (Sum.elim (fun u => .inl (.inr (.inl u))) Sum.inr)

noncomputable def node (f : Frame (LocalPins k U G) (Result V)) :
    Frame (NodePins k U G) (Result V) :=
  post.subst (f.subst (Frame.initial statePin)).withInput

/-- Concatenate child fragments once, exposing all of their gate references. -/
noncomputable def gather (children : Fin k → Frame σ (Result U)) : Frame σ (Fin k × Result U) :=
  ((Crossing.exists_parallelFrames (out := fun _ : Fin k => Result U) children).choose).select
    fun p => ⟨p.1,p.2⟩

noncomputable def sources (children : Fin k → Frame σ (Result U)) (guess : G → σ) :
    Frame σ (NodePins k U G) :=
  (gather children).withInput.select (Sum.elim Sum.inr (fun g => .inl (guess g)))

/-- Apply the actual local transform and profile check to the already computed child states.
Retaining child references makes the gate count additive over the children. -/
noncomputable def combine (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : Frame σ (Result V) := (node f).subst (sources children guess)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- The per-round physical state transform and local validity bit. -/
abbrev Steps (k b : ℕ) (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] :=
  ∀ n, n < b → Frame (LocalPins k (W n) (G n)) (Result (W (n+1)))

/-- A leaf frame attached to its original inputs with a true validity wire. -/
noncomputable def leaf (f : Frame σ (W 0)) : Frame (σ ⊕ Slot k G 0) (Result (W 0)) :=
  Crossing.parallelFrame (f.subst (Frame.initial Sum.inl))
    ((Frame.initial (id : σ ⊕ Slot k G 0 → _)).step (fun _ : Unit => .const true))

def restrict (n : ℕ) (i : Fin k) : σ ⊕ Slot k G n → σ ⊕ Slot k G (n+1) :=
  Sum.elim Sum.inl (fun g => .inr (.inl (i,g)))

variable (step : Steps k b W G)

/-- Compile the ordered finite history tree. Only physical nodes contribute gate lists.
Alternative profiles are runtime inputs to the same fragment. -/
noncomputable def compile : (n : ℕ) → n ≤ b → Leaves k (Frame σ (W 0)) n →
    Frame (σ ⊕ Slot k G n) (Result (W n))
  | 0, _, f => leaf f
  | n+1, hn, fs => combine (step n (by omega))
      (fun i => (compile n (by omega) (fs i)).subst (Frame.initial (restrict n i))) (fun g => .inr (.inr g))

/-- A property holds at every bottom bundle in an ordered tree. -/
def everyLeaf {T : Type*} (test : T → Prop) : (n : ℕ) → Leaves k T n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, everyLeaf test n (a i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- Exact number of ticks on a valid geometry output. -/
def ticks (count width : ℕ) : ℕ :=
  24 + (7*(count*width)+1 + (5 + DiagonalTallyBits.ticks count width) + 1)

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedStableOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

/-- Public rows of address and weight bits, including zero-width unused rows. -/
abbrev Input (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ Fin w)

/-- Read one unsorted address word. -/
def key (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inl j)

/-- Read one unsorted weight word. -/
def weight (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inr j)

def tagPin (p : Raw b k w) : Input b k w ⊕ Unit := match p.2 with
  | .inl j => .inl (p.1,.inl j)
  | .inr (.inl _) => .inr ()
  | .inr (.inr j) => .inl (p.1,.inr j)

noncomputable def source (b k w : ℕ) : Frame (Input b k w) (Raw b k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select tagPin

noncomputable def first (b k w : ℕ) : Frame (Input b k w) (Expanded b k w) :=
  (phases b le_rfl (expanded b k w)).subst (source b k w)

noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.offsetScan (addressWires b k w) (weightWires b k w) (2^b)

noncomputable def ret (b k w : ℕ) : Frame (Input b k w) (Pins b (w+b)) :=
  ((totals b k w).withInput.select (fun ij : Pins b (w+b) =>
    prepend (fun j => Sum.inl (ij.1,ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2)).subst (first b k w)

/-- The exclusive same-bin wire offsets, in the original ordinal order. -/
noncomputable def frame (b k w : ℕ) : Frame (Input b k w) (Pins b w) :=
  (phases b le_rfl (ret b k w)).select fun ij => (ij.1,lowPin b ij.2)

noncomputable def code (x : Input b k w → Bool) (i : Fin (2^b)) :=
  record (fun j => x (i,.inl j)) false ((numberWords b).symm i) (fun j => x (i,.inr j))

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Instruction count through header loading and query gathering. -/
def prepareTicks (u count w : ℕ) : ℕ := 15 + DiagonalTallyBits.ticks count w + 12 + 11 + 7*u + 1

/-- Instruction count through the last shared gate and the validity load. -/
def stageTicks (u k count w : ℕ) : ℕ := prepareTicks u count w + (14*k+11)

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCorrect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Physical state representation at a given round. A relation permits irrelevant padding
registers, whereas profile guess pins themselves have a unique canonical encoding. -/
abbrev Represents (A : ℕ → Type*) (W : ℕ → Type) := ∀ n, (W n → Bool) → A n → Prop

/-- The local per-round compiler checks exactly the actual term words and writes the successor
layout represented by that term. Both fields are stated on all valid child representations. -/
structure LocalCorrect (C : Codec S G) (rep : Represents A W) (step : Steps k b W G) : Prop where
  /-- The local guard accepts precisely the images of the profile indices. -/
  valid : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool),
    (∀ i, rep n (y i) (c i)) →
    ((step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
      ∃ q, g = C.word n hn c q)
  /-- The implemented state on every accepted local term is the successor specified by the system. -/
  next : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool)
    (q : (S.choose n hn c).Index), (∀ i, rep n (y i) (c i)) → g = C.word n hn c q →
    rep (n+1) (fun j => (step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inl j)) ((S.choose n hn c).term q)

variable {σ : Type*} [Fintype σ] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Relabel the genuine inner dependent sum by its final physical state. -/
def flatChoice (S : System k b A) (c : Fin (k^b) → A 0) : ProfileSum (A b) :=
  let a := leavesEquiv k (A 0) b c
  ⟨(S.histories b le_rfl a).Index, inferInstance, state b le_rfl a⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Occupancy, old charge and endpoint orientation input pins. -/
inductive Flag | occupied | charged | positive deriving DecidableEq
instance : Fintype Flag := ⟨{.occupied,.charged,.positive}, by intro f; cases f <;> simp⟩

/-- Input words for one reserved row. Terminal words are the two seed-site addresses. -/
inductive Word | oldSrc | oldDst | span | terminalPos | terminalNeg | pad deriving DecidableEq
instance : Fintype Word := ⟨{.oldSrc,.oldDst,.span,.terminalPos,.terminalNeg,.pad}, by intro f; cases f <;> simp⟩

/-- Word columns of each candidate edge row. Its occupancy bit is emitted separately. -/
inductive Column | src | dst | width deriving DecidableEq
instance : Fintype Column := ⟨{.src,.dst,.width}, by intro f; cases f <;> simp⟩

/-- One fixed input block per candidate row. -/
abbrev Input (w : ℕ) := Flag ⊕ (Word × Fin w)

/-- Occupancy and three word-valued columns of one output row. -/
abbrev Output (w : ℕ) := Unit ⊕ (Column × Fin w)

/-- A tail and a residual band always remain in the old exterior. -/
def isPrefix {D : ℕ} : Band D → Bool
  | some (_,true) => true
  | _ => false

/-- Kind 0 is the old source hook, kind 1 the destination hook, kind 2 the retained cable. -/
def enabled (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) : Bool :=
  flag .occupied && (if kind.val = 2 then !(flag .charged && matchedBand) else flag .charged && matchedBand)

/-- Word columns of the physically occupied candidate, before the padding mux. -/
def activeWord (kind : Fin 3) (positive : Bool) (v : Word → ℕ) : Column → ℕ
  | .width => v .span
  | .src => if kind.val = 1 then v .oldDst else v .oldSrc
  | .dst => if kind.val = 2 then v .oldDst else
      if (if kind.val = 0 then positive else !positive) then v .terminalPos else v .terminalNeg

/-- Arithmetic specification of a serialized row, including all unused candidate holes. -/
def columnValue (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) (v : Word → ℕ) (column : Column) : ℕ :=
  if enabled kind matchedBand flag then activeWord kind (flag .positive) v column
  else if column = .width then 0 else v .pad

def enableBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Expr (Input w) :=
  let matched := (.input (.inl .charged) : Expr (Input w)).and (.const matchedBand)
  (.input (.inl .occupied) : Expr (Input w)).and (if kind.val = 2 then matched.not else matched)

def activeBit {w : ℕ} (kind : Fin 3) (column : Column) (i : Fin w) : Expr (Input w) :=
  let f (v : Word) : Expr (Input w) := .input (.inr (v,i))
  match column with
  | .width => f .span
  | .src => if kind.val = 1 then f .oldDst else f .oldSrc
  | .dst => if kind.val = 2 then f .oldDst else
      let flag : Expr (Input w) := .input (.inl .positive)
      mux (if kind.val = 0 then flag else flag.not) (f .terminalPos) (f .terminalNeg)

def rowBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Output w → Expr (Input w)
  | .inl _ => enableBit kind matchedBand
  | .inr (c,i) => mux (enableBit kind matchedBand) (activeBit kind c i)
      (if c = .width then .const false else .input (.inr (.pad,i)))

variable {R σ : Type*} [Fintype R] [Fintype σ] {w : ℕ}

/-- Emit all padded rows on shared input pins. No gate list is replicated across bits of a cable. -/
noncomputable def frame (kind : R → Fin 3) (matchedBand : R → Bool)
    (source : Frame σ (R × Input w)) : Frame σ (R × Output w) :=
  source.step fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowCircuitCorrect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep Packing.Names
open scoped Classical

/-- Read the source or destination public site number or the width of an actual network cable. -/
def fieldAt {D N : ℕ} {P : Type*} {bits : P → ℕ} (L : Network D P bits)
    (sites : L.Site ↪ Fin N) (z : L.Edge) : Column → ℕ
  | .src => (sites (L.src z)).val
  | .dst => (sites (L.dst z)).val
  | .width => L.width z

variable {D m nSites nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (k : Fin 3) (r : Fin nEdges) (b : Band D) (flag : Flag → Bool) (v : Word → ℕ)

/-- Lookup data for one public candidate row, independent of the histogram branch. -/
structure Represents : Prop where
  /-- Occupancy of the old cable directory. -/
  occupied : flag .occupied = true ↔ r ∈ Set.range old
  /-- A cable is charged when its bin is present. -/
  charged : ∀ c, old c = r → flag .charged = (bin c).isSome
  /-- Orientation determines the terminal sign of each hook. -/
  orientation : ∀ c, old c = r → flag .positive = positive c
  /-- Public source site of the old cable. -/
  src : ∀ c, old c = r → v .oldSrc = (oldSite (p.layout.src c)).val
  /-- Public destination site of the old cable. -/
  dst : ∀ c, old c = r → v .oldDst = (oldSite (p.layout.dst c)).val
  /-- The span is the width of this band of the old cable. -/
  span : ∀ c, old c = r → v .span = (SeedIntervals.layout p.layout bin perm m).width (c,b)
  /-- The reserved padding-site address of this candidate. -/
  pad : v .pad = (siteRows e p oldSite seed (dummy (rowSlot (bandCandidate e nSeeds k r b)))).val
  /-- The two terminal addresses use the inverse direction permutation to recover the seed. -/
  terminal : ∀ c, old c = r → ∀ d, b = some (d,true) → ∀ a, bin c = some a → ∀ sign : Bool,
    v (if sign then .terminalPos else .terminalNeg) =
      (siteRows e p oldSite seed (.inr ⟨(perm d).symm a,.inr (.inl (d,sign))⟩)).val

/-- The numeric column at the candidate slot of the padded output on the given branch. -/
noncomputable abbrev paddedField (first : Fin D × Bool) (q : Counts e p bin perm) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  fieldAt (Packing.Names.layout L (outputRows e p bin perm positive first q old seed) dummy)
    (siteRows e p oldSite seed) (rowSlot (bandCandidate e nSeeds k r b))

variable {e p bin perm positive oldSite old seed dummy k r b flag v}

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

/-- Pin selection from a preceding moved-row frame. Distinct fields may share wires. -/
structure Pins (U σ : Type*) (k w : ℕ) where
  /-- Set only on an occupied, charged row. -/
  active : U → σ
  /-- Numerical address of the moved bin. -/
  key : U → Fin k → σ
  /-- Binary cable width. -/
  width : U → Fin w → σ

variable (p : Pins U σ k w)

def weight (u : U) (j : Fin w) : Expr σ :=
  .and (.input (p.active u)) (.input (p.width u j))

variable [Fintype U] [Fintype A] [Fintype σ]

/-- One sparse batch of additions. Source and query rows are padded jointly. -/
noncomputable def frame (code : A ↪ Fin (2^k)) : Frame σ (A × Fin w) :=
  queries (layout U A) (fun u j => .input (p.key u j)) (weight p) (fun a => fixed (code a))

/-- Gate bound per padded lane in the two sorts and segmented addition. -/
def laneCost (b k w : ℕ) : ℕ :=
  (k+1+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype U] [Fintype A] [Fintype σ] in
/-- The relation between the physical moved rows and the mathematical network.
Only a live row has to hold a legal address or a correct width. -/
structure Represents : Prop where
  /-- Exactly the edges assigned a bin are active in their reserved row. -/
  active : ∀ e, x (p.active (slot e)) = (bin e).isSome
  /-- The remaining reserved row names are inactive. -/
  absent : ∀ u, u ∉ Set.range slot → x (p.active u) = false
  /-- The numerical address names the bin of the moved cable. -/
  address : ∀ e a, bin e = some a → value (x ∘ p.key (slot e)) = (code a).val
  /-- The active cable's word gives its full width. -/
  width : ∀ e a, bin e = some a → value (x ∘ p.width (slot e)) = N.width e

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedStableActiveOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing PackedHistogram Packing.Names ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {m k w : ℕ} {σ : Type*} [Fintype σ] (p : Pins (Fin m) σ k w)

/-- The real row's unchanged ordinal inside the padded power-of-two batch. -/
def paddedSlot (m : ℕ) : Fin m ↪ Fin (2^Nat.clog 2 m) := Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

def rawExpr (a : Stable.Input (Nat.clog 2 m) k w) : Expr σ :=
  if h : a.1.val < m then
    a.2.elim (fun j => .input (p.key ⟨a.1.val,h⟩ j)) (fun j => weight p ⟨a.1.val,h⟩ j)
  else .const false

noncomputable def rawFrame : Frame σ (Stable.Input (Nat.clog 2 m) k w) :=
  (Frame.initial id).step (rawExpr p)

/-- The exact same-bin offsets, returned at each real source row in its original order. -/
noncomputable def offsets : Frame σ (Fin m × Fin w) :=
  ((Stable.frame (Nat.clog 2 m) k w).subst (rawFrame p)).select (fun uj => (paddedSlot m uj.1,uj.2))

variable {A : Type} {D : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network D P bits) (bin : N.Edge → Option A) (slot : N.Edge ↪ Fin m) (code : A ↪ Fin (2^k))

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- Publicly guessed histogram bits, with one fixed-width word per term per seed. -/
abbrev HistogramBits (w : ℕ) := A → Fin e.count → Fin w → Bool

/-- Exactly the public bits accepted by the profile count check at every seed. -/
def Accepted (j : A → ℕ) {w : ℕ} (bits : HistogramBits e (A := A) w) : Prop :=
  ∀ a, (fun t => value (bits a t)) ∈ Crossing.Profile.profiles e.count (j a)

/-- With enough bits for the matched size, accepted transcripts are in bijection with
the actual term indices of the simultaneous profile tensor identity. -/
noncomputable def branches {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w) :
    {bits : HistogramBits e w // Accepted e j bits} ≃ ProfileCounts e j where
  toFun x a := ⟨fun t => value (x.val a t),x.property a⟩
  invFun q := by
    have h (a : A) (t : Fin e.count) : (q a).val t < 2^w :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((q a).val i)) (Finset.mem_univ t)).trans_lt
        ((profileCounts_total e j q a).trans_lt (room a))
    let b (a : A) (t : Fin e.count) := (ParseBatchCounts.numberWords w).symm ⟨(q a).val t,h a t⟩
    refine ⟨b, fun a => ?_⟩
    have hb : (fun t => value (b a t)) = (q a).val := funext fun _ => ParseBatchCounts.value_encode _
    rw [hb]
    exact (q a).property
  left_inv x := by
    apply Subtype.ext
    funext a t
    apply value_injective w
    exact ParseBatchCounts.value_encode _
  right_inv q := by
    funext a
    apply Subtype.ext
    funext t
    exact ParseBatchCounts.value_encode _

/-- Number of gates sufficient for one count checker, including its carry bits. -/
def guardBudget (terms w : ℕ) : ℕ :=
  let W := w + Nat.clog 2 (terms+1)
  (terms+1)*W + (2*terms+1)*(100*(W+1)^2) + (30*W+3)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

/-- Eventual strict cost bound on the actual compiled frame and its static profile pins. -/
def CompiledBudget (k b D Q : ℕ) (α τ growth γ : ℝ) : Prop :=
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
        (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
        ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
        everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
        (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
        (∀ j < b*T, Fintype.card (G j) ≤ U) →
        ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
          r * (n : ℝ)^γ

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

theorem absorbing_of_exec {A : Type*} (step : A → Option A)
    (n : ℕ) {a b : A} (he : exec step n a = some b) :
    (BoundedExecution.absorbingNext step)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj he
  | succ n ih =>
    cases hs : step a with
    | none => simp [exec, hs] at he
    | some c =>
      rw [Function.iterate_succ_apply, BoundedExecution.absorbingNext_of_some step hs]
      exact ih (by simpa [exec, hs] using he)

theorem embed_sticky (p : Program K) (ki ko : K) :
    Function.Semiconj (FiniteTM2.embedCfg (support p))
      (BoundedExecution.stickyNext (finiteMachine p ki ko))
      (BoundedExecution.absorbingNext (TM2.step (machine p))) := by
  intro c
  let f := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  let step := TM2.step (FiniteTM2.machine (machine p) (support p) (machine_supported p))
  have hs : (step c).map f = TM2.step (machine p) (f c) :=
    FiniteTM2.embed_step (machine p) (support p) (machine_supported p) c
  change f ((step c).getD c) = (TM2.step (machine p) (f c)).getD (f c)
  rw [← hs]
  cases step c <;> rfl

/-- After a successful stack evaluation, the finite machine halts with exactly
the prescribed output and stays there at any later clock horizon. There are two
additional steps, for entry and halt. -/
theorem run_of_eval (p : Program K) (ki ko : K) {w y : List Bool} {t T : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (ht : t ≤ T) :
    BoundedExecution.run (finiteMachine p ki ko) w (T+2) = haltList (finiteMachine p ki ko) y := by
  let tm := finiteMachine p ki ko
  let embed := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  have hi : embed (initList tm w) = ⟨some none, none, single ki w⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ki
    · subst k; simp [initList, tm, finiteMachine, single]
    · simp [initList, tm, finiteMachine, single, hk]
  have ho : embed (haltList tm y) = ⟨none, none, single ko y⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ko
    · subst k; simp [haltList, tm, finiteMachine, single]
    · simp [haltList, tm, finiteMachine, single, hk]
  apply FiniteTM2.embedCfg_injective (support p)
  let raw := BoundedExecution.absorbingNext (TM2.step (machine p))
  change embed ((BoundedExecution.stickyNext tm)^[T+2] (initList tm w)) = embed (haltList tm y)
  calc
    _ = raw^[T+2] (embed (initList tm w)) :=
      (embed_sticky p ki ko).iterate_right (T+2) (initList tm w)
    _ = raw^[T+2] ⟨some none, none, single ki w⟩ := congrArg raw^[T+2] hi
    _ = ⟨none, none, single ko y⟩ := by
      have hs : raw^[t+2] ⟨some none, none, single ki w⟩ = ⟨none, none, single ko y⟩ :=
        absorbing_of_exec _ _ (complete_run h)
      rw [show T+2 = (T-t)+(t+2) by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed (BoundedExecution.absorbingNext_of_none _ rfl) _
    _ = embed (haltList tm y) := ho.symm

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackBooleanFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

variable {K : Type} [DecidableEq K] [Fintype K]

theorem initialExpr_eval (p : Program K) (ki ko : K) {W S : ℕ} (w : List Bool)
    (hw : w.length ≤ W) (i : Bits p S) :
    (initialExpr p ki ko W S i).eval (padded W w) =
      configEncoding S (initList (finiteMachine p ki ko) w) i := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · by_cases hk : k = ki
    · subst k
      by_cases hj : j.val < W
      · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine,
          StatementCircuit.Expr.eval, hj, padded]
      · have he : w[j.val]? = none := List.getElem?_eq_none (by omega)
        simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, StatementCircuit.Expr.eval,
          hj, he]
    · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, hk, StatementCircuit.Expr.eval]

theorem initialExpr_size (p : Program K) (ki ko : K) (W S : ℕ) (i : Bits p S) :
    (initialExpr p ki ko W S i).size ≤ 1 := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · simp only [initialExpr]
    split_ifs <;> rfl

theorem layers_correct (p : Program K) (ki ko : K) {W T : ℕ}
    (w : List Bool) (hw : w.length ≤ W) (t : ℕ) (ht : t ≤ T+2) :
    (layers p ki ko W (capacity p ki ko W T) t).eval (padded W w) =
      configEncoding (capacity p ki ko W T) (BoundedExecution.run (finiteMachine p ki ko) w t) := by
  let tm := finiteMachine p ki ko
  let S := capacity p ki ko W T
  induction t with
  | zero =>
    funext i
    change ((Frame.initial id).step _).eval _ _ = _
    rw [Frame.step_eval]
    have h0 : (Frame.initial id).eval (padded W w) = padded W w := funext (fun j => by simp)
    rw [h0]
    exact initialExpr_eval p ki ko w hw i
  | succ t ih =>
    funext i
    change ((layers p ki ko W S t).step (MachineCircuit.stickyExpr S tm.m)).eval _ i = _
    rw [Frame.step_eval,ih (by omega)]
    rw [BoundedExecution.run_succ]
    refine MachineCircuit.stickyExpr_eval S tm.m (BoundedExecution.run tm w t) ?_ i
    intro label _
    apply (BoundedExecution.run_statement_safe tm w (T+2) t (by omega) label).mono
    exact Nat.add_le_add_right hw _

/-- On every stack word of length at most `W`, every genuine evaluation
completed within `T` ticks yields the correct output in each of the `W` slots. -/
theorem programFrame_correct (p : Program K) (ki ko : K) {W T : ℕ} {w y : List Bool} {t : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (hw : w.length ≤ W) (ht : t ≤ T) :
    (programFrame p ki ko W T).eval (padded W w) = padded W y := by
  funext ⟨j,b⟩
  rw [programFrame,Frame.select_eval,layers_correct p ki ko w hw (T+2) le_rfl,run_of_eval p ki ko h ht]
  simp [configEncoding,inputEncoding,haltList,finiteMachine,padded,Fin.castLE]

/-- The gate count is quadratic in the combined time and word-width budget.
The constant depends only on the finite control and register set of the program. -/
theorem programFrame_size (p : Program K) (ki ko : K) :
    ∃ C : ℕ, ∀ W T, (programFrame p ki ko W T).size ≤ C*(W+T+3)^2 := by
  let tm := finiteMachine p ki ko
  let k := Fintype.card K
  let l := Fintype.card ↥(support p)
  let b := Runtime.programPushBound tm
  let e := MachineCircuit.expressionCost tm.m
  refine ⟨(l+4+3*k)*(b+1)*(e+1),?_⟩
  intro W T
  let S := capacity p ki ko W T
  let n := W+T+3
  let first := (Frame.initial id).step (initialExpr p ki ko W S)
  have hinit : first.size ≤ Fintype.card (Bits p S) := by
    simpa [first] using Frame.step_size_le (Frame.initial id) (initialExpr p ki ko W S) 1
      (initialExpr_size p ki ko W S)
  have hsim := Frame.steps_size_le first (fun _ => MachineCircuit.stickyExpr S tm.m) (T+2) e
    (fun _ _ i => MachineCircuit.stickyExpr_size_le S tm.m i)
  have hwidth : Fintype.card (Bits p S) = l+4 + k*(S*3) := by
    simp [Bits,ConfigBit,InputBit,l,k,add_assoc,add_comm,add_left_comm]
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : S ≤ n*(b+1) := by
    change W+(T+2)*b ≤ _
    have ht' : T+2 ≤ n := by dsimp [n]; omega
    calc
      _ ≤ n+n*b := Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul_right _ ht')
      _ = _ := by ring
  have hw : Fintype.card (Bits p S) ≤ (l+4+3*k)*(b+1)*n := by
    rw [hwidth]
    have hn' : 1 ≤ n*(b+1) := Nat.mul_pos hn (by omega)
    calc
      _ ≤ (l+4)*(n*(b+1)) + k*((n*(b+1))*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn') (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 3 hs))
      _ = _ := by ring
  have ht' : T+2 ≤ n := by dsimp [n]; omega
  rw [programFrame,Frame.select_size]
  calc
    _ ≤ Fintype.card (Bits p S) + (T+2)*(Fintype.card (Bits p S)*e) :=
      hsim.trans (Nat.add_le_add_right hinit _)
    _ ≤ ((l+4+3*k)*(b+1)*n)*n + n*(((l+4+3*k)*(b+1)*n)*e) :=
      Nat.add_le_add (hw.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul ht' (Nat.mul_le_mul_right _ hw))
    _ = _ := by dsimp [n]; ring

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFramePairCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceCharge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Packed word count: six operands, three words per gate, query addresses, the
validity reference, and one address per output bit. -/
def packetWords (k u o b : ℕ) := 6+3*k+u+(o*b+1)

/-- The combined native charge of literal-stripe reads, packet staging and output gathering. -/
def ticks (k u o b W : ℕ) :=
  beginStripe.slots + packetWords k u o b*W*(copyStripeBit.slots+1)+1 +
    GeometryAdvicePrepare.stageTicks u k (packetWords k u o b) W + GeometryOutput.ticks o b

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Number of reserved geometry bits per processor, with at least one position
so that the stripe reader's Euclidean division is always defined. -/
def stripeWidth (bits r : ℕ) := max 1 (bits ⌈/⌉ r)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReferencePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The three consecutive parts of the physical advice packet. The frame extension
has one word for each field from 31 through 111 inclusive. -/
structure ReferencePacket (w d : ℕ) where
  /-- Header, gates and input addresses of the signed residue-entry routine. -/
  entry : List (Word w)
  /-- The 81 scalar words installed after the fixed boot frame. -/
  extension : Fin 81 → Word w
  /-- The chosen matrix-index coordinate H*. -/
  reference : Fin d → Bool

variable {w d : ℕ}

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

variable (S : SiteData R r reg k w a)

/-- Optional boot stripe before the shared geometry stripe. Its entries and the geometry
payload are serialized in row-major processor order. Each stripe is zero-padded. -/
def jointHead (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : List Bool)
    (proc addr : ℕ) : Bool :=
  let piece (s : GeometryAdvice.Stripe) (xs : List Bool) :=
    if s.offset ≤ addr ∧ addr < s.offset+s.width then xs[proc*s.width+(addr-s.offset)]?.getD false
    else false
  if addr < geom.offset then piece boot bootBits else piece geom geomBits

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open Packing.Directory

/-- The free suffix contains both public stripes and the private half-tail, in order. -/
structure JointRoom (D : Packing.Directory.Layout) (start a : ℕ) (boot geom : GeometryAdvice.Stripe) : Prop where
  /-- The actual padded literal has the directory width. -/
  literal : start+a = D.literal
  /-- Boot fields follow the parsed literal and its single distributed advice bit. -/
  bootStart : start ≤ boot.offset
  /-- The wider startup copy precedes the shared geometry description. -/
  bootEnd : boot.offset+boot.width ≤ geom.offset
  /-- All geometry bits precede the private half-tail. -/
  geomEnd : geom.offset+geom.width ≤ D.literal-D.literal/2

section Image
variable {D : Packing.Directory.Layout} {start a w team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

end Image

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "fields" => Wiring.processorFields (wiring P lib sites d link n e fit) u pin ext ib hb sb
local notation "region" => fun _ : ℕ => jointHead boot geom (bootBits u) (geomBits u)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Public site payloads and cable rows in stable name order. Each cable
holds a width, source address (true), and destination address (false). -/
abbrev Inputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  (Fin sites × FieldBit) ⊕ (Fin cables × (Fin w ⊕ (Bool × Fin k)))

/-- Joined endpoint records, retaining the original public arrays. -/
abbrev Outputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  Inputs FieldBit sites cables k w ⊕ ((Fin cables × Bool) × FieldBit)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Decoded big-endian address at one end of a public cable row. -/
def address (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool) : ℕ :=
  value (fun j => x (.inr (row, .inr (source,j))))

noncomputable def table [Fintype FieldBit] (row : Fin sites) (j : Fin (Fintype.card FieldBit)) :
    Expr (Inputs FieldBit sites cables k w) :=
  .input (.inl (row,(Fintype.equivFin FieldBit).symm j))

def request (q : Fin cables × Bool) (j : Fin k) : Expr (Inputs FieldBit sites cables k w) :=
  .input (.inr (q.1, .inr (q.2,j)))

/-- Join the dynamic source and target addresses of all cables against
the site array in one shared Boolean network. -/
noncomputable def join (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    Frame (Inputs FieldBit sites cables k w) (Outputs FieldBit sites cables k w) :=
  ((PackedLookup.lookup (layout (Fin sites) (Fin cables × Bool)) (Fin.castLEEmb fit)
    table request).select (fun qj : (Fin cables × Bool) × FieldBit =>
      (qj.1,Fintype.equivFin FieldBit qj.2))).withInput

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Padded layout endpoint addressed by a public row and a source/destination bit. -/
noncomputable def storedSite (i : Fin E) (source : Bool) : Fin S :=
  let L := Packing.Names.layout N rows dummy
  site (if source then L.src (rowSlot i) else L.dst (rowSlot i))

/-- Cable width read at a stable public name, including padding. -/
noncomputable def storedWidth (i : Fin E) : ℕ :=
  (Packing.Names.layout N rows dummy).width (rowSlot i)

/-- The actual live addresses and widths agree with the named padded network. -/
structure Represents (x : Inputs B S E k w → Bool) : Prop where
  /-- Both dynamic address words name the corresponding endpoints. -/
  addresses : ∀ i side, address x i side = (storedSite N site rows dummy i side).val
  /-- Width is read from its independent surviving cable column. -/
  widths : ∀ i, value (fun j => x (.inr (i,.inl j))) = storedWidth N rows dummy i

variable [Fintype B]

/-- Both joined endpoint payloads and the forwarded width of one public cable. -/
def JoinedRow (fit : S ≤ 2^k) (x : Inputs B S E k w → Bool) (i : Fin E)
    (src dst : Fin S) (width : ℕ) : Prop :=
  let y := (join B w fit).eval x
  (∀ b, y (.inr ((i,true),b)) = x (.inl (src,b))) ∧
    (∀ b, y (.inr ((i,false),b)) = x (.inl (dst,b))) ∧
    value (fun j => y (.inl (.inr (i,.inl j)))) = width

variable {x : Inputs B S E k w → Bool}

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduledSizes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- The actual §7 RAM address logarithm is controlled by the branch advice
scale even when the batch size is stretched exponential. -/
theorem logWidth_le_adviceScale (σ ρ : ℝ) (n : ℕ) :
    logWidth (stretch ρ n) n ≤ adviceScale σ ρ n + 1 := by
  let r := stretch ρ n
  have hlog : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  change logWidth r n ≤ _
  rw [hlog]
  refine (Nat.clog_le_of_le_pow (show 2*n*r ≤ 2^(1+n+Nat.clog 2 (r+1)) from ?_)).trans ?_
  · rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      ((Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _))
  · unfold adviceScale
    dsimp [r]
    omega

/-- A concrete schedule uses the source team count and exterior width,
logarithmic-power counter words, and the actual sorter and state-frame
wire names. Register count and all powers are fixed by the program. -/
noncomputable def physicalSchedule {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ) : StretchSchedule where
  σ := σ
  ρ := ρ
  positive := hσ
  separated := hσρ
  teamsPred n := teams α τ K n - 1
  link n := TeamScales.link (τ/5) (teams α τ K n) n
  word n := logWidth (stretch ρ n) n ^ wordDegree
  tally n := logWidth (stretch ρ n) n ^ tallyDegree
  multBits n := logWidth (stretch ρ n) n ^ multDegree
  Edge n := let r := stretch ρ n
            let w := logWidth r n ^ wordDegree
            Wires.Edge r reg w (Wires.sortExponent (block (τ/5) n)) (w+1)
  resources := by
    let d := max 1 (max wordDegree (max tallyDegree multDegree))
    refine ⟨4,d,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let M := adviceScale σ ρ n + 1
    have hM : 0 < M := Nat.succ_pos _
    have hlength : n < M := by dsimp [M,adviceScale]; omega
    have hnreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have htReal : (teams α τ K n : ℝ) ≤ n := (teams_le hK hn hτ hg).trans
      ((Real.rpow_le_rpow_of_exponent_le hnreal hα).trans_eq (Real.rpow_one _))
    have ht : teams α τ K n ≤ n := by exact_mod_cast htReal
    have hp (j : ℕ) (hj : j ≤ d) : logWidth (stretch ρ n) n ^ j ≤ M ^ d :=
      (Nat.pow_le_pow_left (logWidth_le_adviceScale σ ρ n) _).trans (Nat.pow_le_pow_right hM hj)
    have hw := hp wordDegree (by dsimp [d]; omega)
    have hcount := hp multDegree (by dsimp [d]; omega)
    have htot := hp tallyDegree (by dsimp [d]; omega)
    have hMp : M ≤ M^d := Nat.le_self_pow (by dsimp [d]; omega) _
    change teams α τ K n - 1 + 1 + _ + _ + _ ≤ 4*M^d
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverAddressCoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting.StackLanguage BorderVNP.StackFrame

/-- The binary modulus takes at most three bits per level and one additional bit. -/
theorem modulus_length (l : ℕ) : (7^l).bits.length ≤ 3*l+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  have h := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
  rw [← pow_mul] at h
  have hp : 0 < 2^(3*l) := by positivity
  omega

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckLookupFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

noncomputable def keyTest {σ : Type*} [Fintype σ] (key : σ → Bool) : Expr σ :=
  .not (Expr.disjoin (Finset.univ.toList.map fun i =>
    if key i then .not (.input i) else .input i))

theorem keyTest_eval {σ : Type*} [Fintype σ] (key x : σ → Bool) :
    (keyTest key).eval x = true ↔ x = key := by
  have mismatch (i : σ) :
      ((if key i then .not (.input i) else .input i : Expr σ).eval x = true) ↔ x i ≠ key i := by
    cases key i <;> cases hx : x i <;> simp [hx,Expr.eval]
  simp only [keyTest,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expr.eval_disjoin_true,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,mismatch,
    not_exists,not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem keyTest_size {σ : Type*} [Fintype σ] (key : σ → Bool) :
    (keyTest key).size ≤ 3*Fintype.card σ+2 := by
  unfold keyTest
  simp only [Expr.size]
  apply (Nat.add_le_add_right (Expr.size_disjoin_le _ 2 ?_) 1).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases key i <;> simp [Expr.size]

noncomputable def tableBit {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    Expr α := Expr.disjoin (Finset.univ.toList.map fun a => if table a j then .input a else .const false)

theorem tableBit_eval {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ)
    (hit : α → Bool) (a : α) (h : ∀ b, hit b = true ↔ b = a) :
    (tableBit table j).eval hit = table a j := by
  have term (b : α) :
      ((if table b j then .input b else .const false : Expr α).eval hit = true) ↔
        table b j = true ∧ b = a := by
    cases table b j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [tableBit,Expr.eval_disjoin_true,term]

theorem tableBit_size {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    (tableBit table j).size ≤ 2*Fintype.card α+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases table i j <;> rfl

/-- One shared equality test for each encoded key, followed by a table-bit
selection for each output. The gate bound is independent of the table contents. -/
theorem lookupFrame {α σ ρ : Type*} [Fintype α] [Fintype σ] [Fintype ρ]
    (encode : α → σ → Bool) (injective : Function.Injective encode) (table : α → ρ → Bool) :
    ∃ f : Frame σ ρ,
      f.size ≤ Fintype.card α * (3*Fintype.card σ+2) + Fintype.card ρ * (2*Fintype.card α+1) ∧
      ∀ a, f.eval (encode a) = table a := by
  let selectors := (Frame.initial (id : σ → σ)).step (fun a => keyTest (encode a))
  refine ⟨selectors.step (tableBit table), ?_, ?_⟩
  · have hs := Frame.step_size_le (Frame.initial id) (fun a => keyTest (encode a)) _
      (fun a => keyTest_size (encode a))
    exact (Frame.step_size_le selectors (tableBit table) _ (tableBit_size table)).trans
      (Nat.add_le_add_right (by simpa [selectors] using hs) _)
  · intro a
    have hi : (Frame.initial id).eval (encode a) = encode a := funext fun _ => by simp
    have he (b : α) : selectors.eval (encode a) b = true ↔ b = a := by
      dsimp only [selectors]
      rw [Frame.step_eval,hi,keyTest_eval,injective.eq_iff,eq_comm]
    funext j
    rw [Frame.step_eval,tableBit_eval table j _ a he]

/-- Boolean lookup of an arbitrary displacement at a fixed low level. All high-level
output bits share the same low-level key comparisons. -/
theorem offsetFrame (k l : ℕ) (offset : Deck k → Deck l) :
    ∃ f : Frame (Slots (width k)) (Slots (width l)),
      f.size ≤ Fintype.card (Deck k) * (9*width k + 2) +
        3*width l * (2*Fintype.card (Deck k) + 1) ∧
      ∀ x, f.eval (deckWires k x) = deckWires l (offset x) := by

  obtain ⟨f,hf,he⟩ := lookupFrame (deckWires k) (deckWires_injective k) (fun x => deckWires l (offset x))
  refine ⟨f,?_,he⟩
  simpa [Slots,mul_assoc,mul_comm,mul_left_comm] using hf

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

/-- Three computed operands of a sparse port. -/
structure PortCode (I : Type*) where
  /-- First bit of the port in the cell-local bank. -/
  base : WidthExpr I
  /-- Increment between the starts of consecutive copies. -/
  copyStride : WidthExpr I
  /-- Increment between adjacent lanes of a copy. -/
  laneStride : WidthExpr I

/-- The packet's two scalar operands and two ports of a compact feeder route. -/
structure RouteCode (I : Type*) where
  /-- Histogram letter served by this route. -/
  term : WidthExpr I
  /-- Number of one-copy lanes on this feeder. -/
  lanes : WidthExpr I
  /-- Port of the gathered exterior bundle. -/
  original : PortCode I
  /-- Port indexed by occurrence in the chosen subsequence. -/
  compact : PortCode I

/-- The four sparse record shapes with public arithmetic operands. -/
inductive RecordCode (I : Type*) where
  | zero (copies width : WidthExpr I) (p : PortCode I)
  | equal (copies width : WidthExpr I) (src dst : PortCode I)
  | box (id base copies stride : WidthExpr I)
  | profile (copies : WidthExpr I) (selector : PortCode I) (width : WidthExpr I)
      (hist : List (WidthExpr I)) (routes : List (RouteCode I))

variable {I : Type*} (x : I → ℕ)

/-- Read three computed words as a port in the owning cell's bank. -/
def PortCode.read (p : PortCode I) : Port := ⟨p.base.eval x,p.copyStride.eval x,p.laneStride.eval x⟩

/-- Read the compact routing rule assembled from its public words. -/
def RouteCode.read (r : RouteCode I) : Route :=
  ⟨r.term.eval x,r.lanes.eval x,r.original.read x,r.compact.read x⟩

/-- Actual record produced by a static row shape at these operand values. -/
def RecordCode.read : RecordCode I → Record
  | .zero n w p => .zero (n.eval x) (w.eval x) (p.read x)
  | .equal n w s t => .equal (n.eval x) (w.eval x) (s.read x) (t.read x)
  | .box i b n d => .box (i.eval x) (b.eval x) (n.eval x) (d.eval x)
  | .profile n s w h rs => .profile (n.eval x) (s.read x) (w.eval x) (h.map (WidthExpr.eval x)) (rs.map (RouteCode.read x))

def portWords (p : PortCode I) := [p.base,p.copyStride,p.laneStride]

def routeWords (r : RouteCode I) := [r.term,r.lanes] ++ portWords r.original ++ portWords r.compact

/-- The exact tagged wire representation before evaluation of the public operands. -/
def RecordCode.words : RecordCode I → List (WidthExpr I)
  | .zero n w p => [.const 0,n,w] ++ portWords p
  | .equal n w s t => [.const 1,n,w] ++ portWords s ++ portWords t
  | .box i b n d => [.const 2,i,b,n,d]
  | .profile n s w h rs =>
      [.const 3,n] ++ portWords s ++ [w] ++ (.const h.length :: h) ++
        (.const rs.length :: rs.flatMap routeWords)

/-- The static, flattened expressions for a length-prefixed record list. -/
def tape (rows : List (RecordCode I)) : List (WidthExpr I) :=
  .const rows.length :: rows.flatMap RecordCode.words

variable [Fintype I]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

def minimumExpr {D : ℕ} [NeZero D] : List (Fin D) → WidthExpr (Fin D)
  | [] => .field 0
  | i :: rest => .binary .minimum (.field i) (minimumExpr rest)

/-- Public expression for multiplication by a fixed small layout constant. -/
def scaleExpr {I : Type*} (i : I) : ℕ → WidthExpr I
  | 0 => .const 0
  | k+1 => .binary .add (scaleExpr i k) (.field i)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Count, direction-pool width, number of blocks, common seed width, and the selected
prefix for each direction in an old bin. -/
abbrev LocalWord (D : ℕ) := Fin 4 ⊕ Fin D

/-- Numerical values of the public words of the actual geometric allocator. -/
noncomputable def localWord {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    (N : Crossing.Network D P bits) {A : Type} (bin : N.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ) (a : A) : LocalWord D → ℕ :=
  Sum.elim ![count N bin a, count N bin a / D, blocks N bin perm m a, common N bin perm m a]
    (take N bin perm m a)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticTerminalCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- The physical template row of one of the two signed terminals on the given axis. -/
noncomputable def terminalCode (d : Fin D) (side : Bool) : Fin (Fintype.card (TemplateSite e)) :=
  Fintype.equivFin (TemplateSite e) (.inr (.inl (d,side)))

/-- The reserved rectangle's address at a dynamic seed number. -/
noncomputable def address (oldSites : ℕ) (d : Fin D) (side : Bool) (seed : ℕ) : ℕ :=
  oldSites + ((terminalCode e d side).val + Fintype.card (TemplateSite e) * seed)

noncomputable def expression (oldSites : ℕ) (d : Fin D) (side : Bool) : WidthExpr Unit :=
  .binary .add (.const (oldSites + (terminalCode e d side).val))
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e)))

/-- Number of word-expression nodes per signed terminal; it depends only on the fixed template. -/
def nodeBudget : ℕ := (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Copy count, box base, or one source/destination base of a strided equality. -/
abbrev Operand (d : ℕ) := Option (Option (Fin d × Bool))

variable {n : ℕ} (w : Fin n → ℕ)

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankRecordWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

/-- A selector spoke at the origin, or a selector, original, or feeder at a terminal. -/
abbrev Slice (D A : ℕ) := (Fin D × Bool) ⊕ (Unit ⊕ Unit ⊕ Fin A)

/-- Mutable address columns of a row of the fixed-stride local assignment bank. -/
inductive SliceColumn where | base | padBase | padWidth
  deriving DecidableEq

instance : Fintype SliceColumn :=
  ⟨{.base,.padBase,.padWidth},by intro c; cases c <;> simp⟩

/-- Pass-through count words, followed by the computed addresses of all sparse rows. -/
abbrev Header (D A : ℕ) := Option (Fin A) ⊕ (Slice D A × SliceColumn)

variable {D A : ℕ} (b : ℕ)

/-- The fixed number of lanes per copy in this physical slice. -/
def lanes : Slice D A → ℕ
  | .inl _ | .inr (.inl _) => Nat.clog 2 A
  | .inr (.inr _) => b

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Word ParseBatchSort VPVNP.VerifierNetwork Shortening Shortening.StaticRows

/-- The four word columns of a bank cable in the public directory. -/
inductive Column where
  | row | source | destination | width
  deriving DecidableEq

instance : Fintype Column :=
  ⟨{.row,.source,.destination,.width}, by intro c; cases c <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- Input field and fixed multiplier for a cable-width computation. The absent field
is the number of matched blocks; a present field is a particular histogram count. -/
def operand : TemplateEdge e → Option (Fin e.count) × ℕ
  | .inl _ => (none,Nat.clog 2 e.count)
  | .inr (.inl (a,_)) => (some a,m)
  | .inr (.inr ⟨a,z⟩) => (some a,(e.net a).width z)

variable {A : Type*} (seed : A → ℕ) (oldSites oldEdges : ℕ)

noncomputable def siteAddress (a : A) (v : TemplateSite e) : ℕ :=
  oldSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e) * seed a)

noncomputable def edgeAddress (a : A) (u : TemplateEdge e) : ℕ :=
  let r := oldEdges * (2*D+1)
  (r+r) + (r + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*seed a))

/-- The public name, endpoints and width of one bank edge. -/
noncomputable def read (a : A) (u : TemplateEdge e) (fields : Option (Fin e.count) → ℕ) : Column → ℕ
  | .row => edgeAddress e seed oldEdges a u
  | .source => siteAddress e seed oldSites a (templateSrc e u)
  | .destination => siteAddress e seed oldSites a (templateDst e u)
  | .width => templateWidth e (fields none) (fun t => fields (some t)) u

noncomputable def expression (a : A) (u : TemplateEdge e) : Column → WidthExpr (Option (Fin e.count))
  | .row => .const (edgeAddress e seed oldEdges a u)
  | .source => .const (siteAddress e seed oldSites a (templateSrc e u))
  | .destination => .const (siteAddress e seed oldSites a (templateDst e u))
  | .width => PoolCircuit.scaleExpr (operand e u).1 (operand e u).2

/-- Static bound for the arithmetic expression of each output column. -/
def nodeBudget (u : TemplateEdge e) : ℕ :=
  (PoolCircuit.scaleExpr (operand e u).1 (operand e u).2).nodes + 1

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamScales Filter Packing
open GeometryAdviceRate (stripeWidth packetWords)

/-- The large batch reads the small scalar packet from the single designated bit in
each processor. It needs no second wide boot stripe. -/
def emptyBoot (offset : ℕ) : GeometryAdvice.Stripe := ⟨offset,0,0,0⟩

/-- The shared geometry occupies at most one eighth of the literal starting at one
quarter. The dense pointer is independent of the bit positions in the input. -/
def geometryStripe (literal bits r dense words : ℕ) : GeometryAdvice.Stripe :=
  ⟨literal/4,stripeWidth bits r,dense,words⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAEvalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Public descriptor/geometry work at the chosen alphabet size. -/
noncomputable def publicWork (a : ℕ) (α : ℝ) (r n R : ℕ) : ℝ :=
  r*(n:ℝ)^(19/20:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10

/-- Per-team individual bit work and the finite-dimensional tables, with
their polynomial word-length overhead as in (8.3). -/
noncomputable def localWork (a D : ℕ) (α ξ : ℝ) (r n R : ℕ) : ℝ :=
  ((exterior ξ r n:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10) * (logWidth r n:ℝ)^D

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

/-- A fixed cleared motion acts on canonical deck-address wires at polynomial
cost in the running depth. Its finite low table is built into the program. -/
theorem motionDeck_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ d : ℕ, ∃ f : Frame (Slots (width (d+2*a))) (Slots (width d)),
      f.size ≤ C*(d+1)^e ∧ ∀ (hd : 1 ≤ d) (x : Deck (d+2*a)),
      f.eval (deckWires _ x) = deckWires _ (Cover.Frame.motionDeck hg hd x) := by
  obtain ⟨u,v,p,hp⟩ := Cover.Frame.motionDeck_bit_steps hg
  let wt : TimeBound := 30 * (TimeBound.variable + .const (2*a))
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro d
  let W := width (d+2*a)
  have hw : wt.eval (d+1) = W := by simp [wt,W,width]; omega
  let pre := codeWord (code (⟨d⟩ : Unary))
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let combined := f.subst (prependFrame W W pre)
  have hwidth : width d ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width d)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨combined.select pick, ?_, ?_⟩
  · have hs := hce d
    dsimp only at hs
    rw [hw] at hs
    have hh := hbudget (d+1) (by omega)
    simp only [budget,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,hw,
      TimeBound.eval_const,TimeBound.eval_pow,TimeBound.eval_variable] at hh
    simpa only [Frame.select_size,combined,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size W W pre) hs).trans hh
  · intro hd x
    obtain ⟨t,ht,he⟩ := hp d hd x
    have hx := Cover.Frame.motionDeck_input_length d a (deckAddress _ x).val
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by dsimp [W,width]; omega) ht
    have hpref := prependFrame_correct W W pre (word _ (deckAddress _ x).val) (word_length ..)
    funext i
    change ((f.subst (prependFrame W W pre)).select pick).eval (padded W _) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpref]
    exact congrFun hv (pick i)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckFrameOperations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

abbrev ModCoords := {m : ℕ // 0 < m} × BinaryCoords

theorem reduce_poly : Poly (fun z : ModCoords => Cover.Frame.lowCoords z.1.val z.2) := by
  have rem {f : ModCoords → ℕ} (hf : Poly f) : Poly (fun p => f p % p.1.val) :=
    modularRemainder_poly.comp (hf.pair Poly.fst)
  exact (rem (by fun_prop)).pair ((rem (by fun_prop)).pair ((rem (by fun_prop)).pair (rem (by fun_prop))))

theorem reduction_correct {k l : ℕ} (h : k ≤ l) (x : Deck l) :
    Cover.Frame.lowCoords (7^k) (binaryCoords l (deckAddress l x).val) =
      binaryCoords k (deckAddress k (deckReduction h x)).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  exact Cover.Frame.lowCoords_correct h v.val.val

/-- A polynomial number of shared gates, uniform over every shallower level,
projects a depth-`l` tile to its actual lower quotient. -/
theorem deckReduction_frames :
    ∃ C e : ℕ, ∀ (l k : ℕ) (h : k ≤ l), ∃ f : Frame (Slots (width l)) (Slots (width k)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires _ x) = deckWires _ (deckReduction h x) := by
  obtain ⟨p⟩ := reduce_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := budget.growth
  refine ⟨D,z,?_⟩
  intro l k h
  let W := 40*(l+1)
  let pre := codeWord (7^k).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width k ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width k)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [budget,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : ModCoords := (⟨7^k,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length k
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (Cover.Frame.lowCoords (7^k) (binaryCoords l X))) (pick i) at heval
    rw [reduction_correct h x] at heval
    exact heval

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverPlacedTileFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Polynomial gate bound for the actual relative-pattern placement, uniform over
arbitrary fixed displacements on the finite low-residue domain. -/
theorem placedTile_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (offset : Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (Slots (width (d+2*a+2*a))) (Slots (width (d+2*a))),
        f.size ≤ C*(d+1)^e ∧ ∀ x, f.eval (deckWires _ x) =
          deckWires _ (Cover.Frame.placedTile hg hd offset x) := by
  obtain ⟨M,m,hM⟩ := motionDeck_frames hg
  obtain ⟨R,r,hR⟩ := deckReduction_frames
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let k := 1+2*a
  let A := Fintype.card (Deck k)
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let deep : TimeBound := out + .const (2*a)
  let lookup : TimeBound := .const (A*(9*width k+2)) + .const (90*(2*A+1)) * out
  let bound : TimeBound := (.const M * out^m + (.const R * deep^r + lookup)) + .const U * out^u
  obtain ⟨C,e,_,_,hC⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd offset
  let l := d+2*a
  let z := l+2*a
  have hk : k ≤ z := by dsimp [k,z,l]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  obtain ⟨move,hm,hmove⟩ := hM l
  obtain ⟨low,hr,hlow⟩ := hR z k hk
  obtain ⟨table,ht,htable⟩ := offsetFrame k l offset
  obtain ⟨mul,hu,hmul⟩ := hU l
  let pair := Crossing.parallelFrame move (table.subst low)
  refine ⟨mul.subst pair, ?_, ?_⟩
  · have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hz : deep.eval (d+1) = z+1 := by simp [deep,ho,z]; omega
    have ht' : table.size ≤ lookup.eval (d+1) := by
      simp only [lookup,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,ho]
      exact ht.trans (by dsimp [width,A]; ring_nf; rfl)
    have h := Nat.add_le_add (Nat.add_le_add hm (Nat.add_le_add hr ht')) hu
    simp only [pair,Frame.subst_size,Crossing.parallelFrame_size]
    apply h.trans
    simpa only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,ho,hz]
      using hC (d+1) (by omega)
  · intro x
    have hpair : pair.eval (deckWires z x) = Sum.elim
        (deckWires l (Cover.Frame.motionDeck hg hl x))
        (deckWires l (offset (deckReduction hk x))) := by
      funext i
      cases i with
      | inl i => simpa only [pair,Crossing.parallelFrame_eval_inl,Sum.elim_inl] using congrFun (hmove hl x) i
      | inr i =>
        simp only [pair,Crossing.parallelFrame_eval_inr,Sum.elim_inr,Frame.subst_eval,hlow,htable]
    funext i
    rw [Frame.subst_eval,hpair]
    exact congrFun (hmul _ _) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Public sparse ID of each cable in the dense physical presentation. -/
noncomputable def densePublicRows : (denseLayout N rows).Edge ↪ Fin E :=
  (denseSlot N rows).symm.toEmbedding.trans rows

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenProfileCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Local sparse rows, including fixed ties to physical incident words. For a
paid site there is one staging equality per lane and one whole-cable tie per
incident bundle, including a zero-width bundle. Variable terminal hook rows are separate. -/
noncomputable def sparse : TemplateSite e → ℕ
  | .inl _ => 1 + 3*Fintype.card (Fin D × Bool)
  | .inr (.inl _) => (e.count+3) + (e.count+1)
  | .inr (.inr ⟨i,v⟩) =>
    let d := PaidBox.arity e i v
    d + 1 + Fintype.card (PaidBox.Bundle (e.net i) v)

noncomputable def multiplier : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Fintype.card (Fin D × Bool)
  | .inr (.inl _) => 2 * Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
  | .inr (.inr ⟨i,v⟩) => 1 + 2*PaidBox.arity e i v

/-- A common multiplier fixed by the paid identity, before any public branch
or tested output tile. -/
noncomputable def bound := (∑ v : TemplateSite e, sparse e v) + ∑ v : TemplateSite e, multiplier e v

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

/-- Site prefix, merged box ID, compiled paid-box operands and canonical cable bases. -/
abbrev Input (n d : ℕ) := Unit ⊕ Unit ⊕ Operand d ⊕ Fin n

variable {n : ℕ} (w : Fin n → ℕ)

abbrev I := Input n (∑ r, w r)

def off : WidthExpr (I w) := .field (.inl ())

def field (k : Operand (∑ r,w r)) : WidthExpr (I w) := .field (.inr (.inr (.inl k)))

def relative (k : Operand (∑ r,w r)) : WidthExpr (I w) := .binary .add (off w) (field w k)

def port (base : WidthExpr (I w)) (stride : ℕ) : PortCode (I w) := ⟨base,.const stride,.const 1⟩

def tie (r : Fin n) : RecordCode (I w) :=
  let base := .binary .add (off w) (PoolCircuit.scaleExpr (.inr (.inr (.inl none))) (start w r))
  .equal (field w none) (.const (w r)) (port w (.field (.inr (.inr (.inr r)))) (w r)) (port w base (w r))

/-- Complete fixed public record shape of one repeated paid-term bank site. -/
def rows : List (RecordCode (I w)) :=
  (List.ofFn (fun k : Fin (∑ r,w r) =>
    let r := (finSigmaFinEquiv (n := w)).symm k
    .equal (field w none) (.const 1) (port w (relative w (some (some (k,false)))) (w r.1))
      (port w (relative w (some (some (k,true)))) (∑ r,w r))) ++
    [.box (.field (.inr (.inl ()))) (relative w (some none)) (field w none) (.const (∑ r,w r))]) ++
    List.ofFn (tie w)

variable (x : I w → ℕ)

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word BankCircuit CellSparse Crossing.Profile.Cell

/-- The site offset, header operands, and bases of canonical physical bundles. -/
abbrev SiteInput (D A : ℕ) := Option (Header D A ⊕ Slice D A)

variable {D A : ℕ} (b : ℕ)

def header (h : Header D A) : WidthExpr (SiteInput D A) := .field (some (.inl h))

def count (i : Option (Fin A)) : WidthExpr (SiteInput D A) := header (.inl i)

def moved (r : Slice D A) (c : SliceColumn) : WidthExpr (SiteInput D A) :=
  .binary .add (.field none) (header (.inr (r,c)))

def aux (r : Slice D A) : PortCode (SiteInput D A) := ⟨moved r .base,.const (lanes b r),.const 1⟩

def phys (r : Slice D A) : PortCode (SiteInput D A) :=
  ⟨.field (some (.inr r)),.const (lanes b r),.const 1⟩

def zero (r : Slice D A) : RecordCode (SiteInput D A) :=
  .zero (.const 1) (header (.inr (r,.padWidth))) ⟨moved r .padBase,.const 0,.const 1⟩

def ties (i : Option (Fin A)) (r : Slice D A) : RecordCode (SiteInput D A) :=
  .equal (count i) (.const (lanes b r)) (phys b r) (aux b r)

noncomputable def ordered {R T : Type*} [Fintype R] (f : R → T) : List T :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

/-- Executable record templates at the origin, including the ties from the canonical spokes. -/
noncomputable def origin (first : Fin D × Bool) : List (RecordCode (SiteInput D A)) :=
  (.profile (count none) (aux b (.inl first)) (.const (Nat.clog 2 A)) (List.ofFn (fun a => count (some a))) [] ::
      ordered (fun u => .equal (count none) (.const (Nat.clog 2 A)) (aux b (.inl u)) (aux b (.inl first)))) ++
    ordered (fun u => zero (.inl u)) ++ ordered (fun u => ties b none (.inl u))

/-- Executable record templates at the terminal. Only the gathered original is filled
by the variable list of incoming cut-hook intervals. -/
noncomputable def terminal : List (RecordCode (SiteInput D A)) :=
  let original := aux b (.inr (.inr (.inl ())))
  let routes := List.ofFn fun a : Fin A =>
    (⟨.const a.val,.const b,original,aux b (.inr (.inr (.inr a)))⟩ : RouteCode (SiteInput D A))
  let head := RecordCode.profile (count none) (aux b (.inr (.inl ()))) (.const (Nat.clog 2 A))
    (List.ofFn (fun a => count (some a))) routes
  (head :: ordered (fun r => zero (.inr r))) ++
    (ties b none (.inr (.inl ())) :: List.ofFn (fun a => ties b (some a) (.inr (.inr (.inr a)))))

variable (x : SiteInput D A → ℕ)

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckInverseFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

abbrev Input := {m : ℕ // 0 < m} × BinaryCoords

def complement (m v : ℕ) := ((m : ℤ)-(v : ℤ)).natAbs % m

def conjugateCoords (p : Input) : BinaryCoords :=
  let x := p.2
  (x.1,complement p.1 x.2.1,complement p.1 x.2.2.1,complement p.1 x.2.2.2)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

/-- Directory words needed after the sorted split widths and inverse seed IDs are available. -/
inductive DirectoryWord | oldSrc | oldDst | span | seed | pad deriving DecidableEq
instance : Fintype DirectoryWord := ⟨{.oldSrc,.oldDst,.span,.seed,.pad}, by intro f; cases f <;> simp⟩

/-- Input block before computing the terminal-site identifiers. -/
abbrev DirectoryInput (w : ℕ) := Flag ⊕ (DirectoryWord × Fin w)

/-- All candidate rows in the three old-band rectangles, independent of the histogram. -/
abbrev Row (oldEdges D : ℕ) := Fin oldEdges × Band D × Fin 3

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The six row words after computing the two signed terminal names from the inverse seed ID. -/
noncomputable def expandWords (oldSites : ℕ) (axis : Fin D) (raw : DirectoryWord → ℕ) : Word → ℕ
  | .oldSrc => raw .oldSrc | .oldDst => raw .oldDst | .span => raw .span | .pad => raw .pad
  | .terminalPos => address e oldSites axis true (raw .seed)
  | .terminalNeg => address e oldSites axis false (raw .seed)

def expandPin {R : Type*} {w : ℕ} :
    R × Input w → (R × DirectoryInput w) ⊕ (R × Bool × Fin w)
  | (r,.inl f) => .inl (r,.inl f)
  | (r,.inr (.oldSrc,j)) => .inl (r,.inr (.oldSrc,j))
  | (r,.inr (.oldDst,j)) => .inl (r,.inr (.oldDst,j))
  | (r,.inr (.span,j)) => .inl (r,.inr (.span,j))
  | (r,.inr (.pad,j)) => .inl (r,.inr (.pad,j))
  | (r,.inr (.terminalPos,j)) => .inr (r,true,j)
  | (r,.inr (.terminalNeg,j)) => .inr (r,false,j)

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticOldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

/-- Physical span supplied by the cut stage on charged and frozen old cables. -/
noncomputable def emittedSpan (c : p.layout.Edge) (b : Band D) : ℕ :=
  match h : bin c with
  | none => (frozenDescriptor p.layout 0 c b).span
  | some a => (descriptor p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).span

/-- Source-stage correspondence for one candidate row. The seed operand is constrained only
for matched-prefix rows with an actual bin. The span is the preceding cut circuit's result. -/
structure DirectoryRepresents (r : Row nEdges D) (flag : Flag → Bool) (v : DirectoryWord → ℕ) : Prop where
  /-- Old record occupancy in the public rectangle. -/
  occupied : flag .occupied = true ↔ r.1 ∈ Set.range old
  /-- Each occupied old row carries its actual charge and orientation bits. -/
  flags : ∀ c, old c = r.1 → flag .charged = (bin c).isSome ∧ flag .positive = positive c
  /-- Old endpoint site names and retained bit count supplied to the mux. -/
  fields : ∀ c, old c = r.1 → v .oldSrc = (oldSite (p.layout.src c)).val ∧
    v .oldDst = (oldSite (p.layout.dst c)).val ∧ v .span = emittedSpan (m := m) p bin perm seed c r.2.1
  /-- Destination site for unused virtual rows. -/
  padding : v .pad =
    (siteRows e p oldSite seed (dummy (Packing.Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val
  /-- Inverting the public bin permutation recovers the seed number for either hook. -/
  seedNumber : ∀ c, old c = r.1 → ∀ d, r.2.1 = some (d,true) → ∀ a, bin c = some a →
    v .seed = (seed ((perm d).symm a)).val

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

/-- All band codes occur in the rectangle, including the tail at code zero. -/
noncomputable def bandEquiv (D : ℕ) : Band D ≃ Fin (2*D+1) :=
  Equiv.ofBijective (bandRow D) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(bandRow D).injective, by simp [Band,Nat.mul_comm,Nat.add_comm]⟩

def oldRect (n D : ℕ) : Serializer.Row n D ≃ (Fin 3 × (Fin n × Band D)) where
  toFun r := (r.2.2,r.1,r.2.1)
  invFun r := (r.2.1,r.2.2,r.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

/-- The cable pin permutation is fixed by the rectangle capacities and the seed numbering.
It is independent of the old occupancy, the current geometry, and the histogram branch. -/
noncomputable def candidateEquiv (n : ℕ) (seed : A ≃ Fin nSeeds) :
    Serializer.Row n D ⊕ (A × TemplateEdge e) ≃ Fin (edgeCapacity e n nSeeds) :=
  let old := (oldRect n D).trans (((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.refl (Fin n)).prodCongr (bandEquiv D)).trans finProdFinEquiv)).trans finProdFinEquiv)
  let bank := (seed.prodCongr (Fintype.equivFin (TemplateEdge e))).trans finProdFinEquiv
  ((old.sumCongr bank).trans finSumFinEquiv).trans (finCongr (by unfold edgeCapacity; ring))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- Look up the column of a bank cable in the actual sewn network. -/
noncomputable def physical (a : A) (u : TemplateEdge e) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  let edge : L.Edge := .inr (.inr ⟨a,u⟩)
  let sites := siteRows e p oldSite seed
  fun c => match c with
    | .row => (outputRows e p bin perm positive first q oldEdge seed edge).val
    | .source => (sites (L.src edge)).val
    | .destination => (sites (L.dst edge)).val
    | .width => L.width edge

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

/-- A next-stage input table together with the occupancy bit of every cable candidate. -/
abbrev Next (B : Type*) (s n w : ℕ) := Inputs B s n w w ⊕ Fin n

abbrev Wires (B A : Type*) (s n w : ℕ) :=
  (Fin s × B) ⊕ (Serializer.Row n D × Serializer.Output w) ⊕
    (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w) ⊕ Unit

/-- Bank serializer column read by the corresponding field of the complete cable table. -/
def bankColumn : Serializer.Column → Packing.BankCircuit.Column
  | .src => .source | .dst => .destination | .width => .width

def columnPin (r : Serializer.Row n D ⊕ (A × TemplateEdge e)) (col : Serializer.Column) (j : Fin w) :
    Wires e B A s n w :=
  r.elim (fun t => .inr (.inl (t,.inr (col,j)))) (fun t => .inr (.inr (.inl (t.1,t.2,bankColumn col,j))))

noncomputable def pin : Next B s (edgeCapacity e n nSeeds) w → Wires e B A s n w
  | .inl (.inl t) => .inl t
  | .inl (.inr (i,.inl j)) => columnPin e ((candidateEquiv e n seed).symm i) .width j
  | .inl (.inr (i,.inr (true,j))) => columnPin e ((candidateEquiv e n seed).symm i) .src j
  | .inl (.inr (i,.inr (false,j))) => columnPin e ((candidateEquiv e n seed).symm i) .dst j
  | .inr i => ((candidateEquiv e n seed).symm i).elim (fun r => .inr (.inl (r,.inl ()))) (fun _ => .inr (.inr (.inr ())))

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

noncomputable def present (σ : Type*) [Fintype σ] : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step fun _ => .const true

/-- Emit the site table, padded source and target IDs, widths, and occupancy as one Boolean frame.
All fully populated seed rectangles share a single constant occupancy gate. -/
noncomputable def merge : Frame σ (Next B s (edgeCapacity e n nSeeds) w) :=
  (parallelFrame sites (parallelFrame old (parallelFrame bank (present σ)))).select (pin e seed)

variable (x : σ → Bool)

/-- Pin of a width or endpoint ID in a complete public table. -/
def fieldPin {B : Type*} {s n w : ℕ} (i : Fin n) (col : Serializer.Column) (j : Fin w) : Inputs B s n w w :=
  match col with
  | .width => .inr (i,.inl j)
  | .src => .inr (i,.inr (true,j))
  | .dst => .inr (i,.inr (false,j))

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

def endpointExpr (D : ℕ) (b : Band D) (right : Bool) : WidthExpr (LocalWord D) :=
  let pool := Sum.inl 1
  match b, right with
  | none, false => scaleExpr pool D
  | none, true => .field (.inl 0)
  | some (i,true), false => scaleExpr pool i.val
  | some (i,false), true => scaleExpr pool (i.val+1)
  | some (i,_), _ => .binary .add (scaleExpr pool i.val) (.field (.inr i))

/-- Choose the left or right endpoint of the allocator's actual cut interval. -/
def bandEnd {D : ℕ} (c pool : ℕ) (take : Fin D → ℕ) (b : Band D) (right : Bool) : ℕ :=
  if right then (bandCuts c pool take b).2 else (bandCuts c pool take b).1

/-- Total number of arithmetic operations across the fixed one-bin cuts. -/
def endpointNodes (D : ℕ) : ℕ :=
  ∑ i : Band D × Bool, (endpointExpr D i.1 i.2).nodes

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- The combined gate count for compiling bin populations, their pool directories, all
band endpoints and one scatter of those endpoints back to every sparse old row. -/
def scatterCost (A U D C e k w : ℕ) : ℕ :=
  let n := A+U
  let sort := 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w
  sort + (2 + A*(C*(w+1)^e)) + 1 + A*(endpointNodes D*(100*(w+1)^2)) +
    (1 + Fintype.card (Band D × Bool) * sort)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDescriptorInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- The public sparse ID is retained when the real cables are relabeled by dense rank. -/
noncomputable def denseRows : (Names.denseLayout N slot).Edge ↪ Fin M :=
  (Names.denseSlot N slot).symm.toEmbedding.trans slot

/-- Both charged and frozen rows produce one actual cut descriptor in public ID order. -/
noncomputable def liveDescriptor [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)
    (names : A → ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  match hb : bin e with
  | none => frozenDescriptor L 0 c b
  | some a => descriptor L (denseBin N slot bin) perm m names
      (⟨c,by simpa [c,denseBin] using hb⟩ : {c // denseBin N slot bin c = some a}) b

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduleGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots VPVNP.BurstRAM
open GeometryAdviceRate (packetWords)

variable {pc m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- Physical geometry and stream for the 64-register, 32-argument evaluator. -/
def jointGeometryAt (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (E d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  ∀ V dB original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^d →
    (dB:ℝ) ≤ B*(logWidth r n:ℝ)^d → L.literal = literal α n →
    let W := logWidth r n^(E+1)
    let R := teams α τ copies n
    let start := freeStart P lib r W n
    let words := packetWords gates u o b
    let bits := words*W
    let stripe := geometryStripe L.literal bits r dense words
    SiteGeometry P lib α (τ/5) r n (R-1) W (Wires.sortExponent (block (τ/5) n)) ∧
      JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      dB ≤ L.literal/2 ∧ copies^epochs τ n*V*dB ≤ R*r*(L.literal/2)

/-- Uniformity in fixed program and library, with both chosen ahead of the input length. -/
def GeometryBudget (E d copies : ℕ) (α τ ω : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g),
      AdmissibleRange ω (jointGeometryAt P lib E d copies α τ A B)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLiveCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

abbrev Stage (σ : Type*) (D M w : ℕ) := σ ⊕ ((Fin M × Fin w) ⊕ (Fin M × (Band D × Bool) × Fin w))

def inputFormula {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : Expr (Stage σ D M w) :=
  let u := z.1.1
  let b := z.1.2
  let j := z.2.2
  let width := StatementCircuit.Expr.input (.inl (p.width u j))
  let active := StatementCircuit.Expr.input (.inl (p.active u))
  match z.2.1 with
  | .width => width
  | .start => .and active (.input (.inr (.inl (u,j))))
  | .lo => .and active (.input (.inr (.inr (u,(b,false),j))))
  | .hi => mux active (.input (.inr (.inr (u,(b,true),j))))
      (if b.isNone then width else .const false)

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOldDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Bit pins copied from the old site/edge table. Padding sites only enter virtual rows. -/
structure Columns (σ : Type*) (M D w : ℕ) where
  /-- True precisely when a sparse old ID carries a cable. -/
  occupied : Fin M → σ
  /-- Orientation of the old cable in the selected bin. -/
  positive : Fin M → σ
  /-- Stable names of its source and target sites. -/
  endpoint : Fin M → Bool → Fin w → σ
  /-- Stable destination site of a virtual slot. -/
  padding : Serializer.Row M D → Fin w → σ

abbrev Stage (σ : Type*) (M D w : ℕ) :=
  σ ⊕ (((Fin M × Band D) × CutCircuit.Result × Fin w) ⊕ (Fin M × Fin D × Fin w))

def select {σ : Type*} {M D k w : ℕ} [NeZero D] (p : PublicPopulation.Pins (Fin M) σ k w)
    (col : Columns σ M D w) (z : Serializer.Row M D × Serializer.DirectoryInput w) : Stage σ M D w :=
  let r := z.1
  match z.2 with
  | .inl .occupied => .inl (col.occupied r.1)
  | .inl .charged => .inl (p.active r.1)
  | .inl .positive => .inl (col.positive r.1)
  | .inr (.oldSrc,j) => .inl (col.endpoint r.1 true j)
  | .inr (.oldDst,j) => .inl (col.endpoint r.1 false j)
  | .inr (.pad,j) => .inl (col.padding r j)
  | .inr (.span,j) => .inr (.inl ((r.1,r.2.1),.span,j))
  | .inr (.seed,j) => .inr (.inr (r.1,r.2.1.elim 0 Prod.fst,j))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- A fixed multiplier bounds the word widths of every seed-bank cable at an accepted profile. -/
noncomputable def widthMultiplier : ℕ := 1 + ∑ u : TemplateEdge e, (BankCircuit.operand e u).2

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The actual joint histogram is the index of each chosen successor. -/
noncomputable def system : System k b A where
  choose n hn c := ⟨(F.step ⟨n,hn⟩ c).Index e,inferInstance,F.advance ⟨n,hn⟩ c⟩

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSuccessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

/-- Input to the successor serializer after interval cuts and the shared histogram computation. -/
abbrev Source (B A : Type*) (nSites nEdges nSeeds w : ℕ) :=
  (Fin (siteCapacity e nSites nSeeds) × B) ⊕ (Serializer.Row nEdges D × Serializer.DirectoryInput w) ⊕
    (A × Option (Fin e.count) × Fin w)

/-- The data consumed by the cable and bank serializers are the actual current-round outputs. -/
structure SourceData (x : Source e B A nSites nEdges nSeeds w → Bool) : Prop where
  /-- Cut, inverse-seed and old cable records at every physical candidate, including padding. -/
  directory : ∀ r, Serializer.DirectoryRepresents e p bin perm positive oldSite old seed.toEmbedding dummy r
    (fun t => x (.inr (.inl (r,.inl t))))
    (fun t => value (fun j => x (.inr (.inl (r,.inr (t,j)))) ))
  /-- Matched block count and multiplicities of every term in the branch histogram. -/
  histogram : ∀ a (i : Option (Fin e.count)), value (fun j => x (.inr (.inr (a,i,j)))) =
    i.elim (blocks p.layout bin perm m a) (q a).val
  /-- All emitted bank cable widths fit in the width field. -/
  bankWidths : ∀ a u, Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u .width < 2^w

/-- Complete correspondence between the compiled successor table and the sewn pack. -/
structure Result (x : Source e B A nSites nEdges nSeeds w → Bool)
    (y : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w → Bool) : Prop where
  /-- Old and new site records have their prescribed public data. -/
  sites : ∀ z, y (.inl (.inl z)) = x (.inl z)
  /-- Endpoint words and widths are correct at every cable number, including holes. -/
  rows : PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
    (outputRows e p bin perm positive first q old seed.toEmbedding) dummy (y ∘ Sum.inl)
  /-- The enable bit agrees with physical cable presence independently of its width. -/
  occupied : ∀ i, y (.inr i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding)

/-- Gate budget of the combined serializer, after sharing its incoming table. -/
def cost (nEdges nSeeds w : ℕ) : ℕ :=
  3 + nEdges*(2*D+1)*3 * (2*StaticTerminalCircuit.nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) +
    nSeeds * (4 * (∑ u : TemplateEdge e, Packing.BankCircuit.nodeBudget e u) * (100*(w+1)^2))

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The concrete record-emitting tape and its operand type at each seed site. -/
noncomputable def format (first : Fin D × Bool) : TemplateSite e → Σ I : Type, List (RecordCode I)
  | .inl _ => ⟨SiteInput D e.count,origin m first⟩
  | .inr (.inl _) => ⟨SiteInput D e.count,terminal m⟩
  | .inr (.inr ⟨i,v⟩) =>
    let w := PaidBox.widths (e.net i) v
    ⟨Paid.Input (Fintype.card (PaidBox.Bundle (e.net i) v)) (∑ r,w r), Paid.rows w⟩

noncomputable def metadataSize : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr ⟨i,v⟩) => 2 + (3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v))

/-- Length-prefixed public records and one-copy box metadata at a single site. -/
noncomputable def wordCount (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  (tape (format e first v).2).length + metadataSize e v

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog PreparedBins PackMotions
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Integral name of the tile containing a lifted point. -/
noncomputable def origin (x : HyperbolicHost I) : I → gamma 1 := (toTile x)⁻¹

/-- The integral tile displacement of the destination relative to the source. -/
noncomputable def displacement (s : SegmentType I) : I → gamma 1 :=
  (origin s.ends.1)⁻¹ * origin s.ends.2

/-- The fixed low-level table key of an oriented catalog segment. -/
noncomputable def key (k : ℕ) (s : SegmentType I) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (normalize s.ends.1,normalize s.ends.2,fun i => (displacement s i : Deck k))

/-- Key computed on the public records of a source and a destination site. -/
noncomputable def endpointKey {k d : ℕ} (hk : k ≤ d+1) (x y : SurfaceHost I (d+1)) :
    HyperbolicHost I × HyperbolicHost I × (I → Deck k) :=
  (relative d x,relative d y,fun i => deckReduction hk ((productAddress d x i)⁻¹ * productAddress d y i))

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Finite table entry at a normalized endpoint and low-displacement key. -/
noncomputable def lookup (k : ℕ) (u : HyperbolicHost (Cube D) × HyperbolicHost (Cube D) ×
    (Cube D → Deck k)) : Option B.types :=
  if hm : ∃ s : B.types, key k s.val = u then some hm.choose else none

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- One endpoint's normalized site index and product deck address. -/
abbrev FieldBit (Site I : Type*) (l : ℕ) := Site ⊕ I × Slots (width l)

/-- Two public endpoint rows in the stable cable orientation. -/
def pairInput {Site I : Type*} [DecidableEq Site] (l : ℕ) (a b : Site) (x y : I → Deck l) :
    Bool × FieldBit Site I l → Bool := fun z =>
  if z.1 then z.2.elim (fun u => decide (u=a)) (fun i => deckWires l (x i.1) i.2)
  else z.2.elim (fun u => decide (u=b)) (fun i => deckWires l (y i.1) i.2)

def jointTag {Site I : Type*} (l : ℕ) (u : Site × Site) :
    Expr (Bool × FieldBit Site I l) :=
  .and (.input (true,.inl u.1)) (.input (false,.inl u.2))

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Physical site row in the finite catalog and deck-wire representation. -/
noncomputable def siteBits {d : ℕ} (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) :
    FieldBit (↥S) (Cube D) (d+1) → Bool :=
  Sum.elim (fun u => decide (u=(⟨relative d x,hx⟩ : ↥S)))
    (fun z => deckWires (d+1) (productAddress d x z.1) z.2)

/-- Exactly the two wiresets obtained by following an old cable's source and destination IDs. -/
noncomputable def endpointBits {d : ℕ} (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) : Bool × FieldBit (↥S) (Cube D) (d+1) → Bool :=
  pairInput (d+1) (⟨relative d x,hx⟩ : ↥S) ⟨relative d y,hy⟩ (productAddress d x) (productAddress d y)

/-- The output row has no tag for a coincident cable and has precisely one
distance-realizing catalog tag for every positive-length short cable. -/
def TypeRow (d : ℕ) (f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types) : Prop :=
  (∀ (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S),
    f.eval (endpointBits x x hx hx) = fun _ => false) ∧
  ∀ (x y : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) (hy : relative d y ∈ S),
    x ≠ y → dist x y ≤ 2*h → ∃ t : B.types, Realizes x y t.val.ends ∧
      f.eval (endpointBits x y hx hy) = fun u => decide (u=t)

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- The two canonically encoded site payloads of an actual edge in one of the packs. -/
noncomputable def cableBits (i : Fin copies) (e : (input i).layout.Edge) :=
  endpointBits (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e))
    (catalogued i _) (catalogued i _)

/-- The enabled wire tests the original charge and the existence of a type bit.
The circuit shares its type outputs with the following motion table. -/
noncomputable def enabledExpr {T : Type*} [Fintype T] {X : Type*} :
    Expr ((Unit ⊕ X) ⊕ T) :=
  .and (.input (.inl (.inl ()))) (Expr.disjoin (Finset.univ.toList.map fun t : T => .input (.inr t)))

/-- Forward the type mask and compute one public activity bit from its presence. -/
noncomputable def markRow {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    Frame (Unit ⊕ X) (Unit ⊕ T) :=
  let typed := (f.subst (Frame.initial Sum.inr)).withInput
  let mark := (Frame.initial id).step fun _ : Unit => enabledExpr (T := T) (X := X)
  (parallelFrame mark (Frame.initial Sum.inr)).subst typed

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

namespace Directory

/-- Nodes in the public wiring fragments before adding the final terminator. -/
def recordNodes (rs : List Record) := rs.length + (rs.map Record.guardMassBound).sum

end Directory

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The contribution of a seed site to the full private metadata matrix mass. -/
noncomputable def stored : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨a,v⟩) => 1 + (PaidBox.arity e a v+1)*(2^(PaidBox.arity e a v)+1)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankMergeCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Exact static guard charge of a site's frozen record tape. -/
noncomputable def guardNodes (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  Directory.recordNodes ((format e first v).2.map (RecordCode.read (fun _ => 0)))

/-- One-copy factor sweep size at the paid sites; origin and terminal profiles
have no private factor sweeps. -/
noncomputable def sweepNodes : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨i,v⟩) =>
    5 + 10000*((PaidBox.arity e i v+1)*(2^(PaidBox.arity e i v)+1))

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed contribution of a complete seed packet, its stored one-copy table,
its public record syntax and its resolved one-copy factor sweep. -/
noncomputable def staticLoad (first : Fin D × Bool) (v : TemplateSite e) :=
  wordCount e first v + guardNodes e first v + stored e v + sweepNodes e v

noncomputable def templateBound := ∑ u : Fin D × Bool, ∑ v : TemplateSite e, staticLoad e u v

/-- Fixed per-epoch multiplier for all guard, table, staging and visit costs.
It is chosen before the field-valued packs, selected profile and tile test. -/
noncomputable def loadMultiplier := 1 + 1100 + templateBound e + (1 + BankCharges.bound e)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPhysicalCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Physical

open Shortening Shortening.Adaptive Packing BankCircuit Crossing Cover VPVNP.VerifierNetwork
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Absolute addresses of the canonical seed bins at this physical round. -/
abbrev Seed (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ) (i : Fin b) :=
  (I → Deck (depth (i.val+1)+1)) × B i

/-- Public relative bin labels, extended by an empty type beyond the prepared stages. -/
def RelativeAt {b : ℕ} (B : Fin b → Type) (j : ℕ) : Type :=
  if h : j < b then B ⟨j,h⟩ else Empty

instance relativeFintype {b : ℕ} (B : Fin b → Type) [∀ i, Fintype (B i)] (j : ℕ) :
    Fintype (RelativeAt B j) := by unfold RelativeAt; split <;> infer_instance

def relativeEquiv (i : Fin b) : RelativeAt B i.val ≃ B i :=
  Equiv.cast (dite_eq_left i.isLt)

/-- All guess pins of one node, with the count of terms fixed by the paid identity. -/
abbrev Pin (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ)
    (terms : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ((I → Deck (depth (j+1)+1)) × RelativeAt B j) × Fin terms × Fin (w j)

/-- Static bit address of one physical seed's term-count word. -/
def guessPin (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i) (t : Fin e.count)
    (l : Fin (w i.val)) : Pin I B depth e.count w i.val :=
  ((a.1,(relativeEquiv i).symm a.2),t,l)

/-- Physical stage pins and finite-round history pins differ only by the
extension of the relative-bin family outside the prepared depth. -/
def pinEquiv (w : ℕ → ℕ) (i : Fin b) :
    (Seed I B depth i × Fin e.count × Fin (w i.val)) ≃ Pin I B depth e.count w i.val :=
  ((Equiv.refl _).prodCongr (relativeEquiv i).symm).prodCongr (Equiv.refl _)

/-- Uncurrying the static public pins recovers the exact histogram words
checked by the bank circuit. -/
def fields (w : ℕ → ℕ) (i : Fin b) :
    (Pin I B depth e.count w i.val → Bool) ≃ HistogramBits e (A := Seed I B depth i) (w i.val) where
  toFun x a t l := x (guessPin (e := e) w i a t l)
  invFun x j := x (j.1.1,relativeEquiv i j.1.2) j.2.1 j.2.2
  left_inv x := by funext ⟨⟨a,s⟩,t,l⟩; simp [guessPin]
  right_inv x := by funext ⟨a,s⟩ t l; simp [guessPin]

end PackedHistoryCircuit.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- Depth of the rounded site table after the indicated epoch. -/
def terminalDepth (start epoch : ℕ) :=
  start - Levels.totalDrop word last * (epoch+1)

/-- Congruence level of the seed directory at one combining node. -/
def seedDepth (start epoch : ℕ) (j : Fin rounds) :=
  Levels.level word (terminalDepth word last start epoch) last (j.val+1)+1

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCatalogEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Filter Topology PlacedStep
open scoped Classical

variable {I P : Type} [Fintype I] {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- The actual cover depths of the entire prepared path starting at the
specified high level, including a last word reserved for the site motion. -/
def depths (last high : ℕ) : ℕ → ℕ :=
  let word := fun i => (path.pattern i).word
  Levels.level word (high - Levels.totalDrop word last) last

/-- Actual admissible public states on the chosen path of quotient levels. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Port k P j) (width bits k j) K I (path.depths last high j) //
    Catalog.PlacedAt (path.catalog j) hCap p}

end StagePath

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- Every sorted interval allocator can represent its matched block count in its public word. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, (F.stage i c).matched a < 2^w i.val

/-- An accepted histogram on the sorted physical source names precisely one attained term. -/
noncomputable def indices (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (F.stage i c).matched u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (F.stage i c).matched (room i c)

/-- The fixed-slot local encoder of the dense-before-cut system. -/
noncomputable def codec (room : F.Fits w) : Codec F.system (Pin I B depth e.count w) where
  word j h c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm
    ((F.indices room ⟨j,h⟩ c).symm q).val
  injective j h c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm.injective.comp
    (Subtype.val_injective.comp (F.indices room ⟨j,h⟩ c).symm.injective)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSegmentJoin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

/-- Stable public cable charge flags together with the original site/cable arrays. -/
abbrev Raw (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Inputs Data V E k w

/-- Joined site fields and the original stable charge flags. -/
abbrev Expanded (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Outputs Data V E k w

/-- Output wires for all actual or reserved rows, with the complete expanded input. -/
abbrev Classified (Data T : Type*) (V E k w : ℕ) :=
  Expanded Data V E k w ⊕ Fin E × (Unit ⊕ T)

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- One shared endpoint lookup, with the charge flags forwarded to every local row. -/
noncomputable def expand (Data : Type*) [Fintype Data] {V E k : ℕ} (w : ℕ) (fit : V ≤ 2^k) :
    Frame (Raw Data V E k w) (Expanded Data V E k w) :=
  parallelFrame (Frame.initial Sum.inl) ((PublicEndpoints.join Data w fit).subst (Frame.initial Sum.inr))

/-- Projection from the batched public join to the ordered pair of endpoint records.
Other site fields, including private table pointers, remain in the expanded output. -/
def pairAt (field : X → Data) (i : Fin E) (z : Bool × X) : Expanded Data V E k w :=
  .inr (.inr ((i,z.1),field z.2))

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeJoined
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Correspondence to the sparse type reader's exact site payload, padded
cable directory and occupancy bit on every stable row. -/
structure GeometryTable (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (y : Next B V E w → Bool) : Prop where
  /-- Every quotient site is in the fixed successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- Addresses and widths of all rows, occupied and padded. -/
  names : PublicEndpoints.Represents N sites rows dummy (y ∘ Sum.inl)
  /-- Cable row occupancy is independent of its width or charge. -/
  occupied : ∀ r, y (.inr r) = true ↔ r ∈ Set.range rows
  /-- Actual site fields in the next-stage reader's wire order. -/
  payload : ∀ v j, y (.inl (.inl (sites v,field j))) = siteBits (pos v) (valid v) j

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative
open VPVNP.VerifierNetwork ParseBatchSort ParseBatchVerifier BankCircuit
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {σ : Type*} [Fintype σ]
variable {M nSites nSeeds k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
variable (col : Columns σ M D w) (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds)
variable {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K)
variable (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
variable (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M)
variable (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A)

omit [Fintype σ] in
/-- Meaning of the old endpoint pins and moved bin rows. These data precede the cut pass.
The capacity is for the actual populations, uniformly across every possible next profile. -/
structure Ready (x : σ → Bool) : Prop where
  /-- Live charged rows and their decoded bin addresses. -/
  population : PublicPopulation.Represents p pack.layout bin slot code x
  /-- Fixed-multiplier population bound, covering the largest paid template cable. -/
  room : ∀ a, widthMultiplier e * count pack.layout bin a < 2^w
  /-- Old widths are available on uncharged cables too. -/
  widths : ∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c
  /-- Stable occupied flags from the prior directory. -/
  occupied : ∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot
  /-- The same orientation as the chosen geometric labeling. -/
  orientation : ∀ c, x (col.positive (slot c)) = positive c
  /-- Both old endpoint pointers. -/
  endpoints : ∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
    value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val
  /-- Padding pointers are only read for unused virtual output slots. -/
  padding : ∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
    (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val

noncomputable def allChecks (A : Type*) [Fintype A] : Frame A Unit :=
  (Frame.initial id).step (fun _ => every (fun i => .input ((Fintype.equivFin A).symm i)))

/-- Gate bound of the old directory, the independently computed matched size and the profile
tests, all charged by sparse rows and legal seed bins. -/
def roundSourceCost (A D M k w C E C' E' terms offsetCost countCost : ℕ) : ℕ :=
  offsetCost + PoolCircuit.scatterCost A M D C E k w + M*Fintype.card (Band D)*(48*w) +
    1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
    (1+D*(2*(A+M+1)*PublicPopulation.laneCost (Nat.clog 2 (A+M)) k w)) +
    (countCost+2+A*(C'*(w+1)^E')) + (1+A*guardBudget terms w) + (2*A+1)

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRetainedLoadStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover Epoch SeedIntervals CombiningStep Packing
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior records on retained input sites of this particular output histogram. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPrior e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => prior v.1 v.2)

/-- Retained private data and the new term-table uses in this output histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPayload e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => payload v.1 v.2)

/-- Output cost in the actual tile containing each site, in descriptor or expanded mode. -/
noncomputable def resultLocalRecords (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) : ℕ :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

end Shortening.PlacedStep

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed PackMotions CombiningStep Packing
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (e : PaidIdentity K D m)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Use the installed physical layout and local tables at the final physical node. -/
noncomputable def executed : (n : ℕ) → (F.system.layer n).Name →
    PlacedPack D (Port k P n) (width bits k n) K I (depth n)
  | 0, z => view 0 z
  | j+1, z => (F.step ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i))).result e z.2.2

/-- Attained terminal profiles for the original flat input tuple. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- Actual final placed network of an attained terminal profile. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (x : F.Hist flat) :=
  F.executed b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- Integral routes on the ordinary flat external port list of this site pack. -/
noncomputable def flatten : SiteRoutes (flattenPack b p) I d L where
  origin := s.origin
  active := s.active
  step := s.step
  aligned := s.aligned

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicEndpoints.Successor Packing DirectoryCircuit
open scoped Classical

variable {D m V E nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (rows : pack.layout.Edge ↪ Fin E)
    (oldDummy : Fin E → pack.layout.Site) {A : Type} [Fintype A] (seed : A ≃ Fin nSeeds)

noncomputable def publicOrdinal (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Chosen physical dummy site for every reserved successor cable slot. -/
noncomputable def nextDummy (i : Fin (edgeCapacity e E nSeeds)) : SiteShape e (densePack pack rows) A :=
  match (candidateEquiv e E seed).symm (publicOrdinal _ i) with
  | .inl r => .inl ((Names.layout pack.layout rows oldDummy).src (Names.rowSlot r.1))
  | .inr (a,u) => .inr ⟨a,templateSrc e u⟩

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Crossing SeedIntervals StaticRows PublicEndpoints PublicPopulation Packing DirectoryCircuit
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {σ Data : Type*} {E V k w D : ℕ}

/-- Saved wires, numeric bin bits and the shared positive-orientation literal. -/
abbrev Table (σ : Type*) (E k : ℕ) := (σ ⊕ Fin E × Fin k) ⊕ Unit

/-- Attach the true orientation bit after the stable key table. -/
noncomputable def withOrientation [Fintype σ] (keys : Frame σ (σ ⊕ Fin E × Fin k)) : Frame σ (Table σ E k) :=
  (((Frame.initial (id : σ ⊕ Fin E × Fin k → σ ⊕ Fin E × Fin k)).step fun _ : Unit => .const true).withInput).subst keys

/-- Operand wires of the public population contract, using the old raw width column. -/
def populationPins (live : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) :
    Pins (Fin E) (Table σ E k) k w where
  active u := .inl (.inl (live u))
  key u j := .inl (.inr (u,j))
  width u j := .inl (.inl (raw (.inr (u,.inl j))))

/-- Occupancy, signed orientation, source, destination, and padding operands
for the exact old interval directory. -/
def columns (occ : Fin E → σ) (raw : PublicEndpoints.Inputs Data V E w w → σ) : Columns (Table σ E k) E D w where
  occupied u := .inl (.inl (occ u))
  positive _ := .inr ()
  endpoint u s j := .inl (.inl (raw (.inr (u,.inr (s,j)))))
  padding r j := .inl (.inl (raw (.inr (r.1,.inr (true,j)))))

variable {m nSeeds : ℕ} {K : Type*} [Field K] [NeZero D] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (oldSite : pack.layout.Site ↪ Fin V)
    (rows : pack.layout.Edge ↪ Fin E) (oldDummy : Fin E → pack.layout.Site)
    {A : Type} [Fintype A] (bin : pack.layout.Edge → Option A)
    (seed : A ≃ Fin nSeeds) (code : A ↪ Fin (2^k))

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPreBatchSample
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments
open scoped Classical

variable {D n m q copies d lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {M : Type} [DecidableEq M] (index : M ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Relative site pattern used by this prepared segment catalog. -/
noncomputable abbrev sitePattern := publicPattern (fun t : B.types => t.val.radius) B.chart n

/-- The finite selector's candidate index in the site's canonical motion ordering. -/
noncomputable def candidateIndex : M ≃ Fin (sitePattern (n := n) B).moves :=
  index.trans (publicMoveCode (fun t : B.types => t.val.radius) B.chart n)

/-- Reading the selected candidate from the whole-pack sample uses the selector's own ordering. -/
noncomputable def sampledChoice {l : ℕ} (s : PackSample (lattice 1) elliptic (Cube D) l n) : M :=
  index.symm (s.1,s.2.1)

/-- Reindexing a quotient name changes only the expression for its integer depth. -/
def deckCast {a b : ℕ} (h : a=b) (x : Deck a) : Deck b := h ▸ x

variable [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1+2*n))
variable (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
variable (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeCharged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Exact row contract for the next geometric classifier. Holes have false
charge, width zero, and a duplicate endpoint pointing at their reserved site. -/
structure SegmentReady (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (mask : N.Edge → Bool) (x : Raw B V E w w → Bool) : Prop where
  /-- Every site belongs to the successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- The real stable pointer and width fields, including padding. -/
  names : PublicEndpoints.Represents N sites rows dummy (x ∘ Sum.inr)
  /-- The queried site payload is in the classifier's exact factor order. -/
  payload : ∀ v j, x (.inr (.inl (sites v,field j))) = siteBits (pos v) (valid v) j
  /-- The real post-mask is forwarded on every occupied cable. -/
  charge : ∀ z, x (.inl (rows z)) = mask z
  /-- Empty reserved cable numbers have a false charge. -/
  hole : ∀ i, i ∉ Set.range rows → x (.inl i) = false

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Uniform numbering of one rectangular row block per child. -/
def flat (i : Fin copies) (r : Fin V) : Fin (copies*V) := finProdFinEquiv (i,r)

/-- All columns read by a parallel merge. The pointer statement applies to
every well-sized address, including those on reserved hole records. -/
structure MergeRows (f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) : Prop where
  /-- Every public bit at every site is passed through, including any auxiliary payload columns. -/
  site : ∀ x i r j, f.eval x (.inr (.inl (flat i r,j))) = x (i,.inr (.inl (r,j)))
  /-- The child charge bits pass through at the corresponding global cable names. -/
  mask : ∀ x i r, f.eval x (.inl (flat i r)) = x (i,.inl r)
  /-- The complete width words pass through bit by bit. -/
  width : ∀ x i r j, f.eval x (.inr (.inr (flat i r,.inl j))) = x (i,.inr (.inr (r,.inl j)))
  /-- A well-sized endpoint address is translated to its child's site rectangle. -/
  address : ∀ x i r side,
    let ptr := PublicEndpoints.address (fun j => x (i,.inr j)) r side
    ptr + V*i.val < 2^w →
      PublicEndpoints.address ((f.eval x) ∘ Sum.inr) (flat i r) side = ptr + V*i.val

def plus (a : ℕ) : WidthExpr Unit := .binary .add (.field ()) (.const a)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Stable names for a sigma family of site or cable records. -/
def parallelName {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V) :
    (Σ i, X i) ↪ Fin (copies*V) where
  toFun z := flat z.1 (names z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := finProdFinEquiv.injective eq
    obtain rfl : i=j := congrArg Prod.fst h
    obtain rfl : x=y := (names i).injective (congrArg Prod.snd h)
    rfl

noncomputable def slotNumber (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Reserved site of the global padded slot. Undo the global slot permutation
before reading the child, then apply the local slot permutation. -/
noncomputable def parallelDummy {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (r : Fin (copies*E)) : Σ i, X i :=
  let z := finProdFinEquiv.symm (slotNumber _ r)
  ⟨z.1,dummy z.1 (rowSlot z.2)⟩

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCheckedGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit Epoch Catalog Cover Cover.AddressCircuit
open scoped Classical

/-- Share a checked cable/record computation across the physical successor and the final flag. -/
noncomputable def physicalPass {σ Geo Fields Out : Type*} [Fintype σ] [Fintype Geo] [Fintype Fields] [Fintype Out]
    (geo : Frame σ Geo) (fields : Frame σ (Fields ⊕ Unit)) (succ : Frame (Geo ⊕ Fields) Out) :
    Frame σ (Out ⊕ Unit) :=
  let raw := parallelFrame geo fields
  let next := succ.subst (Frame.initial (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) :
    Geo ⊕ Fields → Geo ⊕ (Fields ⊕ Unit)))
  (parallelFrame next (Frame.initial (Sum.inr ∘ Sum.inr))).subst raw

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
variable (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
variable (S : Finset (HyperbolicHost (Cube D)))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledPhysicalSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

noncomputable def nativeVolume (D l : ℕ) := Fintype.card (Cube D → Deck l)

open scoped BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Epoch Crossing Adaptive
open scoped Classical

variable {D m k b d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P B : Type} [Fintype I]
    [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- A uniform bound on descriptor count and expanded weight at every
output tile, for arbitrary input site data on this exact chosen step. -/
def PlacedStep.RecordFactor (s : PlacedStep m B d' child) (e : PaidIdentity K D m) (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1 + s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

namespace Adaptive

variable {e : PaidIdentity K D m} {hCap hSaving ν : ℝ} {S : Finset (HyperbolicHost I)}

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- Concrete embeddings of the physical layout into a pair of reserved row arrays. -/
structure Rows (s : Shape) (N : Network D P bits) where
  /-- Stable site row. -/
  site : N.Site ↪ Fin s.sites
  /-- Stable cable row, including space for unused IDs. -/
  edge : N.Edge ↪ Fin s.edges

namespace Rows

variable {s : Shape} {N : Network D P bits}

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The actual directed-neighbor public rectangle. -/
def gridShape (tiles directions : ℕ) : Shape := ⟨tiles,tiles*directions⟩

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

/-- The public site and cable addresses and the site reserved for each virtual row. -/
structure Directory (p : PlacedPack D P bits K (Cube D) lev) (V E : ℕ) where
  /-- Injective site names in the prepared rectangle. -/
  sites : p.pack.layout.Site ↪ Fin V
  /-- Injective cable names in the prepared rectangle. -/
  cables : p.pack.layout.Edge ↪ Fin E
  /-- Site used by the dummy loop at each vacant cable slot. -/
  dummy : Fin E → p.pack.layout.Site

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The charged geometry and the independently readable presence column of a stored pack. -/
structure Reads (x : Fin E ⊕ Raw Data V E w w → Bool) : Prop where
  /-- Catalog membership, exact site payload, pointers, widths and charge for the next classifier. -/
  geometry : SegmentReady S p.pack.layout a.sites a.cables a.dummy p.site field p.charged (x ∘ Sum.inr)
  /-- Presence is read independently of charge and width. -/
  present : ∀ j, x (.inl j) = true ↔ j ∈ Set.range a.cables

/-- The same physical rows after saving the pack in dense cable order. -/
noncomputable def dense : Directory (p.dense a.cables) V E :=
  ⟨a.sites,PublicEndpoints.densePublicRows p.pack.layout a.cables,a.dummy⟩

end Directory

noncomputable def sewnRows {D m nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K]
    {P A : Type} [Fintype A] {bits : P → ℕ} (e : PaidIdentity K D m) (N : Pack D P bits K)
    (label : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (orient : N.layout.Edge → Bool)
    (hist : CombiningStep.Counts e N label perm) (old : N.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (CombiningStep.output e N label perm orient (0,false) hist).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  outputRows e N label perm orient (0,false) hist old seed

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

set_option maxHeartbeats 1600000 in
/-- Exact saved directory at a histogram of the densely sorted physical stage.
Its cable rows are the actual old-band, hook, residual and bank candidates of
the successor serializer. -/
noncomputable def directory (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) →
      SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) :
    Directory (s.result e hist) (siteCapacity e nSites nSeeds) (edgeCapacity e s.rowCount nSeeds) :=
  by
    let N := s.input
    let out := CombiningStep.output e N s.label s.perm s.orient (0,false) hist
    let cols : N.layout.Edge ↪ Fin s.rowCount := CutCircuit.denseRows (raw child).layout s.slot
    refine ⟨?_,?_,?_⟩
    · change SiteShape e N _ ↪ Fin _
      exact siteRows e N old seed
    · change out.layout.Edge ↪ Fin _
      exact sewnRows e N s.label s.perm s.orient hist cols seed
    · exact dummy

/-- Stable numeric cable row, with the actual sorted old cable, cut band,
or seed-template cable used by the native serializer. -/
noncomputable def cableNumber (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) : ℕ :=
  (outputRows e s.input s.label s.perm s.orient (0,false) hist
    (CutCircuit.denseRows (raw child).layout s.slot) seed z).val

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- A placed pack, the actual sparse names used to read it, all assigned public
pins, and the per-node metadata needed for its local site computations. -/
structure NamedState (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (lev V E : ℕ)
    (Pins : Type) (Payload : Type*) where
  /-- Actual layout and field tables at this node. -/
  placed : PlacedPack D P bits K (Cube D) lev
  /-- The stable rows, including the site of each padded cable slot. -/
  names : Directory placed V E
  /-- The entire bit assignment emitted by the shared program. -/
  words : Pins → Bool
  /-- Retained local computation and any further site data. -/
  payload : Payload

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

/-- An arbitrary level of the named public history. -/
abbrev At (j : ℕ) := NamedState D (Port k P j) (width bits k j) K (lev j) (V j) (E j) (W j) (Extra j)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

/-- Admissible stored rows. An invariant is imposed only on states used in the physical traversal. -/
abbrev Admissible (good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop) (j : ℕ) := {x // good j x}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

/-- Exact input guess assignment of one selected physical histogram. -/
noncomputable def guess (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    Pin (Cube D) B lev e.count w i.val → Bool :=
  (fields (I := Cube D) (B := B) (depth := lev) (e := e) w i).symm
    ((BankCircuit.branches e (stage i c).matched (room i c)).symm hist).val

/-- Evaluate the actual kernel on the child pin assignments, and save the resulting
array together with the physical network and sparse names on that histogram. -/
noncomputable def save (i : Fin b) (c : Fin k → Admissible good i.val) (hist : (stage i c).Index e) :
    At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W) (Extra := Extra)
      (k := k) (bits := bits) (i.val+1) :=
  let d := names i c hist
  let x := Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) (guess e stage room i c hist)
  ⟨((stage i c).result e hist).dense d.cables,d.dense,(kernel i.val i.isLt).eval x ∘ Sum.inl,extra i c hist⟩

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ}

/-- The actual flat summands and site routes returned by a whole epoch on the
specified family of arbitrary valued input packs. -/
structure SiteExpansion {I P : Type} [Fintype I] {bits : P → ℕ} {k b inputDepth outputDepth : ℕ}
    (hk : 0 < k) (input : Fin (k^b) → Pack D P bits K) {L : ℝ}
    (route : ∀ i, SiteRoutes (input i) I inputDepth L) (weight E : ℝ) where
  /-- Number of attained complete joint histograms. -/
  terms : ℕ
  /-- The physical site packs indexed by the attained histograms. -/
  pack : Fin terms → Pack D (Fin (k^b) × P) (fun z => bits z.2) K
  /-- The actual surviving site moves at the lower level. -/
  routes : ∀ j, SiteRoutes (pack j) I outputDepth L
  /-- All entries of the original formal tensor are preserved. -/
  tensor : ∀ x, (parallelPacks input).tensor x = ∑ j, (pack j).tensor x
  /-- The width and incidence of every individual returned network obey (6.1). -/
  bound : ∀ j, (routes j).potential weight / (k:ℝ)^b ≤
    maximumLeaf (b := b) hk id (fun i => (route i).potential weight)/2 +
      E * Fintype.card (I → Deck (inputDepth+1))

/-- The physically selected program for this cover level and external slot list.
It is fixed before the tuple of input circuits and their field entries. -/
structure SiteMachine (path : StagePath b e (Cube D) h H ν) (C : Fin b → ℕ)
    (last high : ℕ) (hk : 0 < k) (P : Type) (bits : P → ℕ) where
  /-- Actual public histogram tree with the prepared site predicate at every node. -/
  F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)
  /-- Each chosen physical motion has its geometric and variance measurements. -/
  measured : ∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk H ν
    (path.pattern i).meanFactor (path.pattern i).motionFactor)
  /-- The record factor applies to this same motion and all its actual profile outputs. -/
  records : ∀ i c, (F.step i c).RecordFactor e (C i)
  /-- A stored output is literally the sewn network on the selected branch. -/
  stored : ∀ i c q, (F.advance i c q).val = (F.step i c).result e q

variable {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ} {last high : ℕ} {hk : 0 < k}
variable (machine : SiteMachine path C last high hk P bits)

/-- One actual input tuple, its equality subdivision, every true joint histogram,
and the final physical site move on that histogram. -/
structure SiteExecution [Fintype P] {low : ℕ} {L : ℝ}
    (hh : 0 < h) (input : Fin (k^b) → Pack D P bits K) (route : ∀ i, SiteRoutes (input i) (Cube D) high L)
    (weight E A Cout : ℝ) (cap : ℕ) where
  /-- The actual leaf states installed on the recursively nested external labels. -/
  flat : Fin (k^b) → path.State P bits k last high 0
  /-- Each stored leaf is the true geodesic equality subdivision of this routed network. -/
  initialSites : ∀ i, InitialSites (flat i).val L hh
  /-- Underlying algebraic input networks match the given tuple entry by entry. -/
  originalPack : ∀ i, (initialSites i).pack = input i
  /-- Reindexing the depth of the given sites preserves even their actual integral routing data. -/
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The selected site motion on each true terminal histogram before flattening. -/
  out : ∀ i : machine.F.Hist flat, SiteOutput (machine.F.terminal flat i) low L A Cout cap
  /-- Equation (6.1) for these very motions and terminal branches. -/
  bound : ∀ i, (out i).routes.potential weight / (k:ℝ)^b ≤
    maximumLeaf hk id (fun j => (route j).potential weight)/2 + E*Fintype.card (Cube D → Deck (high+1))
  /-- Equality on the original external port tuple, for the same histograms. -/
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : machine.F.Hist flat, (flattenPack b (machine.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable [Fintype P] {low : ℕ} {L weight E A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
variable {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
variable {machine} (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

end SiteExecution

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenExecutedEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The finite geometric and quantitative constants of one whole epoch. -/
structure SiteSchedule where
  /-- Public site move budget. -/
  budget : ℝ
  positiveBudget : 0 < budget
  /-- This budget includes the fixed routing generators in each factor. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Geodesic subdivision scale used throughout the epoch. -/
  radius : ℝ
  positiveRadius : 0 < radius
  smallRadius : radius ≤ 1/8
  /-- The chosen scale and tolerance in the crossing saving. -/
  savingScale : ℝ
  /-- Relative endpoint tolerance in the prepared charts. -/
  tolerance : ℝ
  /-- Number of K-way rounds and the common fan-in. -/
  rounds : ℕ
  positiveRounds : 0 < rounds
  /-- Number of child packs combined at each internal node. -/
  fanIn : ℕ
  atLeastTwo : 2 ≤ fanIn
  /-- The actual prepared relative catalog and motion table in each round. -/
  path : StagePath rounds e (Cube D) radius savingScale tolerance
  /-- Uniform per-child descriptor and expanded-load multipliers. -/
  factors : Fin rounds → ℕ
  /-- Word length reserved for final site rounding. -/
  last : ℕ
  /-- Final local record multiplier under that site motion. -/
  finalCap : ℕ
  /-- Multipliers for the final width and incidence concentration. -/
  finalWidth : ℝ
  /-- Factor for the final rounded incidence norm. -/
  finalConcentration : ℝ
  /-- Lower bound on the level at which the epoch may return its output. -/
  floor : ℕ
  /-- Potential weight and additive error per input tile. -/
  weight : ℝ
  positiveWeight : 0 < weight
  /-- Additive coefficient multiplying the number of input tiles. -/
  error : ℝ
  positiveError : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- A positive input count in each combining round. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.atLeastTwo

/-- Total number of congruence levels used by this epoch. -/
def drop : ℕ := Levels.totalDrop (fun i => (S.path.pattern i).word) S.last

/-- The higher input level, given the lower output offset. -/
def inputLevel (d : ℕ) := d+1+S.drop

/-- The program type, fixed before specifying an actual input tuple. -/
abbrev Machine (d : ℕ) (P : Type) (bits : P → ℕ) :=
  SiteMachine S.path S.factors S.last (S.inputLevel d) S.positiveFanIn P bits

/-- The execution for the actual input tuple and this program, with its original and final site moves. -/
abbrev Execution {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (M : S.Machine d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget) :=
  SiteExecution (low := d+1) M S.positiveRadius input route S.weight S.error
    S.finalWidth S.finalConcentration S.finalCap

end SiteSchedule

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSiteEpochs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- Fixed data of a physical shortening epoch, including the chosen joint
histogram expansion for every actual input on every sufficiently deep cover. -/
structure Factory (D : ℕ) (K : Type*) [Field K] where
  /-- Maximum length of an integral site move. -/
  L : ℝ
  /-- The site length bound is positive. -/
  hL : 0 < L
  /-- Single-coordinate public routing letters are allowed site moves. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 →
    (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves (Cube D) L
  /-- Inner stages in one epoch. -/
  stages : ℕ
  /-- The epoch contains a positive number of stages. -/
  stages_pos : 0 < stages
  /-- Number of packs entering each inner combining step. -/
  k : ℕ
  /-- Each inner step combines at least two packs. -/
  k_two : 2 ≤ k
  /-- Congruence levels consumed by an entire epoch. -/
  drop : ℕ
  /-- Lower threshold for the output depth less one. -/
  floor : ℕ
  /-- Coefficient of site incidence in the potential. -/
  weight : ℝ
  /-- The coefficient of incidence is positive. -/
  weight_pos : 0 < weight
  /-- Additive loss per tile in (6.1). -/
  E : ℝ
  /-- The additive coefficient is positive. -/
  E_pos : 0 < E
  /-- The concrete physical summands on the flattened ports of this input. -/
  choose : ∀ d ≥ floor, ∀ {P : Type} [Fintype P] {bits : P → ℕ}
    (input : Fin (k^stages) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (d+1+drop) L),
    SiteExpansion (outputDepth := d+1) (show 0 < k by omega) input route weight E

namespace Factory

variable (F : Factory D K)

/-- Outer fan-in, fixed before the first pack. -/
abbrev fan := F.k ^ F.stages

/-- Physical depth after exactly this many completed epochs. -/
def depth (start t : ℕ) := start - F.drop*t

/-- An actual valued network and its integral site routes at this depth. -/
structure State {P : Type} (bits : P → ℕ) (start t : ℕ) where
  /-- A pack on all its original copy-indexed free slots. -/
  pack : Pack D (Port F.fan P t) (width bits F.fan t) K
  /-- Physical origin of every vertex and allowed move of every charged cable. -/
  route : SiteRoutes pack (Cube D) (F.depth start t) F.L

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
/-- Consecutive routed levels agree with the exact level loss in the epoch. -/
theorem levels {t : ℕ} (ht : t < T) :
    let low := F.depth start (t+1) - 1
    F.floor ≤ low ∧ low + 1 = F.depth start (t+1) ∧
      low + 1 + F.drop = F.depth start t := by
  have ht' := Nat.mul_le_mul_left F.drop (Nat.succ_le_of_lt ht)
  dsimp [depth]
  rw [Nat.mul_succ] at ht' ⊢
  omega

/-- The expansion of this tuple, on the level required by the one-epoch theorem. -/
noncomputable def output {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t) :=
  F.choose (F.depth start (t+1)-1) (F.levels deep ht).1 (fun i => (c i).pack)
    (fun i => reindexRoutes (F.levels deep ht).2.2.symm (c i).route)

/-- One node of the outer tree on its real histograms. Beyond the last level
there are no further choices. -/
noncomputable def epoch (t : ℕ) (c : Fin F.fan → F.State bits start t) :
    ProfileSum (F.State bits start (t+1)) :=
  if ht : t < T then
    let H := F.output deep ht c
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  else ⟨Empty,inferInstance,Empty.elim⟩

end Factory

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRectangles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

/-- The measured per-row work of a public node on its actual site/cable rectangle. -/
def rowWork (C V L exp : ℕ) (s : Shape) : ℕ := C * s.volume V * L^exp

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Retained descriptor histories and extra expanded data associated with each physical box. -/
structure RecordData {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) where
  /-- Number of earlier public descriptor records at this box. -/
  prior : N.Site → ℕ
  /-- Extra expanded data carried by this box. -/
  payload : N.Site → ℕ

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- The fixed factor for the entire site-to-site tree, for either mode of counting. -/
noncomputable def epochRecordFactor (I : Type) [Fintype I] (L δ : ℝ) {b : ℕ} (C : Fin b → ℕ) (H : ℕ) :=
  (1+H)*(1+∑ i, C i)^b*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseSiteReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Select a stored field at an equal circuit depth. This transports just its
wire name, so the same field is read for every branch of the physical stage. -/
def fieldAtLevel {Site I Data : Type*} {a b : ℕ} (h : a=b) (f : FieldBit Site I a → Data) :
    FieldBit Site I b → Data := h ▸ f

variable {D n t m q copies d lev V E k w seeds : ℕ} [NeZero D]
    {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n)) (s : Stage t B.Bin lev child)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)
    (sitesMem : ∀ i v, relative (lev+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1)

/-- Identify the physical seed table with the circuit seed table, whose
level expression may be written differently. -/
def seedLevel {D a b : ℕ} {A : Type} (level : a=b) :
    ((Cube D → Deck a) × A) ≃ ((Cube D → Deck b) × A) := level ▸ Equiv.refl _

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- One Boolean frame for presence and the existing merged table. Presence is direct wiring. -/
noncomputable def occupiedMerge
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w) :=
  let child : Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin copies × Raw B V E w w) :=
    Frame.initial fun z => (z.1,.inr z.2)
  (merge.subst child).withInput.select (Sum.elim (fun j =>
    let z := finProdFinEquiv.symm j
    Sum.inl (z.1,Sum.inl z.2)) Sum.inr)

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPackFrontWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X S R Y Z : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Y] [Fintype Z]

/-- Combine a saved/raw source, its classification, and the motion decoded
from that classification. The saved and classified outputs are direct taps. -/
noncomputable def frontWires (merge : Frame X (S ⊕ R)) (classify : Frame R Y) (motion : Frame Y Z) :
    Frame X ((S ⊕ R) ⊕ (Z ⊕ Y)) :=
  let read := (classify.subst (Frame.initial Sum.inr)).withInput
  let move := (motion.subst (Frame.initial Sum.inr)).withInput
  let pins : (S ⊕ R) ⊕ (Z ⊕ Y) → ((S ⊕ R) ⊕ Y) ⊕ Z :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  ((move.select pins).subst read).subst merge

variable {D n d k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type*}

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- Uniform per-tile record multiplier fixed before the layout, level, field entries or ordinal. -/
noncomputable def recordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => (S.source.pattern i).record*S.fanIn) S.finalCap

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindex the physical numeric directory operand wires. -/
def mapPins {U σ τ : Type*} {k w : ℕ} (f : σ → τ) (p : PublicPopulation.Pins U σ k w) :
    PublicPopulation.Pins U τ k w where
  active := f ∘ p.active
  key u := f ∘ p.key u
  width u := f ∘ p.width u

/-- Reindex the old cable directory operand wires. -/
def mapColumns {σ τ : Type*} {M D w : ℕ} (f : σ → τ) (c : Columns σ M D w) : Columns τ M D w where
  occupied := f ∘ c.occupied
  positive := f ∘ c.positive
  endpoint u s := f ∘ c.endpoint u s
  padding r := f ∘ c.padding r

/-- Source-independent tuple of guessed profile words. -/
abbrev Words (A : Type*) (terms w : ℕ) := A × Fin terms × Fin w

/-- Pair the common computed directory with the raw guess wires. Each
computed prefix gate appears just once. -/
noncomputable def withWords {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : Frame (X ⊕ W) ((Table ⊕ Geo) ⊕ W) :=
  parallelFrame (f.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Crossing Cover Epoch Packing DirectoryCircuit PublicPopulation StaticRows PublicParallel
open BorderVNP.PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

/-- Fixed bin code width on the actual congruence level, prior to any choice of
field table, geometric motion or histogram. -/
noncomputable def operandBits (D : ℕ) (B : Type) [Fintype B] (lev : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card B) + Cover.AddressCircuit.keyWidth (Fintype.card (Cube D)) (lev+1)

/-- The old-only numeric table of the actual selector. The public bin alphabet,
permutation and every live wire position are fixed before evaluating it. -/
structure Operands (Input A : Type) [Fintype Input] (D rows w : ℕ) where
  /-- Physical pins of the intermediate shared table. -/
  Pin : Type
  /-- Enumeration of the intermediate wires in the finite circuit. -/
  finite : Fintype Pin
  /-- Number of bits in each moved seed address. -/
  keyBits : ℕ
  /-- Compiled numeric stage on the old child words, before guessing a profile. -/
  frame : @Frame Input Pin _ finite
  /-- Active bit, moved seed key and full width at every physical cable row. -/
  pop : PublicPopulation.Pins (Fin rows) Pin keyBits w
  /-- Original occupancy, signed direction and both old endpoint pointers. -/
  col : Columns Pin rows D w
  /-- The encoded address of each absolute tile and relative bin. -/
  code : A ↪ Fin (2^keyBits)
  /-- The public permutation that pairs bins across each geometric direction. -/
  perm : Fin D → Equiv.Perm A

attribute [instance] Operands.finite

variable {Input B : Type} [Fintype Input] [Fintype B]
    {D m lev prior copies V rows seeds w : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D P bits K (Cube D) prior}

local notation "A" => (Cube D → Deck (lev+1)) × B

/-- The observed population, width, row occupancy, endpoint pointers and
orientation of exactly the installed stage, with its own fixed seed numbering.
Vacant rows carry the certified padding pointers for the same output directory. -/
def Operands.OnStage (O : Operands Input A D rows w) (e : PaidIdentity K D m) (s : Stage m B lev child)
    (old : (raw child).layout.Site ↪ Fin V) (slot : (raw child).layout.Edge ↪ Fin rows)
    (seed : A ≃ Fin seeds) (x : Input → Bool) : Prop :=
  s.perm = O.perm ∧ ∃ dummy : Fin (edgeCapacity e rows seeds) → SiteShape e (densePack (raw child) slot) A,
    Ready e O.pop O.col O.code seed (raw child) s.bin s.positive old slot dummy (O.frame.eval x)

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSiteRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- A bound on one plus the exact local record count at every site of a
physically routed pack. -/
def SiteCap {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I d L) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) := ∀ tile, 1 + localRecords p.layout ex fields.prior fields.payload
      (fun v => reduceMove d (r.origin v) = tile) ≤ B

omit [Field K] in
theorem cap_reindex {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {a d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I a L) (eq : a = d) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) :
    SiteCap (reindexRoutes eq r) fields ex B ↔ SiteCap r fields ex B := by cases eq; rfl

namespace Factory

variable (F : Factory D K) {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}

/-- The actual additional metadata on the physical outputs of this particular
tuple, carrying both local bounds for exactly those chosen fields. -/
structure RecordStep {t : ℕ} (child : Fin F.fan → F.State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout)
    (outputs : ProfileSum (F.State bits start (t+1))) (C : ℕ) where
  /-- Retained fields on every physical output box. -/
  fields : ∀ j, RecordData (outputs.term j).pack.layout
  /-- The single physical record multiplier applies at all tiles in both modes. -/
  bound : ∀ (ex : Bool) (B : ℕ), (∀ i, SiteCap (child i).route (data i) ex B) →
    ∀ j, SiteCap (outputs.term j).route (fields j) ex (C*B)

variable (deep : F.floor + 1 + F.drop*T ≤ start) {C : ℕ}
variable (extend : ∀ t (child : Fin F.fan → F.State bits start t) (data : ∀ i, RecordData (child i).pack.layout),
  F.RecordStep child data (F.epoch deep t child) C)
variable (bottom : F.State bits start 0) (base : RecordData bottom.pack.layout)

end Factory

namespace ExecutedRecords

variable [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
variable (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
variable (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
  (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
  (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget), S.Execution (machine d hd P bits) input route)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : S.floor + 1 + S.drop*T ≤ start)

end ExecutedRecords
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedEnriched
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

/-- A site-to-site execution of the actual named program, from the installed
subdivisions through the chosen physical motion of each terminal histogram. -/
structure EnrichedExecution where
  /-- Complete public state on each installed subdivision. -/
  flat : Fin (S.fanIn^S.rounds) → A 0
  /-- Genuine geometric subdivision of its given site network. -/
  initialSites : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (route i).potential S.weight
  /-- Actual terminal motion chosen on each stored pin vector. -/
  selected : F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ q, S.Minimizes (F.terminal flat q) (selected q)
  /-- Physical return value of this same execution. -/
  output : EnrichedOutput F flat initialSites selected

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

/-- The exact enriched root, including its assigned words, before final site routing. -/
noncomputable abbrev root (q : F.Hist run.flat) := (flatChoice F.system run.flat).term q

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- All named predecessor data of the selected kernel, including its immutable local payload. -/
abbrev Child := NamedState D P bits K (lev+2*src.word) V E (Fin E ⊕ Raw Data V E w w) Extra

/-- Raw boolean coordinates of the canonical histogram for the sorted physical stage. -/
noncomputable def word {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) :
    Words ((I → Deck (level+1)) × Bin) e.count w → Bool :=
  let raw := ((branches e stage.matched room).symm hist).val
  fun z => raw z.1 z.2.1 z.2.2

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The exact post-selection summand in the gate bound of `selectedReceipt_frames`. -/
def backend (bins bank q n C p F s k V E seeds d l : ℕ) : ℕ :=
  (1 + k*E*(C*(d+1)^p) + k*E*Nat.clog 2 bins*(2*bins+1) + 1) +
    seeds*(bank + 90*q*(d+2*n+1)) + (k*V+k*E+seeds+1)*F*l^s

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

end Packing.SelectedNodeCost

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense

variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The level-specific sorted machine precedes each child tuple. Its run
keeps the actual directory, histograms and attained minimizing terminal move. -/
structure Programs where
  /-- Fixed public schedule with its true sorted rows and finite stage choices. -/
  machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
    PackedHistoryCircuit.Normalized.SiteMachine S d P bits
  /-- Same public machine evaluated at each legal child tuple. -/
  run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    PackedHistoryCircuit.Normalized.SiteExecution S (machine d hd P bits) input route

end Dense

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseEpochs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Epoch Epoch.Round Shortening.Adaptive Packing.InheritedBank
open scoped Classical Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

/-- Fixed factor for the cumulative fields after a full normalized site epoch. -/
noncomputable def SiteSchedule.bankRecordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => loadMultiplier e*(S.source.pattern i).record*S.fanIn) S.finalCap

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route) (fields : ∀ i, RecordData (input i).layout)

end SiteExecution
end PackedHistoryCircuit.Normalized

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Largest number of relative bins in the fixed source path. -/
noncomputable def bins := Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin

/-- Subdivision capacity for a route at the site's prescribed move budget. -/
noncomputable def interiors := ⌈S.budget/S.radius⌉₊

/-- The depth on the scheduled path just before stage number j. -/
noncomputable def stageLevel (start t j : ℕ) :=
  let word := fun i => (S.source.pattern i).word
  Adaptive.Levels.level word (terminalDepth word S.last start t) S.last j

/-- Number of rows in the full seed-by-bin directory at a combining stage. -/
noncomputable def seedCount (start t j : ℕ) : ℕ :=
  if h : j<S.rounds then Fintype.card (Cube D → Deck (stageLevel S start t (j+1)+1)) *
    Fintype.card (S.source.pattern ⟨j,h⟩).bins.Bin else 0

/-- Initial reserved sites and cables of the repeated public grid. -/
noncomputable def bottom (start : ℕ) := gridShape (CoverScale.sites (Cube D) start)
  (Fintype.card (DeckGrid.Direction (Fintype.card (Cube D))))

/-- The exact geometry rectangle of one child at a public combining node. -/
noncomputable def before (start t j : ℕ) :=
  let seeds := seedCount S start
  let incoming := epochRows e S.fanIn S.rounds (interiors S) seeds (bottom (D := D) start) t
  combineRows e S.fanIn (seeds t) (incoming.subdivide (interiors S)) j

/-- All padded identifiers and words needed by a selected kernel at its
actual scheduled rectangle, with one processor word for both pointers and scores. -/
structure Ranges (r n start t : ℕ) (j : Fin S.rounds) (den cut : ℕ) : Prop where
  /-- Admissible auxiliary depth and selector cutoff. -/
  depth : ∃ d : ℕ, 1≤d ∧ stageLevel S start t (j.val+1)+1 = d+2*(S.source.pattern j).word ∧
    (S.source.pattern j).floor ≤ stageLevel S start t (j.val+1) ∧ cut ≤ stageLevel S start t j.val+1
  /-- The incoming level is exactly two prepared word lengths above the output level. -/
  step : stageLevel S start t j.val = stageLevel S start t (j.val+1)+2*(S.source.pattern j).word
  /-- Score denominators, counts, site rows, seed rows and the two successor name spaces fit. -/
  words :
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let sub := (before S start t j).parallel S.fanIn
    let next := before S start t (j.val+1)
    let W := (2*n*r)^2
    let w := 60*logWidth r n
    let T := 2^w
    den<T ∧ S.fanIn*W<T ∧ packRunWidth vol den S.fanIn W ≤ w ∧
      sub.sites ≤ T ∧ sub.edges ≤ T ∧ seedCount S start t j ≤ T ∧ next.sites ≤ T ∧ next.edges ≤ T ∧
      Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(S.fanIn*W)+1) ≤ w ∧
      w ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ 63*logWidth r n
  /-- The tile rectangle at this stage is a quotient of the original one. -/
  tiles : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ CoverScale.sites (Cube D) start

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedTreeWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The common geometric factor used by the inner clause of the history compiler. -/
def receiptFactor (fan bins A p : ℕ) := (fan+bins+3)*A*63^p

/-- Number of selected nodes at each static level times their actual
resource counts, summed over the entire rooted physical history. -/
def treeWork (fan rounds T : ℕ) (cost : Fin T → Fin rounds → ℕ) :=
  ∑ tj : Fin T × Fin rounds, fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*cost tj.1 tj.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduleProgramBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite VPVNP BurstRAM
open GeometryAdviceRate (packetWords)

/-- Quantitative (6.1) iteration, at the same rounded epoch count and exterior
link budget as the physical machine. -/
def nonlocalWidthAt (τ : ℝ) (d : ℕ) (A B ε : ℝ) (n r : ℕ) : Prop :=
  ∀ I : ℕ → ℝ, I 0 ≤ A*volume τ r n*(logWidth r n:ℝ)^d →
    (∀ i < epochs τ n, I (i+1) ≤ I i/2+B*r*(n:ℝ)^(9/10:ℝ)) →
    I (epochs τ n) ≤ ε*exterior (τ/5) r n

/-- The concrete stream for the processor's true (possibly timed) table and
its private half-literal. The prefix is computed from that table's code. -/
def programStreamAt (physical : UniversalMachine.Program) (E d : ℕ) (α A : ℝ) (n r : ℕ) : Prop :=
  ∀ original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    L.literal = literal α n →
    let w := logWidth r n^(E+1)
    let start := freeStartWith physical r 32 64 w n
    let words := packetWords gates u o b
    let bits := words*w
    let stripe := geometryStripe L.literal bits r dense words
    JointRoom L start (FieldProcessor.freeWidth physical α 32 64 r w n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b w+bits ≤ r*width n (95/100:ℝ)

/-- Geometry for the actual supplied public table, including the trusted
private timer, and the nonlocal-width allowance for every measured history. -/
structure ProgramBudget (α τ : ℝ) (E d : ℕ) (ω : ℝ) : Prop where
  table : ∀ {pc μ g : ℕ} {Q Γ : Type} [Fintype Q]
    (_P : TeamOpcode.Program pc 64 32 8) (_lib : Fin 8 → Macro Q Γ μ g)
    (physical : UniversalMachine.Program), AdmissibleRange ω (fun n r => ∀ other : ℕ,
      FieldProcessor.Scale physical pc 64 32 α (τ/5) r n other (logWidth r n^(E+1))
        (Wires.sortExponent (block (τ/5) n)))
  stream : ∀ A : ℝ, 0 ≤ A → ∀ physical, AdmissibleRange ω (programStreamAt physical E d α A)
  nonlocalWidth : ∀ A B ε : ℝ, 0 ≤ A → 0 ≤ B → 0 < ε →
    AdmissibleRange ω (nonlocalWidthAt τ d A B ε)

end Diagonal

end BorderVNP
end Computability
end OAI

end


