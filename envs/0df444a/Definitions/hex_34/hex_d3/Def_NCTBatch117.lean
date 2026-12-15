-- Prove2me | Definitions.hex_34.hex_d3.Def_NCTBatch117
-- name    : NCTBatch117
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:26:45.695193+00:00
-- url     : https://prove2.me/theorems/34d3937b-7fb5-52d0-8ae2-ad151cf59b18
-- title:
--   Polynomial factors from finite quotient components
-- statement:
--   Primitive components of a binary polynomial quotient separate its irreducible factors. The bounds on this separation permit extraction of the factors by finite arithmetic.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/BinaryFactorization.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryQuotientFrobenius, MIPRE.Foundations.LowDegree.BinaryComponents, MIPRE.Foundations.LowDegree.BinaryQuotientFactors, MIPRE.Foundations.LowDegree.BinaryQuotientOrbit, MIPRE.Foundations.LowDegree.BinaryComponentsProg.

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_9f.hex_d9.Def_NCTBatch107
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_7b.hex_65.Def_NCTBatch086

/- MIPRE.Foundations.LowDegree.BinaryQuotientFrobenius -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Computing Frobenius matrices in arbitrary monic binary quotients -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost BinaryPolynomial BinaryLinear

variable (f : Polynomial (ZMod 2)) (hf : f.Monic)

/-- Quotient bit encodings agree with the generic binary linear coordinates. -/
theorem toBits_eq_vectorBits (x : AdjoinRoot f) :
    toBits f hf x = vectorBits (coordinateEquiv f hf x) := rfl

/-- A power-basis vector has the corresponding standard unit-vector encoding. -/
theorem toBits_basis (j : Fin f.natDegree) :
    toBits f hf ((AdjoinRoot.powerBasisAux' hf) j) = unitBits f.natDegree j := by
  rw [toBits_eq_vectorBits, unitBits_eq_vectorBits]
  congr 1
  ext i
  by_cases h : j = i <;> simp [coordinateEquiv, h]

/-- Frobenius is binary linear even when the quotient is not a field. -/
def frobeniusLinear : AdjoinRoot f →ₗ[ZMod 2] AdjoinRoot f :=
  (FiniteField.frobeniusAlgHom (ZMod 2) (AdjoinRoot f)).toLinearMap

/-- In a binary algebra the Frobenius map is squaring. -/
@[simp] theorem frobeniusLinear_apply (x : AdjoinRoot f) :
    frobeniusLinear f x = x ^ 2 := by
  simp [frobeniusLinear, FiniteField.frobeniusAlgHom]

/-- Frobenius in the specified monic power basis. -/
def frobeniusMatrix : Matrix (Fin f.natDegree) (Fin f.natDegree) (ZMod 2) :=
  LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf)
    (frobeniusLinear f)

/-- Squaring modulo a supplied monic polynomial, without constructing a field. -/
def squareProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  mulReduceProg.comp (PolyTimeFun.fst.pair (PolyTimeFun.snd.pair PolyTimeFun.snd))

/-- The supplied-modulus squaring program prints the canonical quotient encoding. -/
theorem squareProg_correct (p : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true]))
    (x : AdjoinRoot f) :
    squareProg (p, toBits f hf x) = toBits f hf (frobeniusLinear f x) := by
  have h := ofBits_mulReduce f hf p (toBits f hf x) (toBits f hf x) hp hpoly
    (length_toBits f hf x) (length_toBits f hf x)
  have hw : (mulReduceProg (p, toBits f hf x, toBits f hf x)).length = f.natDegree := by
    rw [mulReduceProg_apply, length_mulReduce p _ _ ((length_toBits f hf x).trans hp.symm), hp]
  have he := congrArg (toBits f hf) h
  rw [toBits_ofBits f hf _ hw, ofBits_toBits] at he
  simpa only [squareProg, Cost.PolyTimeFun.comp_apply, Cost.PolyTimeFun.pair_apply,
    Cost.PolyTimeFun.fst_apply, Cost.PolyTimeFun.snd_apply,
    frobeniusLinear_apply, pow_two] using he

/-- Compute the squares of the power-basis vectors and transpose their columns. -/
def frobeniusMatrixProg : PolyTimeFun BitStr (List BitStr) :=
  let columns := (PolyTimeFun.mapWith
    (squareProg.comp (PolyTimeFun.snd.pair PolyTimeFun.fst))).comp
      ((identityBitsProg.comp PolyTimeFun.length).pair (PolyTimeFun.id _))
  transposeBitsProg.comp (PolyTimeFun.length.pair columns)

/-- The ambient program computes the exact Frobenius matrix of a monic quotient.
Its columns encode the squares of `1,X,...,X^(d-1)`, not repeated squarings of `X`. -/
theorem frobeniusMatrixProg_correct (p : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true])) :
    frobeniusMatrixProg p = matrixBits (frobeniusMatrix f hf) := by
  let A := frobeniusMatrix f hf
  have hc : (identityBits f.natDegree).map (fun v => squareProg (p, v)) =
      matrixBits A.transpose := by
    apply List.ext_getElem
    · simp [identityBits, matrixBits]
    · intro j hj hj'
      have hjk : j < f.natDegree := by simpa [identityBits] using hj
      simp only [identityBits, List.getElem_map, List.getElem_range, matrixBits,
        List.getElem_ofFn]
      rw [← toBits_basis f hf (⟨j, hjk⟩ : Fin f.natDegree),
        squareProg_correct f hf p hp hpoly, toBits_eq_vectorBits]
      congr 1
      funext i
      exact (LinearMap.toMatrix_apply (AdjoinRoot.powerBasisAux' hf)
        (AdjoinRoot.powerBasisAux' hf) (frobeniusLinear f) i ⟨j, hjk⟩).symm
  simp only [frobeniusMatrixProg, Cost.PolyTimeFun.comp_apply,
    Cost.PolyTimeFun.pair_apply, Cost.PolyTimeFun.id_apply,
    Cost.PolyTimeFun.mapWith_apply, Cost.PolyTimeFun.fst_apply,
    Cost.PolyTimeFun.snd_apply, Cost.PolyTimeFun.length_apply]
  change transposeBits (unary p.length).length
    ((identityBits (unary p.length).length).map (fun v => squareProg (p, v))) = _
  rw [length_unary, hp, hc, transposeBits_matrixBits, Matrix.transpose_transpose]

/-- The fixed-space equation for quotient Frobenius. -/
def fixedMatrix : Matrix (Fin f.natDegree) (Fin f.natDegree) (ZMod 2) :=
  frobeniusMatrix f hf + 1

/-- The binary matrix kernel is exactly the set of quotient idempotents. -/
theorem fixedMatrix_ker (x : AdjoinRoot f) :
    coordinateEquiv f hf x ∈ (fixedMatrix f hf).mulVecLin.ker ↔ x * x = x := by
  rw [LinearMap.mem_ker]
  change (frobeniusMatrix f hf + 1).mulVec (coordinateEquiv f hf x) = 0 ↔ _
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hs : (frobeniusMatrix f hf).mulVec (coordinateEquiv f hf x) =
      coordinateEquiv f hf (x * x) := by
    simpa only [coordinateEquiv, frobeniusMatrix, Module.Basis.equivFun_apply,
      frobeniusLinear_apply, pow_two]
      using LinearMap.toMatrix_mulVec_repr (AdjoinRoot.powerBasisAux' hf)
        (AdjoinRoot.powerBasisAux' hf) (frobeniusLinear f) x
  rw [hs, ← map_add, ← (coordinateEquiv f hf).map_zero,
    (coordinateEquiv f hf).injective.eq_iff]
  by_cases ht : Nontrivial (AdjoinRoot f)
  · let : Nontrivial (AdjoinRoot f) := ht
    let : CharP (AdjoinRoot f) 2 :=
      charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
    exact CharTwo.add_eq_zero
  · have : Subsingleton (AdjoinRoot f) := not_nontrivial_iff_subsingleton.mp ht
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- Compute Frobenius plus identity on coefficient vectors. -/
def fixedMatrixProg : PolyTimeFun BitStr (List BitStr) :=
  addMatrixBitsProg.comp
    (frobeniusMatrixProg.pair (identityBitsProg.comp PolyTimeFun.length))

/-- The fixed-space equation is generated uniformly from the supplied modulus. -/
theorem fixedMatrixProg_correct (p : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true])) :
    fixedMatrixProg p = matrixBits (fixedMatrix f hf) := by
  simp only [fixedMatrixProg, Cost.PolyTimeFun.comp_apply,
    Cost.PolyTimeFun.pair_apply, Cost.PolyTimeFun.length_apply]
  change addMatrixBitsProg (frobeniusMatrixProg p, identityBits (unary p.length).length) = _
  rw [length_unary, hp, frobeniusMatrixProg_correct f hf p hp hpoly,
    identityBits_eq_matrixBits, addMatrixBitsProg_correct]
  rfl

/-- Print a bounded family spanning the quotient's complete Frobenius fixed space. -/
def fixedGeneratorsProg : PolyTimeFun BitStr (List BitStr) :=
  kernelGeneratorsProg.comp (PolyTimeFun.length.pair fixedMatrixProg)

/-- Abstract interpretation of the computed kernel generators in the quotient. -/
def fixedGenerator (j : Fin f.natDegree) : AdjoinRoot f :=
  (coordinateEquiv f hf).symm (kernelMap (fixedMatrix f hf) (Pi.single j 1))

/-- Every generated quotient element is idempotent. -/
theorem fixedGenerator_idempotent (j : Fin f.natDegree) :
    fixedGenerator f hf j * fixedGenerator f hf j = fixedGenerator f hf j := by
  apply (fixedMatrix_ker f hf _).mp
  rw [fixedGenerator, LinearEquiv.apply_symm_apply]
  exact kernelMap_mem_ker _ _

/-- All idempotents lie in the binary span of the computed generator family. -/
theorem fixedGenerator_spans (x : AdjoinRoot f) (hx : x * x = x) :
    x ∈ Submodule.span (ZMod 2) (Set.range (fixedGenerator f hf)) := by
  have hc := (fixedMatrix_ker f hf x).mpr hx
  rw [← kernel_generators_span] at hc
  have hm : x ∈ Submodule.map (coordinateEquiv f hf).symm.toLinearMap
      (Submodule.span (ZMod 2) (Set.range (fun j : Fin f.natDegree =>
        kernelMap (fixedMatrix f hf) (Pi.single j 1)))) :=
    Submodule.mem_map.mpr
      ⟨coordinateEquiv f hf x, hc, (coordinateEquiv f hf).symm_apply_apply x⟩
  rw [Submodule.map_span, ← Set.range_comp] at hm
  exact hm

/-- The program prints exactly the canonical coordinates of these generators. -/
theorem fixedGeneratorsProg_correct (p : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true])) :
    fixedGeneratorsProg p = List.ofFn (fun j => toBits f hf (fixedGenerator f hf j)) := by
  simp only [fixedGeneratorsProg, Cost.PolyTimeFun.comp_apply,
    Cost.PolyTimeFun.pair_apply, Cost.PolyTimeFun.length_apply]
  rw [hp, fixedMatrixProg_correct f hf p hp hpoly, kernelGeneratorsProg_encoding]
  apply congrArg List.ofFn
  funext j
  rw [toBits_eq_vectorBits, fixedGenerator, LinearEquiv.apply_symm_apply]

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryComponents -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Primitive components computed by fixed-space separation -/

noncomputable section

namespace MIPRE.LowDegree.BinaryLinear

open Cost

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The computed generators in their fixed deterministic order. -/
def groupFixedFamily (k : ℕ) [NeZero k] : List (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
  List.ofFn (groupFixedGenerator k)

/-- Separate the components directly in the cyclic algebra, starting with the unit. -/
def groupComponents (k : ℕ) [NeZero k] : List (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
  splitAllComponents [1] (groupFixedFamily k)

theorem groupFixedFamily_idempotent (k : ℕ) [NeZero k] :
    ∀ b ∈ groupFixedFamily k, b * b = b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact groupFixedGenerator_idempotent k j

theorem groupFixedFamily_spans (k : ℕ) [NeZero k]
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) (hz : z * z = z) :
    z ∈ Submodule.span (ZMod 2) {b | b ∈ groupFixedFamily k} := by
  have hs : {b | b ∈ groupFixedFamily k} = Set.range (groupFixedGenerator k) := by
    ext b
    simp [groupFixedFamily]
  rw [hs]
  exact groupFixedGenerator_spans k z hz

theorem unitComponentFamily (k : ℕ) [NeZero k] :
    ComponentFamily ([1] : List (AddMonoidAlgebra (ZMod 2) (Fin k))) := by
  constructor <;> simp

theorem groupComponents_family (k : ℕ) [NeZero k] : ComponentFamily (groupComponents k) :=
  (unitComponentFamily k).splitAll (groupFixedFamily_idempotent k)

theorem groupComponents_primitive (k : ℕ) [NeZero k] :
    ∀ e ∈ groupComponents k, PrimitiveBinaryComponent e :=
  splitAllComponents_primitive (unitComponentFamily k) (groupFixedFamily_idempotent k)
    (groupFixedFamily_spans k)

theorem groupAlgebra_finrank (k : ℕ) :
    Module.finrank (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Fin k)) = k := by
  rw [(groupCoordinates k).finrank_eq]
  simp

/-- The computation has at most `k` nonzero components, despite repeatedly splitting them. -/
theorem groupComponents_length_le (k : ℕ) [NeZero k] : (groupComponents k).length ≤ k := by
  haveI : Module.Finite (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
    Module.Finite.equiv (groupCoordinates k).symm
  simpa only [groupAlgebra_finrank] using (groupComponents_family k).length_le_finrank

/-- Canonical zero of the same raw width. -/
def zeroRow (v : BitStr) : BitStr := v.map (fun _ => false)

theorem zeroRow_vectorBits {k : ℕ} (v : Fin k → ZMod 2) :
    zeroRow (vectorBits v) = vectorBits (0 : Fin k → ZMod 2) := by
  simp [zeroRow, vectorBits, bit]

theorem vectorBits_injective {k : ℕ} : Function.Injective (vectorBits (n := k)) := by
  intro v w h
  have he := congrArg (vectorValue k) h
  simpa using he

def nonzeroRow (v : BitStr) : Bool := decide (v ≠ zeroRow v)

@[simp] theorem nonzeroRow_zero {k : ℕ} :
    nonzeroRow (vectorBits (0 : Fin k → ZMod 2)) = false := by
  simp [nonzeroRow, zeroRow_vectorBits]

theorem nonzeroRow_groupBits (k : ℕ)
    (z : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    nonzeroRow (vectorBits (groupCoordinates k z)) = decide (z ≠ 0) := by
  unfold nonzeroRow
  rw [zeroRow_vectorBits, ← (groupCoordinates k).map_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr ((vectorBits_injective (k := k)).eq_iff.trans
    (groupCoordinates k).injective.eq_iff)

/-- One raw split uses cyclic multiplication and XOR, then omits zero vectors. -/
def splitBits (e b : BitStr) : List BitStr :=
  let x := groupMulBitsProg (e, b)
  [x, BinaryPolynomial.xorBits e x].filter nonzeroRow

theorem splitBits_encoding {k : ℕ} [NeZero k]
    (e b : AddMonoidAlgebra (ZMod 2) (Fin k)) :
    splitBits (vectorBits (groupCoordinates k e)) (vectorBits (groupCoordinates k b)) =
      (splitComponent e b).map (fun z => vectorBits (groupCoordinates k z)) := by
  unfold splitBits
  rw [groupMulBitsProg_correct]
  dsimp only
  rw [xorBits_vectorBits, ← map_add]
  have hsecond : e + e * b = e * (1 - b) := by
    rw [CharTwo.sub_eq_add, mul_add, mul_one]
  rw [hsecond]
  unfold splitComponent
  by_cases h₁ : e * b = 0 <;> by_cases h₂ : e * (1 - b) = 0 <;>
    simp [List.filter_cons, nonzeroRow_groupBits, h₁, h₂]

/-- Raw convolution always has the width of its first operand, including malformed inputs. -/
theorem groupMulBitsProg_length (e b : BitStr) : (groupMulBitsProg (e, b)).length = e.length := by
  change (applyBits (circulantBitsProg e) b).length = _
  simp only [applyBits, List.length_map]
  change (transposeBits (unary e.length).length _).length = _
  simp [transposeBits]

theorem splitBits_width (e b : BitStr) : ∀ x ∈ splitBits e b, x.length = e.length := by
  intro x hx
  have hm := (List.mem_filter.mp hx).1
  rcases List.mem_cons.mp hm with rfl | hm
  · exact groupMulBitsProg_length e b
  · have he := List.mem_singleton.mp hm
    rw [he, BinaryPolynomial.length_xorBits, groupMulBitsProg_length, Nat.min_self]

/-- Raw refinement is clipped to the unary dimension; on valid components this clip is inert. -/
def splitBitsCapped (u : Unary) (l : List BitStr) (b : BitStr) : List BitStr :=
  (l.flatMap (fun e => splitBits e b)).take u.length

theorem splitBitsCapped_encoding {k : ℕ} [NeZero k]
    (l : List (AddMonoidAlgebra (ZMod 2) (Fin k))) (hl : ComponentFamily l)
    (b : AddMonoidAlgebra (ZMod 2) (Fin k)) (hb : b * b = b) :
    splitBitsCapped (unary k) (l.map (fun z => vectorBits (groupCoordinates k z)))
      (vectorBits (groupCoordinates k b)) =
      (splitComponents l b).map (fun z => vectorBits (groupCoordinates k z)) := by
  have he : (l.map (fun z => vectorBits (groupCoordinates k z))).flatMap
      (fun e => splitBits e (vectorBits (groupCoordinates k b))) =
      (splitComponents l b).map (fun z => vectorBits (groupCoordinates k z)) := by
    simp only [List.flatMap_map, splitBits_encoding, splitComponents, List.map_flatMap]
  unfold splitBitsCapped
  rw [he, length_unary, List.take_of_length_le]
  haveI : Module.Finite (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Fin k)) :=
    Module.Finite.equiv (groupCoordinates k).symm
  simpa only [List.length_map, groupAlgebra_finrank] using (hl.split hb).length_le_finrank

end MIPRE.LowDegree.BinaryLinear

end

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientFactors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/







section

/-!
# Extracting polynomial factors from primitive quotient components

An idempotent represented by `E` corresponds to the factor `gcd(f,E-1)`.
Its multiples are exactly the polynomials annihilated by that component.
Primitive-component inverses therefore prove irreducibility without a Chinese
remainder construction or an enumeration of the quotient ring.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Polynomial

/-- The factor supported by the component represented by `E`. -/
def componentFactor (f E : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  gcd f (E - 1)

/-- An idempotent's supported factor describes its polynomial annihilator. -/
theorem componentFactor_dvd_iff (f E H : Polynomial (ZMod 2))
    (he : AdjoinRoot.mk f E * AdjoinRoot.mk f E = AdjoinRoot.mk f E) :
    componentFactor f E ∣ H ↔ AdjoinRoot.mk f E * AdjoinRoot.mk f H = 0 := by
  have hid : f ∣ E * (E - 1) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, he, sub_self]
  constructor
  · intro h
    rw [← map_mul]
    apply AdjoinRoot.mk_eq_zero.mpr
    exact (dvd_mul_gcd_of_dvd_mul hid).trans (mul_dvd_mul_left E h)
  · intro h
    have hprod : f ∣ E * H := AdjoinRoot.mk_eq_zero.mp (by simpa only [map_mul] using h)
    have h₁ : componentFactor f E ∣ E * H := (gcd_dvd_left f (E - 1)).trans hprod
    have h₂ : componentFactor f E ∣ (E - 1) * H :=
      dvd_mul_of_dvd_left (gcd_dvd_right f (E - 1)) H
    have hd := dvd_sub h₁ h₂
    convert hd using 1
    ring

/-- A primitive component of a quotient with bijective squaring yields a prime factor. -/
theorem componentFactor_prime (f E : Polynomial (ZMod 2)) (hf : f ≠ 0)
    [Finite (AdjoinRoot f)]
    (hsq : Function.Bijective (fun x : AdjoinRoot f => x * x))
    (he : PrimitiveBinaryComponent (AdjoinRoot.mk f E)) :
    Prime (componentFactor f E) := by
  have hne : componentFactor f E ≠ 0 :=
    ne_zero_of_dvd_ne_zero hf (gcd_dvd_left f (E - 1))
  have hunit : ¬ IsUnit (componentFactor f E) := by
    intro hu
    have hz := (componentFactor_dvd_iff f E 1 he.2.1).mp (isUnit_iff_dvd_one.mp hu)
    exact he.1 (by simpa only [map_one, mul_one] using hz)
  refine ⟨hne, hunit, ?_⟩
  intro U V huv
  by_cases hu : componentFactor f E ∣ U
  · exact Or.inl hu
  · right
    have hU : AdjoinRoot.mk f E * AdjoinRoot.mk f U ≠ 0 := by
      intro h
      exact hu ((componentFactor_dvd_iff f E U he.2.1).mpr h)
    have hEU : AdjoinRoot.mk f E * (AdjoinRoot.mk f E * AdjoinRoot.mk f U) =
        AdjoinRoot.mk f E * AdjoinRoot.mk f U := by rw [← mul_assoc, he.2.1]
    obtain ⟨z, hz⟩ := he.exists_mul_eq hsq _ hU hEU
    have hUV := (componentFactor_dvd_iff f E (U * V) he.2.1).mp huv
    rw [map_mul] at hUV
    apply (componentFactor_dvd_iff f E V he.2.1).mpr
    calc
      AdjoinRoot.mk f E * AdjoinRoot.mk f V =
          (AdjoinRoot.mk f E * AdjoinRoot.mk f U * z) * AdjoinRoot.mk f V := by rw [hz]
      _ = z * (AdjoinRoot.mk f E * (AdjoinRoot.mk f U * AdjoinRoot.mk f V)) := by ring
      _ = 0 := by rw [hUV, mul_zero]

/-- Irreducibility follows from the primitive-component primality criterion. -/
theorem componentFactor_irreducible (f E : Polynomial (ZMod 2)) (hf : f ≠ 0)
    [Finite (AdjoinRoot f)]
    (hsq : Function.Bijective (fun x : AdjoinRoot f => x * x))
    (he : PrimitiveBinaryComponent (AdjoinRoot.mk f E)) :
    Irreducible (componentFactor f E) :=
  (componentFactor_prime f E hf hsq he).irreducible

/-- Every nonzero quotient modulus has a monic supported gcd factor. -/
theorem componentFactor_monic (f E : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    (componentFactor f E).Monic := by
  have hne : componentFactor f E ≠ 0 :=
    ne_zero_of_dvd_ne_zero hf (gcd_dvd_left f (E - 1))
  simpa only [componentFactor, normalize_gcd] using (Polynomial.monic_normalize hne)

/-- Orthogonal components cannot share a nonunit supported factor. -/
theorem componentFactor_isCoprime (f E H : Polynomial (ZMod 2))
    (he : Irreducible (componentFactor f E))
    (heh : AdjoinRoot.mk f E * AdjoinRoot.mk f H = 0) :
    IsCoprime (componentFactor f E) (componentFactor f H) := by
  apply he.coprime_iff_not_dvd.mpr
  intro hd
  have hprod : f ∣ E * H := AdjoinRoot.mk_eq_zero.mp (by simpa only [map_mul] using heh)
  have h₁ : componentFactor f E ∣ E * H := (gcd_dvd_left f (E - 1)).trans hprod
  have h₂ : componentFactor f E ∣ (E - 1) * H :=
    dvd_mul_of_dvd_left (gcd_dvd_right f (E - 1)) H
  have h₃ : componentFactor f E ∣ H - 1 := hd.trans (gcd_dvd_right f (H - 1))
  have hcomb := dvd_sub (dvd_sub h₁ h₂) h₃
  have hone : componentFactor f E ∣ 1 := by
    convert hcomb using 1
    ring
  exact he.not_isUnit (isUnit_iff_dvd_one.mpr hone)

/-- A complete orthogonal primitive family reconstructs its monic quotient modulus. -/
theorem componentFactors_prod (f : Polynomial (ZMod 2)) (hf : f.Monic)
    [Finite (AdjoinRoot f)]
    (hsq : Function.Bijective (fun x : AdjoinRoot f => x * x))
    {n : ℕ} (E : Fin n → Polynomial (ZMod 2))
    (he : ∀ i, PrimitiveBinaryComponent (AdjoinRoot.mk f (E i)))
    (horth : Pairwise (fun i j => AdjoinRoot.mk f (E i) * AdjoinRoot.mk f (E j) = 0))
    (hsum : ∑ i, AdjoinRoot.mk f (E i) = 1) :
    ∏ i, componentFactor f (E i) = f := by
  have hirr (i : Fin n) : Irreducible (componentFactor f (E i)) :=
    componentFactor_irreducible f (E i) hf.ne_zero hsq (he i)
  have hcop : Pairwise (fun i j => IsCoprime (componentFactor f (E i))
      (componentFactor f (E j))) := by
    intro i j hij
    exact componentFactor_isCoprime f (E i) (E j) (hirr i) (horth hij)
  have hdiv : (∏ i, componentFactor f (E i)) ∣ f :=
    Fintype.prod_dvd_of_coprime hcop (fun i => gcd_dvd_left f (E i - 1))
  have hzero (i : Fin n) : AdjoinRoot.mk f (E i) *
      AdjoinRoot.mk f (∏ j, componentFactor f (E j)) = 0 := by
    apply (componentFactor_dvd_iff f (E i) _ (he i).2.1).mp
    exact Finset.dvd_prod_of_mem (fun j => componentFactor f (E j)) (Finset.mem_univ i)
  have hz : (∑ i, AdjoinRoot.mk f (E i)) *
      AdjoinRoot.mk f (∏ j, componentFactor f (E j)) = 0 := by
    rw [Finset.sum_mul]
    simp only [hzero, Finset.sum_const_zero]
  rw [hsum, one_mul] at hz
  have hrev : f ∣ ∏ i, componentFactor f (E i) := AdjoinRoot.mk_eq_zero.mp hz
  have hmonic : (∏ i, componentFactor f (E i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => componentFactor_monic f (E i) hf.ne_zero)
  exact dvd_antisymm_of_normalize_eq hmonic.normalize_eq_self hf.normalize_eq_self hdiv hrev

/-- The reconstruction theorem in the list representation used by the programs. -/
theorem componentFactors_list_prod (f : Polynomial (ZMod 2)) (hf : f.Monic)
    [Finite (AdjoinRoot f)]
    (hsq : Function.Bijective (fun x : AdjoinRoot f => x * x))
    (l : List (Polynomial (ZMod 2)))
    (hl : ComponentFamily (l.map (AdjoinRoot.mk f)))
    (he : ∀ E ∈ l, PrimitiveBinaryComponent (AdjoinRoot.mk f E)) :
    (l.map (componentFactor f)).prod = f := by
  have hpair : l.Pairwise (fun E H => AdjoinRoot.mk f E * AdjoinRoot.mk f H = 0) :=
    List.pairwise_map.mp hl.orthogonal
  have horth : Pairwise (fun i j : Fin l.length =>
      AdjoinRoot.mk f (l.get i) * AdjoinRoot.mk f (l.get j) = 0) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair.rel_get_of_lt h
    · rw [mul_comm]
      exact hpair.rel_get_of_lt h
  have hsum : (∑ i : Fin l.length, AdjoinRoot.mk f (l.get i)) = 1 := by
    simpa only [List.get_eq_getElem, Fin.sum_univ_fun_getElem] using hl.sum_eq_one
  have hp := componentFactors_prod f hf hsq (fun i : Fin l.length => l.get i)
    (fun i => he _ (List.get_mem l i)) horth hsum
  simpa only [List.get_eq_getElem, Fin.prod_univ_fun_getElem] using hp

/-- The quotient map reads coefficient bits by evaluation at its canonical root. -/
theorem mk_polyOfBits (f : Polynomial (ZMod 2)) (a : Cost.BitStr) :
    AdjoinRoot.mk f (polyOfBits a) = BinaryPolynomial.evalBits (AdjoinRoot.root f) a := by
  rw [← AdjoinRoot.aeval_eq]
  exact BinaryPolynomial.eval₂_polyOfBits (algebraMap (ZMod 2) (AdjoinRoot f)) _ a

/-- Canonical coordinate bits give a polynomial representative of the quotient element. -/
@[simp] theorem mk_polyOfBits_toBits (f : Polynomial (ZMod 2)) (hf : f.Monic)
    (x : AdjoinRoot f) :
    AdjoinRoot.mk f (polyOfBits (toBits f hf x)) = x := by
  rw [mk_polyOfBits, evalBits_toBits]

/-- Canonical representatives of a primitive component family yield the complete factorization. -/
theorem componentFactors_toBits_prod (f : Polynomial (ZMod 2)) (hf : f.Monic)
    [Finite (AdjoinRoot f)]
    (hsq : Function.Bijective (fun x : AdjoinRoot f => x * x))
    (l : List (AdjoinRoot f)) (hl : ComponentFamily l)
    (he : ∀ e ∈ l, PrimitiveBinaryComponent e) :
    (l.map (fun e => componentFactor f (polyOfBits (toBits f hf e)))).prod = f := by
  have hrep : (l.map (fun e => polyOfBits (toBits f hf e))).map (AdjoinRoot.mk f) = l := by
    simp only [List.map_map, Function.comp_def, mk_polyOfBits_toBits]
    exact List.map_id l
  have hfam : ComponentFamily
      ((l.map (fun e => polyOfBits (toBits f hf e))).map (AdjoinRoot.mk f)) := hrep.symm ▸ hl
  have hp := componentFactors_list_prod f hf hsq
    (l.map (fun e => polyOfBits (toBits f hf e))) hfam (by
      intro E hE
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hE
      simpa only [mk_polyOfBits_toBits] using he e he')
  simpa only [List.map_map, Function.comp_def] using hp

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientOrbit -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Polynomial products with coefficients in an explicit binary quotient -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

variable {R : Type*} [CommRing R]

/-- Interpret a list of binary coefficient vectors as a polynomial. -/
def coeffPolynomial (z : R) : List BitStr → Polynomial R
  | [] => 0
  | c :: cs => C (evalBits z c) + X * coeffPolynomial z cs

@[simp] theorem coeffPolynomial_nil (z : R) : coeffPolynomial z [] = 0 := rfl

@[simp] theorem coeffPolynomial_cons (z : R) (c : BitStr) (cs : List BitStr) :
    coeffPolynomial z (c :: cs) = C (evalBits z c) + X * coeffPolynomial z cs := rfl

/-- Multiply by a linear factor, with an extra constant coefficient carried in. -/
def linearMulCarry (p a carry : BitStr) (cs : List BitStr) : List BitStr :=
  (carry :: cs).zipWith xorBits ((cs.map (mulReduce p a)) ++ [zeroBits p])

/-- Multiplication by `X + a` on encoded coefficient lists. -/
def linearMulBits (p a : BitStr) (cs : List BitStr) : List BitStr :=
  linearMulCarry p a (zeroBits p) cs

@[simp] theorem length_linearMulCarry (p a carry : BitStr) (cs : List BitStr) :
    (linearMulCarry p a carry cs).length = cs.length + 1 := by
  simp [linearMulCarry]

@[simp] theorem length_linearMulBits (p a : BitStr) (cs : List BitStr) :
    (linearMulBits p a cs).length = cs.length + 1 := length_linearMulCarry ..

/-- The carried linear multiplication preserves correct coefficient widths. -/
theorem linearMulCarry_width (p a carry : BitStr) (cs : List BitStr)
    (ha : a.length = p.length) (hc : carry.length = p.length)
    (hs : ∀ c ∈ cs, c.length = p.length) :
    ∀ c ∈ linearMulCarry p a carry cs, c.length = p.length := by
  induction cs generalizing carry with
  | nil =>
    simp only [linearMulCarry, List.map_nil, List.nil_append, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.mem_singleton]
    intro c he
    subst c
    simp [hc]
  | cons c cs ih =>
    have hhead := hs c (by simp)
    have htail : ∀ d ∈ cs, d.length = p.length := fun d hd => hs d (by simp [hd])
    change ∀ d ∈ xorBits carry (mulReduce p a c) :: linearMulCarry p a c cs,
      d.length = p.length
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [hc, length_mulReduce p a c ha]
    · exact ih c hhead htail d hd

/-- Linear multiplication has exactly the expected polynomial semantics. -/
theorem coeffPolynomial_linearMulCarry [CharP R 2] (z : R)
    (p a carry : BitStr) (cs : List BitStr)
    (hz : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) (hc : carry.length = p.length)
    (hs : ∀ c ∈ cs, c.length = p.length) :
    coeffPolynomial z (linearMulCarry p a carry cs) =
      C (evalBits z carry) + (X + C (evalBits z a)) * coeffPolynomial z cs := by
  induction cs generalizing carry with
  | nil =>
    simp only [linearMulCarry, List.map_nil, List.nil_append, List.zipWith_cons_cons,
      List.zipWith_nil_left, coeffPolynomial_cons, coeffPolynomial_nil, mul_zero, add_zero]
    rw [evalBits_xor z _ _ (by simp [hc]), evalBits_zeroBits, add_zero]
  | cons c cs ih =>
    have hhead := hs c (by simp)
    have htail : ∀ d ∈ cs, d.length = p.length := fun d hd => hs d (by simp [hd])
    change C (evalBits z (xorBits carry (mulReduce p a c))) +
      X * coeffPolynomial z (linearMulCarry p a c cs) = _
    rw [evalBits_xor z _ _ (hc.trans (length_mulReduce p a c ha).symm),
      evalBits_mulReduce z p a c ha hz, ih c hhead htail, coeffPolynomial_cons]
    simp only [map_add, map_mul]
    ring

/-- Multiplication by a linear factor is correct in any represented binary algebra. -/
theorem coeffPolynomial_linearMulBits [CharP R 2] (z : R) (p a : BitStr)
    (cs : List BitStr) (hz : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) (hs : ∀ c ∈ cs, c.length = p.length) :
    coeffPolynomial z (linearMulBits p a cs) =
      (X + C (evalBits z a)) * coeffPolynomial z cs := by
  rw [linearMulBits, coeffPolynomial_linearMulCarry z p a _ cs hz ha (length_zeroBits p) hs,
    evalBits_zeroBits, map_zero, zero_add]

/-- Scalar multiplication of all coefficient vectors by a supplied quotient element. -/
def scaleCoeffProg : PolyTimeFun (List BitStr × BitStr × BitStr) (List BitStr) :=
  mapWith (mulReduceProg.comp ((fst.comp snd).pair ((snd.comp snd).pair fst)))

/-- A uniform linear-factor multiplication program on arbitrary nested lists. -/
def linearMulCarryProg : PolyTimeFun (BitStr × BitStr × BitStr × List BitStr) (List BitStr) :=
  let p := fst
  let a := fst.comp snd
  let carry := fst.comp (snd.comp snd)
  let cs := snd.comp (snd.comp snd)
  let scaled := scaleCoeffProg.comp (cs.pair (p.pair a))
  let padded := append.comp (scaled.pair (cons (zeroBitsProg.comp p) (const [])))
  (map xorBitsProg).comp (zip.comp ((cons carry cs).pair padded))

@[simp] theorem linearMulCarryProg_apply (p a carry : BitStr) (cs : List BitStr) :
    linearMulCarryProg (p, a, carry, cs) = linearMulCarry p a carry cs := by
  change (((carry :: cs).zip ((cs.map (mulReduce p a)) ++ [zeroBits p])).map
    (fun pair => xorBits pair.1 pair.2)) = _
  exact List.map_zip_eq_zipWith

/-- Polynomial-time multiplication by one encoded monic linear factor. -/
def linearMulBitsProg : PolyTimeFun (BitStr × BitStr × List BitStr) (List BitStr) :=
  linearMulCarryProg.comp
    (fst.pair ((fst.comp snd).pair ((zeroBitsProg.comp fst).pair (snd.comp snd))))

@[simp] theorem linearMulBitsProg_apply (p a : BitStr) (cs : List BitStr) :
    linearMulBitsProg (p, a, cs) = linearMulBits p a cs := by
  change linearMulCarryProg (p, a, zeroBits p, cs) = _
  rw [linearMulCarryProg_apply]
  rfl

/-- Malformed coefficient arithmetic cannot increase a retained coefficient width. -/
theorem linearMulCarry_width_le (p a carry : BitStr) (cs : List BitStr) (N : ℕ)
    (hc : carry.length ≤ N) (hs : ∀ c ∈ cs, c.length ≤ N) :
    ∀ c ∈ linearMulCarry p a carry cs, c.length ≤ N := by
  induction cs generalizing carry with
  | nil =>
    intro c he
    have heq : c = xorBits carry (zeroBits p) := by simpa [linearMulCarry] using he
    rw [heq, length_xorBits]
    exact (min_le_left _ _).trans hc
  | cons c cs ih =>
    change ∀ d ∈ xorBits carry (mulReduce p a c) :: linearMulCarry p a c cs, d.length ≤ N
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [length_xorBits]
      exact (min_le_left _ _).trans hc
    · exact ih c (hs c (by simp)) (fun d hd => hs d (by simp [hd])) d hd

/-- Modulus and accumulated coefficient list for a product of linear factors. -/
abbrev ProductState := BitStr × List BitStr

/-- Multiply the accumulated polynomial by the next supplied linear factor. -/
def productStep (s : ProductState) (a : BitStr) : ProductState :=
  (s.1, linearMulBits s.1 a s.2)

/-- The product loop retains its modulus and adds one coefficient per iteration. -/
theorem fold_productStep_shape (bs : List BitStr) (s : ProductState) :
    (bs.foldl productStep s).1 = s.1 ∧
      (bs.foldl productStep s).2.length = s.2.length + bs.length := by
  induction bs generalizing s with
  | nil => simp
  | cons a bs ih =>
    have h := ih (productStep s a)
    simpa only [List.foldl_cons, productStep, length_linearMulBits, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1 bs.length] using h

/-- Every coefficient width remains bounded independently of the number of factors. -/
theorem fold_productStep_width (bs : List BitStr) (p : BitStr) (cs : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (hs : ∀ c ∈ cs, c.length ≤ N) :
    ∀ c ∈ (bs.foldl productStep (p, cs)).2, c.length ≤ N := by
  induction bs generalizing cs with
  | nil => exact hs
  | cons a bs ih =>
    apply ih (linearMulBits p a cs)
    exact linearMulCarry_width_le p a (zeroBits p) cs N (by simpa using hp) hs

/-- Valid fixed-width coefficients remain valid through the product loop. -/
theorem fold_productStep_width_eq (bs : List BitStr) (p : BitStr) (cs : List BitStr)
    (hb : ∀ a ∈ bs, a.length = p.length) (hs : ∀ c ∈ cs, c.length = p.length) :
    ∀ c ∈ (bs.foldl productStep (p, cs)).2, c.length = p.length := by
  induction bs generalizing cs with
  | nil => exact hs
  | cons a bs ih =>
    apply ih (linearMulBits p a cs) (fun b hb' => hb b (by simp [hb']))
    exact linearMulCarry_width p a _ cs (hb a (by simp)) (length_zeroBits p) hs

/-- The accumulated coefficient polynomial is the product of all supplied factors. -/
theorem coeffPolynomial_fold_productStep [CharP R 2] (z : R) (p : BitStr)
    (bs cs : List BitStr) (hz : z ^ p.length = evalBits z p)
    (hb : ∀ a ∈ bs, a.length = p.length) (hs : ∀ c ∈ cs, c.length = p.length) :
    coeffPolynomial z (bs.foldl productStep (p, cs)).2 =
      (bs.map (fun a => X + C (evalBits z a))).prod * coeffPolynomial z cs := by
  induction bs generalizing cs with
  | nil => simp
  | cons a bs ih =>
    have ha := hb a (by simp)
    have ht : ∀ b ∈ bs, b.length = p.length := fun b hb' => hb b (by simp [hb'])
    have hc := linearMulCarry_width p a (zeroBits p) cs ha (length_zeroBits p) hs
    change coeffPolynomial z (bs.foldl productStep (p, linearMulBits p a cs)).2 = _
    rw [ih (linearMulBits p a cs) ht hc, coeffPolynomial_linearMulBits z p a cs hz ha hs]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- Product of the monic linear factors with the supplied roots. -/
def linearProductBits (p : BitStr) (bs : List BitStr) : List BitStr :=
  (bs.foldl productStep (p, [oneBits p])).2

/-- The encoded product has the expected polynomial semantics. -/
theorem coeffPolynomial_linearProductBits [CharP R 2] (z : R) (p : BitStr)
    (bs : List BitStr) (hp : p ≠ []) (hz : z ^ p.length = evalBits z p)
    (hb : ∀ a ∈ bs, a.length = p.length) :
    coeffPolynomial z (linearProductBits p bs) =
      (bs.map (fun a => X + C (evalBits z a))).prod := by
  rw [linearProductBits, coeffPolynomial_fold_productStep z p bs [oneBits p] hz hb
    (by intro c hc; obtain rfl := List.mem_singleton.mp hc; exact length_oneBits p)]
  simp [evalBits_oneBits z p hp]

def productStepProg : PolyTimeFun (ProductState × BitStr) ProductState :=
  congr ((fst.comp fst).pair (linearMulBitsProg.comp
    ((fst.comp fst).pair (snd.pair (snd.comp fst)))))
    (fun q => productStep q.1 q.2) (by
      rintro ⟨⟨p, cs⟩, a⟩
      change (p, linearMulBitsProg (p, a, cs)) = (p, linearMulBits p a cs)
      rw [linearMulBitsProg_apply])

/-- Nested coefficient-list encoded size is polynomial in count and width. -/
theorem esize_coefficients_le (cs : List BitStr) (N : ℕ)
    (hs : ∀ c ∈ cs, c.length ≤ N) : esize cs ≤ cs.length * (4 * N + 2) + 1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := esize_bitStr_le c
    have hl := hs c (by simp)
    have ht := ih (fun d hd => hs d (by simp [hd]))
    rw [esize_list_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem productStep_bounded : FoldBounded productStepProg (10 * X ^ 2 + 10 * X + 10) := by
  intro bs s pre post heq
  rcases s with ⟨p, cs⟩
  let N := esize (bs, p, cs)
  have hp : p.length ≤ N := by
    have h := length_le_esize_list p
    simp only [N, esize_prod]
    omega
  have hc : cs.length ≤ N := by
    have h := length_le_esize_list cs
    simp only [N, esize_prod]
    omega
  have hb : pre.length ≤ N := by
    have h := length_le_esize_list bs
    have he := congrArg List.length heq
    simp only [N, esize_prod, List.length_append] at *
    omega
  have hw : ∀ c ∈ cs, c.length ≤ N := by
    intro c hc'
    have h₁ := esize_mem_le hc'
    have h₂ := length_le_esize_bitStr c
    simp only [N, esize_prod]
    omega
  have hs := fold_productStep_shape pre (p, cs)
  have hsize := esize_coefficients_le _ N (fold_productStep_width pre p cs N hp hw)
  have hlen : (pre.foldl productStep (p, cs)).2.length = cs.length + pre.length := hs.2
  have hn : (pre.foldl productStep (p, cs)).2.length ≤ 2 * N := by omega
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  have hpe : esize p ≤ N := by simp only [N, esize_prod]; omega
  change esize (pre.foldl productStep (p, cs)) ≤ _
  rw [esize_prod, hs.1]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize p + esize (pre.foldl productStep (p, cs)).2 + 1 ≤ 10 * N ^ 2 + 10 * N + 10
  nlinarith

/-- One globally polynomial-time program for a product of encoded linear factors. -/
def linearProductBitsProg : PolyTimeFun (BitStr × List BitStr) (List BitStr) :=
  snd.comp ((foldl productStepProg (10 * X ^ 2 + 10 * X + 10) productStep_bounded).comp
    (snd.pair (fst.pair (cons (oneBitsProg.comp fst) (const [])))))

@[simp] theorem linearProductBitsProg_apply (p : BitStr) (bs : List BitStr) :
    linearProductBitsProg (p, bs) = linearProductBits p bs := rfl

/-- State for successive Frobenius powers, retaining the modulus. -/
abbrev SquareState := BitStr × BitStr

/-- One repeated-squaring step in a supplied binary quotient. -/
def squareStep (s : SquareState) : SquareState := (s.1, mulReduce s.1 s.2 s.2)

/-- Squaring cannot increase the width even on malformed inputs. -/
theorem iterate_squareStep_shape (n : ℕ) (s : SquareState) :
    (squareStep^[n] s).1 = s.1 ∧ (squareStep^[n] s).2.length ≤ s.2.length := by
  induction n generalizing s with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hm, hw⟩ := ih (squareStep s)
    exact ⟨hm, hw.trans (length_mulReduce_le ..)⟩

/-- Repeated squaring preserves the fixed-width representation. -/
theorem iterate_squareStep_width (n : ℕ) (p a : BitStr) (ha : a.length = p.length) :
    (squareStep^[n] (p, a)).2.length = p.length := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (length_mulReduce p a a ha)

/-- Repeated squaring computes the corresponding Frobenius power. -/
theorem evalBits_iterate_squareStep [CharP R 2] (z : R) (n : ℕ) (p a : BitStr)
    (hz : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    evalBits z (squareStep^[n] (p, a)).2 = evalBits z a ^ (2 ^ n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change evalBits z (squareStep^[n] (p, mulReduce p a a)).2 = _
    rw [ih _ (length_mulReduce p a a ha), evalBits_mulReduce z p a a ha hz]
    rw [← pow_two, ← pow_mul, pow_succ, Nat.mul_comm (2 ^ n) 2]

def squareStepProg : PolyTimeFun SquareState SquareState := fst.pair squareProg

theorem squareStep_bounded (n : ℕ) (s : SquareState) :
    esize ((squareStepProg : SquareState → SquareState)^[n] s) ≤
      (5 * X + 5 : Polynomial ℕ).eval (esize s) := by
  change esize (squareStep^[n] s) ≤ _
  obtain ⟨hm, hw⟩ := iterate_squareStep_shape n s
  have ha := esize_bitStr_le (squareStep^[n] s).2
  have hb := length_le_esize_bitStr s.2
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hm]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- The first Frobenius powers of a supplied represented element. -/
def orbitBits (u : Unary) (p a : BitStr) : List BitStr :=
  (recordIterates squareStep u (p, a)).map Prod.snd

/-- The orbit list has exactly its unary budget of elements. -/
@[simp] theorem length_orbitBits (u : Unary) (p a : BitStr) :
    (orbitBits u p a).length = u.length := by simp [orbitBits, recordIterates]

/-- Every orbit element has the supplied modulus width. -/
theorem orbitBits_width (u : Unary) (p a : BitStr) (ha : a.length = p.length) :
    ∀ b ∈ orbitBits u p a, b.length = p.length := by
  intro b hb
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  exact iterate_squareStep_width i p a ha

/-- The orbit encodes exactly the specified list of Frobenius powers. -/
theorem map_evalBits_orbitBits [CharP R 2] (z : R) (u : Unary) (p a : BitStr)
    (hz : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    (orbitBits u p a).map (evalBits z) =
      List.ofFn (fun i : Fin u.length => evalBits z a ^ (2 ^ (i : ℕ))) := by
  simp only [orbitBits, recordIterates, List.map_ofFn]
  congr 1
  funext i
  exact evalBits_iterate_squareStep z i p a hz ha

/-- A polynomial-time orbit printer, valid on every raw input. -/
def orbitBitsProg : PolyTimeFun (Unary × BitStr × BitStr) (List BitStr) :=
  (map snd).comp (recordIteratesProg squareStepProg (5 * X + 5) squareStep_bounded)

@[simp] theorem orbitBitsProg_apply (u : Unary) (p a : BitStr) :
    orbitBitsProg (u, p, a) = orbitBits u p a := rfl

/-- Multiply the monic linear factors for a specified Frobenius orbit. -/
def orbitProductBits (u : Unary) (p a : BitStr) : List BitStr :=
  linearProductBits p (orbitBits u p a)

/-- A uniform polynomial-time Frobenius-orbit product program. -/
def orbitProductBitsProg : PolyTimeFun (Unary × BitStr × BitStr) (List BitStr) :=
  linearProductBitsProg.comp ((fst.comp snd).pair orbitBitsProg)

@[simp] theorem orbitProductBitsProg_apply (u : Unary) (p a : BitStr) :
    orbitProductBitsProg (u, p, a) = orbitProductBits u p a := by
  change linearProductBitsProg (p, orbitBits u p a) = _
  rw [linearProductBitsProg_apply]
  rfl

/-- The printed product equals the product of the Frobenius conjugate linear factors. -/
theorem coeffPolynomial_orbitProductBits [CharP R 2] (z : R) (u : Unary) (p a : BitStr)
    (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    coeffPolynomial z (orbitProductBits u p a) =
      (List.ofFn (fun i : Fin u.length => X + C (evalBits z a ^ (2 ^ (i : ℕ))))).prod := by
  rw [orbitProductBits, coeffPolynomial_linearProductBits z p _ hp hz (orbitBits_width u p a ha)]
  have h := congrArg (fun l : List R => (l.map (fun x => X + C x)).prod)
    (map_evalBits_orbitBits z u p a hz ha)
  simpa only [List.map_map, List.map_ofFn, Function.comp_def] using h

/-- Every printed coefficient has the prescribed quotient width. -/
theorem orbitProductBits_width (u : Unary) (p a : BitStr) (ha : a.length = p.length) :
    ∀ c ∈ orbitProductBits u p a, c.length = p.length := by
  apply fold_productStep_width_eq _ p [oneBits p] (orbitBits_width u p a ha)
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact length_oneBits p

/-- The orbit product has exactly one more coefficient than its orbit length. -/
@[simp] theorem length_orbitProductBits (u : Unary) (p a : BitStr) :
    (orbitProductBits u p a).length = u.length + 1 := by
  have h := (fold_productStep_shape (orbitBits u p a) (p, [oneBits p])).2
  simpa only [orbitProductBits, linearProductBits, List.length_singleton, length_orbitBits,
    Nat.add_comm 1 u.length] using h

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryComponentsProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Polynomial-time fixed-space component separation -/

noncomputable section

namespace MIPRE.LowDegree.BinaryLinear

open Cost Cost.PolyTimeFun Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def nonzeroRowProg : PolyTimeFun BitStr Bool :=
  congr (ite (SAT.ArrayProg.eqBits.comp ((PolyTimeFun.id _).pair (map (const false))))
    (const false) (const true)) nonzeroRow (by
      intro v
      change (if decide (v = zeroRow v) then false else true) = decide (¬v = zeroRow v)
      rw [decide_not]
      cases decide (v = zeroRow v) <;> rfl)

def keepRowProg : PolyTimeFun BitStr (List BitStr) :=
  ite nonzeroRowProg (cons (PolyTimeFun.id _) (const [])) (const [])

def splitBitsProg : PolyTimeFun (BitStr × BitStr) (List BitStr) :=
  congr (append.comp ((keepRowProg.comp groupMulBitsProg).pair
    (keepRowProg.comp (BinaryPolynomial.xorBitsProg.comp (fst.pair groupMulBitsProg)))))
    (fun p => splitBits p.1 p.2) (by
      rintro ⟨e, b⟩
      change (if nonzeroRow (groupMulBitsProg (e, b)) then [groupMulBitsProg (e, b)] else []) ++
        (if nonzeroRow (BinaryPolynomial.xorBits e (groupMulBitsProg (e, b))) then
          [BinaryPolynomial.xorBits e (groupMulBitsProg (e, b))] else []) = _
      unfold splitBits
      split <;> split <;> simp_all)

def flattenBitsProg : PolyTimeFun (List (List BitStr)) (List BitStr) :=
  congr ((foldlAdd append X (by
    intro l r
    have h := esize_list_append l r
    simp only [append_apply, eval_X]
    omega)).comp ((PolyTimeFun.id _).pair (const []))) List.flatten (by
      intro l
      change l.foldl (fun a b => a ++ b) [] = l.flatten
      simpa using (List.foldl_append_eq_append (l := l) (l' := []) (f := fun b => b)))

def splitBitsCappedProg : PolyTimeFun (Unary × List BitStr × BitStr) (List BitStr) :=
  take.comp ((flattenBitsProg.comp ((mapWith splitBitsProg).comp snd)).pair fst)

@[simp] theorem splitBitsCappedProg_apply (u : Unary) (l : List BitStr) (b : BitStr) :
    splitBitsCappedProg (u, l, b) = splitBitsCapped u l b := by
  change (List.flatten (l.map (fun e => splitBits e b))).take u.length = _
  simp only [splitBitsCapped, List.flatMap_def]

def componentStep (s : Unary × List BitStr) (b : BitStr) : Unary × List BitStr :=
  (s.1, splitBitsCapped s.1 s.2 b)

def componentStepProg : PolyTimeFun ((Unary × List BitStr) × BitStr) (Unary × List BitStr) :=
  congr ((fst.comp fst).pair (splitBitsCappedProg.comp
    ((fst.comp fst).pair ((snd.comp fst).pair snd))))
    (fun p => componentStep p.1 p.2) (by rintro ⟨⟨u, l⟩, b⟩; simp [componentStep])

theorem splitBitsCapped_width (u : Unary) (l : List BitStr) (b : BitStr) (N : ℕ)
    (hl : ∀ e ∈ l, e.length ≤ N) : ∀ e ∈ splitBitsCapped u l b, e.length ≤ N := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp (List.mem_of_mem_take he)
  rw [splitBits_width x b e he]
  exact hl x hx

theorem fold_componentStep_width (bs : List BitStr) (u : Unary) (l : List BitStr) (N : ℕ)
    (hl : ∀ e ∈ l, e.length ≤ N) :
    ∀ e ∈ (bs.foldl componentStep (u, l)).2, e.length ≤ N := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b bs ih => exact ih _ (splitBitsCapped_width u l b N hl)

theorem fold_componentStep_dimension (bs : List BitStr) (u : Unary) (l : List BitStr) :
    (bs.foldl componentStep (u, l)).1 = u := by
  induction bs generalizing l with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem fold_componentStep_length (bs : List BitStr) (u : Unary) (l : List BitStr) (N : ℕ)
    (hu : u.length ≤ N) (hl : l.length ≤ N) :
    (bs.foldl componentStep (u, l)).2.length ≤ N := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b bs ih =>
    apply ih
    exact (List.length_take_le _ _).trans hu

theorem esize_rows_of_width (l : List BitStr) (N : ℕ)
    (hl : ∀ e ∈ l, e.length ≤ N) : esize l ≤ l.length * (4 * N + 2) + 1 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := (esize_bitStr_le e).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 (hl e (by simp))) 1)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    rw [esize_list_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem componentStep_bounded : FoldBounded componentStepProg (5 * X ^ 2 + 5 * X + 5) := by
  intro bs s pre post hbs
  rcases s with ⟨u, l⟩
  let N := esize (bs, u, l)
  have hu : u.length ≤ N := by
    have h := length_le_esize_list u
    simp only [N, esize_prod]
    omega
  have hl : l.length ≤ N := by
    have h := length_le_esize_list l
    simp only [N, esize_prod]
    omega
  have hw : ∀ e ∈ l, e.length ≤ N := by
    intro e he
    have h₁ := esize_mem_le he
    have h₂ := length_le_esize_bitStr e
    simp only [N, esize_prod]
    omega
  have hh := esize_rows_of_width _ N (fold_componentStep_width pre u l N hw)
  have hn := fold_componentStep_length pre u l N hu hl
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  change esize (pre.foldl componentStep (u, l)) ≤ _
  rw [esize_prod, fold_componentStep_dimension]
  have he : esize u ≤ N := by simp only [N, esize_prod]; omega
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize u + esize (pre.foldl componentStep (u, l)).2 + 1 ≤ 5 * N ^ 2 + 5 * N + 5
  nlinarith

/-- Split by every computed fixed-space generator. Clipping controls malformed inputs too. -/
def groupComponentsProg : PolyTimeFun Unary (List BitStr) :=
  snd.comp ((foldl componentStepProg (5 * X ^ 2 + 5 * X + 5) componentStep_bounded).comp
    (groupFixedGeneratorsProg.pair ((PolyTimeFun.id _).pair
      (cons (unitBitsProg.comp ((const 0).pair (PolyTimeFun.id _))) (const [])))))

theorem fold_componentStep_encoding {k : ℕ} [NeZero k]
    (bs l : List (AddMonoidAlgebra (ZMod 2) (Fin k)))
    (hl : ComponentFamily l) (hb : ∀ b ∈ bs, b * b = b) :
    (bs.map (fun z => vectorBits (groupCoordinates k z))).foldl componentStep
      (unary k, l.map (fun z => vectorBits (groupCoordinates k z))) =
    (unary k, (splitAllComponents l bs).map (fun z => vectorBits (groupCoordinates k z))) := by
  induction bs generalizing l with
  | nil => rfl
  | cons b bs ih =>
    have hbb := hb b (by simp)
    rw [List.map_cons, List.foldl_cons]
    change (bs.map _).foldl componentStep (unary k, splitBitsCapped _ _ _) = _
    rw [splitBitsCapped_encoding l hl b hbb, ih _ (hl.split hbb)
      (fun x hx => hb x (by simp [hx]))]
    rfl

theorem unitBits_group_one (k : ℕ) [NeZero k] :
    unitBits k 0 = vectorBits (groupCoordinates k (1 : AddMonoidAlgebra (ZMod 2) (Fin k))) := by
  rw [show unitBits k 0 = vectorBits (Pi.single (0 : Fin k) 1) from
    by simpa using unitBits_eq_vectorBits (0 : Fin k)]
  congr 1
  funext i
  change Pi.single (0 : Fin k) 1 i = (AddMonoidAlgebra.single 0 1).coeff i
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The raw program prints precisely the nonzero primitive components, in deterministic order. -/
theorem groupComponentsProg_correct (k : ℕ) [NeZero k] :
    groupComponentsProg (unary k) =
      (groupComponents k).map (fun z => vectorBits (groupCoordinates k z)) := by
  have hg : groupFixedGeneratorsProg (unary k) =
      (groupFixedFamily k).map (fun z => vectorBits (groupCoordinates k z)) := by
    rw [groupFixedGeneratorsProg_correct]
    simp only [groupFixedFamily, List.map_ofFn]
    rfl
  have hu : ComponentFamily ([1] : List (AddMonoidAlgebra (ZMod 2) (Fin k))) := by
    constructor <;> simp
  change ((groupFixedGeneratorsProg (unary k)).foldl componentStep
    (unary k, [unitBits (unary k).length 0])).2 = _
  rw [hg, length_unary, unitBits_group_one]
  change ((groupFixedFamily k |>.map (fun z => vectorBits (groupCoordinates k z))).foldl
    componentStep (unary k, ([1] : List (AddMonoidAlgebra (ZMod 2) (Fin k))).map
      (fun z => vectorBits (groupCoordinates k z)))).2 = _
  rw [fold_componentStep_encoding _ _ hu (groupFixedFamily_idempotent k)]
  rfl

end MIPRE.LowDegree.BinaryLinear

end

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientComponents -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Bounded component separation in binary polynomial quotients

Refine the unit by a supplied family of Frobenius-fixed vectors. The component
count is clipped to the quotient dimension on every iteration; the algebraic
orthogonality invariant proves that clipping is inert on valid inputs.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun Polynomial BinaryPolynomial

variable (f : Polynomial (ZMod 2)) (hf : f.Monic)

/-- Canonical encoding is injective for every monic quotient. -/
theorem toBits_injective : Function.Injective (toBits f hf) := by
  intro x y h
  have he := congrArg (ofBits f hf) h
  simpa only [ofBits_toBits] using he

/-- The zero row agrees with the canonical zero encoding. -/
theorem zeroRow_toBits (x : AdjoinRoot f) :
    BinaryLinear.zeroRow (toBits f hf x) = toBits f hf 0 := by
  simp only [BinaryLinear.zeroRow, toBits, List.map_ofFn, map_zero, Finsupp.zero_apply]
  rfl

/-- The raw zero test faithfully recognizes quotient zero on canonical encodings. -/
theorem nonzeroRow_toBits (x : AdjoinRoot f) :
    BinaryLinear.nonzeroRow (toBits f hf x) = decide (x ≠ 0) := by
  unfold BinaryLinear.nonzeroRow
  rw [zeroRow_toBits]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr (toBits_injective f hf).eq_iff

/-- Raw XOR agrees exactly with canonical encoding of quotient addition. -/
theorem xorBits_toBits (x y : AdjoinRoot f) :
    xorBits (toBits f hf x) (toBits f hf y) = toBits f hf (x + y) := by
  have h := congrArg (toBits f hf)
    (ofBits_xor f hf (toBits f hf x) (toBits f hf y) (length_toBits f hf x) (length_toBits f hf y))
  have hw : (xorBits (toBits f hf x) (toBits f hf y)).length = f.natDegree := by
    rw [length_xorBits, length_toBits, length_toBits, min_self]
  simpa only [xorBitsProg_apply, toBits_ofBits f hf _ hw, ofBits_toBits] using h

/-- Raw modular multiplication agrees with canonical quotient multiplication. -/
theorem mulReduce_toBits (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (x y : AdjoinRoot f) :
    mulReduce p (toBits f hf x) (toBits f hf y) = toBits f hf (x * y) := by
  have h := congrArg (toBits f hf)
    (ofBits_mulReduce f hf p (toBits f hf x) (toBits f hf y) hp hpoly
      (length_toBits f hf x) (length_toBits f hf y))
  simpa only [mulReduceProg_apply, toBits_ofBits f hf _
    ((length_mulReduce _ _ _ ((length_toBits f hf x).trans hp.symm)).trans hp), ofBits_toBits] using h

/-- One quotient split uses modular multiplication, XOR, and a zero test. -/
def splitBits (p e b : BitStr) : List BitStr :=
  let x := mulReduce p e b
  [x, xorBits e x].filter BinaryLinear.nonzeroRow

/-- Splitting never increases any component's coefficient width. -/
theorem splitBits_width (p e b : BitStr) : ∀ x ∈ splitBits p e b, x.length ≤ e.length := by
  intro x hx
  have hm := (List.mem_filter.mp hx).1
  rcases List.mem_cons.mp hm with rfl | hm
  · exact length_mulReduce_le _ _ _
  · rw [List.mem_singleton.mp hm, length_xorBits]
    exact min_le_left _ _

/-- The encoded split is exactly the abstract idempotent split. -/
theorem splitBits_encoding (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (e b : AdjoinRoot f) :
    splitBits p (toBits f hf e) (toBits f hf b) =
      (splitComponent e b).map (toBits f hf) := by
  unfold splitBits
  rw [mulReduce_toBits f hf p hp hpoly]
  dsimp only
  rw [xorBits_toBits]
  have he : e + e * b = e * (1 - b) := by
    nontriviality (AdjoinRoot f)
    let : CharP (AdjoinRoot f) 2 :=
      charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
    rw [CharTwo.sub_eq_add, mul_add, mul_one]
  rw [he]
  unfold splitComponent
  by_cases h₁ : e * b = 0 <;> by_cases h₂ : e * (1 - b) = 0 <;>
    simp [nonzeroRow_toBits, h₁, h₂]

/-- Refine the component list and retain at most the quotient dimension. -/
def splitBitsCapped (p : BitStr) (l : List BitStr) (b : BitStr) : List BitStr :=
  (l.flatMap (fun e => splitBits p e b)).take p.length

include hf in
/-- The quotient dimension is the degree of the monic modulus. -/
theorem finrank_eq : Module.finrank (ZMod 2) (AdjoinRoot f) = f.natDegree := by
  rw [(coordinateEquiv f hf).finrank_eq]
  simp

/-- The list cap is inert on a genuine family of orthogonal quotient idempotents. -/
theorem splitBitsCapped_encoding (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true]))
    (l : List (AdjoinRoot f)) (hl : ComponentFamily l)
    (b : AdjoinRoot f) (hb : b * b = b) :
    splitBitsCapped p (l.map (toBits f hf)) (toBits f hf b) =
      (splitComponents l b).map (toBits f hf) := by
  have he : (l.map (toBits f hf)).flatMap (fun e => splitBits p e (toBits f hf b)) =
      (splitComponents l b).map (toBits f hf) := by
    simp only [List.flatMap_map, splitBits_encoding f hf p hp hpoly,
      splitComponents, List.map_flatMap]
  unfold splitBitsCapped
  rw [he, List.take_of_length_le]
  let : Module.Finite (ZMod 2) (AdjoinRoot f) :=
    Module.Finite.equiv (coordinateEquiv f hf).symm
  simpa only [List.length_map, finrank_eq f hf, hp] using (hl.split hb).length_le_finrank

/-- Quotient modulus together with its current component list. -/
abbrev ComponentState := BitStr × List BitStr

/-- Refine once by the next supplied fixed-space generator. -/
def componentStep (s : ComponentState) (b : BitStr) : ComponentState :=
  (s.1, splitBitsCapped s.1 s.2 b)

/-- Refinement retains the modulus. -/
theorem fold_componentStep_modulus (bs : List BitStr) (p : BitStr) (l : List BitStr) :
    (bs.foldl componentStep (p, l)).1 = p := by
  induction bs generalizing l with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- Refined lists retain the original coefficient-width bound. -/
theorem splitBitsCapped_width (p : BitStr) (l : List BitStr) (b : BitStr) (N : ℕ)
    (hl : ∀ e ∈ l, e.length ≤ N) : ∀ e ∈ splitBitsCapped p l b, e.length ≤ N := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp (List.mem_of_mem_take he)
  exact (splitBits_width p x b e he).trans (hl x hx)

/-- Every partial refinement has the original maximum component width. -/
theorem fold_componentStep_width (bs : List BitStr) (p : BitStr) (l : List BitStr) (N : ℕ)
    (hl : ∀ e ∈ l, e.length ≤ N) :
    ∀ e ∈ (bs.foldl componentStep (p, l)).2, e.length ≤ N := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b bs ih => exact ih _ (splitBitsCapped_width p l b N hl)

/-- The cap bounds the number of components even for malformed inputs. -/
theorem fold_componentStep_length (bs : List BitStr) (p : BitStr) (l : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (hl : l.length ≤ N) :
    (bs.foldl componentStep (p, l)).2.length ≤ N := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b bs ih => exact ih _ ((List.length_take_le _ _).trans hp)

/-- A single raw component split as a polynomial-time ambient program. -/
def splitBitsProg : PolyTimeFun (BitStr × BitStr × BitStr) (List BitStr) :=
  let e := fst.comp snd
  congr (append.comp ((BinaryLinear.keepRowProg.comp mulReduceProg).pair
    (BinaryLinear.keepRowProg.comp (xorBitsProg.comp (e.pair mulReduceProg)))))
    (fun s => splitBits s.1 s.2.1 s.2.2) (by
      intro s
      change (if BinaryLinear.nonzeroRow (mulReduce s.1 s.2.1 s.2.2)
        then [mulReduce s.1 s.2.1 s.2.2] else []) ++
        (if BinaryLinear.nonzeroRow (xorBits s.2.1 (mulReduce s.1 s.2.1 s.2.2))
        then [xorBits s.2.1 (mulReduce s.1 s.2.1 s.2.2)] else []) = _
      unfold splitBits
      split <;> split <;> simp_all)

/-- Refine a raw list with one generator and apply the dimension cap. -/
def splitBitsCappedProg : PolyTimeFun (BitStr × List BitStr × BitStr) (List BitStr) :=
  let split : PolyTimeFun (BitStr × (BitStr × BitStr)) (List BitStr) :=
    splitBitsProg.comp ((fst.comp snd).pair (fst.pair (snd.comp snd)))
  congr (take.comp ((BinaryLinear.flattenBitsProg.comp ((mapWith split).comp
    ((fst.comp snd).pair (fst.pair (snd.comp snd))))).pair (length.comp fst)))
    (fun s => splitBitsCapped s.1 s.2.1 s.2.2) (by
      intro s
      change (List.flatten (s.2.1.map (fun e => splitBits s.1 e s.2.2))).take
        (unary s.1.length).length = _
      simp only [length_unary, splitBitsCapped, List.flatMap_def])

@[simp] theorem splitBitsCappedProg_apply (p : BitStr) (l : List BitStr) (b : BitStr) :
    splitBitsCappedProg (p, l, b) = splitBitsCapped p l b := rfl

def componentStepProg : PolyTimeFun (ComponentState × BitStr) ComponentState :=
  (fst.comp fst).pair (splitBitsCappedProg.comp
    ((fst.comp fst).pair ((snd.comp fst).pair snd)))

theorem componentStep_bounded : FoldBounded componentStepProg (5 * X ^ 2 + 5 * X + 5) := by
  intro bs s pre post _
  rcases s with ⟨p, l⟩
  let N := esize (bs, p, l)
  have hp : p.length ≤ N := by
    have h := length_le_esize_list p
    simp only [N, esize_prod]
    omega
  have hl : l.length ≤ N := by
    have h := length_le_esize_list l
    simp only [N, esize_prod]
    omega
  have hw : ∀ e ∈ l, e.length ≤ N := by
    intro e he
    have h₁ := esize_mem_le he
    have h₂ := length_le_esize_bitStr e
    simp only [N, esize_prod]
    omega
  have hh := BinaryLinear.esize_rows_of_width _ N (fold_componentStep_width pre p l N hw)
  have hn := fold_componentStep_length pre p l N hp hl
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  change esize (pre.foldl componentStep (p, l)) ≤ _
  rw [esize_prod, fold_componentStep_modulus]
  have he : esize p ≤ N := by simp only [N, esize_prod]; omega
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize p + esize (pre.foldl componentStep (p, l)).2 + 1 ≤ 5 * N ^ 2 + 5 * N + 5
  nlinarith

/-- Refine the unit by the supplied fixed-space generator list. -/
def componentsBits (p : BitStr) (bs : List BitStr) : List BitStr :=
  (bs.foldl componentStep (p, [oneBits p])).2

/-- Uniform polynomial-time quotient component separation. -/
def componentsBitsProg : PolyTimeFun (BitStr × List BitStr) (List BitStr) :=
  snd.comp ((foldl componentStepProg (5 * X ^ 2 + 5 * X + 5) componentStep_bounded).comp
    (snd.pair (fst.pair (cons (oneBitsProg.comp fst) (const [])))))

@[simp] theorem componentsBitsProg_apply (p : BitStr) (bs : List BitStr) :
    componentsBitsProg (p, bs) = componentsBits p bs := rfl

/-- The complete encoded refinement agrees with abstract component refinement. -/
theorem fold_componentStep_encoding (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true]))
    (bs l : List (AdjoinRoot f)) (hl : ComponentFamily l)
    (hb : ∀ b ∈ bs, b * b = b) :
    (bs.map (toBits f hf)).foldl componentStep (p, l.map (toBits f hf)) =
      (p, (splitAllComponents l bs).map (toBits f hf)) := by
  induction bs generalizing l with
  | nil => rfl
  | cons b bs ih =>
    have hbb := hb b (by simp)
    rw [List.map_cons, List.foldl_cons]
    change (bs.map _).foldl componentStep (p, splitBitsCapped _ _ _) = _
    rw [splitBitsCapped_encoding f hf p hp hpoly l hl b hbb, ih _ (hl.split hbb)
      (fun x hx => hb x (by simp [hx]))]
    rfl

/-- The Frobenius-fixed family in the program's specified deterministic order. -/
def fixedFamily : List (AdjoinRoot f) := List.ofFn (fixedGenerator f hf)

/-- The abstract component family produced by separating all fixed-space generators. -/
def components : List (AdjoinRoot f) := splitAllComponents [1] (fixedFamily f hf)

/-- Every generator in the computed fixed-space family is idempotent. -/
theorem fixedFamily_idempotent : ∀ b ∈ fixedFamily f hf, b * b = b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact fixedGenerator_idempotent f hf j

/-- All quotient idempotents lie in the span of the computed family. -/
theorem fixedFamily_spans (z : AdjoinRoot f) (hz : z * z = z) :
    z ∈ Submodule.span (ZMod 2) {b | b ∈ fixedFamily f hf} := by
  have hs : {b | b ∈ fixedFamily f hf} = Set.range (fixedGenerator f hf) := by
    ext b
    simp [fixedFamily]
  rw [hs]
  exact fixedGenerator_spans f hf z hz

/-- The computed abstract components are complete nonzero orthogonal idempotents. -/
theorem components_family [Nontrivial (AdjoinRoot f)] : ComponentFamily (components f hf) := by
  have hu : ComponentFamily ([1] : List (AdjoinRoot f)) := by constructor <;> simp
  exact hu.splitAll (fixedFamily_idempotent f hf)

/-- Separation of the complete fixed space makes every returned component primitive. -/
theorem components_primitive [Nontrivial (AdjoinRoot f)] :
    ∀ e ∈ components f hf, PrimitiveBinaryComponent e := by
  have hu : ComponentFamily ([1] : List (AdjoinRoot f)) := by constructor <;> simp
  exact splitAllComponents_primitive hu (fixedFamily_idempotent f hf) (fixedFamily_spans f hf)

/-- Fixed-width one is the canonical encoding of the quotient unit. -/
theorem oneBits_toBits (p : BitStr) (hp : p.length = f.natDegree) (hp0 : p ≠ []) :
    oneBits p = toBits f hf 1 := by
  apply (evalBits_eq_iff f hf _ _ ((length_oneBits p).trans hp) (length_toBits f hf 1)).mp
  rw [evalBits_oneBits _ p hp0, evalBits_toBits]

/-- Compute the primitive component encodings from the monic modulus alone. -/
def quotientComponentsProg : PolyTimeFun BitStr (List BitStr) :=
  componentsBitsProg.comp ((PolyTimeFun.id _).pair fixedGeneratorsProg)

/-- The uniform program computes precisely the abstract primitive components. -/
theorem quotientComponentsProg_correct (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) :
    quotientComponentsProg p = (components f hf).map (toBits f hf) := by
  have hdegree : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf.ne_zero]
    have hlen : 0 < p.length := List.length_pos_iff.mpr hp0
    exact_mod_cast (show f.natDegree ≠ 0 by omega)
  let : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdegree
  have hg : fixedGeneratorsProg p = (fixedFamily f hf).map (toBits f hf) := by
    rw [fixedGeneratorsProg_correct f hf p hp hpoly]
    simp only [fixedFamily, List.map_ofFn]
    rfl
  have hu : ComponentFamily ([1] : List (AdjoinRoot f)) := by constructor <;> simp
  change ((fixedGeneratorsProg p).foldl componentStep (p, [oneBits p])).2 = _
  rw [hg, oneBits_toBits f hf p hp hp0]
  change (((fixedFamily f hf).map (toBits f hf)).foldl componentStep
    (p, ([1] : List (AdjoinRoot f)).map (toBits f hf))).2 = _
  rw [fold_componentStep_encoding f hf p hp hpoly _ _ hu (fixedFamily_idempotent f hf)]
  rfl

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryOrbitPolynomial -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Algebra of closed binary Frobenius-orbit polynomials -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Polynomial

variable {R : Type*} [CommRing R]

/-- The monic polynomial product over a specified initial Frobenius orbit. -/
def orbitPolynomial (x : R) (n : ℕ) : Polynomial R :=
  (List.ofFn (fun i : Fin n => X + C (x ^ (2 ^ (i : ℕ))))).prod

@[simp] theorem orbitPolynomial_zero (x : R) : orbitPolynomial x 0 = 1 := rfl

/-- Splitting off the first conjugate shifts the remaining orbit by squaring. -/
theorem orbitPolynomial_succ (x : R) (n : ℕ) :
    orbitPolynomial x (n + 1) = (X + C x) * orbitPolynomial (x ^ 2) n := by
  rw [orbitPolynomial, List.ofFn_succ, List.prod_cons]
  simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_succ]
  congr 1
  congr 1
  congr 1
  funext i
  rw [pow_succ, Nat.mul_comm (2 ^ (i : ℕ)) 2, pow_mul]

/-- Splitting off the last conjugate gives the other endpoint of the same product. -/
theorem orbitPolynomial_succ' (x : R) (n : ℕ) :
    orbitPolynomial x (n + 1) = orbitPolynomial x n * (X + C (x ^ (2 ^ n))) := by
  rw [orbitPolynomial, List.ofFn_succ', List.prod_concat]
  rfl

/-- Every orbit polynomial is monic, including the empty orbit. -/
theorem orbitPolynomial_monic (x : R) (n : ℕ) : (orbitPolynomial x n).Monic := by
  induction n generalizing x with
  | zero => exact monic_one
  | succ n ih => rw [orbitPolynomial_succ]; exact (monic_X_add_C x).mul (ih _)

/-- The degree is the specified orbit length even when conjugates repeat. -/
@[simp] theorem natDegree_orbitPolynomial [Nontrivial R] (x : R) (n : ℕ) :
    (orbitPolynomial x n).natDegree = n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [orbitPolynomial_succ, (monic_X_add_C x).natDegree_mul (orbitPolynomial_monic _ _),
      natDegree_X_add_C, ih]
    omega

/-- Applying Frobenius to coefficients shifts the starting element by one conjugate. -/
theorem map_frobenius_orbitPolynomial [CharP R 2] (x : R) (n : ℕ) :
    (orbitPolynomial x n).map (frobenius R 2) = orbitPolynomial (x ^ 2) n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [orbitPolynomial_succ, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, frobenius_def, ih, orbitPolynomial_succ]

/-- A closed orbit gives a polynomial fixed by coefficient Frobenius. -/
theorem map_frobenius_orbitPolynomial_of_closed [IsDomain R] [CharP R 2]
    (x : R) (n : ℕ) (hx : x ^ (2 ^ n) = x) :
    (orbitPolynomial x n).map (frobenius R 2) = orbitPolynomial x n := by
  rw [map_frobenius_orbitPolynomial]
  apply mul_left_cancel₀ (monic_X_add_C x).ne_zero
  rw [← orbitPolynomial_succ, orbitPolynomial_succ', hx, mul_comm]

/-- Coefficients of a closed binary orbit polynomial belong to the prime field. -/
theorem orbitPolynomial_coeff_zero_or_one [IsDomain R] [CharP R 2]
    (x : R) (n : ℕ) (hx : x ^ (2 ^ n) = x) (i : ℕ) :
    (orbitPolynomial x n).coeff i = 0 ∨ (orbitPolynomial x n).coeff i = 1 := by
  have h := congrArg (fun p : Polynomial R => p.coeff i)
    (map_frobenius_orbitPolynomial_of_closed x n hx)
  rw [coeff_map, frobenius_def] at h
  have hz : (orbitPolynomial x n).coeff i * ((orbitPolynomial x n).coeff i - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, h, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)


/-- A nonempty binary orbit product vanishes at its starting element. -/
theorem eval_orbitPolynomial [CharP R 2] (x : R) (n : ℕ) (hn : 0 < n) :
    (orbitPolynomial x n).eval x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [orbitPolynomial_succ, eval_mul, eval_add, eval_X, eval_C,
    CharTwo.add_self_eq_zero, zero_mul]

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryQuotientReduced -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Squarefree binary quotients have bijective squaring -/

namespace MIPRE.LowDegree.BinaryQuotient

variable (f : Polynomial (ZMod 2))

/-- Squarefree divisibility rules out nilpotents in the binary quotient. -/
theorem square_injective (hs : Squarefree f) :
    Function.Injective (fun x : AdjoinRoot f => x * x) := by
  intro x y h
  change x * x = y * y at h
  have hz : (x - y) ^ 2 = 0 := by
    rw [← frobeniusLinear_apply, map_sub, frobeniusLinear_apply,
      frobeniusLinear_apply, pow_two, pow_two, h, sub_self]
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (x - y)
  apply sub_eq_zero.mp
  rw [← hg]
  apply AdjoinRoot.mk_eq_zero.mpr
  apply hs.isRadical 2 g
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_pow, hg, hz]

/-- A monic quotient is finite in its specified power-basis coordinates, so
injective squaring is bijective. No field or irreducibility assumption is used. -/
theorem square_bijective (hf : f.Monic) (hs : Squarefree f) :
    Function.Bijective (fun x : AdjoinRoot f => x * x) := by
  let : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) (coordinateEquiv f hf).symm.toEquiv
  exact ⟨square_injective f hs, Finite.surjective_of_injective (square_injective f hs)⟩

end MIPRE.LowDegree.BinaryQuotient

end

/- MIPRE.Foundations.LowDegree.BinaryOrbitDescent -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Descending a closed orbit product to binary coefficient bits -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

variable {R : Type*} [CommRing R]

/-- Coefficients of the interpreted nested list are the decoded list entries. -/
theorem coeff_coeffPolynomial (z : R) (cs : List BitStr) (i : ℕ) :
    (coeffPolynomial z cs).coeff i = evalBits z (cs.getD i []) := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih]

/-- Select the constant coordinate of each quotient coefficient. -/
def descendBits (cs : List BitStr) : BitStr := cs.map (fun c => c.headD false)

/-- Coefficient descent has a fixed linear-time list program. -/
def descendBitsProg : PolyTimeFun (List BitStr) BitStr := map (headD false)

@[simp] theorem descendBitsProg_apply (cs : List BitStr) :
    descendBitsProg cs = descendBits cs := rfl

/-- If every coefficient is its constant coordinate, descent recovers the same polynomial. -/
theorem map_polyOfBits_descendBits [Algebra (ZMod 2) R] (z : R) (cs : List BitStr)
    (hc : ∀ c ∈ cs, evalBits z c = ofBool (c.headD false)) :
    (polyOfBits (descendBits cs)).map (algebraMap (ZMod 2) R) = coeffPolynomial z cs := by
  induction cs with
  | nil => simp [descendBits, polyOfBits]
  | cons c cs ih =>
    have h := hc c (by simp)
    have ht := ih (fun d hd => hc d (by simp [hd]))
    change (polyOfBits (c.headD false :: descendBits cs)).map _ = _
    rw [polyOfBits_cons, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, ht, coeffPolynomial_cons, h]
    cases c.headD false <;> simp [ofBool]

variable (f : Polynomial (ZMod 2)) (hf : f.Monic)

include hf in
/-- In faithful fixed-width quotient coordinates, a zero or one has only its constant bit. -/
theorem evalBits_eq_head_of_zero_or_one (p c : BitStr)
    (hp : p.length = f.natDegree) (hc : c.length = f.natDegree) (hp0 : p ≠ [])
    (h : evalBits (AdjoinRoot.root f) c = 0 ∨ evalBits (AdjoinRoot.root f) c = 1) :
    evalBits (AdjoinRoot.root f) c = ofBool (c.headD false) := by
  rcases h with h | h
  · have he : c = zeroBits p := (evalBits_eq_iff f hf c (zeroBits p) hc
        ((length_zeroBits p).trans hp)).mp (by simpa using h)
    rw [he, evalBits_zeroBits]
    cases p <;> rfl
  · have he : c = oneBits p := (evalBits_eq_iff f hf c (oneBits p) hc
        ((length_oneBits p).trans hp)).mp (by rw [evalBits_oneBits _ p hp0]; exact h)
    rw [he, evalBits_oneBits _ p hp0]
    cases p with
    | nil => exact (hp0 rfl).elim
    | cons b bs => rfl

/-- Print binary coefficients of the supplied Frobenius orbit. -/
def orbitPolynomialBits (u : Unary) (p a : BitStr) : BitStr :=
  descendBits (orbitProductBits u p a)

/-- A uniform polynomial-time program for a binary orbit polynomial. -/
def orbitPolynomialBitsProg : PolyTimeFun (Unary × BitStr × BitStr) BitStr :=
  descendBitsProg.comp orbitProductBitsProg

@[simp] theorem orbitPolynomialBitsProg_apply (u : Unary) (p a : BitStr) :
    orbitPolynomialBitsProg (u, p, a) = orbitPolynomialBits u p a := by
  change descendBits (orbitProductBitsProg (u, p, a)) = _
  rw [orbitProductBitsProg_apply]
  rfl

include hf in
/-- Closing an orbit in an irreducible quotient justifies executable coefficient descent. -/
theorem map_orbitPolynomialBits [Fact (Irreducible f)] (u : Unary) (p a : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true]))
    (hp0 : p ≠ []) (ha : a.length = p.length)
    (hclosed : evalBits (AdjoinRoot.root f) a ^ (2 ^ u.length) =
      evalBits (AdjoinRoot.root f) a) :
    (polyOfBits (orbitPolynomialBits u p a)).map (algebraMap (ZMod 2) (AdjoinRoot f)) =
      orbitPolynomial (evalBits (AdjoinRoot.root f) a) u.length := by
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  have hprod : coeffPolynomial (AdjoinRoot.root f) (orbitProductBits u p a) =
      orbitPolynomial (evalBits (AdjoinRoot.root f) a) u.length :=
    coeffPolynomial_orbitProductBits _ u p a hp0 (root_eq f p hpoly) ha
  rw [orbitPolynomialBits, map_polyOfBits_descendBits _ _ ?_, hprod]
  intro c hc
  apply evalBits_eq_head_of_zero_or_one f hf p c hp
    ((orbitProductBits_width u p a ha c hc).trans hp) hp0
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hc
  have hcoeff : (coeffPolynomial (AdjoinRoot.root f) (orbitProductBits u p a)).coeff i =
      evalBits (AdjoinRoot.root f) c := by
    simp only [coeff_coeffPolynomial, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]
  rw [← hcoeff, hprod]
  exact orbitPolynomial_coeff_zero_or_one _ _ hclosed i

include hf in
/-- The descended orbit product is monic and has the requested orbit degree. -/
theorem orbitPolynomialBits_monic_natDegree [Fact (Irreducible f)]
    (u : Unary) (p a : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) (ha : a.length = p.length)
    (hclosed : evalBits (AdjoinRoot.root f) a ^ (2 ^ u.length) =
      evalBits (AdjoinRoot.root f) a) :
    (polyOfBits (orbitPolynomialBits u p a)).Monic ∧
      (polyOfBits (orbitPolynomialBits u p a)).natDegree = u.length := by
  have h := map_orbitPolynomialBits f hf u p a hp hpoly hp0 ha hclosed
  constructor
  · have hm := orbitPolynomial_monic (evalBits (AdjoinRoot.root f) a) u.length
    rw [← h] at hm
    exact Polynomial.monic_map_iff.mp hm
  · rw [← natDegree_map_eq_of_injective (algebraMap (ZMod 2) (AdjoinRoot f)).injective, h,
      natDegree_orbitPolynomial]


include hf in
/-- When the orbit length is the element's exact degree, the program prints its minimal polynomial. -/
theorem orbitPolynomialBits_eq_minpoly [Fact (Irreducible f)]
    (u : Unary) (p a : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) (ha : a.length = p.length)
    (hclosed : evalBits (AdjoinRoot.root f) a ^ (2 ^ u.length) =
      evalBits (AdjoinRoot.root f) a) (hu : 0 < u.length)
    (hdegree : (minpoly (ZMod 2) (evalBits (AdjoinRoot.root f) a)).natDegree = u.length) :
    polyOfBits (orbitPolynomialBits u p a) = minpoly (ZMod 2) (evalBits (AdjoinRoot.root f) a) := by
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  have hm := map_orbitPolynomialBits f hf u p a hp hpoly hp0 ha hclosed
  have hz : aeval (evalBits (AdjoinRoot.root f) a) (polyOfBits (orbitPolynomialBits u p a)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hm]
    exact eval_orbitPolynomial _ _ hu
  have hc := orbitPolynomialBits_monic_natDegree f hf u p a hp hpoly hp0 ha hclosed
  have hi : IsIntegral (ZMod 2) (evalBits (AdjoinRoot.root f) a) :=
    ⟨_, hc.1, hz⟩
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hc.1 (minpoly.dvd _ _ hz)
    (by rw [hc.2, hdegree])

include hf in
/-- The exact-degree orbit constructor produces an irreducible binary polynomial. -/
theorem orbitPolynomialBits_irreducible [Fact (Irreducible f)]
    (u : Unary) (p a : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) (ha : a.length = p.length)
    (hclosed : evalBits (AdjoinRoot.root f) a ^ (2 ^ u.length) =
      evalBits (AdjoinRoot.root f) a) (hu : 0 < u.length)
    (hdegree : (minpoly (ZMod 2) (evalBits (AdjoinRoot.root f) a)).natDegree = u.length) :
    Irreducible (polyOfBits (orbitPolynomialBits u p a)) := by
  rw [orbitPolynomialBits_eq_minpoly f hf u p a hp hpoly hp0 ha hclosed hu hdegree]
  let : Module.Finite (ZMod 2) (AdjoinRoot f) := hf.finite_adjoinRoot
  apply minpoly.irreducible
  exact IsIntegral.of_finite (ZMod 2) _

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryFactorization -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Deterministic squarefree factorization over the binary field

Frobenius fixed-space separation computes primitive idempotents of the monic
quotient. The factor supported by an idempotent represented by `E` is
`gcd(f, E - 1)`. All executing operations are uniform ambient programs; the
finite-ring arguments justify correctness without enumerating the quotient.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun Polynomial BinaryPolynomial

/-- XOR is binary polynomial addition on equal-width lists. -/
theorem polyOfBits_xorBits (a b : BitStr) (h : a.length = b.length) :
    polyOfBits (xorBits a b) = polyOfBits a + polyOfBits b := by
  simpa only [polyOfBits_eq_evalBits] using evalBits_xor (X : Polynomial (ZMod 2)) a b h

/-- Fixed-width one represents the constant polynomial one at every positive width. -/
theorem polyOfBits_oneBits (p : BitStr) (hp : p ≠ []) : polyOfBits (oneBits p) = 1 := by
  simpa only [polyOfBits_eq_evalBits] using evalBits_oneBits (X : Polynomial (ZMod 2)) p hp

/-- The factor list extracted from the computed primitive components. -/
def factorBits (p : BitStr) : List BitStr :=
  (quotientComponentsProg p).map (fun e => gcdBits (p ++ [true]) (xorBits e (oneBits p)))

def componentFactorBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  gcdBitsProg.comp ((append.comp (snd.pair (const [true]))).pair
    (xorBitsProg.comp (fst.pair (oneBitsProg.comp snd))))

/-- A fixed deterministic polynomial-time squarefree binary factorization program.
Its input consists of the lower coefficients of the monic polynomial. -/
def factorBitsProg : PolyTimeFun BitStr (List BitStr) :=
  (mapWith componentFactorBitsProg).comp (quotientComponentsProg.pair (PolyTimeFun.id _))

@[simp] theorem factorBitsProg_apply (p : BitStr) : factorBitsProg p = factorBits p := rfl

variable (f : Polynomial (ZMod 2)) (hf : f.Monic)

/-- The extracted coefficient lists represent precisely the primitive-component factors. -/
theorem factorBitsProg_polynomials (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) :
    (factorBitsProg p).map polyOfBits =
      (components f hf).map (fun e => componentFactor f (polyOfBits (toBits f hf e))) := by
  change ((quotientComponentsProg p).map
    (fun e => gcdBits (p ++ [true]) (xorBits e (oneBits p)))).map polyOfBits = _
  rw [quotientComponentsProg_correct f hf p hp hpoly hp0, List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  change polyOfBits (gcdBits (p ++ [true]) (xorBits (toBits f hf e) (oneBits p))) = _
  rw [polyOfBits_gcdBits, polyOfBits_xorBits _ _ (by simp [hp]), polyOfBits_oneBits p hp0]
  rw [← hpoly, componentFactor, CharTwo.sub_eq_add]

include hf in
/-- Every output of squarefree binary factorization is monic and irreducible. -/
theorem factorBitsProg_factors (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) (hs : Squarefree f) :
    ∀ a ∈ factorBitsProg p, (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) := by
  have hdegree : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf.ne_zero]
    have hlen : 0 < p.length := List.length_pos_iff.mpr hp0
    exact_mod_cast (show f.natDegree ≠ 0 by omega)
  let : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdegree
  let : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) (coordinateEquiv f hf).symm.toEquiv
  intro a ha
  have hm : polyOfBits a ∈ (factorBitsProg p).map polyOfBits := List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [factorBitsProg_polynomials f hf p hp hpoly hp0] at hm
  obtain ⟨e, he, hE⟩ := List.mem_map.mp hm
  rw [← hE]
  refine ⟨componentFactor_monic f _ hf.ne_zero, ?_⟩
  apply componentFactor_irreducible f _ hf.ne_zero (square_bijective f hf hs)
  rw [mk_polyOfBits_toBits]
  exact components_primitive f hf e he

include hf in
/-- The output factors reconstruct the entire input polynomial. -/
theorem factorBitsProg_prod (p : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hp0 : p ≠ []) (hs : Squarefree f) :
    ((factorBitsProg p).map polyOfBits).prod = f := by
  have hdegree : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf.ne_zero]
    have hlen : 0 < p.length := List.length_pos_iff.mpr hp0
    exact_mod_cast (show f.natDegree ≠ 0 by omega)
  let : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f hdegree
  let : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2) (coordinateEquiv f hf).symm.toEquiv
  rw [factorBitsProg_polynomials f hf p hp hpoly hp0]
  exact componentFactors_toBits_prod f hf (square_bijective f hf hs) (components f hf)
    (components_family f hf) (components_primitive f hf)

end MIPRE.LowDegree.BinaryQuotient

end

end


