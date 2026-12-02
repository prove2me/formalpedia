-- Prove2me | Definitions.hex_04.hex_7e.Def_HodgeComputerFPT_ArithmeticSimplicity_Descent
-- name    : HodgeComputerFPT_ArithmeticSimplicity_Descent
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:39.587498+00:00
-- url     : https://prove2.me/theorems/047e872b-661d-5f79-8201-29b0e1688821
-- title:
--   HodgeComputer definitions: ArithmeticSimplicity Descent
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ArithmeticSimplicity_Descent` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptArithmeticSimplicity.lean

import Definitions.hex_e7.hex_5d.Def_HodgeComputerFPT_ArithmeticSimplicity_Conn

set_option autoImplicit false

noncomputable section

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

section PoleRelationDescent

abbrev RelationWitness (R : Type*) [CommRing R] :=
  (ℕ × Fin 4) →₀ MvPolynomial (Fin 4) R

def relationColumn {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (q : ℕ × Fin 4) :
    MvPolynomial (Fin 4) R →ₗ[R] Poles R where
  toFun G := Finsupp.single (q.1 + 1) (G * pderiv q.2 H) - Finsupp.single q.1 (pderiv q.2 G)
  map_add' G K := by
    rw [add_mul, map_add, Finsupp.single_add, Finsupp.single_add]; abel
  map_smul' a G := by
    have hp : pderiv q.2 (a • G) = a • pderiv q.2 G := (pderiv q.2).map_smul a G
    simp only [smul_mul_assoc, hp, Finsupp.smul_single, smul_sub, RingHom.id_apply]

def relationMap {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    RelationWitness R →ₗ[R] Poles R :=
  Finsupp.lsum R (relationColumn H)

theorem relationMap_single {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R)
    (n : ℕ) (i : Fin 4) (G : MvPolynomial (Fin 4) R) :
    relationMap H (Finsupp.single (n, i) G) =
      Finsupp.single (n + 1) (G * pderiv i H) - Finsupp.single n (pderiv i G) := by
  rw [relationMap, Finsupp.lsum_single]; rfl

theorem relations_eq_range {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    relations R H = LinearMap.range (relationMap H) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, i, G, rfl⟩
    exact ⟨Finsupp.single (n, i) G, relationMap_single H n i G⟩
  · rintro _ ⟨w, rfl⟩
    induction w using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using (relations R H).zero_mem
    | add w v hw hv => simpa only [map_add] using (relations R H).add_mem hw hv
    | single q G =>
      rcases q with ⟨n, i⟩
      rw [relationMap_single]
      exact Submodule.subset_span ⟨n, i, G, rfl⟩

theorem exists_relationWitness_of_quotient_eq {R : Type*} [CommRing R]
    (H : MvPolynomial (Fin 4) R) (x y : Poles R)
    (h : (relations R H).mkQ x = (relations R H).mkQ y) :
    ∃ w : RelationWitness R, relationMap H w = x - y := by
  have hz : x - y ∈ relations R H := by
    apply (Submodule.Quotient.mk_eq_zero (relations R H)).mp
    change (relations R H).mkQ (x - y) = 0
    rw [map_sub, h, sub_self]
  rwa [relations_eq_range, LinearMap.mem_range] at hz

theorem quotient_eq_of_relationWitness {R : Type*} [CommRing R]
    (H : MvPolynomial (Fin 4) R) (x y : Poles R) (w : RelationWitness R)
    (h : relationMap H w = x - y) :
    (relations R H).mkQ x = (relations R H).mkQ y := by
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← h, relations_eq_range]
  exact ⟨w, rfl⟩

def polynomialCoefficientMap {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) :
    MvPolynomial (Fin 4) A →ₛₗ[θ] MvPolynomial (Fin 4) B where
  __ := (MvPolynomial.map θ).toAddMonoidHom
  map_smul' a p := by
    change MvPolynomial.map θ (a • p) = θ a • MvPolynomial.map θ p
    rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

def polynomialFamilyMap {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B) :
    (I →₀ MvPolynomial (Fin 4) A) →ₛₗ[θ] (I →₀ MvPolynomial (Fin 4) B) :=
  Finsupp.mapRange.linearMap (polynomialCoefficientMap θ)

theorem polynomialFamilyMap_single {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (i : I) (p : MvPolynomial (Fin 4) A) :
    polynomialFamilyMap θ (Finsupp.single i p) = Finsupp.single i (MvPolynomial.map θ p) :=
  Finsupp.mapRange_single (hf := map_zero (polynomialCoefficientMap θ))

theorem polynomialFamilyMap_injective {A B I : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ) :
    Function.Injective (polynomialFamilyMap (I := I) θ) := by
  intro u v h
  exact Finsupp.ext fun i =>
    MvPolynomial.map_injective θ hθ (congrArg (fun w : I →₀ MvPolynomial (Fin 4) B => w i) h)

theorem relationMap_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (H : MvPolynomial (Fin 4) A) (w : RelationWitness A) :
    polynomialFamilyMap θ (relationMap H w) =
      relationMap (MvPolynomial.map θ H) (polynomialFamilyMap θ w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w v hw hv => simp only [map_add, hw, hv]
  | single q G =>
    rcases q with ⟨n, i⟩
    rw [relationMap_single, polynomialFamilyMap_single, relationMap_single, map_sub,
      polynomialFamilyMap_single, polynomialFamilyMap_single]
    simp only [map_mul, pderiv_map]

theorem relationWitness_descends {A B : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (F : MvPolynomial (Fin 4) A) (G : MvPolynomial (Fin 4) B) (hF : MvPolynomial.map θ F = G)
    (w : RelationWitness A) (v : RelationWitness B) (hw : polynomialFamilyMap θ w = v)
    (z : Poles A) (q : Poles B) (hz : polynomialFamilyMap θ z = q)
    (hv : relationMap G v = q) : relationMap F w = z := by
  apply polynomialFamilyMap_injective θ hθ
  rw [relationMap_map, hF, hw, hv, hz]

def polynomialFamilyCoefficients {B I : Type*} [CommRing B]
    (w : I →₀ MvPolynomial (Fin 4) B) : Finset B := by
  classical
  exact w.support.biUnion fun i => (w i).coeffs

theorem polynomialFamily_lift {A B I : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (w : I →₀ MvPolynomial (Fin 4) B)
    (h : ∀ c ∈ polynomialFamilyCoefficients w, c ∈ Set.range θ) :
    ∃ v : I →₀ MvPolynomial (Fin 4) A, polynomialFamilyMap θ v = w := by
  classical
  have hp (i : I) : ∃ p : MvPolynomial (Fin 4) A, MvPolynomial.map θ p = w i := by
    by_cases hi : i ∈ w.support
    · apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      exact h c (Finset.mem_biUnion.mpr ⟨i, hi, hc⟩)
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.mp hi]⟩
  choose p hp using hp
  refine ⟨∑ i ∈ w.support, Finsupp.single i (p i), ?_⟩
  simp only [map_sum, polynomialFamilyMap_single, hp]
  exact Finsupp.sum_single w

def relationFamilyCoefficients {B κ : Type*} [CommRing B] [Fintype κ]
    (w : κ → RelationWitness B) : Finset B := by
  classical
  exact Finset.univ.biUnion fun i => polynomialFamilyCoefficients (w i)

theorem relationFamily_lift {A B κ : Type*} [CommRing A] [CommRing B] [Fintype κ]
    (θ : A →+* B) (w : κ → RelationWitness B)
    (h : ∀ c ∈ relationFamilyCoefficients w, c ∈ Set.range θ) :
    ∃ v : κ → RelationWitness A, ∀ i, polynomialFamilyMap θ (v i) = w i := by
  classical
  have hi (i : κ) : ∃ v : RelationWitness A, polynomialFamilyMap θ v = w i := by
    apply polynomialFamily_lift
    intro c hc
    exact h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)
  exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec⟩

def rawBasis (R : Type*) [CommRing R] (s : Label) : Poles R :=
  Finsupp.single (labelPole s) (mon R (labelTuple s))

def rawFrame (R : Type*) [CommRing R] : (Label → R) →ₗ[R] Poles R where
  toFun v := ∑ i, v i • rawBasis R i
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem rawFrame_single {R : Type*} [CommRing R] (j : Label) :
    rawFrame R (Pi.single (M := fun _ => R) j 1) = rawBasis R j := by
  classical
  change ∑ i : Label, Pi.single (M := fun _ => R) j (1 : R) i • rawBasis R i = rawBasis R j
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
  · simp

theorem mkQ_rawFrame {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (v : Label → R) :
    (relations R H).mkQ (rawFrame R v) = vectorRealize H v := by
  change (relations R H).mkQ (∑ i, v i • rawBasis R i) = ∑ i, v i • basisSymbol H i
  simp only [map_sum, map_smul]
  rfl

def rawRaised {R : Type*} [CommRing R] (V : MvPolynomial (Fin 4) R) (s : Label) : Poles R :=
  -Finsupp.single (labelPole s + 1) (mon R (labelTuple s) * V)

theorem rawRaised_connection {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (s : Label) :
    (relations R H).mkQ (rawRaised (coefficientDerivation D H) s) =
      connection D H (basisSymbol H s) := by
  change -symbol R H (labelPole s + 1) (mon R (labelTuple s) * coefficientDerivation D H) =
    connection D H (symbol R H (labelPole s) (mon R (labelTuple s)))
  simp [mon, connection_symbol, coefficientDerivation_monomial, symbol_zero]

def connectionDefect {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R)
    (B : Matrix Label Label R) (j : Label) : Poles R :=
  rawFrame R (fun i => B i j) - rawRaised (coefficientDerivation D H) j

theorem exists_frame_connection_certificates {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (hB : ∀ v : Label → R,
      vectorRealize H (fun i => D (v i) + B.mulVec v i) =
        connection D H (vectorRealize H v)) :
    ∃ w : Label → RelationWitness R, ∀ j, relationMap H (w j) = connectionDefect D H B j := by
  classical
  have hj (j : Label) :
      ∃ w : RelationWitness R, relationMap H w = connectionDefect D H B j := by
    apply exists_relationWitness_of_quotient_eq
    have he := hB (Pi.single (M := fun _ => R) j 1)
    have hv : (fun i => D (Pi.single (M := fun _ => R) j (1 : R) i) +
        B.mulVec (Pi.single (M := fun _ => R) j 1) i) = fun i => B i j := by
      funext i
      rw [Matrix.mulVec_single_one]
      by_cases hij : i = j <;> simp [hij]
    rw [hv, ← mkQ_rawFrame, ← mkQ_rawFrame, rawFrame_single] at he
    exact he.trans (rawRaised_connection D H j).symm
  exact ⟨fun j => (hj j).choose, fun j => (hj j).choose_spec⟩

theorem frame_connection_of_certificates {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (w : Label → RelationWitness R)
    (hw : ∀ j, relationMap H (w j) = connectionDefect D H B j) :
    ∀ v : Label → R,
      vectorRealize H (fun i => D (v i) + B.mulVec v i) =
        connection D H (vectorRealize H v) := by
  classical
  have hcol (j : Label) : vectorRealize H (fun i => B i j) =
      connection D H (basisSymbol H j) := by
    rw [← mkQ_rawFrame]
    exact (quotient_eq_of_relationWitness H _ _ (w j) (hw j)).trans (rawRaised_connection D H j)
  have hmul (v : Label → R) : vectorRealize H (B.mulVec v) =
      ∑ j, v j • connection D H (basisSymbol H j) := by
    rw [vectorRealize_apply]
    change (∑ i, (∑ j, B i j * v j) • basisSymbol H i) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcol j, vectorRealize_apply]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  intro v
  change vectorRealize H ((fun i => D (v i)) + B.mulVec v) = _
  rw [map_add, hmul, vectorRealize_apply, vectorRealize_apply]
  simp only [map_sum, connection_smul, Finset.sum_add_distrib, add_comm]

theorem rawBasis_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (j : Label) :
    polynomialFamilyMap θ (rawBasis A j) = rawBasis B j := by
  simp only [rawBasis, polynomialFamilyMap_single, mon_map]

theorem rawFrame_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (v : Label → A) :
    polynomialFamilyMap θ (rawFrame A v) = rawFrame B (fun i => θ (v i)) := by
  change polynomialFamilyMap θ (∑ i, v i • rawBasis A i) = ∑ i, θ (v i) • rawBasis B i
  simp only [map_sum, map_smulₛₗ, rawBasis_map]

theorem rawRaised_map {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (V : MvPolynomial (Fin 4) A) (j : Label) :
    polynomialFamilyMap θ (rawRaised V j) = rawRaised (MvPolynomial.map θ V) j := by
  simp only [rawRaised, map_neg, polynomialFamilyMap_single, map_mul, mon_map]

theorem connectionDefect_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (θ : A →+* B)
    (D : Derivation ℤ A A) (E : Derivation ℤ B B) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 4) A) (U : Matrix Label Label A) (j : Label) :
    polynomialFamilyMap θ (connectionDefect D H U j) =
      connectionDefect E (MvPolynomial.map θ H) (U.map θ) j := by
  simp only [connectionDefect, map_sub, rawFrame_map, rawRaised_map, Matrix.map_apply,
    coefficientDerivation_map θ D E hD]

theorem frame_connection_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (θ : A →+* B)
    (D : Derivation ℤ A A) (E : Derivation ℤ B B) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 4) A) (U : Matrix Label Label A)
    (w : Label → RelationWitness A)
    (hw : ∀ j, relationMap H (w j) = connectionDefect D H U j) :
    ∀ v : Label → B,
      vectorRealize (MvPolynomial.map θ H) (fun i => E (v i) + (U.map θ).mulVec v i) =
        connection E (MvPolynomial.map θ H) (vectorRealize (MvPolynomial.map θ H) v) := by
  apply frame_connection_of_certificates E (MvPolynomial.map θ H) (U.map θ)
    (fun j => polynomialFamilyMap θ (w j))
  intro j
  rw [← relationMap_map, hw, connectionDefect_map θ D E hD]

end PoleRelationDescent

end FptArithmeticSimplicity


