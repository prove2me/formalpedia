-- Prove2me | Definitions.hex_9f.hex_92.Def_P06_AffineQueryRankAffine
-- name    : P06_AffineQueryRankAffine
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T11:00:53.417795+00:00
-- url     : https://prove2.me/theorems/9f924ba2-cad1-5646-9dfc-7be62c61b273
-- title:
--   Affine solution torsor and quotient-coordinate residual queries
-- statement:
--   Affine translations of unary/binary parity systems over the published F₂ matrix model, an explicit-witness affine solution subtype, quotient and basis-coordinate query maps, and their construction lemmas.
-- source:
--   P06 research archive, execute-affine-rank.json; affine extension of the published homogeneous zero-sum-packing query-rank result.

import Definitions.hex_b1.hex_2f.Def_P06_AffineQueryRankModel

/-!
Affine translation and quotient-coordinate query interface over the published
homogeneous F₂ matrix/parity model. This file contains the target's types,
query constructions, and the construction lemmas needed to state/use them.
-/

namespace AffineRank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {n m : ℕ}

/-- Affine pins/edges are the translation by `x₀` of homogeneous parity
constraints. -/
def affineParitySystem
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x₀ x : Fin n → ZMod 2) : Prop :=
  (∀ i ∈ P, x i + x₀ i = 0) ∧
    (∀ i j, parityEdge E i j → x i + x₀ i = x j + x₀ j)

theorem affineParitySystem_iff_translatedHomogeneous
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x₀ x : Fin n → ZMod 2) :
    affineParitySystem E P x₀ x ↔
      (fun i => x i + x₀ i) ∈ paritySystemSubmodule E P := by
  rfl

theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul a, htwo, zero_mul]

theorem parityTranslation_involutive (x₀ x : Fin n → ZMod 2) :
    (fun i => (x i + x₀ i) + x₀ i) = x := by
  funext i
  simp [add_assoc, zmodTwo_add_self]

/-- An explicit solution witness identifies `Ax=b` with the translated
homogeneous kernel. -/
theorem affineMatrixSolution_iff_translatedKernel
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ x : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) :
    matrixActionLinearMap A x = b ↔
      (fun i => x i + x₀ i) ∈ LinearMap.ker (matrixActionLinearMap A) := by
  rw [LinearMap.mem_ker]
  change matrixActionLinearMap A x = b ↔
    matrixActionLinearMap A (x + x₀) = 0
  constructor
  · intro hx
    rw [map_add, hx, hx₀]
    exact funext fun j => zmodTwo_add_self (b j)
  · intro hx
    have hsum : matrixActionLinearMap A x + b = 0 := by
      simpa only [map_add, hx₀] using hx
    calc
      matrixActionLinearMap A x = matrixActionLinearMap A x + 0 := by simp
      _ = matrixActionLinearMap A x + (b + b) := by
        rw [show b + b = 0 from funext fun j => zmodTwo_add_self (b j)]
      _ = (matrixActionLinearMap A x + b) + b := by simp [add_assoc]
      _ = 0 + b := by rw [hsum]
      _ = b := zero_add _

/-- Homogeneous residual space, viewed as a subspace of `ker A`. -/
def residualKernelSubmodule (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Submodule (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) :=
  (paritySystemSubmodule E P).comap
    (LinearMap.ker (matrixActionLinearMap A)).subtype

/-- Canonical quotient-valued homogeneous query. -/
def residualQuotientQuery (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    LinearMap.ker (matrixActionLinearMap A) →ₗ[ZMod 2]
      (LinearMap.ker (matrixActionLinearMap A)) ⧸ residualKernelSubmodule A E P :=
  (residualKernelSubmodule A E P).mkQ

@[simp]
theorem residualQuotientQuery_ker (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    LinearMap.ker (residualQuotientQuery A E P) =
      residualKernelSubmodule A E P :=
  Submodule.ker_mkQ _

theorem residualQuotientQuery_finrank
    (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hlegal : LegalResidualSpace A E P) :
    Module.finrank (ZMod 2)
        ((LinearMap.ker (matrixActionLinearMap A)) ⧸ residualKernelSubmodule A E P) =
      residualQueryRank A E P := by
  let K := LinearMap.ker (matrixActionLinearMap A)
  let R := paritySystemSubmodule E P
  let Q := residualKernelSubmodule A E P
  have hlegal' : R ≤ K := by
    change LegalResidualSpace A E P at hlegal
    exact hlegal
  have hmap : Q.map K.subtype = R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨⟨x, hlegal' hx⟩, hx, rfl⟩
  have hdimR : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) R := by
    rw [← hmap]
    exact (Submodule.finrank_map_subtype_eq K Q).symm
  have hdimQ : Module.finrank (ZMod 2) (K ⧸ Q) =
      Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) Q := by
    have h := Q.finrank_quotient_add_finrank
    exact (Nat.add_sub_cancel_right
      (Module.finrank (ZMod 2) (K ⧸ Q))
      (Module.finrank (ZMod 2) Q)).symm.trans
        (congrArg (fun d : ℕ => d - Module.finrank (ZMod 2) Q) h)
  rw [hdimQ, hdimR]
  rfl

theorem residualQuotientQuery_fiber
    (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x y : LinearMap.ker (matrixActionLinearMap A)) :
    residualQuotientQuery A E P x = residualQuotientQuery A E P y ↔
      (x - y : LinearMap.ker (matrixActionLinearMap A)) ∈
        residualKernelSubmodule A E P := by
  simpa only [residualQuotientQuery, Submodule.mkQ_apply] using
    (Submodule.Quotient.eq
      (p := residualKernelSubmodule A E P) (x := x) (y := y))

/-- An affine residual system is legal if all of its points solve Ax=b. -/
def AffineLegalResidualSpace
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ x, affineParitySystem E P x₀ x →
    matrixActionLinearMap A x = b

theorem affineLegalResidualSpace_iff
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    AffineLegalResidualSpace A b x₀ E P ↔ LegalResidualSpace A E P := by
  constructor
  · intro haff y hy
    let x : Fin n → ZMod 2 := fun i => y i + x₀ i
    have hsys : affineParitySystem E P x₀ x := by
      apply (affineParitySystem_iff_translatedHomogeneous E P x₀ x).2
      rw [show (fun i => x i + x₀ i) = y from parityTranslation_involutive x₀ y]
      exact hy
    have haxb := haff x hsys
    have hker := (affineMatrixSolution_iff_translatedKernel A b x₀ x hx₀).mp haxb
    have hshift : (fun i => x i + x₀ i) = y := by
      simpa [x] using parityTranslation_involutive x₀ y
    rw [hshift] at hker
    exact hker
  · intro hlegal x hsys
    have hy : (fun i => x i + x₀ i) ∈ paritySystemSubmodule E P :=
      (affineParitySystem_iff_translatedHomogeneous E P x₀ x).mp hsys
    change paritySystemSubmodule E P ≤ LinearMap.ker (matrixActionLinearMap A) at hlegal
    exact (affineMatrixSolution_iff_translatedKernel A b x₀ x hx₀).mpr
      (hlegal hy)

theorem exists_affineLegalResidualQueryRank
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) :
    ∃ k : ℕ, ∃ E P,
      AffineLegalResidualSpace A b x₀ E P ∧ residualQueryRank A E P = k := by
  classical
  let E : Finset (Fin n × Fin n) := ∅
  let P : Finset (Fin n) := Finset.univ
  have hlegal : AffineLegalResidualSpace A b x₀ E P := by
    intro x hx
    have hy : (fun i => x i + x₀ i) ∈
        LinearMap.ker (matrixActionLinearMap A) := by
      apply LinearMap.mem_ker.mpr
      have hz : (fun i => x i + x₀ i) = 0 := by
        funext i
        exact hx.1 i (by simp [P])
      change matrixActionLinearMap A (fun i => x i + x₀ i) = 0
      rw [hz]
      simp
    exact (affineMatrixSolution_iff_translatedKernel A b x₀ x hx₀).mpr hy
  exact ⟨residualQueryRank A E P, E, P, hlegal, rfl⟩

/-- Minimum affine query rank, with consistency supplied by a witness x₀. -/
noncomputable def minimumAffineResidualQueryRank
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) : ℕ := by
  classical
  exact Nat.find (exists_affineLegalResidualQueryRank A b x₀ hx₀)

/-- The solution set of the affine matrix equation. -/
def AffineMatrixSolutionSet (A : Fin n → Fin m → ZMod 2)
    (b : Fin m → ZMod 2) :=
  {x : Fin n → ZMod 2 // matrixActionLinearMap A x = b}

noncomputable def affineSolutionKernelEquiv
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b) :
    AffineMatrixSolutionSet A b ≃ LinearMap.ker (matrixActionLinearMap A) where
  toFun x :=
    ⟨fun i => x.1 i + x₀ i,
      (affineMatrixSolution_iff_translatedKernel A b x₀ x.1 hx₀).mp x.2⟩
  invFun k :=
    ⟨fun i => (k : Fin n → ZMod 2) i + x₀ i, by
      have hk := LinearMap.mem_ker.mp k.2
      change matrixActionLinearMap A ((k : Fin n → ZMod 2) + x₀) = b
      rw [map_add, hk, hx₀]
      simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [add_assoc, zmodTwo_add_self]
  right_inv k := by
    apply Subtype.ext
    funext i
    simp [add_assoc, zmodTwo_add_self]

noncomputable def affineResidualQuery
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    AffineMatrixSolutionSet A b →
      (LinearMap.ker (matrixActionLinearMap A)) ⧸ residualKernelSubmodule A E P :=
  fun x => residualQuotientQuery A E P (affineSolutionKernelEquiv A b x₀ hx₀ x)

noncomputable def affineResidualCoordinateQuery
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : matrixActionLinearMap A x₀ = b)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hlegal : LegalResidualSpace A E P) :
    AffineMatrixSolutionSet A b →
      (Fin (residualQueryRank A E P) →₀ ZMod 2) :=
  fun x =>
    (Module.finBasisOfFinrankEq (ZMod 2)
      ((LinearMap.ker (matrixActionLinearMap A)) ⧸
        residualKernelSubmodule A E P)
      (residualQuotientQuery_finrank A E P hlegal)).repr
      (affineResidualQuery A b x₀ hx₀ E P x)

end AffineRank


