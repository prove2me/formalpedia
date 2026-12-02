-- Prove2me | Definitions.hex_41.hex_2d.Def_HodgeComputerFPT_GriffithsSurj_Poly
-- name    : HodgeComputerFPT_GriffithsSurj_Poly
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:31.788646+00:00
-- url     : https://prove2.me/theorems/412df402-79cd-57b5-bc7b-9d82d65eea68
-- title:
--   HodgeComputer definitions: GriffithsSurj Poly
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_Poly` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
import Definitions.hex_e9.hex_4f.Def_HodgeComputerFPT_ResidueLaw_KoszulAPI
import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials

namespace FptGriffithsSurj

universe u

section PolyDefs

variable {K : Type u} [Field K]

/-- 4-variable polynomial ring `K[x₀, x₁, x₂, x₃]`. -/
abbrev Poly4 (K : Type u) [CommRing K] := MvPolynomial (Fin 4) K

/-- Canonical free `S`-basis `{dx₀, dx₁, dx₂, dx₃}` of `Ω¹_{S/K}`. -/
def polyBasis : Module.Basis (Fin 4) (Poly4 K) (KaehlerDifferential K (Poly4 K)) :=
  KaehlerDifferential.mvPolynomialBasis K (Fin 4)

@[simp] lemma polyBasis_apply (i : Fin 4) :
    polyBasis (K := K) i = KaehlerDifferential.D K (Poly4 K) (MvPolynomial.X i) :=
  KaehlerDifferential.mvPolynomialBasis_apply K (Fin 4) i

@[simp] lemma polyBasis_repr_D (P : Poly4 K) (i : Fin 4) :
    (polyBasis (K := K)).repr (KaehlerDifferential.D K (Poly4 K) P) i = MvPolynomial.pderiv i P :=
  KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin 4) P i

lemma poly_D_eq_sum_pderiv (P : Poly4 K) :
    KaehlerDifferential.D K (Poly4 K) P =
      ∑ i : Fin 4, MvPolynomial.pderiv i P • polyBasis (K := K) i := by
  conv_lhs => rw [← (polyBasis (K := K)).sum_repr (KaehlerDifferential.D K (Poly4 K) P)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyBasis_repr_D]

/-- Euler 1-form functional `φ_E : Ω¹_{S/K} →ₗ[S] S` sending `dx_i ↦ x_i`. -/
def eulerCoordS : KaehlerDifferential K (Poly4 K) →ₗ[Poly4 K] Poly4 K :=
  (polyBasis (K := K)).constr (Poly4 K) (fun i => MvPolynomial.X i)

@[simp] lemma eulerCoordS_polyBasis (i : Fin 4) :
    eulerCoordS (K := K) (polyBasis (K := K) i) = MvPolynomial.X i := by
  rw [eulerCoordS, Module.Basis.constr_basis]

lemma eulerCoordS_D (P : Poly4 K) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) =
      ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P := by
  rw [poly_D_eq_sum_pderiv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, eulerCoordS_polyBasis, smul_eq_mul, mul_comm]

/-- Euler interior contraction `ι_E` on `DeRhamAlg K (Poly4 K)`. -/
def eulerContrS : DeRhamAlg K (Poly4 K) →ₗ[Poly4 K] DeRhamAlg K (Poly4 K) :=
  interiorContraction (eulerCoordS (K := K))

/-- Euler Cartan Lie derivative `L_E = ι_E ∘ d + d ∘ ι_E` on `DeRhamAlg K (Poly4 K)`. -/
def eulerLieS : DeRhamAlg K (Poly4 K) →ₗ[K] DeRhamAlg K (Poly4 K) :=
  lieDeriv (eulerCoordS (K := K))

lemma mul_mem_homogSubZ {m₁ m₂ : ℤ} {P Q : Poly4 K}
    (hP : P ∈ homogSubZ K m₁) (hQ : Q ∈ homogSubZ K m₂) :
    P * Q ∈ homogSubZ K (m₁ + m₂) := by
  unfold homogSubZ at hP hQ ⊢
  by_cases h1 : 0 ≤ m₁
  · by_cases h2 : 0 ≤ m₂
    · have h12 : 0 ≤ m₁ + m₂ := by omega
      simp only [h1, h2, h12, ↓reduceIte] at hP hQ ⊢
      have hto : (m₁ + m₂).toNat = m₁.toNat + m₂.toNat := by omega
      rw [hto]
      exact hP.mul hQ
    · simp only [h2, ↓reduceIte, Submodule.mem_bot] at hQ
      rw [hQ, mul_zero]; exact Submodule.zero_mem _
  · simp only [h1, ↓reduceIte, Submodule.mem_bot] at hP
    rw [hP, zero_mul]; exact Submodule.zero_mem _

/-- Augmentation `DeRhamAlg K S →ₐ[S] S` sending all 1-forms to `0`. -/
def deRhamAugS : DeRhamAlg K (Poly4 K) →ₐ[Poly4 K] Poly4 K :=
  ExteriorAlgebra.lift (Poly4 K) ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAugS_algebraMap (a : Poly4 K) :
    deRhamAugS (K := K) (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a) = a :=
  AlgHom.commutes _ a

@[simp] lemma deRhamAugS_ι (ω : KaehlerDifferential K (Poly4 K)) :
    deRhamAugS (K := K) (ExteriorAlgebra.ι (Poly4 K) ω) = 0 := by
  simp [deRhamAugS]

/-- Recursive map `DeRhamAlg K S →ₗ[S] KoszulObj (l.map f) S q` splitting off `dx_i` for `i ∈ l`. -/
def extToKoszul (f : Fin 4 → Poly4 K) :
    (l : List (Fin 4)) → (q : ℕ) → DeRhamAlg K (Poly4 K) →ₗ[Poly4 K] KoszulObj (l.map f) (Poly4 K) q
  | [], 0 => (deRhamAugS (K := K)).toLinearMap
  | [], _ + 1 => 0
  | i :: tl, 0 =>
    (extToKoszul f tl 0).comp
      (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)).toLinearMap
  | i :: tl, q + 1 =>
    LinearMap.prod
      ((extToKoszul f tl (q + 1)).comp
        (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)).toLinearMap)
      ((extToKoszul f tl q).comp (interiorContraction ((polyBasis (K := K)).coord i)))

/-- Recursive inverse `KoszulObj (l.map f) S q →ₗ[S] DeRhamAlg K S`. -/
def koszulToExt (f : Fin 4 → Poly4 K) :
    (l : List (Fin 4)) → (q : ℕ) → KoszulObj (l.map f) (Poly4 K) q →ₗ[Poly4 K] DeRhamAlg K (Poly4 K)
  | [], 0 => Algebra.linearMap (Poly4 K) (DeRhamAlg K (Poly4 K))
  | [], _ + 1 => 0
  | _ :: tl, 0 => koszulToExt f tl 0
  | i :: tl, q + 1 =>
    { toFun := fun xy =>
        koszulToExt f tl (q + 1) xy.1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q xy.2
      map_add' := fun x y => by
        change koszulToExt f tl (q + 1) (x.1 + y.1) +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q (x.2 + y.2) = _
        rw [map_add, map_add, mul_add]; abel
      map_smul' := fun s x => by
        change koszulToExt f tl (q + 1) (s • x.1) +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q (s • x.2) = _
        rw [map_smul, map_smul, mul_smul_comm, smul_add]; rfl }

/-- The ordered list `[0, 1, 2, 3]` of all four coordinate indices. -/
def allIdx4 : List (Fin 4) := [0, 1, 2, 3]

lemma allIdx4_nodup : allIdx4.Nodup := by decide

lemma allIdx4_toFinset : allIdx4.toFinset = Finset.univ := by decide

/-- Uniform homogeneity predicate on `KoszulObj fs (Poly4 K) q`: every polynomial leaf lies in
`homogSubZ K m`. Works uniformly on any list `fs` without `List.map Prod.fst` mismatches. -/
def koszulAllInHomog (m : ℤ) : (fs : List (Poly4 K)) → (q : ℕ) → KoszulObj fs (Poly4 K) q → Prop
  | [], 0, x => x ∈ homogSubZ K m
  | [], _ + 1, _ => True
  | _ :: fs, 0, x => koszulAllInHomog m fs 0 x
  | _ :: fs, q + 1, x => koszulAllInHomog m fs (q + 1) x.1 ∧ koszulAllInHomog m fs q x.2

lemma koszulAllInHomog_zero (m : ℤ) (fs : List (Poly4 K)) (q : ℕ) :
    koszulAllInHomog (K := K) m fs q 0 := by
  induction fs generalizing q with
  | nil => cases q <;> [exact Submodule.zero_mem _; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0; exact ⟨ih _, ih _⟩]

lemma koszulAllInHomog_add (m : ℤ) (fs : List (Poly4 K)) (q : ℕ)
    {x y : KoszulObj fs (Poly4 K) q}
    (hx : koszulAllInHomog (K := K) m fs q x) (hy : koszulAllInHomog (K := K) m fs q y) :
    koszulAllInHomog (K := K) m fs q (x + y) := by
  induction fs generalizing q with
  | nil => cases q <;> [exact Submodule.add_mem _ hx hy; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0 hx hy; exact ⟨ih _ hx.1 hy.1, ih _ hx.2 hy.2⟩]

lemma koszulAllInHomog_smul_poly {m₁ m₂ : ℤ} {p : Poly4 K} (hp : p ∈ homogSubZ K m₁)
    (fs : List (Poly4 K)) (q : ℕ) {x : KoszulObj fs (Poly4 K) q}
    (hx : koszulAllInHomog (K := K) m₂ fs q x) :
    koszulAllInHomog (K := K) (m₁ + m₂) fs q (p • x) := by
  induction fs generalizing q with
  | nil => cases q <;> [exact mul_mem_homogSubZ hp hx; trivial]
  | cons _ tl ih => cases q <;> [exact ih 0 hx; exact ⟨ih _ hx.1, ih _ hx.2⟩]

lemma koszulAllInHomog_smul_K (m : ℤ) (fs : List (Poly4 K)) (q : ℕ) (c : K)
    {x : KoszulObj fs (Poly4 K) q} (hx : koszulAllInHomog (K := K) m fs q x) :
    koszulAllInHomog (K := K) m fs q ((MvPolynomial.C c : Poly4 K) • x) := by
  have hc : (MvPolynomial.C c : Poly4 K) ∈ homogSubZ K 0 := by
    unfold homogSubZ; simp only [le_refl, ↓reduceIte, Int.toNat_zero]
    exact MvPolynomial.isHomogeneous_C (Fin 4) c
  simpa [zero_add] using koszulAllInHomog_smul_poly hc fs q hx

/-- Homogeneous total-weight `w : ℤ` submodule of `deRhamModule K (Poly4 K) q`:
a `q`-form has total weight `w` iff every polynomial coefficient in the `dx_I` basis is
homogeneous of degree `w - q` (`0` if `w < q`). -/
def polyFormWeight (K : Type u) [Field K] [CharZero K] (w : ℤ) (q : ℕ) :
    Submodule K (deRhamModule K (Poly4 K) q) where
  carrier := { ω | koszulAllInHomog (K := K) (w - q) (allIdx4.map (fun _ => (0 : Poly4 K))) q
    (extToKoszul (K := K) (fun _ => 0) allIdx4 q ω.1) }
  zero_mem' := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q 0)
    rw [map_zero]; exact koszulAllInHomog_zero _ _ _
  add_mem' {x y} hx hy := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q (x.1 + y.1))
    rw [map_add]; exact koszulAllInHomog_add _ _ _ hx hy
  smul_mem' c {x} hx := by
    change koszulAllInHomog (w - q) _ q (extToKoszul (fun _ => 0) allIdx4 q (c • x.1))
    rw [← algebraMap_smul (Poly4 K) c x.1, map_smul]
    exact koszulAllInHomog_smul_K _ _ _ c hx

/-- Standard polynomial 4-form `ω₄ = dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃ ∈ Ω⁴_{S/K}`. -/
def omega4S : deRhamModule K (Poly4 K) 4 :=
  ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
      have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
      have h012 := (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h2⟩).2
      exact (deRhamWedge K (Poly4 K) 3 1 ⟨_, h012⟩ ⟨_, h3⟩).2⟩

/-- Standard Euler 3-form `Ω_{ℙ³} = ι_E(dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃) ∈ Ω³_{S/K}` (weight `4`, `ι_E(Ω_{ℙ³}) = 0`). -/
def omegaP3S : deRhamModule K (Poly4 K) 3 :=
  ⟨eulerContrS (omega4S (K := K)).1,
   interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) (omega4S (K := K)).2⟩

/-- Standard complementary 3-forms `dx_{\hat i}` (`0 ≤ i < 4`):
`dx_{123}`, `dx_{023}`, `dx_{013}`, `dx_{012}`. -/
def dxHatS : Fin 4 → deRhamModule K (Poly4 K) 3
  | ⟨0, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h12 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h1⟩ ⟨_, h2⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h12⟩ ⟨_, h3⟩).2⟩
  | ⟨1, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h02 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h2⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h02⟩ ⟨_, h3⟩).2⟩
  | ⟨2, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h3 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h3⟩).2⟩
  | ⟨3, _⟩ => ⟨ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
      ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2), by
        have h0 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h2 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) ∈ ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
        have h01 := (deRhamWedge K (Poly4 K) 1 1 ⟨_, h0⟩ ⟨_, h1⟩).2
        exact (deRhamWedge K (Poly4 K) 2 1 ⟨_, h01⟩ ⟨_, h2⟩).2⟩

/-- The `σ`-involution on `Poly4 K`: `(x₀, x₁, y₀, y₁) ↦ (x₀, x₁, -y₀, -y₁)`. -/
def sigmaPoly (K : Type u) [CommRing K] : Poly4 K ≃ₐ[K] Poly4 K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3])
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

@[simp] lemma sigmaPoly_X (i : Fin 4) :
    sigmaPoly K (MvPolynomial.X i) =
      if i.1 < 2 then MvPolynomial.X i else -MvPolynomial.X i := by
  fin_cases i <;> simp [sigmaPoly]

lemma sigmaPoly_invol (P : Poly4 K) : sigmaPoly K (sigmaPoly K P) = P :=
  (sigmaPoly K).left_inv P

section CharZeroPolyDefs

variable [CharZero K]

/-- Constant-coefficient exterior `K`-subalgebra `⋀_K (K⁴) ⊆ DeRhamAlg K S` generated by `dx₀..dx₃`. -/
def constDeRhamAlg (K : Type u) [Field K] [CharZero K] :
    Subalgebra K (DeRhamAlg K (Poly4 K)) :=
  Algebra.adjoin K (Set.range fun i : Fin 4 => ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i))

lemma ι_polyBasis_mem_constDeRhamAlg (i : Fin 4) :
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈ constDeRhamAlg K :=
  Algebra.subset_adjoin ⟨i, rfl⟩

lemma omega4S_mem_const : (omega4S (K := K)).1 ∈ constDeRhamAlg K :=
  mul_mem (mul_mem (mul_mem (ι_polyBasis_mem_constDeRhamAlg 0) (ι_polyBasis_mem_constDeRhamAlg 1))
    (ι_polyBasis_mem_constDeRhamAlg 2)) (ι_polyBasis_mem_constDeRhamAlg 3)

lemma dxHatS_mem_const (i : Fin 4) : (dxHatS (K := K) i).1 ∈ constDeRhamAlg K := by
  fin_cases i <;>
    exact mul_mem (mul_mem (ι_polyBasis_mem_constDeRhamAlg _) (ι_polyBasis_mem_constDeRhamAlg _))
      (ι_polyBasis_mem_constDeRhamAlg _)

end CharZeroPolyDefs

end PolyDefs

/-- Bundled Part 1a polynomial de Rham–Koszul equivalence lemmas. -/
structure GriffithsPolyAProp : Prop where
  euler_identity_poly : ∀ {K : Type u} [Field K] [CharZero K] {n : ℕ} {P : Poly4 K},
    P.IsHomogeneous n → ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P = (n : K) • P
  eulerCoordS_D_homog : ∀ {K : Type u} [Field K] [CharZero K] {n : ℕ} {P : Poly4 K},
    P.IsHomogeneous n → eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) = (n : K) • P
  pderiv_isHomogeneous_poly : ∀ {K : Type u} [Field K] [CharZero K] {n : ℕ} {P : Poly4 K},
    P.IsHomogeneous (n + 1) → ∀ i : Fin 4, (MvPolynomial.pderiv i P).IsHomogeneous n
  pderiv_isHomogeneous_zero : ∀ {K : Type u} [Field K] [CharZero K] {P : Poly4 K},
    P.IsHomogeneous 0 → ∀ i : Fin 4, MvPolynomial.pderiv i P = 0
  pderiv_mem_homogSubZ : ∀ {K : Type u} [Field K] [CharZero K] {m : ℤ} {P : Poly4 K},
    P ∈ homogSubZ K m → ∀ i : Fin 4, MvPolynomial.pderiv i P ∈ homogSubZ K (m - 1)
  homogProjZ_pderiv : ∀ {K : Type u} [Field K] [CharZero K] (m : ℤ) (i : Fin 4) (P : Poly4 K),
    homogProjZ K m (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (homogProjZ K (m + 1) P)
  smooth_H_ne_zero : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K},
    H.IsHomogeneous 6 → ∀ (D : ℕ),
      (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
      H ≠ 0
  deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg : ∀ {K : Type u} [Field K] [CharZero K]
    {z : DeRhamAlg K (Poly4 K)}, z ∈ constDeRhamAlg K → deRhamTotalDiff K (Poly4 K) z = 0
  projKer_mem_constDeRhamAlg : ∀ {K : Type u} [Field K] [CharZero K] (i : Fin 4)
    {z : DeRhamAlg K (Poly4 K)}, z ∈ constDeRhamAlg K →
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z ∈ constDeRhamAlg K
  interiorContraction_mem_constDeRhamAlg : ∀ {K : Type u} [Field K] [CharZero K] (i : Fin 4)
    {z : DeRhamAlg K (Poly4 K)}, z ∈ constDeRhamAlg K →
    interiorContraction ((polyBasis (K := K)).coord i) z ∈ constDeRhamAlg K
  deRhamAugS_mem_homogSubZ_zero : ∀ {K : Type u} [Field K] [CharZero K]
    {z : DeRhamAlg K (Poly4 K)}, z ∈ constDeRhamAlg K → deRhamAugS (K := K) z ∈ homogSubZ K 0
  koszulToExt_mem_exteriorPower : ∀ {K : Type u} [Field K] [CharZero K] (f : Fin 4 → Poly4 K)
    (l : List (Fin 4)) (q : ℕ) (x : KoszulObj (l.map f) (Poly4 K) q),
    koszulToExt (K := K) f l q x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K))
  extToKoszul_koszulToExt : ∀ {K : Type u} [Field K] [CharZero K] (f : Fin 4 → Poly4 K)
    (l : List (Fin 4)), l.Nodup → ∀ (q : ℕ) (x : KoszulObj (l.map f) (Poly4 K) q),
    extToKoszul (K := K) f l q (koszulToExt (K := K) f l q x) = x
  koszulToExt_extToKoszul : ∀ {K : Type u} [Field K] [CharZero K] (f : Fin 4 → Poly4 K)
    (l : List (Fin 4)), l.Nodup → ∀ (q : ℕ) {ω : DeRhamAlg K (Poly4 K)},
    ω ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) →
    projSubset (polyBasis (K := K)) l.toFinset ω = ω →
    koszulToExt (K := K) f l q (extToKoszul (K := K) f l q ω) = ω
  wedge_mul_koszulToExt : ∀ {K : Type u} [Field K] [CharZero K] (f : Fin 4 → Poly4 K)
    (l : List (Fin 4)), l.Nodup → ∀ (q : ℕ) (x : KoszulObj (l.map f) (Poly4 K) q),
    (∑ j ∈ l.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) *
      koszulToExt (K := K) f l q x =
    koszulToExt (K := K) f l (q + 1) (koszulD (l.map f) (Poly4 K) q x)
  exteriorPower_poly_eq_zero_of_gt_four : ∀ {K : Type u} [Field K] [CharZero K] {q : ℕ},
    4 < q → ∀ (ω : deRhamModule K (Poly4 K) q), ω = 0
  ι_D_eq_sum_pderiv : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K),
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) =
      ∑ j ∈ allIdx4.toFinset, MvPolynomial.pderiv j H • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)

/-- Bundled Part 1b homogeneous weight exactness, Euler Lie derivative, `dxHatS`, and `sigmaPoly` lemmas. -/
structure GriffithsPolyBProp : Prop where
  mem_polyFormWeight_iff_any : ∀ {K : Type u} [Field K] [CharZero K] (f : Fin 4 → Poly4 K)
    (w : ℤ) (q : ℕ) (ω : deRhamModule K (Poly4 K) q),
    ω ∈ polyFormWeight K w q ↔
      koszulAllInHomog (K := K) (w - q) (allIdx4.map f) q (extToKoszul (K := K) f allIdx4 q ω.1)
  polyFormWeight_eq_bot_of_lt : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ},
    w < q → polyFormWeight K w q = ⊥
  dH_wedge_exact_homog : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K),
    H.IsHomogeneous 6 → ∀ (D : ℕ),
      (∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) →
      (∀ ω : deRhamModule K (Poly4 K) 0,
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 → ω = 0) ∧
      (∀ (q : ℕ), q < 3 → ∀ (w : ℤ) (ω : deRhamModule K (Poly4 K) (q + 1)),
        ω ∈ polyFormWeight K w (q + 1) →
        ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 = 0 →
        ∃ η : deRhamModule K (Poly4 K) q,
          η ∈ polyFormWeight K (w - 6) q ∧
          ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * η.1 = ω.1)
  smul_const_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ}
    {p : Poly4 K}, p ∈ homogSubZ K (w - q) → ∀ {z : DeRhamAlg K (Poly4 K)},
    z ∈ constDeRhamAlg K → ∀ (hz_deg : z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K))),
    (⟨p • z, Submodule.smul_mem _ p hz_deg⟩ : deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q
  polyFormWeight_induction : ∀ {K : Type u} [Field K] [CharZero K] (w : ℤ) (q : ℕ)
    (P : DeRhamAlg K (Poly4 K) → Prop),
    P 0 → (∀ x y, P x → P y → P (x + y)) →
    (∀ (p : Poly4 K) (z : DeRhamAlg K (Poly4 K)),
      p ∈ homogSubZ K (w - q) → z ∈ constDeRhamAlg K →
      z ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) → P (p • z)) →
    ∀ {ω : deRhamModule K (Poly4 K) q}, ω ∈ polyFormWeight K w q → P ω.1
  deRhamDiff_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ}
    {ω : deRhamModule K (Poly4 K) q}, ω ∈ polyFormWeight K w q →
    deRhamDiff K (Poly4 K) q ω ∈ polyFormWeight K w (q + 1)
  homog_smul_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {d : ℕ} {g : Poly4 K},
    g.IsHomogeneous d → ∀ {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q},
    ω ∈ polyFormWeight K w q → g • ω ∈ polyFormWeight K (w + d) q
  dH_wedge_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {d : ℕ} {g : Poly4 K},
    g.IsHomogeneous (d + 1) → ∀ {w : ℤ} {q : ℕ} {ω : deRhamModule K (Poly4 K) q},
    ω ∈ polyFormWeight K w q →
    (⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g) * ω.1, by
      have hm := (deRhamWedge K (Poly4 K) 1 q
        ⟨ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) g), by simp⟩ ω).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q] at hm; exact hm⟩ : deRhamModule K (Poly4 K) (q + 1)) ∈
      polyFormWeight K (w + (d + 1)) (q + 1)
  eulerContrS_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ}
    {ω : deRhamModule K (Poly4 K) (q + 1)}, ω ∈ polyFormWeight K w (q + 1) →
    (⟨eulerContrS ω.1, interiorContraction_mem_exteriorPower (eulerCoordS (K := K)) ω.2⟩ :
      deRhamModule K (Poly4 K) q) ∈ polyFormWeight K w q
  eulerLieS_of_mem_polyFormWeight : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ}
    {ω : deRhamModule K (Poly4 K) q}, ω ∈ polyFormWeight K w q →
    eulerLieS (K := K) ω.1 = (w : K) • ω.1
  omega4S_mem_weight : ∀ {K : Type u} [Field K] [CharZero K], omega4S (K := K) ∈ polyFormWeight K 4 4
  omegaP3S_mem_weight : ∀ {K : Type u} [Field K] [CharZero K], omegaP3S (K := K) ∈ polyFormWeight K 4 3
  ι_polyBasis_mul_dxHatS : ∀ {K : Type u} [Field K] [CharZero K] (i j : Fin 4),
    ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * ((-1 : ℤ) ^ j.1 • (dxHatS (K := K) j).1) =
      if i = j then (omega4S (K := K)).1 else 0
  sigmaPoly_monomial : ∀ {K : Type u} [Field K] [CharZero K] (a : Tuple) (c : K),
    sigmaPoly K (MvPolynomial.monomial (toExp a) c) =
      ((-1 : K) ^ (a 2 + a 3)) • MvPolynomial.monomial (toExp a) c
  sigmaPoly_mon_of_yParity : ∀ {K : Type u} [Field K] [CharZero K] (a : Tuple),
    sigmaPoly K (mon K a) = if yParity a = 0 then mon K a else -mon K a
  sigmaPoly_coeff : ∀ {K : Type u} [Field K] [CharZero K] (P : Poly4 K) (d : Fin 4 →₀ ℕ),
    (sigmaPoly K P).coeff d = ((-1 : K) ^ (d 2 + d 3)) * P.coeff d
  sigmaPoly_isHomogeneous : ∀ {K : Type u} [Field K] [CharZero K] {n : ℕ} {P : Poly4 K},
    P.IsHomogeneous n → (sigmaPoly K P).IsHomogeneous n
  sigmaPoly_homogProjZ : ∀ {K : Type u} [Field K] [CharZero K] (m : ℤ) (P : Poly4 K),
    sigmaPoly K (homogProjZ K m P) = homogProjZ K m (sigmaPoly K P)
  sigmaPoly_eq_of_isHomogeneous_zero : ∀ {K : Type u} [Field K] [CharZero K] {P : Poly4 K},
    P.IsHomogeneous 0 → sigmaPoly K P = P
  deRhamAlgMap_sigmaPoly_omega4S : ∀ {K : Type u} [Field K] [CharZero K],
    deRhamAlgMap (sigmaPoly K).toAlgHom (omega4S (K := K)).1 = (omega4S (K := K)).1
  deRhamAlgMap_sigmaPoly_comm_eulerContrS : ∀ {K : Type u} [Field K] [CharZero K]
    (x : DeRhamAlg K (Poly4 K)),
    eulerContrS (deRhamAlgMap (sigmaPoly K).toAlgHom x) =
      deRhamAlgMap (sigmaPoly K).toAlgHom (eulerContrS x)
  deRhamAlgMap_sigmaPoly_mem_weight : ∀ {K : Type u} [Field K] [CharZero K] {w : ℤ} {q : ℕ}
    {ω : deRhamModule K (Poly4 K) q}, ω ∈ polyFormWeight K w q →
    deRhamMap (sigmaPoly K).toAlgHom q ω ∈ polyFormWeight K w q

end FptGriffithsSurj


