-- Prove2me | Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:03.967015+00:00
-- url     : https://prove2.me/theorems/c1491ba6-a20f-5a59-8606-f237bc5ac027
-- title:
--   Base change of a chart algebra to an extension of the coefficient field
-- statement:
--   For a field $L$, an $L[X]$-algebra $C$ and an extension $E/L$, `BC L C E` $=E\otimes_LC$, an $E[X]$-algebra through $X\mapsto1\otimes X$.
--   - Algebra structures and `bcX`, `bcInr`; `gE g` the image of $g$ in $E[X]$.
--   - For $L_p/L$ purely inseparable and perfect: `BC L C Lp` is reduced, a domain and integrally closed; integrality after powers of $g$ and finite type pass to `BC`; `psiBC`, `thetaN`, `phiN`, `eqvN` compare the base changes along $E\subset L_p$.
--   - `FrobTw`, `frobAlgebra`: the Frobenius-twisted field and its algebra structure.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a4.hex_22.Def_WeilConjectures_TraceFormula_FinitenessRadGenFrob
import Definitions.hex_93.hex_bd.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerf
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a chart algebra to an extension of the coefficient field -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

/-- The base change `E ⊗[L] C`. -/
def BC (E : Type) [Field E] [Algebra L E] : Type := E ⊗[L] C

section BCInst

variable (E : Type) [Field E] [Algebra L E]

/-- `BC L C E` is a commutative ring. Registered as an instance. -/
instance instCommRingBC : CommRing (BC L C E) := inferInstanceAs (CommRing (E ⊗[L] C))

/-- `BC L C E` is an `E`-algebra. Registered as an instance. -/
instance instAlgebraBC : Algebra E (BC L C E) := inferInstanceAs (Algebra E (E ⊗[L] C))

/-- `BC L C E` is an `L`-algebra. Registered as an instance. -/
instance instAlgebraBC_1 : Algebra L (BC L C E) := inferInstanceAs (Algebra L (E ⊗[L] C))

/-- Scalar tower `L → E → BC L C E`. Registered as an instance. -/
instance instIsScalarTowerBC : IsScalarTower L E (BC L C E) := inferInstanceAs (IsScalarTower L E (E ⊗[L] C))

/-- The element `1 ⊗ X` of `BC L C E`. -/
def bcX : BC L C E := (1 : E) ⊗ₜ[L] algebraMap L[X] C X

/-- `BC L C E` as an `E[X]`-algebra via `X ↦ 1 ⊗ X`. Registered as an instance. -/
instance algPolyBC : Algebra E[X] (BC L C E) :=
  (Polynomial.aeval (R := E) (bcX L C E)).toRingHom.toAlgebra

/-- Scalar tower `E → E[X] → BC L C E`. Registered as an instance. -/
instance instIsScalarTowerPolynomialBC : IsScalarTower E E[X] (BC L C E) :=
  IsScalarTower.of_algebraMap_eq fun e ↦ (Polynomial.aeval_C (bcX L C E) e).symm

/-- The inclusion `C → E ⊗[L] C`. -/
def bcInr : C →ₐ[L] BC L C E := Algebra.TensorProduct.includeRight

theorem algebraMap_map_bc (p : L[X]) :
    algebraMap E[X] (BC L C E) (p.map (algebraMap L E)) = bcInr L C E (algebraMap L[X] C p) := by
  change Polynomial.aeval (bcX L C E) (p.map (algebraMap L E)) = _
  rw [Polynomial.aeval_map_algebraMap]
  have h1 : bcX L C E = bcInr L C E (IsScalarTower.toAlgHom L L[X] C X) := rfl
  rw [h1, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_X_left_apply]
  rfl

theorem algebraMap_comp_mapRingHom_bc :
    (algebraMap E[X] (BC L C E)).comp (Polynomial.mapRingHom (algebraMap L E)) =
      (bcInr L C E).toRingHom.comp (algebraMap L[X] C) :=
  RingHom.ext fun p ↦ algebraMap_map_bc L C E p

end BCInst

section Perfect

variable [IsDomain C] [Algebra.Smooth L C] (Lp : Type) [Field Lp] [Algebra L Lp]
  [IsPurelyInseparable L Lp]

lemma isDomain_of_isReduced_of_irreducibleSpace (R : Type) [CommRing R] [IsReduced R]
    [IrreducibleSpace (PrimeSpectrum R)] : IsDomain R := by
  have h := (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical (R := R)).mp inferInstance
  rw [nilradical_eq_zero] at h
  have : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ h.ne_top (Ideal.eq_top_of_isUnit_mem _
    (by rw [← h01]; exact Submodule.zero_mem _) isUnit_one)⟩⟩
  have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    have := h.mem_or_mem (show a * b ∈ (0 : Ideal R) by rw [hab]; exact Submodule.zero_mem _)
    simpa [Ideal.zero_eq_bot] using this⟩
  exact NoZeroDivisors.to_isDomain R

omit [Algebra L[X] C] [IsScalarTower L L[X] C] [IsPurelyInseparable L Lp] in

lemma isReduced_bc : IsReduced (BC L C Lp) := by
  have : Algebra.Smooth Lp (BC L C Lp) := inferInstanceAs (Algebra.Smooth Lp (Lp ⊗[L] C))
  refine isReduced_ofLocalizationMaximal _ fun P _ ↦ ?_
  have := (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    Lp (BC L C Lp) P (Localization.AtPrime P)).1
  change IsReduced (Localization.AtPrime P)
  infer_instance

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in

theorem isDomain_bc : IsDomain (BC L C Lp) := by
  have : IsReduced (Lp ⊗[L] C) := isReduced_bc L C Lp
  let e : C ⊗[L] Lp ≃ₐ[L] Lp ⊗[L] C := Algebra.TensorProduct.comm L C Lp
  have : IsReduced (C ⊗[L] Lp) := isReduced_of_injective e.toRingHom e.injective
  have hH := PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable L Lp C
  have : IrreducibleSpace (PrimeSpectrum (C ⊗[L] Lp)) :=
    (Homeomorph.irreducibleSpace_iff hH.homeomorph).mpr inferInstance
  have := isDomain_of_isReduced_of_irreducibleSpace (C ⊗[L] Lp)
  exact e.symm.toMulEquiv.isDomain

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in

theorem isIntegrallyClosed_bc : IsIntegrallyClosed (BC L C Lp) := by
  have := isDomain_bc L C Lp
  have : Algebra.Smooth Lp (BC L C Lp) := inferInstanceAs (Algebra.Smooth Lp (Lp ⊗[L] C))
  exact Algebra.Smooth.isIntegrallyClosed_of_isDomain Lp (BC L C Lp)

end Perfect

section Away

variable (E : Type) [Field E] [Algebra L E]

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in
lemma bcInr_tmul (c : C) : bcInr L C E c = (1 : E) ⊗ₜ[L] c := rfl

/-- The image of `g ∈ L[X]` in `E[X]`. -/
abbrev gE (g : L[X]) : E[X] := g.map (algebraMap L E)

theorem exists_isIntegral_bc (g : L[X])
    (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c)) (d : BC L C E) :
    ∃ n : ℕ, IsIntegral E[X] (algebraMap E[X] (BC L C E) (gE L E g) ^ n * d) := by
  set G := algebraMap E[X] (BC L C E) (gE L E g) with hGdef
  have hG : IsIntegral E[X] G := isIntegral_algebraMap
  have hinr : ∀ c : C, IsIntegral L[X] c → IsIntegral E[X] (bcInr L C E c) := fun c hc ↦
    hc.map_of_comp_eq (Polynomial.mapRingHom (algebraMap L E)) (bcInr L C E).toRingHom
      (algebraMap_comp_mapRingHom_bc L C E)
  induction d using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    change IsIntegral E[X] (G ^ 0 * (0 : BC L C E))
    rw [mul_zero]
    exact isIntegral_zero
  | tmul e c =>
    obtain ⟨n, hn⟩ := hgi c
    refine ⟨n, ?_⟩
    have h : G ^ n * (by exact e ⊗ₜ[L] c : BC L C E) = algebraMap E[X] (BC L C E) (Polynomial.C e) *
        bcInr L C E (algebraMap L[X] C g ^ n * c) := by
      rw [hGdef, algebraMap_map_bc, ← map_pow, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, bcInr_tmul, bcInr_tmul]
      change ((1 : E) ⊗ₜ[L] (algebraMap L[X] C g ^ n)) * (e ⊗ₜ[L] c) =
        (e ⊗ₜ[L] (1 : C)) * ((1 : E) ⊗ₜ[L] (algebraMap L[X] C g ^ n * c))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h]
    exact isIntegral_algebraMap.mul (hinr _ hn)
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have h : G ^ (n + m) * (by exact x + y : BC L C E) =
        G ^ m * (G ^ n * (by exact x : BC L C E)) + G ^ n * (G ^ m * (by exact y : BC L C E)) := by
      change G ^ (n + m) * ((by exact x : BC L C E) + (by exact y : BC L C E)) = _
      ring
    change IsIntegral E[X] (G ^ (n + m) * (by exact x + y : BC L C E))
    rw [h]
    exact ((hG.pow m).mul hn).add ((hG.pow n).mul hm)

omit [IsScalarTower L L[X] C] in
theorem finiteType_bc [Algebra.FiniteType L C] : Algebra.FiniteType E[X] (BC L C E) := by
  have : Algebra.FiniteType E (BC L C E) := inferInstanceAs (Algebra.FiniteType E (E ⊗[L] C))
  exact Algebra.FiniteType.of_restrictScalars_finiteType E E[X] (BC L C E)

theorem algebraMap_gE_ne_zero [Nontrivial (BC L C E)] (g : L[X])
    (hgu : IsUnit (algebraMap L[X] C g)) : algebraMap E[X] (BC L C E) (gE L E g) ≠ 0 := by
  rw [algebraMap_map_bc]
  exact (hgu.map (bcInr L C E)).ne_zero

end Away

section PerfectN

variable [IsDomain C] [Algebra.Smooth L C] (g : L[X]) (hgu : IsUnit (algebraMap L[X] C g))
  (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
  (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp]

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

/-- The map `E ⊗[L] C → Lp ⊗[L] C` induced by `E ⊆ Lp`. -/
def psiBC : BC L C E →ₐ[L] BC L C Lp :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom L E Lp) (AlgHom.id L C)

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in
lemma psiBC_tmul (e : E) (c : C) :
    psiBC L C Lp E (e ⊗ₜ[L] c) = (algebraMap E Lp e ⊗ₜ[L] c : Lp ⊗[L] C) := rfl

theorem psiBC_comp_algebraMap :
    (psiBC L C Lp E).toRingHom.comp (algebraMap E[X] (BC L C E)) =
      (algebraMap Lp[X] (BC L C Lp)).comp (Polynomial.mapRingHom (algebraMap E Lp)) := by
  refine Polynomial.ringHom_ext (fun e ↦ ?_) ?_
  · change psiBC L C Lp E (Polynomial.aeval (bcX L C E) (Polynomial.C e)) =
      Polynomial.aeval (bcX L C Lp) ((Polynomial.C e).map (algebraMap E Lp))
    rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C]
    rfl
  · change psiBC L C Lp E (Polynomial.aeval (bcX L C E) Polynomial.X) =
      Polynomial.aeval (bcX L C Lp) (Polynomial.X.map (algebraMap E Lp))
    rw [Polynomial.map_X, Polynomial.aeval_X, Polynomial.aeval_X, bcX, bcX]
    change (algebraMap E Lp 1 ⊗ₜ[L] _ : Lp ⊗[L] C) = _
    rw [map_one]
    rfl

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in
theorem psiBC_injective : Function.Injective (psiBC L C Lp E) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := C)
    (IsScalarTower.toAlgHom L E Lp).toLinearMap (algebraMap E Lp).injective

/-- The induced map of integral closures from `BC L C E` to `BC L C Lp`. -/
def thetaN : integralClosure E[X] (BC L C E) →+* integralClosure Lp[X] (BC L C Lp) :=
  ((psiBC L C Lp E).toRingHom.comp (integralClosure E[X] (BC L C E)).val.toRingHom).codRestrict
    (integralClosure Lp[X] (BC L C Lp)) fun z ↦
      z.2.map_of_comp_eq _ _ (psiBC_comp_algebraMap L C Lp E).symm

lemma coe_thetaN (z : integralClosure E[X] (BC L C E)) :
    (thetaN L C Lp E z : BC L C Lp) = psiBC L C Lp E z := rfl

theorem thetaN_injective : Function.Injective (thetaN L C Lp E) := fun _ _ h ↦
  Subtype.ext (psiBC_injective L C Lp E (congrArg Subtype.val h))

theorem thetaN_algebraMap_gE (g : L[X]) :
    thetaN L C Lp E (algebraMap E[X] (integralClosure E[X] (BC L C E)) (gE L E g)) =
      algebraMap Lp[X] (integralClosure Lp[X] (BC L C Lp)) (gE L Lp g) := by
  apply Subtype.ext
  rw [coe_thetaN]
  change (psiBC L C Lp E).toRingHom (algebraMap E[X] (BC L C E) (gE L E g)) =
    algebraMap Lp[X] (BC L C Lp) (gE L Lp g)
  rw [← RingHom.comp_apply, psiBC_comp_algebraMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

omit [Algebra L[X] C] [IsScalarTower L L[X] C] in
lemma cancelBaseChange_tmul_eq (a : Lp) (d : E ⊗[L] C) :
    Algebra.TensorProduct.cancelBaseChange L E Lp Lp C (a ⊗ₜ[E] d) =
      (a ⊗ₜ[L] (1 : C)) * Algebra.TensorProduct.map (IsScalarTower.toAlgHom L E Lp)
        (AlgHom.id L C) d := by
  induction d using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
  | tmul e c =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def, mul_comm]
    rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add, mul_add]

/-- The map of integral closures from the base change along `E ⊆ Lp`. -/
def phiN : Lp ⊗[E] integralClosure E[X] (BC L C E) →ₐ[Lp] BC L C Lp :=
  (Algebra.TensorProduct.cancelBaseChange L E Lp Lp C).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id Lp Lp)
      ((integralClosure E[X] (BC L C E)).val.restrictScalars E))

lemma phiN_tmul (a : Lp) (z : integralClosure E[X] (BC L C E)) :
    phiN L C Lp E (a ⊗ₜ[E] z) = (by exact a ⊗ₜ[L] (1 : C) : BC L C Lp) * psiBC L C Lp E z :=
  cancelBaseChange_tmul_eq L C Lp E a z.1

lemma phiN_one_tmul (z : integralClosure E[X] (BC L C E)) :
    phiN L C Lp E (1 ⊗ₜ[E] z) = (thetaN L C Lp E z : BC L C Lp) := by
  rw [phiN_tmul, coe_thetaN]
  exact one_mul _

theorem phiN_injective : Function.Injective (phiN L C Lp E) := by
  have h1 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Lp Lp)
      ((integralClosure E[X] (BC L C E)).val.restrictScalars E)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := Lp)
      ((integralClosure E[X] (BC L C E)).val.restrictScalars E).toLinearMap Subtype.val_injective
  exact (Algebra.TensorProduct.cancelBaseChange L E Lp Lp C).injective.comp h1

theorem range_phiN_le :
    (phiN L C Lp E).range ≤ (integralClosure Lp[X] (BC L C Lp)).restrictScalars Lp := by
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a z =>
    change phiN L C Lp E (a ⊗ₜ[E] z) ∈ _
    rw [phiN_tmul]
    refine Subalgebra.mul_mem _ ?_ (thetaN L C Lp E z).2
    have : (by exact a ⊗ₜ[L] (1 : C) : BC L C Lp) =
        algebraMap Lp[X] (BC L C Lp) (Polynomial.C a) := by
      change _ = Polynomial.aeval (bcX L C Lp) (Polynomial.C a)
      rw [Polynomial.aeval_C]
      rfl
    rw [this]
    exact isIntegral_algebraMap
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem range_phiN_eq (T : Finset (integralClosure Lp[X] (BC L C Lp)))
    (hT : Algebra.adjoin Lp (T : Set (integralClosure Lp[X] (BC L C Lp))) = ⊤)
    (hgen : ∀ y ∈ T, ∃ z, thetaN L C Lp E z = y) :
    (phiN L C Lp E).range = (integralClosure Lp[X] (BC L C Lp)).restrictScalars Lp := by
  refine le_antisymm (range_phiN_le L C Lp E) fun y hy ↦ ?_
  let ι := (integralClosure Lp[X] (BC L C Lp)).val.restrictScalars Lp
  have hy' : y ∈ ι.range := ⟨⟨y, hy⟩, rfl⟩
  rw [← Algebra.map_top, ← hT, AlgHom.map_adjoin] at hy'
  refine Algebra.adjoin_le ?_ hy'
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz⟩ := hgen t ht
  refine ⟨1 ⊗ₜ[E] z, ?_⟩
  change phiN L C Lp E (1 ⊗ₜ[E] z) = _
  rw [phiN_one_tmul, hz]
  rfl

/-- The identification of the integral closure over `Lp` with the base change from `E`. -/
def eqvN (h : (phiN L C Lp E).range = (integralClosure Lp[X] (BC L C Lp)).restrictScalars Lp) :
    Lp ⊗[E] integralClosure E[X] (BC L C E) ≃ₐ[Lp] integralClosure Lp[X] (BC L C Lp) :=
  ((AlgEquiv.ofInjective (phiN L C Lp E) (phiN_injective L C Lp E)).trans
    (Subalgebra.equivOfEq _ _ h)).trans
    { Equiv.refl _ with
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

lemma eqvN_comp_includeRight
    (h : (phiN L C Lp E).range = (integralClosure Lp[X] (BC L C Lp)).restrictScalars Lp) :
    ((eqvN L C Lp E h : _ →+* _).comp (Algebra.TensorProduct.includeRight (R := E) (A := Lp)
      (B := integralClosure E[X] (BC L C E))).toRingHom) =
      thetaN L C Lp E :=
  RingHom.ext fun z ↦ Subtype.ext (phiN_one_tmul L C Lp E z)

end Main

/-- The Frobenius twist of a field is a field. Registered as an instance. -/
instance instFieldFrobTw (B : Type) [Field B] (e : ℕ) : Field (FrobTw B e) := inferInstanceAs (Field B)

/-- The algebra structure on `FrobTw L e` given by the `e`-th Frobenius. -/
abbrev frobAlgebra (B : Type) [Field B] (e : ℕ) : Algebra B (FrobTw B e) :=
  (iterateFrobenius B (ringExpChar B) e).toAlgebra

end WeilConjectures.TraceFormula.Finiteness


