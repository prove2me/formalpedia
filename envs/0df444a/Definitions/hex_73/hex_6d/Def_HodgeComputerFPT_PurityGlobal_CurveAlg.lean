-- Prove2me | Definitions.hex_73.hex_6d.Def_HodgeComputerFPT_PurityGlobal_CurveAlg
-- name    : HodgeComputerFPT_PurityGlobal_CurveAlg
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:36.818917+00:00
-- url     : https://prove2.me/theorems/736d3da7-e061-5c63-b71d-e001c1a0da07
-- title:
--   PurityGlobal CurveAlg: Algebraic de Rham Equivalences, `derL`, `derLInf`, and DVR/Loc Bundles
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_CurveAlg` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_ac.hex_aa.Def_HodgeComputerFPT_PurityBadLocusAPI
import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# PurityGlobal CurveAlg: Algebraic de Rham Equivalences, `derL`, `derLInf`, and DVR/Loc Bundles
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham FptNormContactMap FptNormContactSeed FptPurityBadLocus

namespace FptPurityGlobal

def deRham0Equiv (A : Type) [CommRing A] [Algebra K A] :
    A ≃ₗ[K] deRhamModule K A 0 := by
  let fwd : A →ₗ[K] deRhamModule K A 0 :=
    { toFun := fun a => ⟨algebraMap A (DeRhamAlg K A) a, by
        have h1 : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
          simp [ExteriorAlgebra.ιMulti_apply]
        have hm : (1 : DeRhamAlg K A) ∈ ⋀[A]^0 (KaehlerDifferential K A) := by
          rw [h1]; exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ a hm⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun c a => Subtype.ext (by
        change algebraMap A (DeRhamAlg K A) (c • a) = c • algebraMap A (DeRhamAlg K A) a
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A (DeRhamAlg K A),
          ← Algebra.smul_def]) }
  let aug : DeRhamAlg K A →ₐ[A] A :=
    ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩
  let bwd : deRhamModule K A 0 →ₗ[K] A :=
    { toFun := fun ω => aug ω.1
      map_add' := fun x y => map_add aug x.1 y.1
      map_smul' := fun c x => by
        change aug (c • x.1) = c • aug x.1
        rw [← algebraMap_smul A c x.1, map_smul, algebraMap_smul] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext ω
    change algebraMap A (DeRhamAlg K A) (aug ω.1) = ω.1
    have hmem : ω.1 ∈ ⋀[A]^0 (KaehlerDifferential K A) := ω.2
    generalize hval : ω.1 = y at hmem ⊢
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      simp [ExteriorAlgebra.ιMulti_apply]
    · simp
    · intro x z _ _ hx hz; rw [map_add, map_add, hx, hz]
    · intro a x _ hx
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, hx, Algebra.algebraMap_self,
        RingHom.id_apply]
  · ext a
    change aug (algebraMap A (DeRhamAlg K A) a) = a
    exact AlgHom.commutes aug a

lemma deRham0Equiv_apply {A : Type} [CommRing A] [Algebra K A] (a : A) :
    (deRham0Equiv A a).1 = algebraMap A (DeRhamAlg K A) a := rfl

lemma deRhamMap_deRham0Equiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) :
    deRhamMap f 0 (deRham0Equiv A a) = deRham0Equiv B (f a) :=
  Subtype.ext (deRhamAlgMap_algebraMap f a)

/-- Canonical `K`-linear equivalence `Ω¹_{A/K} ≃ₗ[K] deRhamModule K A 1` via `ω ↦ ι ω`. -/
def deRham1Equiv (A : Type) [CommRing A] [Algebra K A] :
    KaehlerDifferential K A ≃ₗ[K] deRhamModule K A 1 := by
  let fwd : KaehlerDifferential K A →ₗ[K] deRhamModule K A 1 :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι A ω, by simp⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (by
        change ExteriorAlgebra.ι A (c • x) = c • ExteriorAlgebra.ι A x
        rw [← algebraMap_smul A c x, map_smul, algebraMap_smul]) }
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro x y hxy
    exact (ExteriorAlgebra.ι_inj A x y).mp (congrArg Subtype.val hxy)
  · intro η
    have hmem : η.1 ∈ ⋀[A]^1 (KaehlerDifferential K A) := η.2
    suffices h : ∃ ω : KaehlerDifferential K A, ExteriorAlgebra.ι A ω = η.1 by
      obtain ⟨ω, hω⟩ := h
      exact ⟨ω, Subtype.ext hω⟩
    generalize hval : η.1 = y at hmem ⊢
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 1] at hmem
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      exact ⟨v 0, by simp [ExteriorAlgebra.ιMulti_apply]⟩
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨ω₁, rfl⟩ ⟨ω₂, rfl⟩
      exact ⟨ω₁ + ω₂, map_add _ _ _⟩
    · rintro a _ _ ⟨ω, rfl⟩
      exact ⟨a • ω, map_smul _ _ _⟩

lemma deRham1Equiv_apply {A : Type} [CommRing A] [Algebra K A]
    (ω : KaehlerDifferential K A) :
    (deRham1Equiv A ω).1 = ExteriorAlgebra.ι A ω := rfl

lemma deRham1Equiv_smul {A : Type} [CommRing A] [Algebra K A]
    (a : A) (ω : KaehlerDifferential K A) :
    deRham1Equiv A (a • ω) = a • deRham1Equiv A ω :=
  Subtype.ext (map_smul (ExteriorAlgebra.ι A) a ω)

lemma deRhamDiff_deRham0Equiv {A : Type} [CommRing A] [Algebra K A] (a : A) :
    deRhamDiff K A 0 (deRham0Equiv A a) = deRham1Equiv A (KaehlerDifferential.D K A a) :=
  Subtype.ext (deRhamTotalDiff_algebraMap K A a)

lemma deRhamMap_deRham1Equiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (ω : KaehlerDifferential K A) :
    deRhamMap f 1 (deRham1Equiv A ω) = deRham1Equiv B (kaehlerMap f ω) :=
  Subtype.ext (deRhamAlgMap_ι f ω)

/-! ### 1.3: Algebraic Derivation `derL` on `LGamma` and Constants = Algebraic Elements over `K` -/

/-- Characteristic zero of `K = FptSymbols.GenericField`. -/
instance instCharZeroK : CharZero K :=
  ⟨fun m n h => Nat.cast_injective
    (((IsFractionRing.injective FptSymbols.ParamPoly K).comp
      (MvPolynomial.C_injective (Fin 44) ℂ)) (by
        simp only [Function.comp_apply, map_natCast]
        exact h))⟩

lemma exists_r1_frac (x : LGamma) :
    ∃ a b : R1, b ≠ 0 ∧ r1ToLGamma b * x = r1ToLGamma a := by
  obtain ⟨⟨a₀, s₀⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O0Ring) x
  dsimp only
  refine ⟨algebraMap O0Ring R1 a₀, algebraMap O0Ring R1 s₀.1, fun h0 => ?_, ?_⟩
  · have h1 : algebraMap O0Ring LGamma s₀.1 = 0 := by
      rw [← r1ToLGamma_algebraMap, h0, map_zero]
    exact (nonZeroDivisors.ne_zero s₀.2) (o0_algebraMap_injective (h1.trans (map_zero _).symm))
  · rw [r1ToLGamma_algebraMap, r1ToLGamma_algebraMap]
    exact IsLocalization.mk'_spec' LGamma a₀ s₀

lemma derR1_frac_well_def {a₁ b₁ a₂ b₂ : R1} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : r1ToLGamma a₁ / r1ToLGamma b₁ = r1ToLGamma a₂ / r1ToLGamma b₂) :
    (r1ToLGamma b₁ * r1ToLGamma (derR1 a₁) - r1ToLGamma a₁ * r1ToLGamma (derR1 b₁)) /
        (r1ToLGamma b₁) ^ 2 =
      (r1ToLGamma b₂ * r1ToLGamma (derR1 a₂) - r1ToLGamma a₂ * r1ToLGamma (derR1 b₂)) /
        (r1ToLGamma b₂) ^ 2 := by
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hcrossL : r1ToLGamma (a₁ * b₂) = r1ToLGamma (a₂ * b₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb₁L hb₂L).mp heq
  have hcross : a₁ * b₂ = a₂ * b₁ := r1ToLGamma_injective hcrossL
  have hD := congrArg (fun u => r1ToLGamma (derR1 u)) hcross
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hD
  rw [div_eq_div_iff (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L)]
  have hcrossL' : r1ToLGamma a₁ * r1ToLGamma b₂ = r1ToLGamma a₂ * r1ToLGamma b₁ := by
    simpa only [map_mul] using hcrossL
  linear_combination r1ToLGamma b₁ * r1ToLGamma b₂ * hD -
    (r1ToLGamma (derR1 b₁) * r1ToLGamma b₂ + r1ToLGamma b₁ * r1ToLGamma (derR1 b₂)) * hcrossL'

def derLFun (x : LGamma) : LGamma :=
  let a := (exists_r1_frac x).choose
  let b := (exists_r1_frac x).choose_spec.choose
  (r1ToLGamma b * r1ToLGamma (derR1 a) - r1ToLGamma a * r1ToLGamma (derR1 b)) / (r1ToLGamma b) ^ 2

lemma derLFun_eq {x : LGamma} {a b : R1} (hb : b ≠ 0) (hbx : r1ToLGamma b * x = r1ToLGamma a) :
    derLFun x = (r1ToLGamma b * r1ToLGamma (derR1 a) - r1ToLGamma a * r1ToLGamma (derR1 b)) /
      (r1ToLGamma b) ^ 2 := by
  let a₀ := (exists_r1_frac x).choose
  let b₀ := (exists_r1_frac x).choose_spec.choose
  have hb₀ : b₀ ≠ 0 := (exists_r1_frac x).choose_spec.choose_spec.1
  have hbx₀ : r1ToLGamma b₀ * x = r1ToLGamma a₀ := (exists_r1_frac x).choose_spec.choose_spec.2
  have hbL : r1ToLGamma b ≠ 0 := fun h0 => hb (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₀L : r1ToLGamma b₀ ≠ 0 := fun h0 => hb₀ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  apply derR1_frac_well_def hb₀ hb
  rw [← hbx₀, ← hbx, mul_div_cancel_left₀ _ hb₀L, mul_div_cancel_left₀ _ hbL]

lemma derLFun_add (x y : LGamma) : derLFun (x + y) = derLFun x + derLFun y := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_r1_frac x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_r1_frac y
  have hb₁₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hsum : r1ToLGamma (b₁ * b₂) * (x + y) = r1ToLGamma (a₁ * b₂ + a₂ * b₁) := by
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination r1ToLGamma b₂ * h₁ + r1ToLGamma b₁ * h₂
  rw [derLFun_eq hb₁₂ hsum, derLFun_eq hb₁ h₁, derLFun_eq hb₂ h₂]
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₁₂L : r1ToLGamma (b₁ * b₂) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb₁L hb₂L
  rw [div_add_div _ _ (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L),
    div_eq_div_iff (pow_ne_zero 2 hb₁₂L)
      (mul_ne_zero (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L))]
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  ring

lemma derLFun_smul (c : K) (x : LGamma) : derLFun (c • x) = c • derLFun x := by
  obtain ⟨a, b, hb, hbx⟩ := exists_r1_frac x
  have hcx : r1ToLGamma b * (c • x) = r1ToLGamma (c • a) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, r1ToLGamma_algebraMap_K, ← mul_assoc,
      mul_comm (r1ToLGamma b), mul_assoc, hbx]
  rw [derLFun_eq hb hcx, derLFun_eq hb hbx, Derivation.map_smul]
  simp only [Algebra.smul_def, map_mul, r1ToLGamma_algebraMap_K]
  ring

lemma derLFun_one : derLFun 1 = 0 := by
  rw [derLFun_eq one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero,
    map_zero, mul_zero, sub_self, zero_div]

lemma derLFun_mul (x y : LGamma) : derLFun (x * y) = x • derLFun y + y • derLFun x := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_r1_frac x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_r1_frac y
  have hb₁₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hmul : r1ToLGamma (b₁ * b₂) * (x * y) = r1ToLGamma (a₁ * a₂) := by
    rw [map_mul, map_mul]
    calc r1ToLGamma b₁ * r1ToLGamma b₂ * (x * y)
        = (r1ToLGamma b₁ * x) * (r1ToLGamma b₂ * y) := by ring
      _ = r1ToLGamma a₁ * r1ToLGamma a₂ := by rw [h₁, h₂]
  rw [derLFun_eq hb₁₂ hmul, derLFun_eq hb₁ h₁, derLFun_eq hb₂ h₂]
  have hb₁L : r1ToLGamma b₁ ≠ 0 := fun h0 => hb₁ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₂L : r1ToLGamma b₂ ≠ 0 := fun h0 => hb₂ (r1ToLGamma_injective (h0.trans (map_zero _).symm))
  have hb₁₂L : r1ToLGamma (b₁ * b₂) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hb₁L hb₂L
  have hx : x = r1ToLGamma a₁ / r1ToLGamma b₁ := eq_div_of_mul_eq hb₁L (by rw [mul_comm]; exact h₁)
  have hy : y = r1ToLGamma a₂ / r1ToLGamma b₂ := eq_div_of_mul_eq hb₂L (by rw [mul_comm]; exact h₂)
  rw [hx, hy, smul_eq_mul, smul_eq_mul, div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (mul_ne_zero hb₁L (pow_ne_zero 2 hb₂L)) (mul_ne_zero hb₂L (pow_ne_zero 2 hb₁L)),
    div_eq_div_iff (pow_ne_zero 2 hb₁₂L)
      (mul_ne_zero (mul_ne_zero hb₁L (pow_ne_zero 2 hb₂L)) (mul_ne_zero hb₂L (pow_ne_zero 2 hb₁L)))]
  simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
  ring

/-- The canonical `K`-derivation `d/dt : Derivation K LGamma LGamma` extending `derR1`. -/
def derL : Derivation K LGamma LGamma where
  toFun := derLFun
  map_add' := derLFun_add
  map_smul' := derLFun_smul
  map_one_eq_zero' := derLFun_one
  leibniz' := derLFun_mul

lemma derL_r1ToLGamma (a : R1) : derL (r1ToLGamma a) = r1ToLGamma (derR1 a) := by
  change derLFun (r1ToLGamma a) = _
  rw [derLFun_eq (a := a) (b := 1) one_ne_zero (by rw [map_one, one_mul]),
    Derivation.map_one_eq_zero, map_one, map_zero, one_mul, mul_zero, sub_zero, one_pow, div_one]

lemma derL_tParamL : derL tParamL = 1 := by
  have ht : r1ToLGamma tParamR1 = tParamL := r1ToLGamma_zVarsR1 ⟨43, by omega⟩
  rw [← ht, derL_r1ToLGamma, derR1_tParamR1, map_one]

def lGammaAlgEquivInf : LGamma ≃ₐ[K] LGammaInf :=
  { __ := lGammaEquivInf
    commutes' := fun _ => rfl }

lemma o0AwayTToLGamma_alg (a : O0Ring) :
    o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq tO0 _ a

lemma oInfAwayTToLGammaInf_alg (b : OInfRing) :
    oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT b) = algebraMap OInfRing LGammaInf b :=
  IsLocalization.Away.lift_eq tOInf _ b

/-- Transported derivation `derLInf : Derivation K LGammaInf LGammaInf` along `lGammaAlgEquivInf`. -/
def derLInf : Derivation K LGammaInf LGammaInf where
  toFun y := lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y))
  map_add' y₁ y₂ := by simp only [map_add]
  map_smul' c y := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm (c • y))) =
      c • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y))
    rw [map_smul, Derivation.map_smul, map_smul]
  map_one_eq_zero' := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' y₁ y₂ := by
    change lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm (y₁ * y₂))) =
      y₁ • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y₂)) +
        y₂ • lGammaAlgEquivInf (derL (lGammaAlgEquivInf.symm y₁))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      lGammaAlgEquivInf.apply_symm_apply, lGammaAlgEquivInf.apply_symm_apply,
      smul_eq_mul, smul_eq_mul]

/-- Bundle for Section 1.3–1.4 (DVR differential regularity & algebraic constants of `derL`). -/
structure PurityGlobalCurveDvrBundle : Prop where
  isIntegral_K_of_derL_eq_zero :
    ∀ {x : LGamma}, derL x = 0 → IsIntegral K x
  kaehler_D_eq_zero_of_isIntegral_K :
    ∀ {A : Type} [CommRing A] [IsDomain A] [Algebra K A] {x : A},
      IsIntegral K x → KaehlerDifferential.D K A x = 0
  kaehler_atPrime_cyclic :
    ∀ {A : Type} [CommRing A] [IsDedekindDomain A]
      [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
      [Module.Finite (Polynomial K) A]
      (p : Ideal A) (_hp : p.IsPrime), p ≠ ⊥ →
      ∀ (ϖ : Localization.AtPrime p), Irreducible ϖ →
      ∀ ω : KaehlerDifferential K (Localization.AtPrime p),
        ∃ c : Localization.AtPrime p, ω = c • KaehlerDifferential.D K (Localization.AtPrime p) ϖ

/-- Bundle for Section 1.4b (injectivity of `kaehlerMap`, no-pole lemma, `derLInf` constants). -/
structure PurityGlobalCurveLocBundle : Prop where
  kaehlerMap_injective_of_der :
    ∀ {A L : Type} [CommRing A] [IsDedekindDomain A]
      [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
      [Module.Finite (Polynomial K) A]
      [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      (der : Derivation K L L), (∀ x : L, der x = 0 → IsIntegral K x) →
      Function.Injective (kaehlerMap (IsScalarTower.toAlgHom K A L))
  no_pole_of_der :
    ∀ {A L : Type} [CommRing A] [IsDedekindDomain A]
      [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
      [Module.Finite (Polynomial K) A]
      [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      (der : Derivation K L L), (∀ x : L, der x = 0 → IsIntegral K x) →
      ∀ (ω : KaehlerDifferential K A) (x : L),
        kaehlerMap (IsScalarTower.toAlgHom K A L) ω = KaehlerDifferential.D K L x →
        ∃ a : A, algebraMap A L a = x
  isIntegral_K_of_derLInf_eq_zero :
    ∀ {y : LGammaInf}, derLInf y = 0 → IsIntegral K y

end FptPurityGlobal

end


