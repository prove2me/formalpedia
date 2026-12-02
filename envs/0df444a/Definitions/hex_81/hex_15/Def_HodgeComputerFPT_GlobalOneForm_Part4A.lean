-- Prove2me | Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
-- name    : HodgeComputerFPT_GlobalOneForm_Part4A
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:25.390779+00:00
-- url     : https://prove2.me/theorems/8115936a-fb82-5e3e-84c4-13f544772584
-- title:
--   ## Rank-1 Free `Ω¹_{D/K}` at Every DVR of `O0Ring` and `OInfRing` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_Part4A` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_02.hex_52.Def_HodgeComputerFPT_GlobalOneForm_BezoutianAPI
import Definitions.hex_be.hex_da.Def_HodgeComputerFPT_GlobalOneForm_Part3API
import Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section FourPlusTwoPartACore

lemma isFractionRing_atPrime {O L : Type*} [CommRing O] [IsDomain O]
    [Field L] [Algebra O L] [IsFractionRing O L]
    (v : Ideal O) [v.IsPrime]
    [Algebra (Localization.AtPrime v) L] [IsScalarTower O (Localization.AtPrime v) L] :
    IsFractionRing (Localization.AtPrime v) L := by
  let Ov := Localization.AtPrime v
  have : IsDomain Ov := IsLocalization.isDomain_of_le_nonZeroDivisors Ov v.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap Ov L) := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective v.primeCompl x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective v.primeCompl y
    have heq1 : algebraMap Ov L (IsLocalization.mk' Ov a₁ s₁) * algebraMap O L s₁.1 = algebraMap O L a₁ := by
      rw [IsScalarTower.algebraMap_apply O Ov L, ← map_mul, IsLocalization.mk'_spec Ov a₁ s₁]
      exact (IsScalarTower.algebraMap_apply O Ov L a₁).symm
    have heq2 : algebraMap Ov L (IsLocalization.mk' Ov a₂ s₂) * algebraMap O L s₂.1 = algebraMap O L a₂ := by
      rw [IsScalarTower.algebraMap_apply O Ov L, ← map_mul, IsLocalization.mk'_spec Ov a₂ s₂]
      exact (IsScalarTower.algebraMap_apply O Ov L a₂).symm
    have hcross : algebraMap O L (s₂.1 * a₁) = algebraMap O L (s₁.1 * a₂) := by
      rw [map_mul, map_mul, ← heq1, ← heq2, hxy]; ring
    have hOeq : s₂.1 * a₁ = s₁.1 * a₂ := IsFractionRing.injective O L hcross
    exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap O Ov) hOeq)
  refine
    { map_units := fun s =>
        isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero s.2 (hinj (by rw [map_zero]; exact h0)))
      surj := fun x => by
        obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors O) x
        refine ⟨⟨algebraMap O Ov a, ⟨algebraMap O Ov b.1,
          mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero b.2
            (IsLocalization.injective Ov v.primeCompl_le_nonZeroDivisors (by rw [map_zero]; exact h0))⟩⟩, ?_⟩
        rwa [← IsScalarTower.algebraMap_apply O Ov L, ← IsScalarTower.algebraMap_apply O Ov L]
      exists_of_eq := fun {a b} hab =>
        ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact hinj hab⟩ }

open FptNormContactSeed FptNormContactMap

/-- `K`-algebra equivalence `LGamma ≃ₐ[K] LGammaInf`. -/
noncomputable def lGammaAlgEquivInf : LGamma ≃ₐ[K] LGammaInf where
  __ := lGammaEquivInf
  commutes' _ := rfl

/-- `R₁`-algebra structure on `LGamma` via `r1ToLGamma : R1 →+* LGamma`. -/
noncomputable instance instAlgebraR1LGamma : Algebra R1 LGamma := r1ToLGamma.toAlgebra

instance instIsScalarTowerKR1LGamma : IsScalarTower K R1 LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => (r1ToLGamma_algebraMap_K c).symm

instance instIsScalarTowerO0R1LGamma : IsScalarTower O0Ring R1 LGamma :=
  IsScalarTower.of_algebraMap_eq fun a => (r1ToLGamma_algebraMap a).symm

instance instIsFractionRingR1LGamma : IsFractionRing R1 LGamma where
  map_units := by
    rintro ⟨x, hx⟩
    exact isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero hx (r1ToLGamma_injective (h0.trans (map_zero r1ToLGamma).symm))
  surj := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O0Ring) z
    have hbR1 : algebraMap O0Ring R1 b.1 ∈ nonZeroDivisors R1 := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hL : algebraMap O0Ring LGamma b.1 = 0 := by
        rw [← r1ToLGamma_algebraMap, h0, map_zero]
      exact nonZeroDivisors.ne_zero b.2 (o0_algebraMap_injective (hL.trans (map_zero _).symm))
    refine ⟨⟨algebraMap O0Ring R1 a, ⟨algebraMap O0Ring R1 b.1, hbR1⟩⟩, ?_⟩
    simpa only [← IsScalarTower.algebraMap_apply O0Ring R1 LGamma] using hab
  exists_of_eq := fun h => ⟨1, by simp [r1ToLGamma_injective h]⟩

/-- `Ω¹_{R₁/K} → Ω¹_{L_Γ/K}` is injective (`R₁` is a domain and `Ω¹_{R₁/K} ≃ R₁`). -/
theorem r1_kaehler_map_injective :
    Function.Injective (KaehlerDifferential.map K K R1 LGamma) := by
  have : IsLocalizedModule (nonZeroDivisors R1)
      ((KaehlerDifferential.map K K R1 LGamma).restrictScalars R1) :=
    isLocalizedModule_kaehler (K := K) (A := R1) (B := LGamma) (nonZeroDivisors R1)
  rw [injective_iff_map_eq_zero]
  intro ω hω
  obtain ⟨⟨s, hs⟩, hsω⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R1)
    ((KaehlerDifferential.map K K R1 LGamma).restrictScalars R1)).mp hω
  rw [Submonoid.smul_def] at hsω
  have hmul : s * omega1R1Equiv ω = 0 := by
    have h1 := congrArg omega1R1Equiv hsω
    simpa only [map_smul, map_zero, smul_eq_mul] using h1
  have h0 : omega1R1Equiv ω = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (nonZeroDivisors.ne_zero hs)
  exact omega1R1Equiv.injective (h0.trans (map_zero _).symm)

/-- `Ω¹_{L_Γ/K}` is nontrivial (since `D(tParamR1) ≠ 0` injects into `Ω¹_{L_Γ/K}`). -/
theorem LGamma_kaehler_nontrivial : Nontrivial (KaehlerDifferential K LGamma) := by
  refine ⟨KaehlerDifferential.D K LGamma tParamL, 0, ?_⟩
  have ht : KaehlerDifferential.D K LGamma tParamL =
      KaehlerDifferential.map K K R1 LGamma (KaehlerDifferential.D K R1 tParamR1) := by
    rw [KaehlerDifferential.map_D]
    congr 1
    exact (r1ToLGamma_zVarsR1 ⟨43, by omega⟩).symm
  rw [ht]
  intro h0
  have hR1 : KaehlerDifferential.D K R1 tParamR1 = 0 :=
    r1_kaehler_map_injective (h0.trans (map_zero _).symm)
  have h1 : omega1R1Equiv (KaehlerDifferential.D K R1 tParamR1) = 1 := by
    change derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 tParamR1) = 1
    rw [Derivation.liftKaehlerDifferential_comp_D, derR1_tParamR1]
  rw [hR1, map_zero] at h1
  exact zero_ne_one h1

/-- `Ω¹_{L_Γ^∞/K}` is nontrivial (transported via `lGammaAlgEquivInf`). -/
theorem LGammaInf_kaehler_nontrivial : Nontrivial (KaehlerDifferential K LGammaInf) := by
  let : Algebra LGammaInf LGamma := lGammaAlgEquivInf.symm.toRingHom.toAlgebra
  have : IsScalarTower K LGammaInf LGamma :=
    IsScalarTower.of_algebraMap_eq fun c => (lGammaAlgEquivInf.symm.commutes c).symm
  refine ⟨KaehlerDifferential.D K LGammaInf (lGammaEquivInf tParamL), 0, fun h0 => ?_⟩
  have h1 := congrArg (KaehlerDifferential.map K K LGammaInf LGamma) h0
  rw [KaehlerDifferential.map_D, map_zero] at h1
  have hL : KaehlerDifferential.D K LGamma tParamL = 0 := h1
  have ht : KaehlerDifferential.D K LGamma tParamL =
      KaehlerDifferential.map K K R1 LGamma (KaehlerDifferential.D K R1 tParamR1) := by
    rw [KaehlerDifferential.map_D]; congr 1; exact (r1ToLGamma_zVarsR1 ⟨43, by omega⟩).symm
  rw [ht] at hL
  have hR1 : KaehlerDifferential.D K R1 tParamR1 = 0 :=
    r1_kaehler_map_injective (hL.trans (map_zero _).symm)
  have h2 : omega1R1Equiv (KaehlerDifferential.D K R1 tParamR1) = 1 := by
    change derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 tParamR1) = 1
    rw [Derivation.liftKaehlerDifferential_comp_D, derR1_tParamR1]
  rw [hR1, map_zero] at h2
  exact zero_ne_one h2

/-! ### Rank-1 Free `Ω¹_{D/K}` at Every DVR of `O0Ring` and `OInfRing` -/

private theorem not_maximal_bot_of_integral_over_poly {K O L : Type*} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O] [Algebra (Polynomial K) O]
    [IsScalarTower K (Polynomial K) O]
    [Field L] [Algebra (Polynomial K) L] [Algebra O L] [IsScalarTower (Polynomial K) O L]
    (ht_inj : Function.Injective (algebraMap (Polynomial K) L))
    (hO_int : ∀ x : O, IsIntegral (Polynomial K) x) :
    ¬ (⊥ : Ideal O).IsMaximal := by
  intro hmax
  let _ : Field (O ⧸ (⊥ : Ideal O)) := Ideal.Quotient.field (⊥ : Ideal O)
  let xO : O := algebraMap (Polynomial K) O Polynomial.X
  have hxO_ne : xO ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (ht_inj (by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
      change algebraMap O L xO = algebraMap (Polynomial K) L 0
      rw [h0, map_zero, map_zero]))
  have hmk_ne : Ideal.Quotient.mk (⊥ : Ideal O) xO ≠ 0 := fun h0 =>
    hxO_ne (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (⊥ : Ideal O) xO)⁻¹
  have hxu : xO * u = 1 := by
    have h1 : Ideal.Quotient.mk (⊥ : Ideal O) (xO * u - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hu, mul_inv_cancel₀ hmk_ne, sub_self]
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  obtain ⟨P, hPmon, hPu⟩ := hO_int u
  have hPu' : Polynomial.aeval u P = 0 := by rwa [Polynomial.aeval_def]
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon hd0
    rw [hP1, map_one] at hPu'
    exact one_ne_zero hPu'
  let Q : Polynomial K := 1 + ∑ i ∈ Finset.range d, P.coeff i * Polynomial.X ^ (d - i)
  have hQ0 : algebraMap (Polynomial K) L Q = 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
    have hO0 : algebraMap (Polynomial K) O Q = 0 := by
      have h1 : xO ^ d * Polynomial.aeval u P = 0 := by rw [hPu', mul_zero]
      rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ, hPmon.coeff_natDegree,
        map_add, map_sum, map_one, one_mul, map_pow, Polynomial.aeval_X, mul_add] at h1
      have hxd : xO ^ d * u ^ d = 1 := by rw [← mul_pow, hxu, one_pow]
      have hsum : xO ^ d * ∑ i ∈ Finset.range d, Polynomial.aeval u (Polynomial.C (P.coeff i) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range d, algebraMap (Polynomial K) O (P.coeff i * Polynomial.X ^ (d - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
        have hxi : xO ^ d * u ^ i = xO ^ (d - i) := by
          calc xO ^ d * u ^ i = xO ^ (d - i) * (xO ^ i * u ^ i) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hid]
            _ = xO ^ (d - i) := by rw [← mul_pow, hxu, one_pow, mul_one]
        calc xO ^ d * (algebraMap (Polynomial K) O (P.coeff i) * u ^ i)
            = algebraMap (Polynomial K) O (P.coeff i) * (xO ^ d * u ^ i) := by ring
          _ = algebraMap (Polynomial K) O (P.coeff i) * xO ^ (d - i) := by rw [hxi]
      rw [hxd, hsum] at h1
      simpa only [Q, map_add, map_one, map_sum, add_comm] using h1
    rw [hO0, map_zero]
  have hQeq0 : Q = 0 := ht_inj (hQ0.trans (map_zero _).symm)
  have hev0 := congrArg (Polynomial.evalRingHom (0 : K)) hQeq0
  simp only [Q, map_add, map_one, map_sum, map_mul, map_pow, map_zero, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at hev0
  have hsum0 : ∑ i ∈ Finset.range d, Polynomial.eval 0 (P.coeff i) * (0 : K) ^ (d - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hpos : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow hpos, mul_zero]
  rw [hsum0, add_zero] at hev0
  exact one_ne_zero hev0

/-- Explicit rank-1 `D`-basis of `Ω¹_{D/K}` at every nonzero prime `v` of `O0Ring`. -/
noncomputable def o0_dvr_kaehlerBasis (v : Ideal O0Ring) [v.IsPrime] (hv : v ≠ ⊥) :
    Module.Basis (Fin 1) (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v)) := by
  let Ov := Localization.AtPrime v
  haveI : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O0Ring hv Ov
  haveI : Algebra.FiniteType K O0Ring := finiteType_of_finite_over_poly
  haveI : Algebra.EssFiniteType O0Ring Ov :=
    Algebra.EssFiniteType.of_isLocalization (S := Ov) v.primeCompl
  haveI : Algebra.EssFiniteType K Ov := Algebra.EssFiniteType.comp K O0Ring Ov
  haveI : FiniteDimensional K (IsLocalRing.ResidueField Ov) :=
    finiteDimensional_residueField_atPrime_of_finite_over_poly v hv
  let : Algebra Ov LGamma := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap O0Ring LGamma)
    (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
  have : IsScalarTower O0Ring Ov LGamma := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsScalarTower K Ov LGamma := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K O0Ring LGamma, IsScalarTower.algebraMap_apply K O0Ring Ov,
      ← IsScalarTower.algebraMap_apply O0Ring Ov LGamma]
  haveI : IsFractionRing Ov LGamma := isFractionRing_atPrime v
  exact kaehlerBasisDvr (L := LGamma) LGamma_kaehler_nontrivial
    (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible Ov))

/-- Explicit `Module.Free` proof for `Ω¹_{D/K}` at every nonzero prime `v` of `O0Ring`. -/
theorem o0_dvr_kaehlerFree (v : Ideal O0Ring) [v.IsPrime] (hv : v ≠ ⊥) :
    Module.Free (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v)) :=
  Module.Free.of_basis (o0_dvr_kaehlerBasis v hv)

/-- Explicit rank-1 `D`-basis of `Ω¹_{D/K}` at every nonzero prime `v` of `OInfRing`. -/
noncomputable def oInf_dvr_kaehlerBasis (v : Ideal OInfRing) [v.IsPrime] (hv : v ≠ ⊥) :
    Module.Basis (Fin 1) (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v)) := by
  let Ov := Localization.AtPrime v
  haveI : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain OInfRing hv Ov
  haveI : Algebra.FiniteType K OInfRing := finiteType_of_finite_over_poly
  haveI : Algebra.EssFiniteType OInfRing Ov :=
    Algebra.EssFiniteType.of_isLocalization (S := Ov) v.primeCompl
  haveI : Algebra.EssFiniteType K Ov := Algebra.EssFiniteType.comp K OInfRing Ov
  haveI : FiniteDimensional K (IsLocalRing.ResidueField Ov) :=
    finiteDimensional_residueField_atPrime_of_finite_over_poly v hv
  let : Algebra Ov LGammaInf := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap OInfRing LGammaInf)
    (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
  have : IsScalarTower OInfRing Ov LGammaInf := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsScalarTower K Ov LGammaInf := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K OInfRing LGammaInf, IsScalarTower.algebraMap_apply K OInfRing Ov,
      ← IsScalarTower.algebraMap_apply OInfRing Ov LGammaInf]
  haveI : IsFractionRing Ov LGammaInf := isFractionRing_atPrime v
  exact kaehlerBasisDvr (L := LGammaInf) LGammaInf_kaehler_nontrivial
    (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible Ov))

/-- Explicit `Module.Free` proof for `Ω¹_{D/K}` at every nonzero prime `v` of `OInfRing`. -/
theorem oInf_dvr_kaehlerFree (v : Ideal OInfRing) [v.IsPrime] (hv : v ≠ ⊥) :
    Module.Free (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v)) :=
  Module.Free.of_basis (oInf_dvr_kaehlerBasis v hv)

/-- `Ω¹_{O₀/K} ↪ Ω¹_{L_Γ/K}` is injective. -/
theorem o0_kaehler_map_injective :
    Function.Injective (KaehlerDifferential.map K K O0Ring LGamma) := by
  refine kaehler_map_injective_of_local_free (K := K) (O := O0Ring) (L := LGamma) fun v hv_max => ?_
  have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := O0Ring) (L := LGamma)
    tParamL_transcendental (fun x => IsIntegral.of_finite (Polynomial K) x) (h0 ▸ hv_max)
  exact o0_dvr_kaehlerFree v hv_ne

/-- `Ω¹_{O_∞/K} ↪ Ω¹_{L_Γ^∞/K}` is injective. -/
theorem oInf_kaehler_map_injective :
    Function.Injective (KaehlerDifferential.map K K OInfRing LGammaInf) := by
  refine kaehler_map_injective_of_local_free (K := K) (O := OInfRing) (L := LGammaInf) fun v hv_max => ?_
  have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := OInfRing) (L := LGammaInf)
    tParamL_inv_transcendental (fun x => IsIntegral.of_finite (Polynomial K) x) (h0 ▸ hv_max)
  exact oInf_dvr_kaehlerFree v hv_ne

/-- **Char-0 Injectivity on `curveC`:** any global 1-form `(ω₀, ω_∞)` exact in `Ω¹_{L_Γ/K}` vanishes! -/
theorem global_oneForm_curveC_eq_zero_of_exact
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (f : LGamma)
    (h0 : KaehlerDifferential.map K K O0Ring LGamma ω₀ = KaehlerDifferential.D K LGamma f)
    (hInf : KaehlerDifferential.map K K OInfRing LGammaInf ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf f)) :
    ω₀ = 0 ∧ ωInf = 0 := by
  obtain ⟨a₀, ha₀⟩ := mem_domain_of_dvr_regular_exact LGamma_kaehler_nontrivial f ω₀ h0
  obtain ⟨aInf, haInf⟩ :=
    mem_domain_of_dvr_regular_exact LGammaInf_kaehler_nontrivial (lGammaEquivInf f) ωInf hInf
  have halg : IsAlgebraic K f := by
    rw [← ha₀]
    exact globalFunc_isAlgebraic_over_K a₀ aInf (by rw [ha₀, haInf])
  have hDf0 : KaehlerDifferential.D K LGamma f = 0 := kaehler_D_eq_zero_of_isAlgebraic halg
  have hDfinf0 : KaehlerDifferential.D K LGammaInf (lGammaEquivInf f) = 0 := by
    have halgInf : IsAlgebraic K (lGammaEquivInf f) := by
      obtain ⟨P, hPne, hPf⟩ := halg
      refine ⟨P, hPne, ?_⟩
      change Polynomial.aeval (lGammaAlgEquivInf f) P = 0
      rw [Polynomial.aeval_algHom_apply, hPf, map_zero]
    exact kaehler_D_eq_zero_of_isAlgebraic halgInf
  refine ⟨o0_kaehler_map_injective (by rw [h0, hDf0, map_zero]),
    oInf_kaehler_map_injective (by rw [hInf, hDfinf0, map_zero])⟩

/-! ### Explicit Definition & Purely Algebraic Nonvanishing of `η_{R₁}` and `η_L` -/

theorem isUnit_algebraMap_B0_deltaArt : IsUnit (algebraMap ZPoly B0 deltaArt) := by
  have hseed : IsUnit (algebraMap ZPoly B0 deltaSeed) :=
    IsLocalization.Away.algebraMap_isUnit deltaSeed
  rw [deltaSeed, map_mul] at hseed
  exact isUnit_of_mul_isUnit_right hseed

/-- Homogeneous degree-37 Artinian representation matrix `A_Art` over `B₀` (`X_i^37 = ∑_j A_{ij} f_j`). -/
noncomputable def artMatB0 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) B0) := fun i j =>
  (Classical.choose (deg37_Art_of_unit (algebraMap ZPoly B0) isUnit_algebraMap_B0_deltaArt
    (Finsupp.single i 37) (by fin_cases i <;> simp))) j

theorem artMatB0_hom (i j : Fin 4) : (artMatB0 i j).IsHomogeneous (37 - degs_Art j) :=
  (Classical.choose_spec (deg37_Art_of_unit (algebraMap ZPoly B0) isUnit_algebraMap_B0_deltaArt
    (Finsupp.single i 37) (by fin_cases i <;> simp))).1 j

theorem artMatB0_eq (i : Fin 4) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) B0) ^ 37 =
      ∑ j : Fin 4, artMatB0 i j * MvPolynomial.map (algebraMap ZPoly B0) (gensArtZPoly j) := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact (Classical.choose_spec (deg37_Art_of_unit (algebraMap ZPoly B0) isUnit_algebraMap_B0_deltaArt
    (Finsupp.single i 37) (by fin_cases i <;> simp))).2

/-- Pushforward of `artMatB0` to `R₁`, `L_Γ`, and the explicit `ℂ`-seed! -/
noncomputable def artMatR1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R1) :=
  artMatB0.map (MvPolynomial.map b0ToR1)

noncomputable def artMatL : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma) :=
  artMatR1.map (MvPolynomial.map r1ToLGamma)

noncomputable def artMatC : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  artMatB0.map (MvPolynomial.map evalSeedB0)

theorem artMatR1_eq (i : Fin 4) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) R1) ^ 37 =
      ∑ j : Fin 4, artMatR1 i j * MvPolynomial.map zPolyToR1 (gensArtZPoly j) := by
  have h1 := congrArg (MvPolynomial.map b0ToR1) (artMatB0_eq i)
  simp only [map_pow, MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_map] at h1
  have hcomp : b0ToR1.comp (algebraMap ZPoly B0) = zPolyToR1 := RingHom.ext b0ToR1_algebraMap
  simpa only [artMatR1, Matrix.map_apply, hcomp] using h1

theorem artMatC_hom (i j : Fin 4) : (artMatC i j).IsHomogeneous (37 - degs_Art j) :=
  (artMatB0_hom i j).map evalSeedB0

theorem artMatC_eq (i : Fin 4) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) ^ 37 =
      ∑ j : Fin 4, artMatC i j * MvPolynomial.map evalSeedZ (gensArtZPoly j) := by
  have h1 := congrArg (MvPolynomial.map evalSeedB0) (artMatB0_eq i)
  simp only [map_pow, MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_map] at h1
  have hcomp : evalSeedB0.comp (algebraMap ZPoly B0) = evalSeedZ := RingHom.ext evalSeedB0_algebraMap
  simpa only [artMatC, Matrix.map_apply, hcomp] using h1

/-- Explicit test numerator `-Q₁ · (x₀³ x₂) · (∂_t h)` over `R₁`. -/
noncomputable def testNumR1 : MvPolynomial (Fin 4) R1 :=
  (-Q1_R1) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) *
    polyCurveH (fun j => derR1 (zVarsR1 j))

theorem testNumR1_eq_smul_map_testPolyZ :
    testNumR1 = isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • MvPolynomial.map zPolyToR1 testPolyZ := by
  have hQ1 : MvPolynomial.map zPolyToR1 (polyQ1 zVars) = Q1_R1 := by
    rw [map_polyQ1]
    congr 1; funext j; exact MvPolynomial.eval₂_X _ _ j
  have hdh : polyCurveH (fun j => derR1 (zVarsR1 j)) =
      isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • MvPolynomial.map zPolyToR1 (polyCurveH vPoly) := by
    rw [map_polyCurveH]
    have hA : polyA (fun j => derR1 (zVarsR1 j)) =
        isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • polyA (fun j => zPolyToR1 (vPoly j)) := by
      simp only [polyA, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derR1_zVarsR1, mul_comm]
    have hB : polyB (fun j => derR1 (zVarsR1 j)) =
        isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • polyB (fun j => zPolyToR1 (vPoly j)) := by
      simp only [polyB, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derR1_zVarsR1, mul_comm]
    simp only [polyCurveH, hA, hB, smul_add]
  simp only [testNumR1, testPolyZ, map_mul, map_neg, map_pow, MvPolynomial.map_X, hQ1, hdh,
    mul_smul_comm]

/-- Canonical scalar residue coefficient `η_coeff ∈ R₁`, 1-form `η_{R₁} ∈ Ω¹_{R₁/K}`, and
generic-fiber 1-form `η_L ∈ Ω¹_{L_Γ/K}`! -/
noncomputable def etaCoeffR1 : R1 := algRes 37 artMatR1 testNumR1

noncomputable def etaR1 : KaehlerDifferential K R1 :=
  etaCoeffR1 • KaehlerDifferential.D K R1 tParamR1

noncomputable def etaL : KaehlerDifferential K LGamma :=
  KaehlerDifferential.map K K R1 LGamma etaR1

/-- **Purely Algebraic Nonvanishing of `η_coeff ∈ R₁`:** proved via `schejaStorch_homog_socle_ne_zero`
specialized at the explicit `ℂ`-seed (`evalSeedZ_testPolyZ_not_mem_artinian`)! -/
theorem etaCoeffR1_ne_zero : etaCoeffR1 ≠ 0 := by
  have hB0_ne : algRes 37 artMatB0 (MvPolynomial.map (algebraMap ZPoly B0) testPolyZ) ≠ 0 := by
    intro h0
    have hC0 := congrArg evalSeedB0 h0
    rw [algRes_map, map_zero, MvPolynomial.map_map] at hC0
    have hcomp : evalSeedB0.comp (algebraMap ZPoly B0) = evalSeedZ := RingHom.ext evalSeedB0_algebraMap
    rw [hcomp] at hC0
    have htest_hom : (MvPolynomial.map evalSeedZ testPolyZ).IsHomogeneous ((∑ j : Fin 4, degs_Art j) - 4) := by
      have hdeg : (∑ j : Fin 4, degs_Art j) - 4 = 9 := by decide
      rw [hdeg]
      have hQ1 : (polyQ1 zVars).IsHomogeneous 2 := polyQ1_isHomogeneous zVars
      have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ZPoly) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 := by
        simpa using ((MvPolynomial.isHomogeneous_X ZPoly 0).pow 3).mul (MvPolynomial.isHomogeneous_X ZPoly 2)
      have hH3 : (polyCurveH vPoly).IsHomogeneous 3 := polyCurveH_isHomogeneous vPoly
      have htot : testPolyZ.IsHomogeneous 9 := by
        simpa [testPolyZ] using ((hQ1.neg).mul hP4).mul hH3
      exact htot.map evalSeedZ
    have hneC : algRes 37 artMatC (MvPolynomial.map evalSeedZ testPolyZ) ≠ 0 :=
      schejaStorch_homog_socle_ne_zero (hN := by decide) (d := degs_Art)
        (hd := by intro j; fin_cases j <;> decide)
        (hsum_ge := by decide) artMatC artMatC_eq artMatC_hom htest_hom
        evalSeedZ_testPolyZ_not_mem_artinian
    exact hneC hC0
  have hR1_ne : algRes 37 artMatR1 (MvPolynomial.map zPolyToR1 testPolyZ) ≠ 0 := by
    have hmap : algRes 37 artMatR1 (MvPolynomial.map zPolyToR1 testPolyZ) =
        b0ToR1 (algRes 37 artMatB0 (MvPolynomial.map (algebraMap ZPoly B0) testPolyZ)) := by
      rw [algRes_map, MvPolynomial.map_map]
      have hcomp : b0ToR1.comp (algebraMap ZPoly B0) = zPolyToR1 := RingHom.ext b0ToR1_algebraMap
      rw [hcomp]; rfl
    rw [hmap]
    intro h0
    exact hB0_ne (b0ToR1_injective (h0.trans (map_zero b0ToR1).symm))
  rw [etaCoeffR1, testNumR1_eq_smul_map_testPolyZ, algRes_smul]
  exact mul_ne_zero isUnit_zPolyToR1_deltaJac.unit⁻¹.ne_zero hR1_ne

theorem etaR1_ne_zero : etaR1 ≠ 0 := by
  intro h0
  have h1 := congrArg omega1R1Equiv h0
  rw [etaR1, map_smul, map_zero, smul_eq_mul] at h1
  change etaCoeffR1 * derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 tParamR1) = 0 at h1
  rw [Derivation.liftKaehlerDifferential_comp_D, derR1_tParamR1, mul_one] at h1
  exact etaCoeffR1_ne_zero h1

theorem etaL_ne_zero : etaL ≠ 0 := fun h0 =>
  etaR1_ne_zero (r1_kaehler_map_injective (h0.trans (map_zero _).symm))

/-! ### `GL₄`-Transformed Artinian, Smoothness & Jacobian Certificates -/

end FourPlusTwoPartACore

end FptGlobalOneForm


