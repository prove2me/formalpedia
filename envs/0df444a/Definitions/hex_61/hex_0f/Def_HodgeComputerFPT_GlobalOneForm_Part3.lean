-- Prove2me | Definitions.hex_61.hex_0f.Def_HodgeComputerFPT_GlobalOneForm_Part3
-- name    : HodgeComputerFPT_GlobalOneForm_Part3
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:54:52.902322+00:00
-- url     : https://prove2.me/theorems/610ff38d-f9e3-50c3-a85a-f87fab13fb1c
-- title:
--   HodgeComputer definitions: GlobalOneForm Part3
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_Part3` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

/-- Bundled smooth Dedekind curve Kähler differential regularity and char-0 injectivity theorems (Part 3). -/
structure SmoothDedekindBundle : Prop where
  isLocalizedModule_kaehler : ∀ {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (M : Submonoid A) [IsLocalization M B],
    IsLocalizedModule M ((KaehlerDifferential.map K K A B).restrictScalars A)
  kaehler_dvr_basis_of_uniformizer :
    ∀ {K D L : Type u} [Field K] [CharZero K]
      [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
      [Algebra K D] [Algebra.EssFiniteType K D]
      [FiniteDimensional K (IsLocalRing.ResidueField D)]
      [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L],
      Nontrivial (KaehlerDifferential K L) →
      ∀ {ϖ : D}, Irreducible ϖ →
      LinearIndependent D (fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) ∧
        Submodule.span D (Set.range fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) = ⊤
  finiteType_of_finite_over_poly : ∀ {K O : Type u} [Field K] [CommRing O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O],
    Algebra.FiniteType K O
  finiteDimensional_residueField_atPrime_of_finite_over_poly :
    ∀ {K O : Type u} [Field K] [CommRing O] [IsDomain O]
      [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
      [Module.Finite (Polynomial K) O]
      (v : Ideal O) [v.IsPrime], v ≠ ⊥ →
      FiniteDimensional K (IsLocalRing.ResidueField (Localization.AtPrime v))
  kaehler_map_injective_of_local_free : ∀ {K O L : Type u} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L],
    (∀ (v : Ideal O) [v.IsMaximal],
      Module.Free (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v))) →
    Function.Injective (KaehlerDifferential.map K K O L)
  exists_mem_kaehler_of_local_regular : ∀ {K O L : Type u} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (ηL : KaehlerDifferential K L),
    (∀ (v : Ideal O) [v.IsMaximal],
      ∃ (s : O), s ∉ v ∧ ∃ (ω : KaehlerDifferential K O),
        KaehlerDifferential.map K K O L ω = (algebraMap O L s) • ηL) →
    ∃ (η : KaehlerDifferential K O), KaehlerDifferential.map K K O L η = ηL
  mem_domain_of_dvr_regular_exact : ∀ {K O L : Type u} [Field K] [CharZero K]
    [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L],
    Nontrivial (KaehlerDifferential K L) →
    ∀ (f : L) (ω : KaehlerDifferential K O),
    KaehlerDifferential.map K K O L ω = KaehlerDifferential.D K L f →
    ∃ a : O, algebraMap O L a = f
  kaehler_D_eq_zero_of_isAlgebraic : ∀ {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    {f : L}, IsAlgebraic K f → KaehlerDifferential.D K L f = 0
  global_oneForm_eq_zero_of_exact_in_L :
    ∀ {K O₀ OInf L : Type u} [Field K] [CharZero K]
      [CommRing O₀] [IsDedekindDomain O₀]
      [Algebra K O₀] [Algebra (Polynomial K) O₀] [IsScalarTower K (Polynomial K) O₀]
      [Module.Finite (Polynomial K) O₀]
      [CommRing OInf] [IsDedekindDomain OInf]
      [Algebra K OInf] [Algebra (Polynomial K) OInf] [IsScalarTower K (Polynomial K) OInf]
      [Module.Finite (Polynomial K) OInf]
      [Field L] [Algebra K L] [Algebra O₀ L] [IsScalarTower K O₀ L] [IsFractionRing O₀ L]
      [Algebra OInf L] [IsScalarTower K OInf L] [IsFractionRing OInf L],
      Nontrivial (KaehlerDifferential K L) →
      (∀ (x : O₀) (y : OInf), algebraMap O₀ L x = algebraMap OInf L y →
        IsAlgebraic K (algebraMap O₀ L x)) →
      ∀ (ω₀ : KaehlerDifferential K O₀) (ωInf : KaehlerDifferential K OInf) (f : L),
      KaehlerDifferential.map K K O₀ L ω₀ = KaehlerDifferential.D K L f →
      KaehlerDifferential.map K K OInf L ωInf = KaehlerDifferential.D K L f →
      KaehlerDifferential.D K L f = 0

end FptGlobalOneForm


