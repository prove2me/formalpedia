-- Prove2me | Definitions.hex_be.hex_da.Def_HodgeComputerFPT_GlobalOneForm_Part3API
-- name    : HodgeComputerFPT_GlobalOneForm_Part3API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:58:56.268465+00:00
-- url     : https://prove2.me/theorems/beda57c5-0790-552c-a46a-b678ea7456cd
-- title:
--   HodgeComputer definitions: GlobalOneForm Part3API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_Part3API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_61.hex_0f.Def_HodgeComputerFPT_GlobalOneForm_Part3
import Theorems.hex_9c.hex_a4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_smooth_dedekind

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

theorem isLocalizedModule_kaehler {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (M : Submonoid A) [IsLocalization M B] :
    IsLocalizedModule M ((KaehlerDifferential.map K K A B).restrictScalars A) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.isLocalizedModule_kaehler M

theorem kaehler_dvr_basis_of_uniformizer
    {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    LinearIndependent D (fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) ∧
      Submodule.span D (Set.range fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) = ⊤ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.kaehler_dvr_basis_of_uniformizer hL_nontriv hϖ

def kaehlerBasisDvr {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    Module.Basis (Fin 1) D (KaehlerDifferential K D) :=
  Module.Basis.mk (kaehler_dvr_basis_of_uniformizer hL_nontriv hϖ).1
    (le_of_eq (kaehler_dvr_basis_of_uniformizer hL_nontriv hϖ).2.symm)

lemma kaehlerBasisDvr_zero {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    kaehlerBasisDvr hL_nontriv hϖ 0 = KaehlerDifferential.D K D ϖ :=
  Module.Basis.mk_apply _ _ 0

theorem kaehler_free_dvr {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L)) :
    Module.Free D (KaehlerDifferential K D) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  exact Module.Free.of_basis (kaehlerBasisDvr hL_nontriv hϖ)

theorem finiteType_of_finite_over_poly {K O : Type u} [Field K] [CommRing O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O] :
    Algebra.FiniteType K O :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.finiteType_of_finite_over_poly

theorem finiteDimensional_residueField_atPrime_of_finite_over_poly
    {K O : Type u} [Field K] [CommRing O] [IsDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O]
    (v : Ideal O) [hv : v.IsPrime] (hv_ne : v ≠ ⊥) :
    FiniteDimensional K (IsLocalRing.ResidueField (Localization.AtPrime v)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.finiteDimensional_residueField_atPrime_of_finite_over_poly v hv_ne

theorem kaehler_map_injective_of_local_free {K O L : Type u} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (hfree : ∀ (v : Ideal O) [v.IsMaximal],
      Module.Free (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v))) :
    Function.Injective (KaehlerDifferential.map K K O L) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.kaehler_map_injective_of_local_free hfree

theorem exists_mem_kaehler_of_local_regular {K O L : Type u} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (ηL : KaehlerDifferential K L)
    (hloc : ∀ (v : Ideal O) [v.IsMaximal],
      ∃ (s : O), s ∉ v ∧ ∃ (ω : KaehlerDifferential K O),
        KaehlerDifferential.map K K O L ω = (algebraMap O L s) • ηL) :
    ∃ (η : KaehlerDifferential K O), KaehlerDifferential.map K K O L η = ηL :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.exists_mem_kaehler_of_local_regular ηL hloc

theorem mem_domain_of_dvr_regular_exact {K O L : Type u} [Field K] [CharZero K]
    [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    (f : L) (ω : KaehlerDifferential K O)
    (hω : KaehlerDifferential.map K K O L ω = KaehlerDifferential.D K L f) :
    ∃ a : O, algebraMap O L a = f :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.mem_domain_of_dvr_regular_exact hL_nontriv f ω hω

theorem kaehler_D_eq_zero_of_isAlgebraic {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    {f : L} (halg : IsAlgebraic K f) : KaehlerDifferential.D K L f = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.kaehler_D_eq_zero_of_isAlgebraic halg

theorem global_oneForm_eq_zero_of_exact_in_L
    {K O₀ OInf L : Type u} [Field K] [CharZero K]
    [CommRing O₀] [IsDedekindDomain O₀]
    [Algebra K O₀] [Algebra (Polynomial K) O₀] [IsScalarTower K (Polynomial K) O₀]
    [Module.Finite (Polynomial K) O₀]
    [CommRing OInf] [IsDedekindDomain OInf]
    [Algebra K OInf] [Algebra (Polynomial K) OInf] [IsScalarTower K (Polynomial K) OInf]
    [Module.Finite (Polynomial K) OInf]
    [Field L] [Algebra K L] [Algebra O₀ L] [IsScalarTower K O₀ L] [IsFractionRing O₀ L]
    [Algebra OInf L] [IsScalarTower K OInf L] [IsFractionRing OInf L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    (hglob_alg : ∀ (x : O₀) (y : OInf), algebraMap O₀ L x = algebraMap OInf L y →
      IsAlgebraic K (algebraMap O₀ L x))
    (ω₀ : KaehlerDifferential K O₀) (ωInf : KaehlerDifferential K OInf)
    (f : L)
    (h0 : KaehlerDifferential.map K K O₀ L ω₀ = KaehlerDifferential.D K L f)
    (hInf : KaehlerDifferential.map K K OInf L ωInf = KaehlerDifferential.D K L f) :
    KaehlerDifferential.D K L f = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind.global_oneForm_eq_zero_of_exact_in_L hL_nontriv hglob_alg ω₀ ωInf f h0 hInf

end FptGlobalOneForm


