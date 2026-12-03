-- Prove2me | Definitions.hex_1e.hex_4d.Def_HodgeComputerFPT_GlobalOneFormAPI
-- name    : HodgeComputerFPT_GlobalOneFormAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:06:42.570248+00:00
-- url     : https://prove2.me/theorems/1e4d0236-c329-522f-a2c9-6bcb27c3f3f1
-- title:
--   HodgeComputer definitions: GlobalOneFormAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneFormAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Definitions.hex_dd.hex_9f.Def_HodgeComputerFPT_GlobalOneForm_CurveCAPI
import Theorems.hex_bc.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_exists_etaO0_OInf

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactSeed FptNormContactMap

namespace FptGlobalOneForm

private lemma kaehlerMap_comp_apply {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
    (ω : KaehlerDifferential K A) :
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B ω) =
      KaehlerDifferential.map K K A C ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy])
    (fun a x _ hx => by
      rw [map_smul, ← algebraMap_smul B a, map_smul, map_smul, hx,
        ← algebraMap_smul C, ← algebraMap_smul C, ← IsScalarTower.algebraMap_apply A B C]
      simp only [algebraMap_smul]) hmem
  rintro _ ⟨a, rfl⟩
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply A B C]

theorem exists_etaO0 :
    ∃ η₀ : KaehlerDifferential K O0Ring, KaehlerDifferential.map K K O0Ring LGamma η₀ = etaL :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf.1

theorem exists_etaOInf :
    ∃ ηInf : KaehlerDifferential K OInfRing,
      KaehlerDifferential.map K K OInfRing LGammaInf ηInf =
        HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf.2

noncomputable def etaO0 : KaehlerDifferential K O0Ring := Classical.choose exists_etaO0

/-- The global regular 1-form `η_R` on `Spec O_∞ ⊂ curveC`. -/
noncomputable def etaOInf : KaehlerDifferential K OInfRing := Classical.choose exists_etaOInf

theorem etaO0_map_LGamma : KaehlerDifferential.map K K O0Ring LGamma etaO0 = etaL :=
  Classical.choose_spec exists_etaO0

theorem etaOInf_map_LGammaInf :
    KaehlerDifferential.map K K OInfRing LGammaInf etaOInf =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL :=
  Classical.choose_spec exists_etaOInf

theorem etaO0_glue :
    KaehlerDifferential.map K K O0Ring LGamma etaO0 =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom
        (KaehlerDifferential.map K K OInfRing LGammaInf etaOInf) := by
  rw [etaO0_map_LGamma, etaOInf_map_LGammaInf, ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp]
  have hid : lGammaAlgEquivInf.symm.toAlgHom.comp lGammaAlgEquivInf.toAlgHom = AlgHom.id K LGamma :=
    AlgHom.ext fun x => lGammaAlgEquivInf.symm_apply_apply x
  rw [hid, HodgeComputer.CechDeRham.kaehlerMap_id, LinearMap.id_apply]

theorem etaO0_map_R1_eq_etaR1 :
    KaehlerDifferential.map K K O0Ring R1 etaO0 = etaR1 := by
  apply r1_kaehler_map_injective
  have hcomp : KaehlerDifferential.map K K R1 LGamma (KaehlerDifferential.map K K O0Ring R1 etaO0) =
      KaehlerDifferential.map K K O0Ring LGamma etaO0 :=
    kaehlerMap_comp_apply (K := K) (A := O0Ring) (B := R1) (C := LGamma) etaO0
  rw [hcomp, etaO0_map_LGamma]; rfl

theorem etaO0_ne_zero : etaO0 ≠ 0 := fun h0 =>
  etaL_ne_zero (by rw [← etaO0_map_LGamma, h0, map_zero])

/-- The global de Rham 1-class `[η_R] ∈ H¹_{dR}(curveC / K)`. -/
noncomputable def etaCurveC_class (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC)) :
    HodgeComputer.CechDeRham.H_dR sC hC 1 :=
  curveC_global_oneForm_class hC etaO0 etaOInf etaO0_glue

/-- **Main Nonvanishing Theorem (`etaCurveC_class_ne_zero`):** `[η_R] ≠ 0 ∈ H¹_{dR}(curveC / K)`! -/
theorem etaCurveC_class_ne_zero (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC)) :
    etaCurveC_class hC ≠ 0 :=
  curveC_global_oneForm_class_ne_zero hC etaO0 etaOInf etaO0_glue etaO0_ne_zero

/-- **Restriction Nonvanishing on `U₁`:** `i_{U₁}^*( [η_R] ) ≠ 0 ∈ H¹_{dR}(curveU1 / K)`! -/
theorem curveU1_pullback_etaCurveC_ne_zero
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
      (etaCurveC_class hC) ≠ 0 :=
  curveU1_pullback_global_oneForm_ne_zero hC hU1 etaO0 etaOInf etaO0_glue etaO0_ne_zero

/-- **Explicit Identification on `U₁`:** `i_{U₁}^*( [η_R] )` coincides with the explicit cochain
determined by `etaR1 = algRes 37 artMatR1 (-Q₁ · x₀³ x₂ · ∂_t h) • D(tParamR1) ∈ Ω¹_{R₁/K}`! -/
theorem curveU1_pullback_etaCurveC_eq_etaR1
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    let hI : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) = ⊤ := by
      apply Opens.ext; ext z
      change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ (![(0 : Fin 1)] : Fin 1 → Fin 1) ↔
        z ∈ (⊤ : curveU1.toScheme.Opens)
      simp [HodgeComputer.CechDeRham.mem_opensInter, covCurveU1]
    let eU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K] R1 :=
      (hI ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K]
        HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    let cU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 1 := fun p q _ =>
      match p, q with
      | 1, 0 => fun (α : Fin 1 → Fin 1) =>
          have hα : α = ![(0 : Fin 1)] := by funext m; fin_cases m; exact Subsingleton.elim _ _
          hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1 (deRham1OfKaehler etaR1)
      | _, _ => 0
    ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
      HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
        (etaCurveC_class hC) =
      HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
        ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) := by
  suffices h : ∀ (ω : KaehlerDifferential K R1), KaehlerDifferential.map K K O0Ring R1 etaO0 = ω →
      let hI : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) = ⊤ := by
        apply Opens.ext; ext z
        change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ (![(0 : Fin 1)] : Fin 1 → Fin 1) ↔
          z ∈ (⊤ : curveU1.toScheme.Opens)
        simp [HodgeComputer.CechDeRham.mem_opensInter, covCurveU1]
      let eU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K] R1 :=
        (hI ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K]
          HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top
      haveI : curveU1.toScheme.IsSeparated :=
        ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
      let cU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 1 := fun p q _ =>
        match p, q with
        | 1, 0 => fun (α : Fin 1 → Fin 1) =>
            have hα : α = ![(0 : Fin 1)] := by funext m; fin_cases m; exact Subsingleton.elim _ _
            hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1 (deRham1OfKaehler ω)
        | _, _ => 0
      ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
        HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
          (etaCurveC_class hC) =
        HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
          ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) from
    h etaR1 etaO0_map_R1_eq_etaR1
  rintro _ rfl
  exact curveU1_pullback_global_oneForm_eq hC hU1 etaO0 etaOInf etaO0_glue

end FptGlobalOneForm


