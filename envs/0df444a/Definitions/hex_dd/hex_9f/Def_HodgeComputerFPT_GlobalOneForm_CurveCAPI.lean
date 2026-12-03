-- Prove2me | Definitions.hex_dd.hex_9f.Def_HodgeComputerFPT_GlobalOneForm_CurveCAPI
-- name    : HodgeComputerFPT_GlobalOneForm_CurveCAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:04:02.867694+00:00
-- url     : https://prove2.me/theorems/dd9f0baa-4f2a-57e6-9997-b2c33606cf51
-- title:
--   HodgeComputer definitions: GlobalOneForm CurveCAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_CurveCAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass
import Theorems.hex_1d.hex_c1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveC_class_ne_zero
import Theorems.hex_6f.hex_89.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveU1_pullback_eq

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem curveC_global_oneForm_class_ne_zero (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (hω₀ : ω₀ ≠ 0) :
    curveC_global_oneForm_class hC ω₀ ωInf hglue ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_class_ne_zero hC ω₀ ωInf hglue hω₀

theorem curveU1_pullback_global_oneForm_ne_zero
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (hω₀ : ω₀ ≠ 0) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
      (curveC_global_oneForm_class hC ω₀ ωInf hglue) ≠ 0 := fun h =>
  curveC_global_oneForm_class_ne_zero hC ω₀ ωInf hglue hω₀
    (H_dR_pullback_curveU1_injective hC hU1 (h.trans (map_zero _).symm))

theorem curveU1_pullback_global_oneForm_eq
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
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
          hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1
            (deRham1OfKaehler (KaehlerDifferential.map K K O0Ring R1 ω₀))
      | _, _ => 0
    ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
      HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
        (curveC_global_oneForm_class hC ω₀ ωInf hglue) =
      HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
        ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveU1_pullback_eq hC hU1 ω₀ ωInf hglue

end FptGlobalOneForm


