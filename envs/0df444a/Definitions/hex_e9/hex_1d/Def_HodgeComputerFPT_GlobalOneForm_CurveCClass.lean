-- Prove2me | Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass
-- name    : HodgeComputerFPT_GlobalOneForm_CurveCClass
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:00:48.286167+00:00
-- url     : https://prove2.me/theorems/e91d5435-1c18-5b0c-8a34-843f233a6cd8
-- title:
--   HodgeComputer definitions: GlobalOneForm CurveCClass
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_CurveCClass` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham
import Theorems.hex_0b.hex_18.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveC_pullback_inj
import Theorems.hex_4b.hex_55.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveC_cochain_closed

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveCClassDef

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem H_dR_pullback_curveU1_injective
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme)) :
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    Function.Injective (HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι)
      (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_pullback_inj hC hU1

theorem curveC_global_oneForm_cochain_closed
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom
        (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1
      (curveC_global_oneForm_cochain ω₀ ωInf) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_cochain_closed.curveC_global_oneForm_cochain_closed ω₀ ωInf hglue

noncomputable def curveC_global_oneForm_class (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    HodgeComputer.CechDeRham.H_dR sC hC 1 :=
  HodgeComputer.CechDeRham.H_dR_equiv sC hC covCurveC 1
    ((HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC).mkH 1
      (curveC_global_oneForm_cochain ω₀ ωInf) (curveC_global_oneForm_cochain_closed ω₀ ωInf hglue))

end CurveCClassDef

end FptGlobalOneForm


