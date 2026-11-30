-- Prove2me | solution 1 for GlobalTheory.PsCo.Cw2a.coefM_dMu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:34:06.48356+00:00
-- url     : https://prove2.me/submissions/3f4af0ce-f79f-423d-89e8-9dbce7b4e54e

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftRenameSomeComplexEqC
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
import Theorems.hex_31.hex_9a.Thm_GlobalTheory_PsCo_Cw2a_coefM_apply_eq_coeff
import Theorems.hex_77.hex_68.Thm_GlobalTheory_PsCo_Cw2a_dMu_eq_extDerivation
import Theorems.hex_3a.hex_8f.Thm_GlobalTheory_coeff_optionEquivLeft_extDerivation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a
namespace GlobalTheory.PsCo.Cw2a
theorem _root_.solution : T_coefM_dMu := by
  intro n L ε x k s
  have h := GlobalTheory.coeff_optionEquivLeft_extDerivation (dL L ε x) k s
  rw [coefM_apply_eq_coeff, coefM_apply_eq_coeff, ← h]
  have e : dMu L ε x = mkDerivation ℂ (fun w : Option (Fin L ⊕ EntIdx n) => match w with
      | none => (0 : MvPolynomial (Option (Fin L ⊕ EntIdx n)) ℂ)
      | some v => rename some (dL L ε x (X v))) := dMu_eq_extDerivation ε x
  refine congrArg (fun D : Derivation ℂ (PolyM n L) (PolyM n L) => (optionEquivLeft ℂ (Fin L ⊕ EntIdx n) (D s)).coeff k) (e.trans ?_)
  refine congrArg _ (funext fun w => ?_)
  cases w <;> rfl
end GlobalTheory.PsCo.Cw2a
