-- Prove2me | solution 1 for GlobalTheory.SerSys.Sys.IsOf.charIn_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:30:24.743765+00:00
-- url     : https://prove2.me/submissions/cd07b406-25ea-45dc-8a8c-6045a6765872

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Theorems.hex_76.hex_fd.Thm_GlobalTheory_SerSys_Sys_IsOf_has_iff
import Theorems.hex_65.hex_10.Thm_GlobalTheory_SerSys_Loc_tamePart_tame
import Theorems.hex_84.hex_7d.Thm_GlobalTheory_SerSys_Loc_has_det
import Theorems.hex_a7.hex_81.Thm_GlobalTheory_GLp_Model_hasLab_tame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
namespace GlobalTheory.SerSys
namespace Sys.IsOf
theorem _root_.solution {S : Sys g} {L : LabelDatum g} (h : S.IsOf L) {χ : (ZMod g)ˣ →* ℂˣ} {c : ZMod g}
    (hc : IsCharLab L χ c) (χ' : (ZMod g)ˣ →* ℂˣ) : CharIn S χ' 1 (X - C c) ↔ χ' = χ := by
  rw [← Loc.has_det (Loc.tamePart_tame χ'), h.has_iff, Model.hasLab_tame L hc]
end Sys.IsOf
end GlobalTheory.SerSys
