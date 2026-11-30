-- Prove2me | solution 1 for GlobalTheory.Models.CharSign.span_unit_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:38.85606+00:00
-- url     : https://prove2.me/submissions/72b1cb4c-6bda-4903-8b39-c514391b17f9

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePow
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterModelExponentsSignsSenWeight
import Theorems.hex_f2.hex_3b.Thm_GlobalTheory_Models_CharSign_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.CharSign
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
namespace GlobalTheory.Models.CharSign
theorem _root_.solution (a : ℤ) (u : (k⟦X⟧)ˣ) (y : V) :
    Submodule.span k⟦X⟧ {(((u : k⟦X⟧) : k⸨X⸩) * vv k ^ a) • y} = sh a (Submodule.span k⟦X⟧ {y}) := by
  rw [sh, Submodule.map_span, Set.image_singleton, mul_smul, coe_smul,
    Submodule.span_singleton_smul_eq u.isUnit]
  rfl
end GlobalTheory.Models.CharSign
