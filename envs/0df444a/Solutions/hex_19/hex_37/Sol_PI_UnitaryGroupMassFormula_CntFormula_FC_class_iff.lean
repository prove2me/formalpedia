-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.class_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:38.527036+00:00
-- url     : https://prove2.me/submissions/7b0e52ba-a10e-49cb-a53e-77091033ad20

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_0f.hex_fa.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_smulLat_mem
import Theorems.hex_c6.hex_bf.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_red_sub
import Theorems.hex_e9.hex_2d.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_red_zero_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (hR : RedData ϖ k r n b Λ) (H : Loc.HermSp M V) {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    x - y ∈ H.smulLat (algebraMap F E (ϖ : F)) Λ ↔ red hR x = red hR y := by
  rw [smulLat_mem, ← red_zero_iff hR (Λ.sub_mem hx hy), red_sub hR hx hy, sub_eq_zero]
end PI.UnitaryGroupMassFormula.CntFormula.FC
