-- Prove2me | Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:37:54.109692+00:00
-- url     : https://prove2.me/theorems/f0749ee9-5ae2-58da-bbd4-3dcf3b72b335
-- title:
--   Is Aut Form UCoef
-- statement:
--   Definitions and structural lemmas for Is Aut Form UCoef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAutFormUCoef.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
import Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
namespace GlobalTheory.EquivCoef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {X : Type} [AddCommGroup X] [Module ℂ X]
def coefL (R : UA E n →* Module.End ℂ X) (F : UA E n → X) : Module.Dual ℂ X →ₗ[ℂ] (UA E n → ℂ) where
  toFun μ := fun g => μ (R g⁻¹ (F g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.EquivCoef


