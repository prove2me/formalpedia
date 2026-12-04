-- Prove2me | Definitions.hex_cc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsHilbertModuleExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsHilbertModuleExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:46:58.58009+00:00
-- url     : https://prove2.me/theorems/cc5a26ba-875f-5d9d-8590-bf79b2099845
-- title:
--   Adelic Forms Hilbert Module Exists
-- statement:
--   Definitions and structural lemmas for Adelic Forms Hilbert Module Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFormsHilbertModuleExists.lean

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR Formalism.IndefR.Links
open scoped InnerProductSpace
namespace GlobalTheory.AdFormsModel
section
variable {G Γ W : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ι : Γ →* G} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ} {I : Type} {y : I → G}
end
end GlobalTheory.AdFormsModel


