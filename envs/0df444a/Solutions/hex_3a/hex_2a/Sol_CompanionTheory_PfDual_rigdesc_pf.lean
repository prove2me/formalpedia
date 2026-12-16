-- Prove2me | solution 1 for CompanionTheory.PfDual.rigdesc_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:24.186852+00:00
-- url     : https://prove2.me/submissions/fa325ea4-3697-48f8-ac6c-9e480aff7fe9

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_b2.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_RigDescent
import Definitions.hex_f9.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AppTopCompApply
import Definitions.hex_24.hex_51.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_Rigdesc
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_CompanionTheory_RigDesc_rigDescent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CompanionTheory.ObstructionTrivialLocus
open CompanionTheory CompanionTheory.PfDual
namespace CompanionTheory.PfDual
theorem _root_.solution : H90 → RigDescent := GlobalTheory.CompanionTheory.RigDesc.rigDescent
end CompanionTheory.PfDual
