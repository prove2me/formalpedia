-- Prove2me | Definitions.hex_cd.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AntiInvolutionSwapsUpperLower
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AntiInvolutionSwapsUpperLower
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T09:54:11.271956+00:00
-- url     : https://prove2.me/theorems/cdfc306e-f6dd-4bf4-b38f-d32e691e927c
-- title:
--   Anti Involution Swaps Upper Lower
-- statement:
--   Definitions and structural lemmas for Anti Involution Swaps Upper Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AntiInvolutionSwapsUpperLower.lean

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_ed.hex_53.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsCongIdealTwoTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.FlB
namespace GlobalTheory.CompanionTheory.Iwahori.Unitary
variable {E ι : Type} [Ring E] [Fintype ι]
section Anti
variable {wt : ι → ℕ} {P : ι → E} {rev : ι → ι} {st : E → E}
end Anti
end GlobalTheory.CompanionTheory.Iwahori.Unitary


