-- Prove2me | Definitions.hex_43.hex_41.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtShl
-- name    : CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtShl
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:43:02.115323+00:00
-- url     : https://prove2.me/theorems/43410465-0a17-5dbf-9cc2-3960d7ccbf3c
-- title:
--   Juxt Shl
-- statement:
--   Definitions and structural lemmas for Juxt Shl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtShl.lean

import Definitions.hex_78.hex_e9.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDefs
import Definitions.hex_ff.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosImports
import Definitions.hex_65.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WordOccursOfSubquotientImports
import Definitions.hex_ba.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ShuffleOfPermImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
namespace CompanionTheory.Exh
section Comb
variable {T : Type*}
end Comb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end CompanionTheory.Exh
end


