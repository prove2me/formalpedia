-- Prove2me | Definitions.hex_a2.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_HdgAffIsoOnto
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_HdgAffIsoOnto
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:34:08.793202+00:00
-- url     : https://prove2.me/theorems/a2bba315-2169-5392-bbe5-bc2a604ab6da
-- title:
--   Hdg Aff Iso Onto
-- statement:
--   Definitions and structural lemmas for Hdg Aff Iso Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/AffineHodgeIsomorphisms/HdgAffIsoOnto.lean

import Mathlib
import Definitions.hex_18.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_AsmOnto
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_72.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormPullbackCompatStatement
import Definitions.hex_50.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormCupWedgeStatement
import Definitions.hex_46.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormOneStatement
import Definitions.hex_7f.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormIsoOfBijectiveStatement
import Definitions.hex_9f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
namespace CrystallineSemistableComparison.Om.L2
end CrystallineSemistableComparison.Om.L2


