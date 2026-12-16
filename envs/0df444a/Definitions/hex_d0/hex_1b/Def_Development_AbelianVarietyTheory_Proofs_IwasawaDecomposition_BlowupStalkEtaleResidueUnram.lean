-- Prove2me | Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupStalkEtaleResidueUnram
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupStalkEtaleResidueUnram
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:50.928214+00:00
-- url     : https://prove2.me/theorems/d01b93d3-e860-52be-b52b-63c44e69b4a4
-- title:
--   Blowup Stalk Etale Residue Unram
-- statement:
--   Definitions and structural lemmas for Blowup Stalk Etale Residue Unram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupStalkEtaleResidueUnram.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEtaleOfIsEtaleCompletion
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatementCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.MixedLower
end GlobalTheory.MixedLower


