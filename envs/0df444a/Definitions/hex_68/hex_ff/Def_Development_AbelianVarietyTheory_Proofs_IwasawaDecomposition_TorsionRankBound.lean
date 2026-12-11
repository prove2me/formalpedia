-- Prove2me | Definitions.hex_68.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T21:49:53.290498+00:00
-- url     : https://prove2.me/theorems/68ff7e00-7821-564e-b853-a5f50ebcdb7c
-- title:
--   Torsion Rank Bound
-- statement:
--   Definitions and structural lemmas for Torsion Rank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRankBound.lean

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
namespace GlobalTheory.CharRankZ
end GlobalTheory.CharRankZ
namespace GlobalTheory.CharRankZ
open GlobalTheory.CharRank
end GlobalTheory.CharRankZ


