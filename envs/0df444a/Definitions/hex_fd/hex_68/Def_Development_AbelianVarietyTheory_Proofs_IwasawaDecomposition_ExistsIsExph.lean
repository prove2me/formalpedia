-- Prove2me | Definitions.hex_fd.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExph
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:51.518669+00:00
-- url     : https://prove2.me/theorems/fd6832f4-cbb5-5adf-a93c-5efedda5f2b8
-- title:
--   Exists Is Exph
-- statement:
--   Definitions and structural lemmas for Exists Is Exph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExph.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOn
import Definitions.hex_9d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOfIsExphOnUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernReg
open Set
end GlobalTheory.ChernReg


