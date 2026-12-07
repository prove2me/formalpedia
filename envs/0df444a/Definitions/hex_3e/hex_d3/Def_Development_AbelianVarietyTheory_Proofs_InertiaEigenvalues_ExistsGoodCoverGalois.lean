-- Prove2me | Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodCoverGalois
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodCoverGalois
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:10.668025+00:00
-- url     : https://prove2.me/theorems/3ed3a691-4c6c-5531-9c80-5c06e76a1c6d
-- title:
--   Exists Good Cover Galois
-- statement:
--   Definitions and structural lemmas for Exists Good Cover Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodCoverGalois.lean

import Mathlib
import Definitions.hex_bc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalZeta
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.StandardLattice Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoverGalois
end GlobalTheory.CoverGalois


