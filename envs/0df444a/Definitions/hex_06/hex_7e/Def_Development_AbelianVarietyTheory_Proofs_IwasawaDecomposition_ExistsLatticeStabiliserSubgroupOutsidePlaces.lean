-- Prove2me | Definitions.hex_06.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabiliserSubgroupOutsidePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabiliserSubgroupOutsidePlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:45.809791+00:00
-- url     : https://prove2.me/theorems/067e7ab1-b055-53f7-865f-16cc12b960be
-- title:
--   Exists Lattice Stabiliser Subgroup Outside Places
-- statement:
--   Definitions and structural lemmas for Exists Lattice Stabiliser Subgroup Outside Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeStabiliserSubgroupOutsidePlaces.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.Mem.Ksph
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.Ksph


