-- Prove2me | Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:53:57.472725+00:00
-- url     : https://prove2.me/theorems/cb110472-cab1-57d6-a326-3d2b8c5f119c
-- title:
--   Exists Diag Spaces Norm
-- statement:
--   Definitions and structural lemmas for Exists Diag Spaces Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagSpacesNorm.lean

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct


