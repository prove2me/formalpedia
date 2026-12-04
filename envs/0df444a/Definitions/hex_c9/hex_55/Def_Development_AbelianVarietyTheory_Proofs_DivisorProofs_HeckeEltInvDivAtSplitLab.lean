-- Prove2me | Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:30:04.334263+00:00
-- url     : https://prove2.me/theorems/c9554704-69b2-5eb0-9077-6abec1de536b
-- title:
--   Hecke Elt Inv Div At Split Lab
-- statement:
--   Definitions and structural lemmas for Hecke Elt Inv Div At Split Lab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeEltInvDivAtSplitLab.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


