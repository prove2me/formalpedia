-- Prove2me | Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesWithLoc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesWithLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:15:09.968198+00:00
-- url     : https://prove2.me/theorems/2e0832d8-2201-5e92-87af-3f71f4466322
-- title:
--   Types With Loc
-- statement:
--   Definitions and structural lemmas for Types With Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypesWithLoc.lean

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTied
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
noncomputable section
namespace GlobalTheory.HeightCounting.Fin
end GlobalTheory.HeightCounting.Fin
end


