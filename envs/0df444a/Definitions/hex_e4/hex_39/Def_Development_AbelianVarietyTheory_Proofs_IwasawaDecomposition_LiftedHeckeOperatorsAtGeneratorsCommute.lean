-- Prove2me | Definitions.hex_e4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommute
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommute
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:23.239256+00:00
-- url     : https://prove2.me/theorems/e43938e4-9f80-55fe-b9a6-b0932f872f9d
-- title:
--   Lifted Hecke Operators At Generators Commute
-- statement:
--   Definitions and structural lemmas for Lifted Hecke Operators At Generators Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftedHeckeOperatorsAtGeneratorsCommute.lean

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeLocCommute
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
end GlobalTheory.HeckeLocCommute


