-- Prove2me | Definitions.hex_28.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigenspaceNeBotEveryLocalisationPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:24:20.601213+00:00
-- url     : https://prove2.me/theorems/28d97637-9b40-5266-bd62-83acd003c395
-- title:
--   Hecke Eigenspace Ne Bot Every Localisation Point
-- statement:
--   Definitions and structural lemmas for Hecke Eigenspace Ne Bot Every Localisation Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeEigenspaceNeBotEveryLocalisationPoint.lean

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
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
namespace GlobalTheory.EigOcc
open Module Module.End
section Lin
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
end Lin
end GlobalTheory.EigOcc
namespace GlobalTheory.EigOcc
end GlobalTheory.EigOcc
namespace GlobalTheory.EigOcc
section Main
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
end Main
end GlobalTheory.EigOcc


