-- Prove2me | Definitions.hex_1f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPlacesOverReal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPlacesOverReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:53.728556+00:00
-- url     : https://prove2.me/theorems/1f08acf3-5f51-5296-8444-f3ce7c188a82
-- title:
--   Galois Family Places Over Real
-- statement:
--   Definitions and structural lemmas for Galois Family Places Over Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyPlacesOverReal.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
namespace GlobalTheory.ChiMuArtin
end GlobalTheory.ChiMuArtin


