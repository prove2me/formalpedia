-- Prove2me | Definitions.hex_1b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyHeckeCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyHeckeCompatible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:03.043001+00:00
-- url     : https://prove2.me/theorems/1b3ad0bf-a88f-5dfd-a459-5d42f71c4aae
-- title:
--   Galois Family Hecke Compatible
-- statement:
--   Definitions and structural lemmas for Galois Family Hecke Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyHeckeCompatible.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyConductorBoundStatement
import Definitions.hex_33.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyResidualImageStatement
import Definitions.hex_f7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPlacesOverRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial


