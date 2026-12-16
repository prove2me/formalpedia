-- Prove2me | Definitions.hex_45.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PTrRho
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PTrRho
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:00:32.110602+00:00
-- url     : https://prove2.me/theorems/45b42fb3-d70a-5b25-9421-5a94243b668b
-- title:
--   PTr Rho
-- statement:
--   Definitions and structural lemmas for PTr Rho, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PTrRho.lean

import Mathlib
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
import Definitions.hex_32.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInfinitePlacesWeightRepresentationEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions UpperTheory.Gal.CertificateRingHomMap
open scoped Classical


