-- Prove2me | Definitions.hex_b2.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PCharConj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PCharConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:00:26.726346+00:00
-- url     : https://prove2.me/theorems/b25594ca-fdea-5460-b30a-b707b6c8b566
-- title:
--   PChar Conj
-- statement:
--   Definitions and structural lemmas for PChar Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PCharConj.lean

import Mathlib
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConj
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


