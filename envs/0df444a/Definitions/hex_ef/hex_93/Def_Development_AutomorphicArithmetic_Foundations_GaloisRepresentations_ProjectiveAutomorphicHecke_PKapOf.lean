-- Prove2me | Definitions.hex_ef.hex_93.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PKapOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PKapOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:47.006082+00:00
-- url     : https://prove2.me/theorems/ef931297-ff8c-50c0-aef4-c87e9eeebb26
-- title:
--   PKap Of
-- statement:
--   Definitions and structural lemmas for PKap Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PKapOf.lean

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open GlobalTheory.LFun (KGL)
open scoped Classical


