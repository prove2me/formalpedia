-- Prove2me | Definitions.hex_d3.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PPadicSqFin
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PPadicSqFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:20.418509+00:00
-- url     : https://prove2.me/theorems/d385a692-ac2a-5c60-a381-924c06422418
-- title:
--   PPadic Sq Fin
-- statement:
--   Definitions and structural lemmas for PPadic Sq Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PPadicSqFin.lean

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1
open scoped TensorProduct


