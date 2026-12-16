-- Prove2me | Definitions.hex_46.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PHenselV
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PHenselV
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:31:14.200235+00:00
-- url     : https://prove2.me/theorems/46d20e33-fe8d-5949-bd96-752a3c3f9b6b
-- title:
--   PHensel V
-- statement:
--   Definitions and structural lemmas for PHensel V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PHenselV.lean

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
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


