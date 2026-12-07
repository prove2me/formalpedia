-- Prove2me | Definitions.hex_57.hex_08.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_MatInS
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_MatInS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:48.149806+00:00
-- url     : https://prove2.me/theorems/570830f1-7e1f-5417-b3c6-f269f1ec99c1
-- title:
--   Mat In S
-- statement:
--   Definitions and structural lemmas for Mat In S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/MatInS.lean

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open Formalism.BasicNotions.Loc Formalism.MainNotions.N CrystallineSemistableComparison UpperTheory.Gal.Int.Geo
open GlobalTheory.GalV (HTower Htot hop galV galTot pullTot)
open UpperTheory.Gal.Seam


