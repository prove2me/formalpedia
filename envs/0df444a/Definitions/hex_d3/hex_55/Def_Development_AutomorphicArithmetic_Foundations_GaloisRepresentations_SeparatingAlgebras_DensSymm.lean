-- Prove2me | Definitions.hex_d3.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_DensSymm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_DensSymm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:50:49.826967+00:00
-- url     : https://prove2.me/theorems/d355a3c9-715e-581e-95a2-5f0429b8baa7
-- title:
--   Dens Symm
-- statement:
--   Definitions and structural lemmas for Dens Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/DensSymm.lean

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen
noncomputable def densPhi {n : ℕ} (t : ℂ) (z : Fin n → ℂˣ) (p : Fin n × Fin n) : ℂ :=
  (1 - (z p.1 : ℂ) / (z p.2 : ℂ)) / (1 - t * ((z p.1 : ℂ) / (z p.2 : ℂ)))


