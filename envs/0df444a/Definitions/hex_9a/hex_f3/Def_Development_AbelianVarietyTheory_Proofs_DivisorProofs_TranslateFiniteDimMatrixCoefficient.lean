-- Prove2me | Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficient
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:50.668916+00:00
-- url     : https://prove2.me/theorems/9af30108-8a72-42c3-997a-f700ca59c48f
-- title:
--   Translate Finite Dim Matrix Coefficient
-- statement:
--   Definitions and structural lemmas for Translate Finite Dim Matrix Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateFiniteDimMatrixCoefficient.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
def rightTranslLin {G : Type} [CommGroup G] (s : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun t => t * s)
end GlobalTheory


