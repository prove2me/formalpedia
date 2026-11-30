-- Prove2me | Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:10.195054+00:00
-- url     : https://prove2.me/theorems/feebcab9-72cb-47d8-ae46-51fa4cbf5a5c
-- title:
--   Exists Orthonormal Basis
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
namespace GlobalTheory.LieONB
variable {n : ℕ}
def sg (ε : Fin n → Bool) (a : Fin n) : ℝ := if ε a then 1 else -1
noncomputable def bas (ε : Fin n → Bool) (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single a b ((1 + Complex.I) / 2) +
    Matrix.single b a (-((sg ε a * sg ε b : ℝ) : ℂ) * ((1 - Complex.I) / 2))
end GlobalTheory.LieONB


