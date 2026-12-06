-- Prove2me | Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:59:59.860336+00:00
-- url     : https://prove2.me/theorems/c858c867-726c-5c95-8bd9-60f42d526afa
-- title:
--   Exists Orthonormal Of Finite
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Of Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.FiniteHermitian
def HasOrthonormal (R : Type) [CommRing R] : Prop :=
  ∀ s : R →+* R, (∀ x, s (s x) = x) → (∃ τ : R, τ + s τ = 1) →
    (∀ u : R, IsUnit u → s u = u → ∃ x : R, s x * x = u) →
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) R), (Q.map s).transpose = Q → IsUnit Q →
      ∃ a : Matrix (Fin n) (Fin n) R, (a.map s).transpose * Q * a = 1
end GlobalTheory.FiniteHermitian


