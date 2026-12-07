-- Prove2me | Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLower
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:08.089503+00:00
-- url     : https://prove2.me/theorems/366469d7-1216-5228-8a4f-83b1e0863b3f
-- title:
--   Compact Adelic Column Norm Lower
-- statement:
--   Definitions and structural lemmas for Compact Adelic Column Norm Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicColumnNormLower.lean

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.AdelicColumn
def trGL {n : ℕ} {R : Type*} [CommRing R] (m : GL (Fin n) R) : GL (Fin n) R :=
  ⟨(m : Matrix (Fin n) (Fin n) R)ᵀ, ((m⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ,
    by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
end GlobalTheory.CompanionTheory.AdelicColumn


