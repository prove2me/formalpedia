-- Prove2me | Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:27.883339+00:00
-- url     : https://prove2.me/theorems/bec7cfef-c277-5aef-a9ae-c16e13c6c19f
-- title:
--   Local Fourier Transform Identity
-- statement:
--   Definitions and structural lemmas for Local Fourier Transform Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFourierTransformIdentity.lean

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.LFFour
open Ad3 Ad3.LFS Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def bx (ι : Type) (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) : Set (ι → F) :=
  Set.pi Set.univ fun _ ↦ (valBall F n : Set F)
def mh : (Fin 2 × Fin 3 → F) ≃ₜ Matrix (Fin 2) (Fin 3) F where
  toFun f := Matrix.of fun i j ↦ f (i, j)
  invFun X p := X p.1 p.2
  left_inv f := rfl
  right_inv X := rfl
  continuous_toFun := continuous_matrix fun i j ↦ continuous_apply (i, j)
  continuous_invFun := continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
variable [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.LFFour


