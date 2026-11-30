-- Prove2me | Definitions.hex_3f.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:25:49.587837+00:00
-- url     : https://prove2.me/theorems/3fd195de-0dcd-5859-8181-021c5ebea2c5
-- title:
--   Unitary Lift Det One Adelic Approx
-- statement:
--   Definitions and structural lemmas for Unitary Lift Det One Adelic Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryLiftDetOneAdelicApprox.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_24.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPair
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_det_qr
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_hform_incV
import Theorems.hex_77.hex_97.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_iB_mul_one_tmul
import Theorems.hex_b4.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_qr_mulVec
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_sigR_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.SaGen.NotCompact
open GlobalTheory.CompanionTheory.SaGen.LiftPlane (det_qr qr_mulVec iB_mul_one_tmul sigR_incl hform_incV)
section Ring
variable {R : Type} [CommRing R] {M : ℕ}
end Ring
section Lift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [NontriviallyNormedField K] [Algebra F K]
def pB (P : PlaceMap F K) : AF F ⊗[F] E →ₐ[F] K ⊗[F] E :=
  Algebra.TensorProduct.map P.proj (AlgHom.id F E)
def cd (ψ : E →ₗ[F] F) : AF F ⊗[F] E →ₗ[AF F] AF F :=
  (TensorProduct.AlgebraTensorModule.rid F (AF F) (AF F)).toLinearMap ∘ₗ ψ.baseChange (AF F)
def phi (K : Type) [CommRing K] [Algebra F K] (ψ : E →ₗ[F] F) : K ⊗[F] E →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid F K K).toLinearMap ∘ₗ ψ.baseChange K
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
end Lift
end GlobalTheory.CompanionTheory.SaGen.NotCompact


