-- Prove2me | Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:07:48.220063+00:00
-- url     : https://prove2.me/theorems/bea69c02-b884-56b7-ab7f-13eb1da7d257
-- title:
--   Eigen Lattices Different Statement Holds
-- statement:
--   Definitions and structural lemmas for Eigen Lattices Different Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EigenLatticesDifferentStatementHolds.lean

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}
def diffIm (s : E →+* K) : Submodule (𝓞 K) K :=
  Submodule.span (𝓞 K) ((fun x : 𝓞 E => s (x : E)) '' (differentIdeal ℤ (𝓞 E) : Set (𝓞 E)))
variable (E K) in

def intLat : Submodule (𝓞 K) ((E →+* K) → K) :=
  Submodule.span (𝓞 K) (Set.range fun (b : 𝓞 E) (σ : E →+* K) => σ (b : E))
def pair [Fintype (E →+* K)] (y : E) : ((E →+* K) → K) →ₗ[𝓞 K] K where
  toFun v := ∑ σ, σ y * v σ
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul_comm]
def tmap (φ : Fin N → E) : ((E →+* K) → Fin N → K) →ₗ[𝓞 K] ((E →+* K) → K) where
  toFun v σ := ∑ n, σ (φ n) * v σ n
  map_add' u v := by
    funext σ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext σ
    simp [Finset.smul_sum, mul_smul_comm]
end GlobalTheory.CompanionTheory.Ar.EigLat


