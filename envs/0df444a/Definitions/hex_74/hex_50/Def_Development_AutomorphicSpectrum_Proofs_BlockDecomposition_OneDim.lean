-- Prove2me | Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:06.561318+00:00
-- url     : https://prove2.me/theorems/7450d266-e2b9-5322-9090-d7df6d011ec2
-- title:
--   One Dim
-- statement:
--   Definitions and structural lemmas for One Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneDim.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
namespace GlobalTheory.CompanionTheory.RSFT
def oneDim (S : Finset Pl) (g : ∀ v : S, Qv v.1 → ℂ) : Af → ℂ :=
  (awayIntegral S : Set Af).indicator fun x => ∏ v : S, g v (x v.1)
def idl (S : Finset Pl) (N : S → ℤ) : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ :=
  ∏ᶠ w : Pl, primeIdealUnit w ^ (if h : w ∈ S then N ⟨w, h⟩ else 0)
def sup (S : Finset Pl) (a : ∀ v : S, Qv v.1) : Af := ∑ v : S, finiteAdeleSingleAdd v.1 (a v)
def cE {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (N : ℤ) (a : Fin 2 → F) : (Fin 2 → F) → ℂ :=
  localTensor fun i => cosetInd (valBall F N) (a i)
end GlobalTheory.CompanionTheory.RSFT
end


