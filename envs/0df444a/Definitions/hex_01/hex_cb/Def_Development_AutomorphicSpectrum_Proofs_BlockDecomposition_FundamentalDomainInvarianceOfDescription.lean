-- Prove2me | Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:17.233079+00:00
-- url     : https://prove2.me/theorems/01cb4221-9a17-5296-93ed-041a2b31db8e
-- title:
--   Fundamental Domain Invariance Of Description
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Invariance Of Description, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainInvarianceOfDescription.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology Set
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.RSGlobal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance countable_GL_rat : Countable (GL (Fin 2) ℚ) :=
  Function.Injective.countable
    (f := fun g : GL (Fin 2) ℚ => (fun i j => (g : Matrix (Fin 2) (Fin 2) ℚ) i j : Fin 2 → Fin 2 → ℚ))
    fun _ _ h => Units.ext (by ext i j; exact congrFun (congrFun h i) j)
end GlobalTheory.CompanionTheory.RSGlobal
end


