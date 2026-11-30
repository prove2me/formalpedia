-- Prove2me | Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:46.646812+00:00
-- url     : https://prove2.me/theorems/3c5d3008-a0cc-5582-8bcb-1df486af85a8
-- title:
--   Smooth Phi Minus
-- statement:
--   Definitions and structural lemmas for Smooth Phi Minus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPhiMinus.lean

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_cb.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmoothTwAct
import Definitions.hex_61.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VectorStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
namespace GlobalTheory.CompanionTheory.BZMirSmooth
section General
variable {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
noncomputable def vecStab {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ M X) (x : X) : Subgroup M :=
  _root_.UpperTheory.Reformulated.B.VectorStabilizer.vecStab ρ x
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.BZMirSmooth
end


