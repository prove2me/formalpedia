-- Prove2me | Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineTheta
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T20:54:52.936827+00:00
-- url     : https://prove2.me/theorems/5998ab4d-af9e-5c8f-ac63-ff17f63dfb68
-- title:
--   Differentiable At Zero Heisenberg CMReal Line Theta
-- statement:
--   Definitions and structural lemmas for Differentiable At Zero Heisenberg CMReal Line Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtZeroHeisenbergCMRealLineTheta.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
namespace GlobalTheory.HeisLineDiffF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local instance isModTopAEF : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
theorem finiteDimensional_FE : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
local instance _p2m_local_instance_660a7eb21d_21 : FiniteDimensional F E := finiteDimensional_FE
local instance topRingAEF : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)
end GlobalTheory.HeisLineDiffF


