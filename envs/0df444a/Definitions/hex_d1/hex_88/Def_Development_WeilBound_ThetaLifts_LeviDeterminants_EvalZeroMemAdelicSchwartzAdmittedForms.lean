-- Prove2me | Definitions.hex_d1.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvalZeroMemAdelicSchwartzAdmittedForms
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_EvalZeroMemAdelicSchwartzAdmittedForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:22.620273+00:00
-- url     : https://prove2.me/theorems/d188bb00-fb37-5636-a965-4aac1ea86f33
-- title:
--   Eval Zero Mem Adelic Schwartz Admitted Forms
-- statement:
--   Definitions and structural lemmas for Eval Zero Mem Adelic Schwartz Admitted Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvalZeroMemAdelicSchwartzAdmittedForms.lean

import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace PositivityTheory.ThKF0
def SiegelChar : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (ε : ℤˣ), (∀ i j, σ (J j i) = ((ε : ℤ) : E) * J i j) → J.det ≠ 0 → ∀ c : UG (cA σ) (dbl (incM F J)) →* ℂˣ, Continuous c → (∀ (p : UG (cA σ) (dbl (incM F J))) (t : GL (Fin n) (AE F E)), (p.1.1 : Matrix _ _ (AE F E)) * diagCols (Fin n) = diagCols (Fin n) * t.1 → c p = 1) → c = 1
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.ThKF0
end


