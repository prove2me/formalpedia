-- Prove2me | Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:50:17.706452+00:00
-- url     : https://prove2.me/theorems/ac1b027b-f2b6-5faa-a659-d3abd092e4c9
-- title:
--   Lowest KType Function Equivalence
-- statement:
--   Definitions and structural lemmas for Lowest KType Function Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFunctionEquivalence.lean

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.SphJet.PsEquivar
open GlobalTheory.Dec.Local
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
  {j : W →ₗᵢ[ℂ] V}
end GlobalTheory.SphJet.PsEquivar


