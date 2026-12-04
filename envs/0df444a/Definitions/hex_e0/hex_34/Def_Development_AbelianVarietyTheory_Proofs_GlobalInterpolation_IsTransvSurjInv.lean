-- Prove2me | Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:35.715444+00:00
-- url     : https://prove2.me/theorems/e03422e7-f3b2-5850-b194-01fcd1b4e8d9
-- title:
--   Is Transv Surj Inv
-- statement:
--   Definitions and structural lemmas for Is Transv Surj Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsTransvSurjInv.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
namespace GlobalTheory.ThetaMove.Step
open GlobalTheory.ThetaInter
section Transversal
variable {G : Type*} [AddCommGroup G]
def IsTransv {I : Type*} (A B : AddSubgroup G) (r : I → G) : Prop :=
  (∀ i, r i ∈ A) ∧ (∀ i j, r i - r j ∈ B → i = j) ∧ ∀ a ∈ A, ∃ i, a - r i ∈ B
end Transversal
section Heis
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Sesq V} {α : V → ℂ}
end Heis
end GlobalTheory.ThetaMove.Step


