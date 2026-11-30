-- Prove2me | Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:04.670771+00:00
-- url     : https://prove2.me/theorems/a01e7596-4ec8-5fba-9a26-55d5a59ec61e
-- title:
--   Cp Series Multiplicative Shift Comp And Subst
-- statement:
--   Definitions and structural lemmas for Cp Series Multiplicative Shift Comp And Subst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]
structure Hom (Φ : ℂ_[q]⟦X⟧ → ℂ_[q]⟦X⟧) : Prop where
  bd : ∀ f B, Bd B f → Bd B (Φ f)
  add : ∀ f g, Bdd f → Bdd g → Φ (f + g) = Φ f + Φ g
  mul : ∀ f g, Bdd f → Bdd g → Φ (f * g) = Φ f * Φ g
  const : ∀ c, Φ (C c) = C c
end GlobalTheory.MomOne.ShiftComp


