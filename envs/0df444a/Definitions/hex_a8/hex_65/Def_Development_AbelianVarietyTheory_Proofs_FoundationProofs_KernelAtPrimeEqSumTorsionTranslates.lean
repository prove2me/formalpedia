-- Prove2me | Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:21:35.040907+00:00
-- url     : https://prove2.me/theorems/a8656dd4-7232-4b1a-85bc-cc3ee7bf0874
-- title:
--   Kernel At Prime Eq Sum Torsion Translates
-- statement:
--   Definitions and structural lemmas for Kernel At Prime Eq Sum Torsion Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.NormSum.KernelAt
def Bd {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (C : ℝ) (z : ℂ) : Prop :=
  ∃ h : z ∈ Qbar, ‖lam ⟨z, h⟩‖ ≤ C
def Cmb (D : D7) (T : Tor D) {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (B : AddSubgroup (VC D N N'))
    (F₀ : VC D N N' → ℂ) (n : ℕ) (C : ℝ) (G : VC D N N' → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℂ) (s : ι → VC D N N'), (∀ i, n • s i ∈ B) ∧ (∀ i, Bd lam C (r i)) ∧
    G = fun z => ∑ i, r i * U D T (s i) F₀ z
section
variable {D : D7} {T : Tor D} {N N' : ℕ} {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {B : AddSubgroup (VC D N N')}
  {F₀ : VC D N N' → ℂ} {n : ℕ}
end
end GlobalTheory.NormSum.KernelAt


