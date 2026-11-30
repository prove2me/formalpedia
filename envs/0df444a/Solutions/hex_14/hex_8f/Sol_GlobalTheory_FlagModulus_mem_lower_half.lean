-- Prove2me | solution 1 for GlobalTheory.FlagModulus.mem_lower_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:26.935684+00:00
-- url     : https://prove2.me/submissions/50fe3052-1354-4c87-9a13-9cd929ecd330

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConjStatement
import Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitaryStatement
import Definitions.hex_5c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPartStatement
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProdStatement
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmulStatement
import Definitions.hex_06.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulus
import Theorems.hex_58.hex_45.Thm_GlobalTheory_FlagModulus_mem_perpJ
import Theorems.hex_27.hex_cc.Thm_GlobalTheory_FlagModulus_dblFlag_succ
import Theorems.hex_c7.hex_04.Thm_GlobalTheory_FlagModulus_dblFlag_castSucc
import Theorems.hex_b8.hex_23.Thm_GlobalTheory_FlagModulus_dblFlag_last
import Theorems.hex_4d.hex_81.Thm_GlobalTheory_FlagModulus_dblFlag_sub
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_GaugeSubLip_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
open Formalism.REAL (Jm inG UJ Jm_mul_self Jm_conjTranspose)
variable {n : ℕ} {ε : Fin n → Bool}
variable {a : ℕ}
variable {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.FlagModulus
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} : X ∈ lower (dblFlag ε W) (a + 1) ↔
    (∀ i : Fin a, ∀ y ∈ W i.succ, X *ᵥ y ∈ W i.castSucc) ∧
      ∀ y, (∀ x ∈ W (Fin.last a), star x ⬝ᵥ (Jm ε *ᵥ y) = 0) → X *ᵥ y ∈ W (Fin.last a) := by
  have ea1 : dblFlag ε W (a + 1) = perpJ ε (W (Fin.last a)) := by
    have h := dblFlag_sub (ε := ε) (W := W) (le_refl a)
    rwa [show 2 * a + 1 - a = a + 1 by omega, dblFlag_last] at h
  constructor
  · intro hX
    have hX' : ∀ s, s < a + 1 → ∀ y ∈ dblFlag ε W (s + 1), X *ᵥ y ∈ dblFlag ε W s := hX
    refine ⟨fun i y hy => ?_, fun y hy => ?_⟩
    · have h := hX' i (by omega) y (by rw [dblFlag_succ]; exact hy)
      rwa [dblFlag_castSucc] at h
    · have h := hX' a (by omega) y (by rw [ea1, mem_perpJ]; exact hy)
      rwa [dblFlag_last] at h
  · rintro ⟨h1, h2⟩
    show ∀ s, s < a + 1 → ∀ y ∈ dblFlag ε W (s + 1), X *ᵥ y ∈ dblFlag ε W s
    intro s hs y hy
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · have e1 : dblFlag ε W (s + 1) = W ⟨s + 1, by omega⟩ := dblFlag_succ (ε := ε) (W := W) ⟨s, hs⟩
      have e2 : dblFlag ε W s = W ⟨s, by omega⟩ := dblFlag_castSucc (ε := ε) (W := W) ⟨s, hs⟩
      rw [e1] at hy
      rw [e2]
      exact h1 ⟨s, hs⟩ y hy
    · rw [ea1, mem_perpJ] at hy
      rw [dblFlag_last]
      exact h2 y hy
end GlobalTheory.FlagModulus
