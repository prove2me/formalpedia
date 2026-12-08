-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.principal_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:36:08.081486+00:00
-- url     : https://prove2.me/submissions/a90be6fb-618e-4a36-9e0f-a47b133e5ed9

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_8c.hex_ac.Thm_GlobalTheory_IwaIdeals_intAt_mul
import Theorems.hex_7a.hex_70.Thm_GlobalTheory_IwaIdeals_incA_mem_intRing
import Theorems.hex_80.hex_74.Thm_GlobalTheory_IwaIdeals_inv_int_mul_mem
import Theorems.hex_7e.hex_5e.Thm_GlobalTheory_IwaIdeals_mul_mem_intAt_of_intRing
import Theorems.hex_ea.hex_b9.Thm_GlobalTheory_IwaIdeals_intAt_add
import Theorems.hex_93.hex_23.Thm_GlobalTheory_IwaIdeals_exists_approx
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_IwaIdeals_principal_of_dense
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {v : Pl D} {ε : AE D} (hεI : ε ∈ intAt D (· = v)) (hε : ∀ a, a ∈ idAt D (· = v) ↔ ε * a = a)
    (I : AddSubgroup (AE D)) (N : ℕ) (hN : 0 < N) (hI : ∀ a ∈ I, a ∈ idAt D (· = v))
    (hmod : ∀ o ∈ intAt D (· = v), ∀ a ∈ I, o * a ∈ I) (hlow : (N : AE D) * ε ∈ I)
    (hup : ∀ a ∈ I, (N : AE D) * a ∈ intAt D (· = v)) :
    ∃ α β : AE D, α ∈ idAt D (· = v) ∧ β ∈ idAt D (· = v) ∧ α * β = ε ∧
      ∀ a ∈ idAt D (· = v), a ∈ I ↔ a * β ∈ intAt D (· = v) := by
  have hinv : ∀ n : ℤ, ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n - 1 →
      n ≠ 0 ∧ ∀ a ∈ intAt D (· = v), incA D (n : D.host.E)⁻¹ * a ∈ intAt D (· = v) := by
    rintro n ⟨c, hc⟩
    have hnv : (n : 𝓞 D.host.F) ∉ v.asIdeal := by
      intro h
      have h1 : ((n - 1 : ℤ) : 𝓞 D.host.F) ∈ v.asIdeal := by
        rw [hc, Int.cast_mul, Int.cast_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
      have h2 := sub_mem h h1
      rw [Int.cast_sub, Int.cast_one, sub_sub_cancel] at h2
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
    refine ⟨?_, fun a ha => inv_int_mul_mem n hnv ha⟩
    rintro rfl
    exact hnv (by rw [Int.cast_zero]; exact zero_mem _)
  obtain ⟨α, β, h1, h2, h3, h4⟩ := principal_of_dense (incA D) (intAt D (· = v)) ε ((hε ε).1 hεI.1)
    (fun a ha => (hε a).1 ha.1) (fun a ha b hb => intAt_add ha hb) (fun a ha b hb => intAt_mul ha hb)
    (fun o => mul_mem_intAt_of_intRing (incA_mem_intRing o) hεI) _
    (Int.natCast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) hinv
    (fun M hM a ha => exists_approx hεI hε M hM ha) I N hN hmod hlow hup
  exact ⟨α, β, hI α h1, (hε β).2 h2, h3, fun a ha => h4 a ((hε a).1 ha)⟩
end GlobalTheory.IwaIdeals
