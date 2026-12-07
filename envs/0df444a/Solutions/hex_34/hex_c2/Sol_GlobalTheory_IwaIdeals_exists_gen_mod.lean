-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.exists_gen_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:32:18.853012+00:00
-- url     : https://prove2.me/submissions/9346ff71-d74e-40f8-848a-200bcfe50cf0

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace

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
theorem _root_.solution {E : Type} [Field E] [NumberField E] (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) (p : ℤ) (hp : p ≠ 0) :
    ∃ x ∈ J, ∃ n : ℤ, p ∣ n - 1 ∧ ∀ y ∈ J, ∃ z : 𝓞 E, (n : 𝓞 E) * y = z * x := by
  have hp' : (p : 𝓞 E) ≠ 0 := Int.cast_ne_zero.2 hp
  have h0 : Ideal.span {(p : 𝓞 E)} * J ≠ 0 :=
    mul_ne_zero (fun h => hp' (Ideal.span_singleton_eq_bot.1 h)) hJ
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq (I := Ideal.span {(p : 𝓞 E)} * J) (J := J)
    Ideal.mul_le_right h0
  have hxJ : x ∈ J := by
    rw [← hx]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  obtain ⟨n, hn, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := Ideal.span {p})
    (N := (Ideal.span {x}).restrictScalars ℤ) (N' := J.restrictScalars ℤ) (P := J.restrictScalars ℤ)
    (IsNoetherian.noetherian _) le_rfl (by
      intro y hy
      have hy' : y ∈ Ideal.span {(p : 𝓞 E)} * J ⊔ Ideal.span {x} := by rw [hx]; exact hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
      obtain ⟨c, hc, rfl⟩ := Ideal.mem_span_singleton_mul.1 ha
      rw [add_comm]
      refine Submodule.add_mem_sup hb ?_
      rw [← zsmul_eq_mul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) hc)
  refine ⟨x, hxJ, n, Ideal.mem_span_singleton.1 hn, fun y hy => ?_⟩
  have : n • y ∈ (Ideal.span {x}).restrictScalars ℤ := hle (Submodule.smul_mem_pointwise_smul y n _ hy)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨z, by rw [hz, zsmul_eq_mul]⟩
end GlobalTheory.IwaIdeals
