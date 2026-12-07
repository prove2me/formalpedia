-- Prove2me | solution 1 for PositivityTheory.ThKCT.orbit_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:17:52.42718+00:00
-- url     : https://prove2.me/submissions/e9d05265-29f3-449c-9c73-03f94054fb7f

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4a.hex_86.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeLawAB
import Definitions.hex_d8.hex_c5.Def_Development_WeilBound_ThetaLifts_SmallCones_IsoActFree
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {Γ I : Type} [Group Γ] [MulAction Γ I] (hfree : ∀ (ξ η : Γ) (x : I), ξ • x = η • x → ξ = η) {f : I → ℂ}
    (hf : Summable f) : ∑' x, f x = ∑' q : MulAction.orbitRel.Quotient Γ I, ∑' ξ : Γ, f (ξ • q.out) := by
  classical
  let e : MulAction.orbitRel.Quotient Γ I × Γ → I := fun p => p.2 • p.1.out
  have hinj : Function.Injective e := by
    rintro ⟨q1, ξ1⟩ ⟨q2, ξ2⟩ h
    simp only [e] at h
    have hq : q1 = q2 := by
      rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
      apply Quotient.sound
      exact ⟨ξ1⁻¹ * ξ2, by simp only; rw [mul_smul, ← h, inv_smul_smul]⟩
    subst hq
    simp [hfree _ _ _ h]
  have hsurj : Function.Surjective e := by
    intro x
    have hx := Quotient.mk_out (s := MulAction.orbitRel Γ I) x
    obtain ⟨ξ, hξ⟩ := (MulAction.orbitRel_apply).mp ((MulAction.orbitRel Γ I).iseqv.symm hx)
    exact ⟨(Quotient.mk _ x, ξ), hξ⟩
  let E := Equiv.ofBijective e ⟨hinj, hsurj⟩
  have hs : Summable (f ∘ E) := (E.summable_iff).mpr hf
  rw [← E.tsum_eq f]
  exact hs.tsum_prod
