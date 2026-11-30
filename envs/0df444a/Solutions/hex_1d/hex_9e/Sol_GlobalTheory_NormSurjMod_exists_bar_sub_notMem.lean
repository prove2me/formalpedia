-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.exists_bar_sub_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:32.373604+00:00
-- url     : https://prove2.me/submissions/0fafe548-21c4-4975-b209-6187245ffca9

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Theorems.hex_9b.hex_6a.Thm_GlobalTheory_NormSurjMod_host_bar_rt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (H : Host E) (I : Ideal (𝓞 E)) (hI : I ≠ ⊤) : ∃ b, H.bar b - b ∉ I := by
  haveI := H.unram
  by_contra hn
  push_neg at hn
  let g : 𝓞 E →ₐ[𝓞 (maximalRealSubfield E)] 𝓞 E :=
    { (H.bar : 𝓞 E →+* 𝓞 E) with
      commutes' := fun r => by
        apply Subtype.ext
        show ((H.bar (algebraMap _ (𝓞 E) r) : 𝓞 E) : E) = ((algebraMap _ (𝓞 E) r : 𝓞 E) : E)
        rw [H.bar_eq]
        exact IsCMField.complexConj_apply_eq_self E (r : maximalRealSubfield E) }
  have hg : ∀ x, g x = H.bar x := fun x => rfl
  have h := Algebra.FormallyUnramified.ext_of_iInf (R := 𝓞 (maximalRealSubfield E)) I
    (Ideal.iInf_pow_eq_bot_of_isDomain I hI) (g₁ := AlgHom.id _ (𝓞 E)) (g₂ := g)
    (fun x => Ideal.Quotient.eq.2 (by
      rw [AlgHom.id_apply, hg, ← neg_sub]
      exact I.neg_mem (hn x)))
  have hrt : H.bar H.rt = H.rt := by rw [← hg, ← h]; rfl
  rw [host_bar_rt] at hrt
  have h0 : H.rt = 0 := by
    have : (2 : 𝓞 E) * H.rt = 0 := by linear_combination -hrt
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hd := H.rt_sq
  rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at hd
  exact H.d_prime.ne_zero hd
end GlobalTheory.NormSurjMod
