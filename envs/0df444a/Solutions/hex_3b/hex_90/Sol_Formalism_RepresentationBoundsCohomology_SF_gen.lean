-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:30:32.48672+00:00
-- url     : https://prove2.me/submissions/266ef082-9a3a-4440-8fe7-df9bf7d67e25

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_d7.hex_27.Thm_Formalism_RepresentationBoundsCohomology_BR_powSubOneO
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : StatGen := by
  intro ℓ hℓ O _ _ _ G _ ε g₀ s₀ y ⟨hu, h0, hs1, hs2, hx⟩
  have key : ∀ n : ℕ, n ≠ 0 → (ε g₀) ^ n ≠ 1 := by
    intro n hn h1
    have h := powSubOneO O ℓ hℓ hu s₀ hs1 hs2 ((ε g₀ : Oˣ) : O) y hx n hn
    have h2 : ((ε g₀ : Oˣ) : O) ^ n - 1 = 0 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one, sub_self]
    rw [h2, IsDiscreteValuationRing.addVal_zero] at h
    have h3 : IsDiscreteValuationRing.addVal O (ℓ : O) ≠ ⊤ := by
      intro h4
      exact h0 (IsDiscreteValuationRing.addVal_eq_top_iff.1 h4)
    exact (WithTop.mul_ne_top h3 (ENat.natCast_ne_top _)) h.symm
  refine ⟨?_, ?_⟩
  · have aux : ∀ i j : ℕ, i ≤ j → (ε g₀) ^ i = (ε g₀) ^ j → i = j := by
      intro i j hij h
      by_contra hne
      refine key (j - i) (by omega) ?_
      have : (ε g₀) ^ j = (ε g₀) ^ i * (ε g₀) ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rw [this] at h
      exact (mul_eq_left.1 h.symm)
    intro i j h
    rcases le_total i j with hij | hij
    · exact aux i j hij h
    · exact (aux j i hij h.symm).symm
  · intro O' _ _
    have h := congrArg (algebraMap O O') hx
    simpa [bcChar] using h
end Formalism.RepresentationBoundsCohomology.SF
