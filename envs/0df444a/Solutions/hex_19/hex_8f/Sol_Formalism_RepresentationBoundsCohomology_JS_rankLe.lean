-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JS.rankLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:12:13.234848+00:00
-- url     : https://prove2.me/submissions/7ad2883a-d910-468c-9216-410505272342

import Definitions.hex_4a.hex_b6.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_WachTwistSplitTheoremStatedForm
import Definitions.hex_19.hex_11.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_KerTors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JS
theorem _root_.solution : StatRankLe := by
  intro O _ _ _ Cs HV _ _ _ _ _ _ jT Fs Hf hfin hpre hker
  obtain ⟨s, hs, hli⟩ := exists_finset_linearIndependent_of_le_finrank
    (R := O) (M := Fs) le_rfl

  have hli2 : LinearIndependent O (fun x : s => jT ((x : Fs) : Cs)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc k
    have h1 : jT ((∑ x : s, c x • (x : Fs) : Fs) : Cs) = 0 := by
      rw [← hc]
      simp
    obtain ⟨a, ha0, ha⟩ := hker _ (∑ x : s, c x • (x : Fs) : Fs).2 h1
    have h2 : ∑ x : s, (a * c x) • (x : Fs) = 0 := by
      have h4 : a • (∑ x : s, c x • (x : Fs) : Fs) = 0 := Subtype.ext ha
      rw [← h4, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_smul _ _ _
    have h3 := hli (fun x => a * c x) h2 k
    exact (mul_eq_zero.1 h3).resolve_left ha0
  have hli3 : LinearIndependent (FractionRing O) (fun x : s => jT ((x : Fs) : Cs)) :=
    hli2.localization (FractionRing O) (nonZeroDivisors O)
  have hli4 : LinearIndependent (FractionRing O)
      (fun x : s => (⟨jT ((x : Fs) : Cs), hpre _ (x : Fs).2⟩ : Hf)) := by
    refine LinearIndependent.of_comp Hf.subtype ?_
    exact hli3
  have := hli4.fintype_card_le_finrank
  rw [Fintype.card_coe, hs] at this
  exact this
end Formalism.RepresentationBoundsCohomology.JS
