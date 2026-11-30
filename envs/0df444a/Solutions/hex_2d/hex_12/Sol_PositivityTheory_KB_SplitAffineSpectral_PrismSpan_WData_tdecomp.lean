-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.WData.tdecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:10.960422+00:00
-- url     : https://prove2.me/submissions/a6e8ac86-adfe-4986-8c2a-bf72fd4233d2

import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Theorems.hex_e3.hex_9f.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_pull_inv
import Theorems.hex_fc.hex_a0.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_pull_sum
import Theorems.hex_41.hex_ef.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_smul
import Theorems.hex_4a.hex_4e.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_tcup
import Theorems.hex_ea.hex_5f.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_add
import Theorems.hex_d1.hex_d4.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_cupH
import Theorems.hex_27.hex_45.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_inv
import Theorems.hex_57.hex_89.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_tcup_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {G P : Type} [Group G] [Group P]
variable (W : WData G P)
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
namespace WData
theorem _root_.solution (hG : SpanFor G) (q : ℕ) (a : (Fin (q + 1) → G) → ℝ) (ha : InvS Set.univ a)
    (hda : dc a = 0) : ∃ (k : ℕ) (b : Fin k → ℝ) (β : Fin k → Fin (q + 1) → (Additive P →+ ℝ))
      (e : (Fin (q + 1) → P) → ℝ), InvS Set.univ e ∧
        tcup W.lR (fun z : Fin (q + 1) → P => a (fun i => W.ρ (z i))) = (∑ i, b i • cupH (β i)) + dc e := by
  cases q with
  | zero =>
    have hconst : ∀ y : Fin 1 → G, a y = a (fun _ => 1) := by
      intro y
      have := ha (y 0)⁻¹ (Set.mem_univ _) y
      rw [← this]
      congr 1
      funext j
      rw [Fin.fin_one_eq_zero j, inv_mul_cancel]
    refine ⟨1, fun _ => a (fun _ => 1), fun _ => fun _ => W.lR, 0, fun _ _ _ => rfl, ?_⟩
    funext y
    simp [tcup, cupH, hconst, mul_comm, dc]
  | succ q =>
    obtain ⟨k, a', α, eG, heG, hdecomp⟩ := hG q a ha hda
    refine ⟨k, a', fun i => Fin.cons W.lR (fun j => (α i j).comp (MonoidHom.toAdditive W.ρ)),
      (-1 : ℝ) • tcup W.lR (fun z => eG (fun i => W.ρ (z i))), ?_, ?_⟩
    · intro g _ y
      simp only [Pi.smul_apply]
      rw [tcup_inv W.lR Set.univ _ (pull_inv W.ρ eG heG) g (Set.mem_univ _) y]
    · have hpull : (fun z : Fin (q + 2) → P => a (fun i => W.ρ (z i))) =
          (fun z : Fin (q + 2) → P => (∑ i, a' i • cupH (α i)) (fun j => W.ρ (z j))) +
            dc (fun z => eG (fun i => W.ρ (z i))) := by
        funext z
        rw [hdecomp]
        rfl
      rw [hpull, pull_sum, tcup_add, tcup_sum, dc_smul, dc_tcup]
      simp only [tcup_cupH]
      simp
end WData
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
