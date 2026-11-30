-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.lem_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:49:44.211408+00:00
-- url     : https://prove2.me/submissions/6f66b305-7413-4940-b2cd-b556a3f38497

import Definitions.hex_26.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemLz
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_22.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution (hHt : SHt) (hPU : SPU) (hWhit : SWhit) (hCen : SCen) (L : Type) [Field L] [NumberField L]
    (hC : IsTotallyComplex L) (k a N : ℕ) (h1N : 1 ≤ N) (hPUa : Nonempty (PU L N fun x => ht x ^ a))
    (c : (Fin (k + 2) → Gm L N) → ℝ) (hcI : Inv (MonoidHom.id (Gm L N)) c) (hcd : dC c = 0) :
    ∃ ω' : Form (HS L N) (k + 1), Good ω' ∧ (∀ γ, FInv ω' (emb L N γ)) ∧ (∀ s, FInv ω' (scal L N s)) ∧
      (∀ z : Chn (Gm L N) (k + 1), IsCyc z →
        ev (emb L N) (intP ω') (one L N) z = ev (MonoidHom.id (Gm L N)) c 1 z) ∧
      ∃ K, ∀ x, ‖fr ω' x‖ ≤ K * ht x ^ (a * (k + 1)) := by
  obtain ⟨P⟩ := hPUa
  obtain ⟨_, hHtinv, ⟨c0, hc0, hc0le⟩, hHtK⟩ := hHt L hC N h1N
  have hht0 : ∀ x, 0 ≤ ht x := fun x => hc0.le.trans (hc0le x)
  obtain ⟨ω, hωG, hωγ, hωs, hωz, C1, hC1⟩ := hWhit L N k (fun x => ht x ^ a) P
    (fun γ x => by simp only [hHtinv]) (fun x => pow_nonneg (hht0 x) _) c hcI hcd
  obtain ⟨p, hp⟩ : ∃ p, p = a * (k + 1) := ⟨_, rfl⟩
  have hfrB : ∀ x, ‖fr ω x‖ ≤ |C1| * ht x ^ p := fun x => by
    calc ‖fr ω x‖ ≤ C1 * (ht x ^ a) ^ (k + 1) := hC1 x
      _ ≤ |C1| * (ht x ^ a) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (pow_nonneg (hht0 x) _) _)
      _ = |C1| * ht x ^ p := by rw [hp, ← pow_mul]
  have hB : ∀ K : Set (Gp L N), IsCompact K →
      ∃ C, ∀ g ∈ K, ∀ x, |C1| * ht (x * g) ^ p ≤ C * (|C1| * ht x ^ p) := by
    intro K hK
    obtain ⟨C, hC⟩ := hHtK K hK
    refine ⟨|C| ^ p, fun g hg x => ?_⟩
    have h1 : ht (x * g) ≤ |C| * ht x :=
      (hC g hg x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hht0 x))
    calc |C1| * ht (x * g) ^ p ≤ |C1| * (|C| * ht x) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hht0 _) h1 p) (abs_nonneg _)
      _ = |C| ^ p * (|C1| * ht x ^ p) := by rw [mul_pow]; ring
  obtain ⟨ω', hω'G, hω'γ, hω's, hω'z, C2, hC2⟩ :=
    hCen L N k ω hωG hωγ hωs (fun x => |C1| * ht x ^ p) hB hfrB
  refine ⟨ω', hω'G, hω'γ, hω's, fun z hz => (hω'z z hz).trans (hωz z hz), |C2| * |C1|, fun x => ?_⟩
  rw [← hp]
  calc ‖fr ω' x‖ ≤ C2 * (|C1| * ht x ^ p) := hC2 x
    _ ≤ |C2| * (|C1| * ht x ^ p) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (abs_nonneg _) (pow_nonneg (hht0 x) _))
    _ = |C2| * |C1| * ht x ^ p := by ring
end PositivityTheory.KB.JoinReconstruction
