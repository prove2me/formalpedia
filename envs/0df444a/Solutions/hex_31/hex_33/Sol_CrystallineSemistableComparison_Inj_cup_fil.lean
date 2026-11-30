-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.cup_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:35:27.375097+00:00
-- url     : https://prove2.me/submissions/775462b5-79ff-4dce-a7ea-17d66fceb54a

import Mathlib
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {K B : Type*} [Field K] [CommRing B] (P : Subring B) (t : B) (ht : t ∈ P) (o : K →+* B)
    (ho : ∀ k, o k ∈ P) {H1 H2 H3 : Type*} [AddCommGroup H1] [Module K H1] [AddCommGroup H2] [Module K H2]
    [AddCommGroup H3] [Module K H3] (F1 : ℕ → Set H1) (F2 : ℕ → Set H2) (F3 : ℕ → Set H3)
    (cup : H1 →ₗ[K] H2 →ₗ[K] H3) (hcup : ∀ r s, ∀ x ∈ F1 r, ∀ y ∈ F2 s, cup x y ∈ F3 (r + s))
    (d : ℕ) (hd : ∀ e, d < e → ∀ x ∈ F3 e, x = 0)
    {m m' : ℕ} (b : Module.Basis (Fin m) K H1) (w : Fin m → ℕ)
    (hb : ∀ s, b s ∈ F1 (w s) ∧ ∀ x ∈ F1 (w s + 1), b.coord s x = 0)
    (b' : Module.Basis (Fin m') K H2) (w' : Fin m' → ℕ)
    (hb' : ∀ s, b' s ∈ F2 (w' s) ∧ ∀ x ∈ F2 (w' s + 1), b'.coord s x = 0)
    (C1 : Module.Dual K H1 → B) (hC1 : ∀ r φ, (∀ x ∈ F1 (r + 1), φ x = 0) → t ^ r * C1 φ ∈ P)
    (C2 : Module.Dual K H2 → B) (hC2 : ∀ r φ, (∀ x ∈ F2 (r + 1), φ x = 0) → t ^ r * C2 φ ∈ P)
    (φ : Module.Dual K H3) :
    t ^ d * ∑ s, ∑ s', C1 (b.coord s) * C2 (b'.coord s') * o (φ (cup (b s) (b' s'))) ∈ P := by
  rw [Finset.mul_sum]
  refine P.sum_mem fun s _ => ?_
  rw [Finset.mul_sum]
  refine P.sum_mem fun s' _ => ?_
  by_cases h : w s + w' s' ≤ d
  · have h1 := hC1 (w s) (b.coord s) (hb s).2
    have h2 := hC2 (w' s') (b'.coord s') (hb' s').2
    have e : t ^ d * (C1 (b.coord s) * C2 (b'.coord s') * o (φ (cup (b s) (b' s')))) =
        t ^ (d - (w s + w' s')) * (t ^ w s * C1 (b.coord s)) * (t ^ w' s' * C2 (b'.coord s')) *
          o (φ (cup (b s) (b' s'))) := by
      have : d = (d - (w s + w' s')) + w s + w' s' := by omega
      conv_lhs => rw [this]
      ring
    rw [e]
    exact P.mul_mem (P.mul_mem (P.mul_mem (P.pow_mem ht _) h1) h2) (ho _)
  · have h0 : cup (b s) (b' s') = 0 :=
      hd _ (by omega) _ (hcup _ _ _ (hb s).1 _ (hb' s').1)
    rw [h0, map_zero, map_zero, mul_zero, mul_zero]
    exact P.zero_mem
end CrystallineSemistableComparison.Inj
