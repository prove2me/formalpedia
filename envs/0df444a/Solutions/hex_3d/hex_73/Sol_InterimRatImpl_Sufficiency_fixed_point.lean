-- Prove2me | solution 1 for InterimRatImpl.Sufficiency.fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:28:09.700298+00:00
-- url     : https://prove2.me/submissions/65e2dc1d-d184-49df-b670-81d0040566b4

import Definitions.hex_63.hex_9f.Def_InterimRatImpl_Sufficiency_Model

namespace InterimRatImpl.Sufficiency

universe u v w x
variable {I : Type u} [Fintype I] [DecidableEq I] {T : I → Type v} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] {A : Type w} [Fintype A] [DecidableEq A] {M : I → Type x}

/-- §3, p. 5: b is increasing, its greatest post-fixed point is fixed,
and every post-fixed point lies below it. -/
theorem _root_.solution (E : Env I T A) (g : Profile M → Lottery A) :
    Monotone (b E g) ∧ b E g (SGamma E g) = SGamma E g ∧
    (∀ S : MsgCorr T M, S ≤ b E g S → S ≤ SGamma E g) := by
  have hm : Monotone (b E g) := by
    intro S S' hSS' i ti mi hmi
    obtain ⟨lam, ⟨hn, hsupp, hsum⟩, hsum', hbest⟩ := hmi
    exact ⟨lam, ⟨hn, fun p hp j => hSS' j (p.1 j) (hsupp p hp j), hsum⟩, hsum', hbest⟩
  have hmax (S : MsgCorr T M) (hS : S ≤ b E g S) : S ≤ SGamma E g :=
    le_sSup hS
  have hpost : SGamma E g ≤ b E g (SGamma E g) := by
    apply sSup_le
    intro S hS
    exact le_trans hS (hm (hmax S hS))
  exact ⟨hm, le_antisymm (hmax _ (hm hpost)) hpost, hmax⟩


end InterimRatImpl.Sufficiency
