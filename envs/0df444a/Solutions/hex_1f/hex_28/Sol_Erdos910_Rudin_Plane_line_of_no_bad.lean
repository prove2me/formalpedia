-- Prove2me | solution 1 for Erdos910.Rudin.Plane.line_of_no_bad
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:40:02.575581+00:00
-- url     : https://prove2.me/submissions/400097a4-7c0c-492f-a404-d6a96bd062f5

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_c5.hex_a2.Thm_Erdos910_Rudin_split_preimage
import Theorems.hex_c8.hex_82.Thm_Erdos910_Rudin_Plane_dlink_disjoint
import Theorems.hex_68.hex_26.Thm_Erdos910_Rudin_Plane_line_of_run

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem I_subset_image (t : ℕ) : Q.I ⊆ (stage t).φ '' rect (stage t).L := by
  rw [I_eq t]
  exact image_mono (Islice_subset_rect _ _)

/-- `Xₜ` cannot be split by two closed sets. -/
theorem split_pre {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (t : ℕ) {A B : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : ∀ p ∈ pre X t, p ∈ A ∨ p ∈ B) (hdis : ∀ p ∈ pre X t, p ∈ A → p ∉ B) :
    (∀ p ∈ pre X t, p ∈ A) ∨ (∀ p ∈ pre X t, p ∈ B) := by
  have := split_preimage (isCompact_rect _) (stage t).emb.cont (stage t).emb.inj hXp hXc
    (hXI.trans (I_subset_image t)) hA hB (fun p hp hpX => hcov p ⟨hp, hpX⟩)
    (fun p hp hpX => hdis p ⟨hp, hpX⟩)
  exact this.imp (fun h p hp => h p hp.1 hp.2) (fun h p hp => h p hp.1 hp.2)

/-- A point of `Xₜ` is not over a link that misses `X`. -/
theorem off_link {X : Set E} {t i : ℕ} (h : Disjoint ((stage t).φ '' slink i) X) {p : ℝ × ℝ}
    (hp : p ∈ pre X t) : p.1 < i ∨ (i : ℝ) + 1 < p.1 := by
  by_contra hc
  push Not at hc
  exact disjoint_left.1 h ⟨p, ⟨⟨hc.1, hc.2⟩, hp.1.2⟩, rfl⟩ hp.2

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (W : Section Q) (hbad : ∀ r : Fin 3, pt (base planeHomeomorph) r ∉ X) :
    ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y := by
  choose n hn using fun r => dlink_disjoint hXc (hbad r)
  set t := Finset.univ.sup n with htdef
  have hmiss : ∀ j : Fin 3, Disjoint ((stage t).dlink j) X := by
    intro j
    have := hn (j + t) t (Finset.le_sup (f := n) (Finset.mem_univ _))
    rwa [add_sub_cancel_right] at this
  have h0 : Disjoint ((stage t).φ '' slink 0) X := hmiss 0
  have hm : Disjoint ((stage t).φ '' slink (stage t).m) X := hmiss 1
  have hL : Disjoint ((stage t).φ '' slink ((stage t).L - 1)) X := hmiss 2
  have hLm := (stage t).lt
  have hcast : (((stage t).L - 1 : ℕ) : ℝ) = (stage t).L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hx0 : ∀ p ∈ pre X t, 1 < p.1 := by
    intro p hp
    rcases off_link h0 hp with h | h
    · simp only [Nat.cast_zero] at h
      linarith [hp.1.1.1]
    · simpa using h
  have hxL : ∀ p ∈ pre X t, p.1 < (stage t).L - 1 := by
    intro p hp
    rcases off_link hL hp with h | h
    · rwa [hcast] at h
    · rw [hcast] at h
      linarith [hp.1.1.2]
  suffices H : ∃ c e : ℝ, (∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x') ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e by
    obtain ⟨c, e, hrun, hsub⟩ := H
    obtain ⟨c', e', y, hline, hpt⟩ := line_of_run hXc hXp hXI hrun hsub
    exact ⟨t, c', e', y, hline, fun p hp _ => hpt p hp⟩
  rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ (stage t).m})
      (B := {p | ((stage t).m : ℝ) + 1 ≤ p.1})
      (isClosed_le continuous_fst continuous_const) (isClosed_le continuous_const continuous_fst)
      (fun p hp => by
        rcases off_link hm hp with h | h
        exacts [Or.inl h.le, Or.inr h.le])
      (fun p _ (h1 : p.1 ≤ (stage t).m) (h2 : ((stage t).m : ℝ) + 1 ≤ p.1) => by linarith)
      with h | h
  · exact ⟨1, (stage t).m, fun x hx x' hx' => Or.inl ⟨hx, hx'⟩,
      fun p hp => ⟨(hx0 p hp).le, h p hp⟩⟩
  · exact ⟨(stage t).m + 1, (stage t).L - 1, fun x hx x' hx' => Or.inr ⟨hx, hx'⟩,
      fun p hp => ⟨h p hp, (hxL p hp).le⟩⟩
