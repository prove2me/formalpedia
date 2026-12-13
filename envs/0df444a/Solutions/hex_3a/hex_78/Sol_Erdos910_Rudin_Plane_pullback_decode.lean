-- Prove2me | solution 1 for Erdos910.Rudin.Plane.pullback_decode
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.515275+00:00
-- url     : https://prove2.me/submissions/9c5aa41a-84be-469c-a393-48f2f55190e2

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_6b.hex_dc.Thm_Erdos910_Rudin_Chains_StepNum_decode
import Theorems.hex_50.hex_ea.Thm_Erdos910_Rudin_Chains_StepNum_run1
import Theorems.hex_48.hex_5b.Thm_Erdos910_Rudin_Chains_StepNum_run2
import Theorems.hex_0f.hex_57.Thm_Erdos910_Rudin_Plane_pullback

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem Good.bounds {L m : ℕ} {x : ℝ} (hmL : m + 2 ≤ L) (h : Good L m x) :
    1 ≤ x ∧ x ≤ (L : ℝ) - 1 := by
  have : (m : ℝ) + 2 ≤ L := by exact_mod_cast hmL
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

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

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t)
    (hx : Good (stage t).L (stage t).m p.1) :
    ∃ p' ∈ pre X (t + 1),
      (((stage t).m : ℝ) + 1 ≤ p.1 ∧ p'.1 ∈ Icc (1 : ℝ) (stage (t + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2 - 1) ∨
      (p'.1 ∈ Icc (((stage (t + 1)).m : ℝ) + 1) ((stage (t + 1)).L - 1) ∧
        p'.2 = 5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2) := by
  obtain ⟨p', hp', he⟩ := pullback hXI hp
  obtain ⟨hn, hs⟩ := nums_spec (base planeHomeomorph) (t + 1)
  rw [hs] at he
  refine ⟨p', hp', ?_⟩
  rcases hn.decode (x := p.1) (y := p.2) hx hp'.1 he with ⟨h1, rfl, -⟩ | ⟨rfl, -⟩
  · left
    have hr : p.1 ∈ Icc ((stage t).m + 1 : ℝ) ((stage t).L - 1) := ⟨h1, (hx.bounds hn.hmL).2⟩
    exact ⟨h1, hn.run1 hr, rfl⟩
  · right
    exact ⟨hn.run2 hx, rfl⟩
