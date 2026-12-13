-- Prove2me | solution 1 for Erdos910.Rudin.Plane.pullback
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:34:19.269054+00:00
-- url     : https://prove2.me/submissions/48d14afa-703d-4b46-90af-09ce3905ca8c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq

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

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    ∃ p' ∈ pre X (t + 1), stepOf (base planeHomeomorph) (t + 1) p' = p := by
  have h := hXI hp.2
  rw [I_eq (t + 1)] at h
  obtain ⟨p', hp'S, he⟩ := h
  have hp'r := Islice_subset_rect _ _ hp'S
  have hmap : stepOf (base planeHomeomorph) (t + 1) p' ∈ rect (stage t).L :=
    orect_subset_rect _ (stepOf_mapsTo _ (t + 1) hp'r)
  have he' : (stage t).φ (stepOf (base planeHomeomorph) (t + 1) p') = (stage t).φ p := by
    rw [← he, phi_succ _ (t + 1)]
    rfl
  refine ⟨p', ⟨hp'r, ?_⟩, (stage t).emb.inj hmap hp.1 he'⟩
  rw [he]
  exact hp.2
