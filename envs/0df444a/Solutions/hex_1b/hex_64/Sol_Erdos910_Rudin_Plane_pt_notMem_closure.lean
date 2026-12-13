-- Prove2me | solution 1 for Erdos910.Rudin.Plane.pt_notMem_closure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:43.104847+00:00
-- url     : https://prove2.me/submissions/a8713acb-edde-4b4a-94a8-21745f468065

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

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

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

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
theorem solution (W : Section Q) (r : Fin 3) :
    pt (base planeHomeomorph) r ∉ closure W.carrier := by
  have hcl : IsClosed W.links := by
    rw [Section.links_eq]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((stage W.k).emb.cont.mono (box_subset_rect W subset_rfl subset_rfl))).isClosed
  have hsub : closure W.carrier ⊆ W.links :=
    closure_minimal (inter_subset_right.trans interior_subset) hcl
  intro h
  obtain ⟨l, hl, hlink⟩ := mem_iUnion₂.1 (hsub h)
  have := W.nobad l hl.1 hl.2
  rcases pt_cases (base planeHomeomorph) r with e | e | e <;> rw [e] at hlink
  · exact this.1 hlink
  · exact this.2.1 hlink
  · exact this.2.2 hlink
