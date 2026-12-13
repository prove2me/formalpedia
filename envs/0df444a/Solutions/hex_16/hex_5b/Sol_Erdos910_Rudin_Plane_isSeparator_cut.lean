-- Prove2me | solution 1 for Erdos910.Rudin.Plane.isSeparator_cut
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.511852+00:00
-- url     : https://prove2.me/submissions/3b05a7ef-8541-4206-9925-846cccfe32b3

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation
import Theorems.hex_ed.hex_0c.Thm_Erdos910_Rudin_isSeparator_iff
import Theorems.hex_6a.hex_42.Thm_Erdos910_Rudin_RudinSeq_abc_mem_I
import Theorems.hex_a0.hex_10.Thm_Erdos910_Rudin_Chains_Stage_not_isPreconnected_diff_cut

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem type_mod (N : ℕ) : (Q.Γ (3 * N)).IsType Q.a Q.b Q.c ∧
    (Q.Γ (3 * N + 1)).IsType Q.b Q.c Q.a ∧ (Q.Γ (3 * N + 2)).IsType Q.c Q.a Q.b := by
  have h0 := Q.type (3 * N)
  have h1 := Q.type (3 * N + 1)
  have h2 := Q.type (3 * N + 2)
  unfold CycType at h0 h1 h2
  rw [show 3 * N % 3 = 0 by omega] at h0
  rw [show (3 * N + 1) % 3 = 1 by omega] at h1
  rw [show (3 * N + 2) % 3 = 2 by omega] at h2
  exact ⟨h0, h1, h2⟩

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

end RudinSeq

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

theorem Stage.isCompact_image {S : Stage E} {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (hsr : s ⊆ rect S.L) : IsCompact (S.φ '' s) :=
  hs.image_of_continuousOn (S.emb.cont.mono hsr)

theorem Stage.isClosed_cut (S : Stage E) {x₀ : ℝ} (h0 : 0 ≤ x₀) (hL : x₀ ≤ S.L) :
    IsClosed (S.cut x₀) :=
  (Stage.isCompact_image (isCompact_singleton.prod isCompact_Icc)
    (prod_mono (singleton_subset_iff.2 ⟨h0, hL⟩) subset_rfl)).isClosed

end Chains

namespace Plane

open Chains

end Plane

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
theorem solution {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < (stage 0).L) :
    IsSeparator Q.I (Q.I ∩ (stage 0).cut x₀) := by
  have hL : 1 ≤ (stage 0).L := by have := (stage 0).lt; omega
  have hIs : Q.I ⊆ (stage 0).φ '' rect (stage 0).L := by
    rw [← star_toChain (stage 0).emb hL]
    exact Q.I_subset_star 0
  rw [isSeparator_iff]
  refine ⟨Q.isCompact_I.isClosed.inter ((stage 0).isClosed_cut (by linarith) (by linarith)),
    inter_subset_left, ?_⟩
  obtain ⟨ha, -, hc⟩ := Q.abc_mem_I
  rcases ((Q.type_mod 0).1).ends with ⟨ha0, hc1⟩ | ⟨hc0, ha1⟩
  · exact (stage 0).not_isPreconnected_diff_cut hIs h1 h2 ha ha0 hc hc1
  · exact (stage 0).not_isPreconnected_diff_cut hIs h1 h2 hc hc0 ha ha1
