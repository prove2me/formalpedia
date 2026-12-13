-- Prove2me | solution 1 for Erdos910.Rudin.Plane.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:49:40.084979+00:00
-- url     : https://prove2.me/submissions/d96e22ec-13fb-49ed-b453-653b5f0dd5b2

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_97.hex_ee.Thm_Erdos910_Rudin_Plane_exists_strip_forall_meets
import Theorems.hex_e9.hex_20.Thm_Erdos910_Rudin_Plane_strip_mem_G
import Theorems.hex_ee.hex_57.Thm_Erdos910_Rudin_Plane_exists_disjoint_strips

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.refl (U : Section Q) : U.IsStrip U := ⟨subset_rfl, subset_rfl⟩

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.RudinSeq.Section(IsStrip)
theorem solution {S K : Set E} {V : Section Q} (hKV : K ⊆ V.carrier)
    (hstrip : ∀ X : Section Q, X.IsStrip V →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K ∩ S = ∅) :
    Q.ShrinksAway S K := by
  intro U hU
  obtain ⟨n, Vs, hVs, -, hcov, hP⟩ := exists_disjoint_strips U V
  have key : ∀ t ≤ n, ∃ W : Section Q, W ∈ Q.G S ∧ W.IsStrip U ∧
      ∀ m : Fin n, (m : ℕ) < t → W.carrier ∩ (Vs m).carrier ∩ K ∩ S = ∅ := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨U, hU, IsStrip.refl U, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨W, hWG, hWU, hW⟩ := ih (by omega)
      set m₀ : Fin n := ⟨t, by omega⟩ with hm₀
      have step : ∃ W' : Section Q, W' ∈ Q.G S ∧ W'.IsStrip W ∧
          W'.carrier ∩ (Vs m₀).carrier ∩ K ∩ S = ∅ := by
        by_cases hm : (W.carrier ∩ (Vs m₀).carrier).Nonempty
        · obtain ⟨X, hXV, hX⟩ := exists_strip_forall_meets (Vs m₀) W (by rwa [inter_comm])
          obtain ⟨Y, hYX, hY⟩ := hstrip X (hXV.trans (hVs m₀))
          obtain ⟨Z, hZW, hZ⟩ := exists_strip_forall_meets W Y (by
            obtain ⟨p, hp⟩ := hX Y hYX
            exact ⟨p, hp.2, hp.1⟩)
          refine ⟨Z, strip_mem_G hWG hZW, hZW, ?_⟩
          rw [hP m₀ Y Z (hYX.trans hXV) (hZW.trans hWU) hZ]
          exact subset_empty_iff.1 fun x hx => hY.subset ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
        · refine ⟨W, hWG, IsStrip.refl W, ?_⟩
          rw [not_nonempty_iff_eq_empty.1 hm, empty_inter, empty_inter]
      obtain ⟨W', hW'G, hW'W, hW'⟩ := step
      refine ⟨W', hW'G, hW'W.trans hWU, fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
      · exact subset_empty_iff.1 fun x hx =>
          (hW m hm).subset ⟨⟨⟨hW'W.1 hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, hx.2⟩
      · have : m = m₀ := Fin.ext hm
        rw [this]
        exact hW'
  obtain ⟨W, hWG, hWU, hW⟩ := key n le_rfl
  refine ⟨W, hWG, hWU.1, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hxS, hxW⟩ hxK
  obtain ⟨m, hxm⟩ := mem_iUnion.1 (hcov ⟨hWU.1 hxW, hKV hxK⟩)
  have hx : x ∈ W.carrier ∩ (Vs m).carrier ∩ K ∩ S := ⟨⟨⟨hxW, hxm⟩, hxK⟩, hxS⟩
  rw [hW m m.2] at hx
  exact hx
