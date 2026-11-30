-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.Supplement.neighborhood_offline_monochromatic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:02:54.995513+00:00
-- url     : https://prove2.me/submissions/8f4eccb2-bc80-44b4-8316-3a3c1b6627eb

import Definitions.hex_eb.hex_cd.Def_OnlineThreeColorBounds_LowerBound_Supplement_Graphs
set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound.Supplement
namespace OTCX31

theorem fin3_two (a u w : Fin 3) (hu : u ≠ a) (hw : w ≠ a) (huw : u ≠ w) :
    (decide (u = a + 1) = !decide (w = a + 1)) := by
  revert a u w; decide

theorem fin3_det (a u w : Fin 3) (hu : u ≠ a) (hw : w ≠ a)
    (h : decide (u = a + 1) = decide (w = a + 1)) : u = w := by
  revert a u w; decide

theorem m31 {V : Type*} (G : SimpleGraph V)
    (hG : G.Colorable 3) (v : V) :
    (G.induce (G.neighborSet v)).Colorable 2 ∧
      ∀ b : (G.induce (G.neighborSet v)).Coloring Bool, ∀ x : G.neighborSet v, ∀ i : Bool,
        OfflineMonochromatic G
          {y : V | ∃ hy : y ∈ G.neighborSet v,
            (G.induce (G.neighborSet v)).Reachable x ⟨y, hy⟩ ∧ b ⟨y, hy⟩ = i} := by
  have hne : ∀ (c : G.Coloring (Fin 3)) (u : G.neighborSet v), c u.1 ≠ c v := by
    intro c u h
    exact c.valid (G.adj_symm u.2) h
  refine ⟨?_, ?_⟩
  · obtain ⟨c⟩ := hG
    refine ⟨SimpleGraph.Coloring.mk (fun u => (⟨if c u.1 = c v + 1 then 0 else 1, by split_ifs <;> omega⟩ : Fin 2)) ?_⟩
    intro u w huw
    have h1 := hne c u; have h2 := hne c w
    have h3 : c u.1 ≠ c w.1 := c.valid huw
    have := fin3_two (c v) (c u.1) (c w.1) h1 h2 h3
    intro heq
    by_cases hu : c u.1 = c v + 1 <;> by_cases hw : c w.1 = c v + 1 <;> simp_all
  · intro b x i c y ⟨hy, hry, hby⟩ z ⟨hz, hrz, hbz⟩
    let H := G.induce (G.neighborSet v)
    let f : G.neighborSet v → Bool := fun u => decide (c u.1 = c v + 1)
    have hadj : ∀ u w : G.neighborSet v, H.Adj u w → f u = !f w := by
      intro u w huw
      exact fin3_two (c v) (c u.1) (c w.1) (hne c u) (hne c w) (c.valid huw)
    have hwalk : ∀ (u w : G.neighborSet v), H.Walk u w → (f u = f w ↔ b u = b w) := by
      intro u w p
      induction p with
      | nil => simp
      | cons hab p ih =>
        rename_i a a' w'
        have h1 := hadj _ _ hab
        have h2 : b a ≠ b a' := b.valid hab
        cases hfa : f a <;> cases hfa' : f a' <;> cases hba : b a <;> cases hba' : b a' <;>
          simp_all
    obtain ⟨py⟩ := hry
    obtain ⟨pz⟩ := hrz
    have e1 := hwalk _ _ py
    have e2 := hwalk _ _ pz
    have hfyz : f ⟨y, hy⟩ = f ⟨z, hz⟩ := by
      cases hfx : f x <;> cases hfy : f ⟨y, hy⟩ <;> cases hfz : f ⟨z, hz⟩ <;>
        cases hbx : b x <;> simp_all
    exact fin3_det (c v) (c y) (c z) (hne c ⟨y, hy⟩) (hne c ⟨z, hz⟩) hfyz

end OTCX31
end OnlineThreeColorBounds.LowerBound.Supplement

open OnlineThreeColorBounds.LowerBound.Supplement in
theorem solution {V : Type*} (G : SimpleGraph V)
    (hG : G.Colorable 3) (v : V) :
    (G.induce (G.neighborSet v)).Colorable 2 ∧
      ∀ b : (G.induce (G.neighborSet v)).Coloring Bool, ∀ x : G.neighborSet v, ∀ i : Bool,
        OfflineMonochromatic G
          {y : V | ∃ hy : y ∈ G.neighborSet v,
            (G.induce (G.neighborSet v)).Reachable x ⟨y, hy⟩ ∧ b ⟨y, hy⟩ = i} :=
  OnlineThreeColorBounds.LowerBound.Supplement.OTCX31.m31 G hG v
