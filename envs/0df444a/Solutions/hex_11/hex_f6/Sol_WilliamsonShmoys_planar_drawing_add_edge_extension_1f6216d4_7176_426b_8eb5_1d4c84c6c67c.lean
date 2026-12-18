-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_add_edge_extension_1f6216d4_7176_426b_8eb5_1d4c84c6c67c
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:39:10.58125+00:00
-- url     : https://prove2.me/submissions/4a828ec1-c5bb-44bb-a35a-2d712063dce9

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem solution :
    ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
      (G : SimpleGraph V)
      (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G)
      (hnotconn : ¬ G.Connected),
      ∃ K : SimpleGraph V,
        G ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
          G.edgeSet.ncard < K.edgeSet.ncard) := by
  intro hclaim
  let G : SimpleGraph Empty := ⊥
  have hdraw : WilliamsonShmoys.HasPlanarDrawingOn G := by
    refine ⟨fun v => v.elim, fun u v t => u.elim, ?_, ?_, ?_⟩
    · intro x; exact x.elim
    · intro u; exact u.elim
    · intro u; exact u.elim
  have hnotconn : ¬ G.Connected := by
    intro hc
    exact hc.nonempty.elim (fun x => x.elim)
  obtain ⟨K, -, -, hlt⟩ := hclaim G hdraw hnotconn
  have hG0 : G.edgeSet.ncard = 0 := by
    have h : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => exact x.elim
    rw [h]; simp
  have hK0 : K.edgeSet.ncard = 0 := by
    have h : K.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y => exact x.elim
    rw [h]; simp
  omega
