-- Prove2me | solution 1 for IdentifyControl.theorem_4_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:41.673758+00:00
-- url     : https://prove2.me/submissions/bb98a6c2-7324-4572-b27e-8a369b3e4d52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Theorems.hex_2c.hex_de.Thm_IdentifyControl_vertex_cover_inapprox
import Theorems.hex_5b.hex_d2.Thm_IdentifyControl_Hub_ident_approx_to_vc

set_option autoImplicit false

open IdentifyControl

theorem theorem_4_4_main (hUGC : UGC) (hPNP : PneNP) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : STInst, I.G.toDigraph.IsDAG →
        ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
          ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
            (S.card : ℝ) ≤ (2 - ε) * S'.card := by
  rintro ε hε ⟨A, hA, hspec⟩
  exact vertex_cover_inapprox hUGC hPNP (ε / 2) (by linarith)
    (Hub.ident_approx_to_vc ε hε A hA hspec)

theorem solution (hUGC : UGC) (hPNP : PneNP) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : STInst, I.G.toDigraph.IsDAG →
        ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
          ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
            (S.card : ℝ) ≤ (2 - ε) * S'.card :=
  theorem_4_4_main hUGC hPNP
