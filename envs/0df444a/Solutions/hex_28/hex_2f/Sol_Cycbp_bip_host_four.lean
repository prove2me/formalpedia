-- Prove2me | solution 1 for Cycbp.bip_host_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:35:37.773999+00:00
-- url     : https://prove2.me/submissions/5150b511-e1d1-4ce3-946a-ea19293142fe

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
import Theorems.hex_d4.hex_3a.Thm_Cycbp_adj_of_odd_path_four
import Theorems.hex_9a.hex_d6.Thm_Cycbp_exists_odd_walk_of_proc_adj
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem odd_length_iff_ne {G : SimpleGraph V} (c : G.Coloring Bool) {x y : V} (p : G.Walk x y) :
    Odd p.length ↔ c x ≠ c y := by
  rw [c.odd_length_iff_not_congr p]
  cases c x <;> cases c y <;> simp

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem isPathFn_getVert {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) {k : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ p.length + 1) : IsPathFn G k p.getVert x (p.getVert (k - 1)) :=
  ⟨hk, p.getVert_zero, rfl, fun i hi => p.adj_getVert_succ (by omega), fun i j hi hj e => by
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **K4.2(a), upper bound (bipartite graphs).** Every 2-colourable graph on `m` vertices has
`τ_4(G) ≤ ⌈log₃(m - 2)⌉`. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V) (hcol : G.Colorable 2) :
    runTime 4 G ≤ Nat.clog 3 (Fintype.card V - 2) := by
  classical
  obtain ⟨c2⟩ := hcol
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c2
  set j := Nat.clog 3 (Fintype.card V - 2) with hj
  have hpow : Fintype.card V - 2 ≤ 3 ^ j := Nat.le_pow_clog (by norm_num) _
  have hodd3 : 3 ^ j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ j)) (fun x y h => ?_)
  have hc := proc_coloring ⟨2, rfl⟩ c (j + 1) x y h
  obtain ⟨w, -⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G (j + 1) x y h
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hpodd : Odd p.length := (odd_length_iff_ne c p).mpr hc
  have hlt : p.length < Fintype.card V := hp.length_lt
  have hu := isPathFn_getVert p hp (k := p.length + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel, Walk.getVert_length] at hu
  obtain ⟨d, hd⟩ := hpodd
  exact adj_of_odd_path_four hu (by omega) (by omega)
