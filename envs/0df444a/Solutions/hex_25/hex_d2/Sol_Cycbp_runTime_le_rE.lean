-- Prove2me | solution 1 for Cycbp.runTime_le_rE
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:51:15.047865+00:00
-- url     : https://prove2.me/submissions/98bcc227-ee34-4294-9d62-9b2bb2d041a6

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_5d.hex_48.Thm_Cycbp_comp_lift
import Theorems.hex_b5.hex_48.Thm_Cycbp_runTime_le_choose
import Theorems.hex_55.hex_7b.Thm_Cycbp_adj_rE_bip
import Theorems.hex_3b.hex_7a.Thm_Cycbp_adj_rE_nonbip
import Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card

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

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

theorem pset_card {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) : (pset n f).card = n := by
  unfold pset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hf.inj i j hi hj e

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem step_le_step {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) : step k G ≤ step k H := by
  intro x y hxy
  rcases hxy with hG | ⟨hne, hp⟩
  · exact Or.inl (h hG)
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    exact Or.inr ⟨hne, (hf.mono h).hasKPath⟩

/-- **(Mono).** `G ≤ H` implies `G_i ≤ H_i` for every `i`. -/
theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [proc_succ, proc_succ]; exact step_le_step ih

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

/-- **(Comp), part 1.** The process never joins two components. -/
theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w

theorem pathFn_reach {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {n : ℕ}
    {f : ℕ → V} {x y : V} (hf : IsPathFn H n f x y) : ∀ t, t < n → G.Reachable x (f t) := by
  intro t
  induction t with
  | zero => intro _; rw [hf.start]
  | succ t ih => intro ht; exact (ih (by omega)).trans (hH _ _ (hf.adj t (by omega)))

end Cycbp

open Cycbp
open SimpleGraph

theorem solution (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), runTime k G ≤ rE n k := by
  classical
  obtain ⟨N2, hN2⟩ := adj_rE_bip k hk heven
  obtain ⟨N3, hN3⟩ := adj_rE_nonbip k hk heven
  refine ⟨max ((k - 1) ^ (k.choose 2) + 5) (max N2 N3), ?_⟩
  intro n hn G
  have hn0 : (k - 1) ^ (k.choose 2) + 5 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set R := rE n k with hRdef
  -- the crude bound C(k,2) < R
  have hT0 : k.choose 2 < R := by
    rw [hRdef, rE, Nat.lt_clog_iff_pow_lt (by omega)]
    have h1 : 5 * k ≤ k ^ 2 + 4 := by nlinarith
    omega
  apply runTime_le
  apply le_antisymm (proc_mono k G (Nat.le_succ R))
  intro x y h
  have hR1 := h
  rw [proc_succ] at h
  rcases h with h | ⟨hxy, hp⟩
  · exact h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  set S := Finset.univ.filter (G.Reachable x) with hSdef
  have hreachf := pathFn_reach (reach_proc (k := k) G R) hf
  have hfS : ∀ t, t < k → f t ∈ S := fun t ht => by
    rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hreachf t ht⟩
  have hSk : k ≤ S.card := by
    rw [← pset_card hf]
    exact Finset.card_le_card (fun z hz => by obtain ⟨t, ht, rfl⟩ := mem_pset.mp hz; exact hfS t ht)
  have hxS : x ∈ S := by rw [← hf.start]; exact hfS 0 hf.pos
  have hyS : y ∈ S := by rw [← hf.stop]; exact hfS _ (by have := hf.pos; omega)
  have hSclosed : ∀ a b, a ∈ S → G.Reachable a b → b ∈ S := fun a b ha hab => by
    rw [hSdef, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2.trans hab⟩
  let e := Function.Embedding.subtype (fun z => z ∈ S)
  set H := G.comap e with hHdef
  have back : ∀ i (a b : {z // z ∈ S}), (proc k H i).Adj a b → (proc k G i).Adj a b := by
    intro i a b hab
    have hle := proc_le_proc (k := k) (map_comap_le e G) i
    rw [proc_map] at hle
    exact hle ((SimpleGraph.map_adj e _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  have h1 : (proc k H (R + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    comp_lift G (fun z => z ∈ S) hSclosed (R + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
  suffices hH : (proc k H R).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from back R _ _ hH
  by_contra hno
  have hne : proc k H R ≠ proc k H (R + 1) := fun heq => hno (by rw [heq]; exact h1)
  have hlt : R < runTime k H := lt_runTime hne
  have hcard : Fintype.card {z // z ∈ S} = S.card := Fintype.card_coe S
  have hcardn : Fintype.card {z // z ∈ S} ≤ n := by
    rw [hcard]
    have := Finset.card_le_univ S
    simpa using this
  rcases (by omega : S.card ≤ k ∨ k + 1 ≤ S.card) with hS | hS
  · -- small component: crude bound
    have hsm := runTime_le_choose k H
    rw [hcard] at hsm
    have := Nat.choose_le_choose 2 hS
    omega
  · -- large component
    have hS' : k + 1 ≤ Fintype.card {z // z ∈ S} := by rw [hcard]; exact hS
    have lift : ∀ (a b : Fin n) (w : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact Reachable.refl _
      | cons hadj w ih =>
        intro ha hb
        have hc := hSclosed _ _ ha hadj.reachable
        exact (Adj.reachable (show H.Adj ⟨_, ha⟩ ⟨_, hc⟩ from hadj)).trans (ih hc hb)
    have hconn : H.Connected := by
      haveI : Nonempty {z // z ∈ S} := ⟨⟨x, hxS⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : G.Reachable x u.1 := (Finset.mem_filter.mp u.2).2
      have hv : G.Reachable x v.1 := (Finset.mem_filter.mp v.2).2
      obtain ⟨wu⟩ := hu
      obtain ⟨wv⟩ := hv
      exact (lift _ _ wu hxS u.2).symm.trans (lift _ _ wv hxS v.2)
    have hpos : 0 < runTime k H := by omega
    by_cases hcol : H.Colorable 2
    · obtain ⟨c2⟩ := hcol
      let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c2
      have hc := proc_coloring heven c (R + 1) _ _ h1
      exact hno (hN2 n hn2 {z // z ∈ S} H hcardn hconn hS' hpos c _ _ hc)
    · exact hno (hN3 n hn3 {z // z ∈ S} H hcardn hconn hS' hpos hcol _ _
        (fun heq => hxy (congrArg Subtype.val heq)))
