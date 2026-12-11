-- Prove2me | solution 1 for Cycbp.upper_even_all
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:21:50.004603+00:00
-- url     : https://prove2.me/submissions/665a20fa-5d94-4229-9d70-ceb0da41bf1a

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_5d.hex_48.Thm_Cycbp_comp_lift
import Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
import Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
import Theorems.hex_b8.hex_e8.Thm_Cycbp_reach_proc
import Theorems.hex_c8.hex_c6.Thm_Cycbp_orderk_le_even
import Theorems.hex_ce.hex_f8.Thm_Cycbp_bip_host_even
import Theorems.hex_6e.hex_a2.Thm_Cycbp_nonbip_host_even
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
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

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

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

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

theorem pathFn_reach {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {n : ℕ}
    {f : ℕ → V} {x y : V} (hf : IsPathFn H n f x y) : ∀ t, t < n → G.Reachable x (f t) := by
  intro t
  induction t with
  | zero => intro _; rw [hf.start]
  | succ t ih => intro ht; exact (ih (by omega)).trans (hH _ _ (hf.adj t (by omega)))

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem exists_pathFn_of_runTime_pos {k : ℕ} {H : SimpleGraph V} (hpos : 0 < runTime k H) :
    ∃ (R : ℕ → V) (a b : V), IsPathFn H k R a b := by
  by_contra hno
  have hstable : proc k H 0 = proc k H (0 + 1) := by
    rw [proc_succ, proc_zero]
    ext a b
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨-, hp⟩)
      · exact h
      · obtain ⟨R, hR⟩ := hp.exists_isPathFn
        exact absurd ⟨R, a, b, hR⟩ hno
  have := runTime_le hstable
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

/-- A graph on fewer than `k` vertices has no `k`-path. -/
theorem card_ge_of_hasKPath {V : Type u} [Fintype V] {G : SimpleGraph V} {x y : V}
    (h : HasKPath G k x y) : k ≤ Fintype.card V := by
  obtain ⟨f, hf⟩ := h.exists_isPathFn
  have := Fintype.card_le_of_injective (fun t : Fin k => f t.val)
    (fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e))
  simpa using this

/-- **The order-`k` bound**, for at most `k` vertices. -/
theorem runTime_le_of_card_le {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0)
    (G : SimpleGraph V) (hV : Fintype.card V ≤ k) : runTime k G ≤ k / 2 + 1 := by
  rcases Nat.lt_or_ge (Fintype.card V) k with hlt | hge
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨-, hp⟩)
        · exact h
        · have := card_ge_of_hasKPath hp
          omega
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  · exact orderk_le_even hk6 hke G (le_antisymm hV hge)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Upper half** (Theorem M', upper bound), every even `k ≥ 6`: every graph on `n` vertices has
running time at most `max(k/2 + 1, r(n,k))`. A pair joined in round `I + 1` lies in one component;
a component on at most `k` vertices has stopped (order-`k` theorem), a bipartite one has all its
cross pairs (Theorem B'), and any other one is complete. -/
theorem solution {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max (k / 2 + 1) (rE n k) := by
  classical
  obtain ⟨I, hIdef⟩ : ∃ I, I = max (k / 2 + 1) (rE n k) := ⟨_, rfl⟩
  have hI1 : k / 2 + 1 ≤ I := hIdef ▸ le_max_left _ _
  have hI2 : rE n k ≤ I := hIdef ▸ le_max_right _ _
  rw [← hIdef]
  apply runTime_le
  apply le_antisymm (proc_mono k G (Nat.le_succ I))
  intro x y h
  have hR1 := h
  rw [proc_succ] at h
  rcases h with h | ⟨hxy, hp⟩
  · exact h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  set S := Finset.univ.filter (G.Reachable x) with hSdef
  have hreachf := pathFn_reach (reach_proc (k := k) G I) hf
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
  have h1 : (proc k H (I + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    comp_lift G (fun z => z ∈ S) hSclosed (I + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
  suffices hH : (proc k H I).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from back I _ _ hH
  by_contra hno
  have hne : proc k H I ≠ proc k H (I + 1) := fun heq => hno (by rw [heq]; exact h1)
  have hlt : I < runTime k H := lt_runTime hne
  have hcard : Fintype.card {z // z ∈ S} = S.card := Fintype.card_coe S
  have hcardn : Fintype.card {z // z ∈ S} ≤ n := by
    rw [hcard]
    have := Finset.card_le_univ S
    simpa using this
  rcases (by omega : S.card ≤ k ∨ k + 1 ≤ S.card) with hS | hS
  · have := runTime_le_of_card_le hk (Nat.even_iff.mp heven) H (by rw [hcard]; exact hS)
    omega
  · have hS' : k + 1 ≤ Fintype.card {z // z ∈ S} := by rw [hcard]; exact hS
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
      have : Nonempty {z // z ∈ S} := ⟨⟨x, hxS⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : G.Reachable x u.1 := (Finset.mem_filter.mp u.2).2
      have hv : G.Reachable x v.1 := (Finset.mem_filter.mp v.2).2
      obtain ⟨wu⟩ := hu
      obtain ⟨wv⟩ := hv
      exact (lift _ _ wu hxS u.2).symm.trans (lift _ _ wv hxS v.2)
    have hpos : 0 < runTime k H := by omega
    obtain ⟨R, a, b, hR⟩ := exists_pathFn_of_runTime_pos hpos
    by_cases hcol : H.Colorable 2
    · obtain ⟨c2⟩ := hcol
      let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c2
      have hc := proc_coloring heven c (I + 1) _ _ h1
      have hmono : rE (Fintype.card {z // z ∈ S}) k ≤ rE n k :=
        Nat.clog_mono_right (k - 1) (by omega)
      exact hno (bip_host_even hk heven hconn hS' hR c (max_le (by omega) (by omega)) hc)
    · have htop := nonbip_host_even hk heven hconn hS' hR hcol hcardn (max_le hI1 hI2)
      exact hno (by
        rw [htop, top_adj]
        exact fun heq => hxy (congrArg Subtype.val heq))
