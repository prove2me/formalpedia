-- Prove2me | solution 1 for DynApproxIdx.Main.errata_light_child_halving
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:56:52.842329+00:00
-- url     : https://prove2.me/submissions/19badec9-6622-40af-b71a-83b3425de969

import Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.MajorityReference

private theorem nodes (keys : List Word) (c : ℕ) (s : Word) :
    (child c keys).count s=keys.count (c::s) := by
  induction keys with
  | nil => simp [child]
  | cons w keys ih =>
    cases w with
    | nil => simpa [child] using ih
    | cons x xs =>
      by_cases h : c=x
      · subst x
        by_cases e : xs=s <;> simp [child,e,ih] at *
      · simpa [child,List.count_cons,h,Ne.symm h] using ih

private theorem following (keys : List Word) (p s : Word) :
    (follow keys p).count s = keys.count (p++s) := by
  induction p generalizing keys with
  | nil => rfl
  | cons x p ih => rw [follow,ih,nodes];rfl

private theorem two (keys : List Word) (c d : ℕ) (ne : c≠d) :
    (child c keys).length + (child d keys).length ≤ keys.length := by
  induction keys with
  | nil => simp [child]
  | cons w keys ih =>
    cases w with
    | nil => exact ih.trans (Nat.le_succ _)
    | cons x xs =>
      by_cases h : c=x <;> by_cases q : d=x <;>
        simp_all only [child,List.filterMap_cons,if_true,if_false,List.length_cons] <;> omega

private theorem get_child (keys : List Word) (c : ℕ) :
    (child c keys).length ≤ keys.length := List.length_filterMap_le _ _

private theorem choose_light (keys : List Word) (c : ℕ) (ne : choose keys ≠ some c) :
    2*(child c keys).length ≤ keys.length := by
  by_contra! h
  have non : (child c keys) ≠ [] := by intro e;rw [e] at h;simp at h
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ non
  have positive : 0 < keys.count (c::s) := by rw [←nodes];exact List.count_pos_iff.mpr hs
  have mem : c∈keys.filterMap List.head? := List.mem_filterMap.mpr
    ⟨c::s,List.count_pos_iff.mp positive,rfl⟩
  cases eq : choose keys with
  | none =>
    change List.find? _ _ = none at eq
    have := List.find?_eq_none.mp eq c mem
    simp [h] at this
  | some d =>
    have diff : c≠d := by rintro rfl;exact ne eq
    have hd := List.find?_some eq
    change decide (keys.length < 2*(child d keys).length)=true at hd
    have l := of_decide_eq_true hd
    have := two keys c d diff
    omega

private theorem shorter (keys : List Word) (f c : ℕ) (maxlen : ∀ s∈keys, s.length≤f+1) :
    ∀ s∈child c keys, s.length≤f := by
  intro s hs
  have count := List.count_pos_iff.mpr hs
  rw [nodes] at count
  have le := maxlen (c::s) (List.count_pos_iff.mp count)
  simpa using le

private theorem half (f : ℕ) (keys : List Word) (p : Word)
    (bound : ∀ s∈keys, s.length ≤ f) (non : lcp (path f keys) p < p.length) :
    2*(follow keys (p.take (lcp (path f keys) p+1))).length ≤ keys.length := by
  induction f generalizing keys p with
  | zero =>
    cases p with
    | nil => simp at non
    | cons x ps =>
      have empty : child x keys=[] := by
        by_contra h
        obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ h
        have hits := List.count_pos_iff.mpr hs
        rw [nodes] at hits
        have le := bound _ (List.count_pos_iff.mp hits)
        simp at le
      simp [path,lcp,follow,empty]
  | succ f ih =>
    cases p with
    | nil => simp at non
    | cons x ps =>
      cases eq : choose keys with
      | none =>
        simpa [path,eq,lcp,follow] using choose_light keys x (by simp [eq])
      | some c =>
        by_cases h : c=x
        · subst x
          simp [path,eq,lcp,Nat.add_comm 1] at non ⊢
          exact (ih (child c keys) ps (shorter keys f c bound) non).trans (get_child ..)
        · simpa [path,eq,lcp,h,follow] using choose_light keys x (by simp [eq,h])

private theorem height_bound (keys : List Word) : ∀ s∈keys, s.length ≤ height keys := by
  induction keys with
  | nil => simp
  | cons w keys ih =>
    intro s h
    rcases List.mem_cons.mp h with rfl|hs
    · exact le_max_left _ _
    · exact (ih _ hs).trans (le_max_right _ _)

theorem solution (keys : List Word) :
    (∀ p s, (follow keys p).count s = keys.count (p++s)) ∧
    ∀ p : Word, lcp (heavy keys) p < p.length →
      2*(offChild keys p).length ≤ keys.length := by
  exact ⟨following keys,fun p n => half _ _ p (height_bound keys) n⟩
