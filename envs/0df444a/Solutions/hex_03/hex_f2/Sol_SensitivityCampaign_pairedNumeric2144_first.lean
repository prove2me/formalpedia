-- Prove2me | solution 1 for SensitivityCampaign.pairedNumeric2144_first
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T10:23:53.56113+00:00
-- url     : https://prove2.me/submissions/b21b7aec-07dc-4d96-8396-0297b4fee593

import Definitions.hex_80.hex_fd.Def_SensitivityPairedCertificate2144
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lean214.Numeric

theorem p2m_first_of_allN {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem p2m_first_le_foldMax {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    a ≤ xs.foldl (fun s x => max s (f x)) a ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun s x => max s (f x)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hb, hx⟩ := ih (max a (f x))
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · exact Nat.le_trans (Nat.le_max_left ..) hb
    · intro y hy
      rcases hy with heq | hs
      · subst y; exact Nat.le_trans (Nat.le_max_right ..) hb
      · exact hx y hs
theorem p2m_first_le_maxN {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ maxN n f :=
  (p2m_first_le_foldMax (List.range n) f 0).2 i (List.mem_range.mpr hi)

end Lean214.Numeric

namespace Lean214.Numeric

theorem p2m_first_sum_affine (s : List WeightedHead) (den slope intercept : Int)
    (h : ∀ v ∈ s, den*v.surplus ≤ intercept + slope*(v.degree : Int)) :
    den * totalSurplus s ≤ (s.length : Int)*intercept + slope*totalDegree s := by
  induction s with
  | nil => simp [totalSurplus, totalDegree]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [totalSurplus, totalDegree, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
      Int.mul_add, Int.one_mul] at *
    omega
theorem p2m_first_affine_tournament_bound (guards own : List WeightedHead)
    (den : Nat) (slope cG cP base limit : Int) (hd : 0 < den)
    (hg : ∀ v ∈ guards, (den : Int)*v.surplus ≤ cG + slope*(v.degree : Int))
    (hp : ∀ v ∈ own, (den : Int)*v.surplus ≤ cP + slope*(v.degree : Int))
    (ht : totalDegree guards + totalDegree own = (tri (guards.length + own.length) : Int))
    (hv : (den : Int)*base + slope*(tri (guards.length + own.length) : Int) +
      (guards.length : Int)*cG + (own.length : Int)*cP < (den : Int)*(limit+1)) :
    base + totalSurplus guards + totalSurplus own ≤ limit := by
  have A := p2m_first_sum_affine guards (den : Int) slope cG hg
  have B := p2m_first_sum_affine own (den : Int) slope cP hp
  rw [← ht, Int.mul_add] at hv
  have hscaled : (den : Int)*(base+totalSurplus guards+totalSurplus own) < (den : Int)*(limit+1) := by
    simp only [Int.mul_add] at hv ⊢
    omega
  by_cases hn : base + totalSurplus guards + totalSurplus own ≤ limit
  · exact hn
  have hd' : (0 : Int) ≤ den := by omega
  have hrev := Int.mul_le_mul_of_nonneg_left (show limit+1 ≤ base+totalSurplus guards+totalSurplus own by omega) hd'
  omega

end Lean214.Numeric

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_max_some_le {xs : List Int} {x : Int} (hx : x ∈ xs) :
    ∃ y ∈ xs.max?, x ≤ y := by
  cases H : xs.max? with
  | none =>
    have h := List.max?_eq_none_iff.mp H
    simp [h] at hx
  | some y => exact ⟨y, by simp, (List.max?_eq_some_iff.mp H).2 x hx⟩
theorem p2m_first_markedFit_degreePrice {p : PairedFees} {m u n0 : Nat} {b : Bool} {v : HeadToken}
    (hv : markedFit p m u n0 b v) :
    ∃ z : Int, (v.degree,z) ∈ degreePrices p m u n0 b ∧ markedTokenScore p m u b v ≤ z := by
  let o := v.degree
  let k := v.failures-v.degree
  have ho : o ∈ List.range (min (m+u-1) (p.q+(if b then 1 else 0))+1) := by
    exact List.mem_range.mpr (Nat.succ_le_succ (le_min hv.1 hv.2.1))
  have hd := hv.2.2.1
  have hq := hv.2.2.2.1
  have hk : k ∈ List.range (p.q+2-o) := List.mem_range.mpr (by dsimp [k,o]; omega)
  have eq : (⟨o,o+k⟩ : HeadToken) = v := by
    cases v with
    | mk o' d' =>
      change o' ≤ d' at hd
      change HeadToken.mk o' (o'+(d'-o')) = _
      rw [Nat.add_sub_of_le hd]
  let sc := (List.range (p.q+2-o)).filterMap fun j =>
    let w : HeadToken := ⟨o,o+j⟩
    if markedFit p m u n0 b w then some (markedTokenScore p m u b w) else none
  have mem : markedTokenScore p m u b v ∈ sc :=
    List.mem_filterMap.mpr ⟨k,hk,by
      change (if markedFit p m u n0 b ⟨o,o+k⟩ then
        some (markedTokenScore p m u b ⟨o,o+k⟩) else none) = _
      rw [eq, if_pos hv]⟩
  obtain ⟨z,hz,hv⟩ := p2m_first_max_some_le mem
  have he : sc.max? = some z := hz
  refine ⟨z, List.mem_filterMap.mpr ⟨o,ho,?_⟩, hv⟩
  change sc.max?.map (o, ·) = some (v.degree,z)
  rw [he]
  rfl
private theorem p2m_first_getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by
  simp [Array.getD,hi]
theorem p2m_first_degreeConvolution_le (cap : Nat) (opts : Bool → List (Nat × Int))
    (s : List (Bool × WeightedHead))
    (hs : ∀ b v, (b,v) ∈ s → ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z)
    (hcap : (s.map fun k => k.2.degree).sum < cap) :
    ∃ y ∈ (degreeConvolution cap opts (s.map Prod.fst)).getD
        ((s.map fun k => k.2.degree).sum) none,
      (s.map fun k => k.2.surplus).sum ≤ y := by
  induction s with
  | nil =>
    refine ⟨0,?_,le_rfl⟩
    simp only [List.map_nil,List.sum_nil,degreeConvolution,Option.mem_def]
    rw [p2m_first_getD_ofFn _ _ (by simpa using hcap)]
    simp
  | cons p ps ih =>
    let k := (ps.map fun k => k.2.degree).sum
    have hpk : p.2.degree+k < cap := hcap
    have hks : k < cap := by omega
    have hLe : p.2.degree ≤ p.2.degree+k := by omega
    obtain ⟨v,hv,hvv⟩ := hs p.1 p.2 (by cases p; simp)
    obtain ⟨z,hz,hzz⟩ := ih (fun b v hv => hs b v (by simp [hv])) hks
    have hze : (degreeConvolution cap opts (ps.map Prod.fst)).getD k none = some z := hz
    have cand :
        v+z ∈ ((opts p.1).filterMap fun (o,w) =>
          if o ≤ p.2.degree+k then
            ((degreeConvolution cap opts (ps.map Prod.fst)).getD (p.2.degree+k-o) none).map (w+·)
          else none) := by
      refine List.mem_filterMap.mpr ⟨(p.2.degree,v),hv,?_⟩
      simp only [if_pos hLe, show p.2.degree+k-p.2.degree=k by omega, hze, Option.map_some]
    obtain ⟨y,hy,hy'⟩ := p2m_first_max_some_le cand
    refine ⟨y,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,degreeConvolution,Option.mem_def]
      rw [p2m_first_getD_ofFn _ _ hpk]
      exact hy
    · simp only [List.map_cons,List.sum_cons]
      omega
theorem p2m_first_independentMaximum_le (opts : List (Nat × Int)) (ws : List WeightedHead)
    (h : ∀ v ∈ ws, ∃ z : Int, (v.degree,z) ∈ opts ∧ v.surplus ≤ z) :
    ∃ z ∈ independentMaximum opts ws.length, totalSurplus ws ≤ z := by
  cases ws with
  | nil => exact ⟨0,rfl,by simp [totalSurplus]⟩
  | cons w ws =>
    obtain ⟨z,hz,_⟩ := h w (by simp)
    have hm : z ∈ opts.map Prod.snd := List.mem_map.mpr ⟨(w.degree,z),hz,rfl⟩
    obtain ⟨hi,hhi,_⟩ := p2m_first_max_some_le hm
    have E : (opts.map Prod.snd).max? = some hi := hhi
    refine ⟨((w::ws).length : Int)*hi,?_,?_⟩
    · simp [Option.mem_def,independentMaximum,E]
    · have H (v : WeightedHead) (hv : v ∈ w::ws) :
          (1 : Int)*v.surplus ≤ hi + 0*(v.degree : Int) := by
        obtain ⟨y,hy,hv⟩ := h v hv
        have hb := (List.max?_eq_some_iff.mp E).2 y
          (List.mem_map.mpr ⟨(v.degree,y),hy,rfl⟩)
        simpa using hv.trans hb
      simpa using p2m_first_sum_affine (w::ws) 1 0 hi H
theorem p2m_first_markedOK_empty {p : PairedFees} {bound : Nat} (h : markedOK p bound = true) :
    markedEmpty p ≤ bound := by
  unfold markedOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
theorem p2m_first_markedOK_bound {p : PairedFees} {bound : Nat} (H : markedOK p bound = true)
    (gs ps : List HeadToken) (n0 : Nat)
    (hm : gs.length < 2*p.q+4) (hu : ps.length < 2*p.q+2)
    (hshape : feasibleShape p.q gs.length ps.length = true) (hpos : gs.length+ps.length ≠ 0)
    (hn0 : n0 ≤ p.K)
    (hdeg : (gs.map HeadToken.degree).sum + (ps.map HeadToken.degree).sum =
      tri (gs.length+ps.length))
    (hg : ∀ v ∈ gs, markedFit p gs.length ps.length n0 true v)
    (hp : ∀ v ∈ ps, markedFit p gs.length ps.length n0 false v) :
    markedBase p gs.length n0 +
      (gs.map (markedTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ (bound : Int) := by
  let G := gs.map fun v => (true, (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead))
  let P := ps.map fun v => (false, (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead))
  let cap := tri (gs.length+ps.length)+1
  let opts (b : Bool) := degreePrices p gs.length ps.length n0 b
  have ho (b : Bool) (v : WeightedHead) (hmem : (b,v) ∈ G ++ P) :
      ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z := by
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact p2m_first_markedFit_degreePrice (hg w hw)
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact p2m_first_markedFit_degreePrice (hp w hw)
  by_cases quick : markedQuickOK p bound gs.length ps.length n0 = true
  · let gW := gs.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead)
    let pW := ps.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead)
    have ng (v : WeightedHead) (hv : v ∈ gW) : ∃ z : Int,
        (v.degree,z) ∈ opts true ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact p2m_first_markedFit_degreePrice (hg w hw)
    have np (v : WeightedHead) (hv : v ∈ pW) : ∃ z : Int,
        (v.degree,z) ∈ opts false ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact p2m_first_markedFit_degreePrice (hp w hw)
    obtain ⟨g,hg',hl⟩ := p2m_first_independentMaximum_le (opts true) gW ng
    obtain ⟨u,hu',hr⟩ := p2m_first_independentMaximum_le (opts false) pW np
    have eg : independentMaximum (opts true) gs.length = some g := by
      simpa [gW,Option.mem_def] using hg'
    have ep : independentMaximum (opts false) ps.length = some u := by
      simpa [pW,Option.mem_def] using hu'
    have lim : markedBase p gs.length n0 + g + u ≤ (bound : Int) := by
      unfold markedQuickOK at quick
      change (match independentMaximum (opts true) gs.length,
        independentMaximum (opts false) ps.length with
        | some g, some u => decide (markedBase p gs.length n0 + g + u ≤ (bound : Int))
        | _, _ => true) = true at quick
      rw [eg,ep] at quick
      exact of_decide_eq_true quick
    simpa [gW,pW,totalSurplus,List.map_map,Function.comp_def] using
      (show markedBase p gs.length n0 + totalSurplus gW + totalSurplus pW ≤ (bound : Int) by omega)
  have hd : ((G++P).map fun k => k.2.degree).sum = tri (gs.length+ps.length) := by
    simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hdeg
  have hc : ((G++P).map fun k => k.2.degree).sum < cap := by
    rw [hd]; exact Nat.lt_succ_self _
  obtain ⟨z,hz,hs⟩ := p2m_first_degreeConvolution_le cap opts (G++P) ho hc
  have hmap : (G++P).map Prod.fst = List.replicate gs.length true ++ List.replicate ps.length false := by
    simp [G,P,List.map_append,Function.comp_def]
  have hopt : (fun b => if b then opts true else opts false) = opts := by
    funext b; cases b <;> rfl
  have hz' : markedMaximum p gs.length ps.length n0 = some z := by
    unfold markedMaximum
    change (degreeConvolution cap (fun b => if b then opts true else opts false)
      (List.replicate gs.length true ++ List.replicate ps.length false)).getD (cap-1) none = some z
    rw [hopt,← hmap, show cap-1 = tri (gs.length+ps.length) by simp [cap], ← hd]
    exact hz
  have checks : markedBase p gs.length n0 + z ≤ (bound : Int) := by
    unfold markedOK at H
    simp only [Bool.and_eq_true] at H
    have C := p2m_first_of_allN (p2m_first_of_allN (p2m_first_of_allN H.2 hm) hu) (by omega : n0 < p.K+1)
    have hn : ¬ (gs = [] ∧ ps = []) := by
      rintro ⟨rfl,rfl⟩; exact hpos rfl
    have qq : markedQuickOK p bound gs.length ps.length n0 = false := Bool.eq_false_iff.mpr quick
    simpa [hn,hshape,hz',qq] using C
  have hs' : (gs.map (markedTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ z := by
    simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hs
  omega

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

theorem p2m_first_markedOK_of_cases {p : PairedFees} {bound : Nat}
    (empty : markedEmpty p ≤ bound)
    (h : ∀ m < 2*p.q+4, ∀ u < 2*p.q+2, ∀ n ≤ p.K, markedCase p bound m u n = true) :
    markedOK p bound = true := by
  unfold markedOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨empty,?_⟩
  unfold allN
  apply List.all_eq_true.mpr
  intro m hm
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro n hn
  exact h m (List.mem_range.mp hm) u (List.mem_range.mp hu) n
    (Nat.le_of_lt_succ (List.mem_range.mp hn))
theorem p2m_first_degreePrices_small_low {p : PairedFees} (m u : Nat) (b : Bool) {n : Nat} (hn : n ≤ p.J) :
    degreePrices p m u n b = degreePrices p m u p.J b := by
  unfold degreePrices
  congr 1
  funext o
  dsimp only
  apply congrArg (fun s : List Int => s.max?.map (o, ·))
  congr 1
  funext k
  let v : HeadToken := ⟨o,o+k⟩
  have E : markedFit p m u n b v ↔ markedFit p m u p.J b v := by
    unfold markedFit
    simp [show n ≤ p.J+(v.failures-v.degree) by omega]
  by_cases H : markedFit p m u n b v
  · rw [if_pos (show markedFit p m u n b ⟨o,o+k⟩ from H),
        if_pos (show markedFit p m u p.J b ⟨o,o+k⟩ from E.mp H)]
  · rw [if_neg (show ¬ markedFit p m u n b ⟨o,o+k⟩ from H),
        if_neg (show ¬ markedFit p m u p.J b ⟨o,o+k⟩ from fun h => H (E.mpr h))]
theorem p2m_first_markedBase_small_low {p : PairedFees} (m : Nat) {n : Nat} (hn : n ≤ p.J) :
    markedBase p m n ≤ markedBase p m p.J := by
  unfold markedBase
  simp only [Nat.sub_eq_zero_of_le hn,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Int.natCast_zero,sub_zero]
  exact Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
theorem p2m_first_markedCase_small_low {p : PairedFees} {bound m u n : Nat} (hn : n ≤ p.J)
    (h : markedCase p bound m u p.J = true) : markedCase p bound m u n = true := by
  have dg := p2m_first_degreePrices_small_low m u true hn
  have dp := p2m_first_degreePrices_small_low m u false hn
  have hb := p2m_first_markedBase_small_low m hn
  unfold markedCase at h ⊢
  have E : markedMaximum p m u n = markedMaximum p m u p.J := by simp [markedMaximum,dg,dp]
  have Q : markedQuickOK p bound m u p.J = true → markedQuickOK p bound m u n = true := by
    unfold markedQuickOK
    rw [dg,dp]
    cases independentMaximum (degreePrices p m u p.J true) m <;>
      cases independentMaximum (degreePrices p m u p.J false) u <;>
      simp only [decide_eq_true_eq]
    all_goals try omega
    all_goals simp
  by_cases S : (m+u=0 || !feasibleShape p.q m u)=true
  · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
      simpa only [Bool.or_eq_true] using (Or.inl S : _ ∨ _)
    rw [if_pos R]
  · by_cases qb : markedQuickOK p bound m u p.J = true
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
        simpa only [Bool.or_eq_true] using (Or.inr (Q qb) : _ ∨ _)
      rw [if_pos R]
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u p.J) ≠ true := by
        intro h
        simp only [Bool.or_eq_true] at h
        rcases h with U | V
        · exact S (by simpa only [Bool.or_eq_true] using U)
        · exact qb V
      rw [if_neg R] at h
      rw [E]
      split
      · rfl
      · cases v : markedMaximum p m u p.J with
        | none => rfl
        | some i =>
          rw [v] at h
          apply decide_eq_true
          have z := of_decide_eq_true h
          omega

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_getD_ofFn' {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by simp [Array.getD,hi]
private theorem p2m_first_degreeConvolution_affine (cap : Nat) (opts : Bool → List (Nat × Int))
    (bs : List Bool) (D slope : Int) (cs : Bool → Int)
    (fit : ∀ b o v, (o,v) ∈ opts b → D*v ≤ cs b+slope*(o : Int))
    {k : Nat} {z : Int} (hk : k < cap)
    (hz : (degreeConvolution cap opts bs).getD k none = some z) :
    D*z ≤ (bs.map cs).sum + slope*(k : Int) := by
  induction bs generalizing k z with
  | nil =>
    unfold degreeConvolution at hz
    rw [p2m_first_getD_ofFn' _ _ hk] at hz
    by_cases e : k = 0
    · simp [e] at hz
      subst z
      simp [e]
    · simp [e] at hz
  | cons b bs ih =>
    let old := degreeConvolution cap opts bs
    have S : degreeStep (opts b) old k = some z := by
      unfold degreeConvolution at hz
      rw [p2m_first_getD_ofFn' _ _ hk] at hz
      exact hz
    unfold degreeStep at S
    obtain ⟨⟨o,v⟩,hm,he⟩ := List.mem_filterMap.mp (List.max?_eq_some_iff.mp S).1
    dsimp only at he
    split_ifs at he with ho
    have hk' : k-o < cap := by omega
    cases hprev : old.getD (k-o) none with
    | none => simp [hprev] at he
    | some w =>
      simp only [hprev, Option.map_some, Option.some.injEq] at he
      subst z
      have hv := fit b o v hm
      have hw := ih hk' hprev
      simp only [List.map_cons,List.sum_cons,Int.mul_add]
      have hcast : ((k-o : Nat) : Int) + (o : Int) = k := by omega
      have hre := congrArg (slope * ·) hcast
      simp only [Int.mul_add] at hre
      omega
private theorem p2m_first_intercept_bound (opts : List (Nat × Int)) (D slope : Int) {o : Nat} {v : Int}
    (h : (o,v) ∈ opts) : D*v ≤ markedIntercept opts D slope+slope*(o : Int) := by
  let f := fun (p : Nat × Int) => D*p.2-slope*(p.1 : Int)
  have mem : f (o,v) ∈ opts.map f := List.mem_map_of_mem h
  cases E : (opts.map f).max? with
  | none =>
    have he := List.max?_eq_none_iff.mp E
    rw [he] at mem
    simp at mem
  | some hi =>
    have hb := (List.max?_eq_some_iff.mp E).2 _ mem
    change D*v-slope*(o : Int) ≤ hi at hb
    unfold markedIntercept
    change D*v ≤ ((opts.map f).max?).getD 0 + slope*(o : Int)
    rw [E]
    simp
    omega
theorem p2m_first_markedMaximum_le_of_affine {p : PairedFees} {m u n D bound : Nat} {slope : Int}
    (hD : 0 < D) (hv : markedAffineValue p m u n D slope < (D : Int)*((bound : Int)+1))
    {z : Int} (hz : markedMaximum p m u n = some z) :
    markedBase p m n + z ≤ (bound : Int) := by
  let opts := fun (b : Bool) => if b then degreePrices p m u n true else degreePrices p m u n false
  let cs := fun (b : Bool) => markedIntercept (opts b) D slope
  have hopt (b : Bool) (o : Nat) (v : Int) (hh : (o,v) ∈ opts b) :
      (D : Int)*v ≤ cs b+slope*(o : Int) := p2m_first_intercept_bound _ _ _ hh
  have hs := p2m_first_degreeConvolution_affine (tri (m+u)+1) opts
    (List.replicate m true ++ List.replicate u false) D slope cs hopt
    (k := tri (m+u)) (by omega) (by simpa [markedMaximum,opts] using hz)
  have E : ((List.replicate m true ++ List.replicate u false).map cs).sum =
      (m : Int)*cs true+(u : Int)*cs false := by simp [Int.nsmul_eq_mul]
  rw [E] at hs
  have hh : (D : Int)*markedBase p m n + (m : Int)*cs true+(u : Int)*cs false +
      slope*(tri (m+u) : Int) < (D : Int)*((bound : Int)+1) := hv
  have hstrict : (D : Int)*(markedBase p m n + z) < (D : Int)*((bound : Int)+1) := by
    rw [Int.mul_add]; omega
  by_contra H
  have hr := Int.mul_le_mul_of_nonneg_left (show (bound : Int)+1 ≤ markedBase p m n+z by omega)
    (show (0 : Int) ≤ D by omega)
  omega

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

theorem p2m_first_markedCase_of_plan {p : PairedFees} {bound m u n : Nat} {plan : AffinePlan}
    (h : markedPlanCase p bound plan m u n = true) :
    markedCase p bound m u n = true := by
  by_cases mark : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n) = true
  · rw [markedCase, if_pos mark]
  unfold markedPlanCase at h
  rw [if_neg mark] at h
  let aff := (plan m u n).getD (1,defaultSlope p bound m u n)
  change (if aff.1 = 0 then markedCase p bound m u n else
    decide (markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1))) = true at h
  by_cases d : aff.1 = 0
  · simpa only [if_pos d] using h
  · have hi : markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1) := by
      simpa only [if_neg d,decide_eq_true_eq] using h
    rw [markedCase,if_neg mark]
    cases v : markedMaximum p m u n
    · rfl
    · have step := p2m_first_markedMaximum_le_of_affine (by omega : 0 < aff.1) hi v
      exact decide_eq_true step
theorem p2m_first_markedOK_of_certificate {p : PairedFees} {bound : Nat} {plan : AffinePlan}
    (h : markedCertOK p bound plan = true) : markedOK p bound = true := by
  unfold markedCertOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine p2m_first_markedOK_of_cases h.1.1 ?_
  intro m hm u hu n hn
  have row := p2m_first_of_allN h.2 hm
  have step := p2m_first_of_allN row hu
  by_cases ge : p.J ≤ n
  · have z := p2m_first_of_allN step (i := n-p.J) (by omega)
    have y : p.J+(n-p.J)=n := by omega
    exact p2m_first_markedCase_of_plan (by simpa only [y] using z)
  · have z := p2m_first_of_allN step (i := 0) (by have := h.1.2; omega)
    have y : p.J+0=p.J := Nat.add_zero _
    exact p2m_first_markedCase_small_low (by omega) (p2m_first_markedCase_of_plan (by simpa only [y] using z))

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

theorem p2m_first_pairedGainOK_of_kernelOK {t code : Nat} (h : pairedKernelOK t code = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  unfold pairedKernelOK at h
  dsimp only at h
  by_cases hq : 4 ≤ (entries t (gainC code)).quota
  · rw [if_pos hq] at h
    unfold pairedGainOK
    rw [if_pos hq]
    exact h
  · rw [if_neg hq] at h
    unfold pairedGainOK
    rw [if_neg hq]
    unfold nonuniformGainOK
    dsimp only
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    by_cases hh : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hh] using h.2
    · rw [if_neg hh]
      apply p2m_first_markedOK_of_certificate
      simpa only [if_neg hh] using h.2
theorem p2m_first_pairedGainOK_of_cases {t code : Nat}
    (hb : pairedKernelBaseOK t code = true)
    (hr : ∀ m < 2*(witnessFees t (gainA code) (gainC code)).q + 4,
      pairedMarkedCaseOK t code m = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply p2m_first_pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  by_cases hq : 4 ≤ (entries t (gainC code)).quota
  · simpa only [if_pos hq] using hb
  · rw [if_neg hq] at hb ⊢
    simp only [Bool.and_eq_true] at hb ⊢
    refine ⟨hb.1,?_⟩
    by_cases hs : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hs] using hb.2
    · rw [if_neg hs] at hb ⊢
      unfold markedCertOK
      rw [Bool.and_eq_true]
      exact ⟨hb.2, List.all_eq_true.mpr fun m hm => hr m (List.mem_range.mp hm)⟩
theorem p2m_first_pairedGainOK_easy {t code : Nat} (hb : pairedKernelBaseOK t code = true)
    (h : (witnessFees t (gainA code) (gainC code)).q ≤ 1 ∨
      4 ≤ (entries t (gainC code)).quota) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply p2m_first_pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  rcases h with h | h
  · simpa only [if_pos h] using hb
  · simpa only [if_pos h] using hb

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_good1_0 : pairedGainOK 1 (gainA 0) (gainC 0) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 0) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_row1_1_0 : pairedMarkedCaseOK 1 1 0 = true := by decide +kernel
private theorem p2m_first_row1_1_1 : pairedMarkedCaseOK 1 1 1 = true := by decide +kernel
private theorem p2m_first_row1_1_2 : pairedMarkedCaseOK 1 1 2 = true := by decide +kernel
private theorem p2m_first_row1_1_3 : pairedMarkedCaseOK 1 1 3 = true := by decide +kernel
private theorem p2m_first_row1_1_4 : pairedMarkedCaseOK 1 1 4 = true := by decide +kernel
private theorem p2m_first_row1_1_5 : pairedMarkedCaseOK 1 1 5 = true := by decide +kernel
private theorem p2m_first_row1_1_6 : pairedMarkedCaseOK 1 1 6 = true := by decide +kernel
private theorem p2m_first_row1_1_7 : pairedMarkedCaseOK 1 1 7 = true := by decide +kernel
private theorem p2m_first_row1_1_8 : pairedMarkedCaseOK 1 1 8 = true := by decide +kernel
private theorem p2m_first_row1_1_9 : pairedMarkedCaseOK 1 1 9 = true := by decide +kernel
private theorem p2m_first_good1_1 : pairedGainOK 1 (gainA 1) (gainC 1) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 1) (code := 1)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row1_1_0
    · exact p2m_first_row1_1_1
    · exact p2m_first_row1_1_2
    · exact p2m_first_row1_1_3
    · exact p2m_first_row1_1_4
    · exact p2m_first_row1_1_5
    · exact p2m_first_row1_1_6
    · exact p2m_first_row1_1_7
    · exact p2m_first_row1_1_8
    · exact p2m_first_row1_1_9
private theorem p2m_first_row1_11_0 : pairedMarkedCaseOK 1 11 0 = true := by decide +kernel
private theorem p2m_first_row1_11_1 : pairedMarkedCaseOK 1 11 1 = true := by decide +kernel
private theorem p2m_first_row1_11_2 : pairedMarkedCaseOK 1 11 2 = true := by decide +kernel
private theorem p2m_first_row1_11_3 : pairedMarkedCaseOK 1 11 3 = true := by decide +kernel
private theorem p2m_first_row1_11_4 : pairedMarkedCaseOK 1 11 4 = true := by decide +kernel
private theorem p2m_first_row1_11_5 : pairedMarkedCaseOK 1 11 5 = true := by decide +kernel
private theorem p2m_first_row1_11_6 : pairedMarkedCaseOK 1 11 6 = true := by decide +kernel
private theorem p2m_first_row1_11_7 : pairedMarkedCaseOK 1 11 7 = true := by decide +kernel
private theorem p2m_first_row1_11_8 : pairedMarkedCaseOK 1 11 8 = true := by decide +kernel
private theorem p2m_first_row1_11_9 : pairedMarkedCaseOK 1 11 9 = true := by decide +kernel
private theorem p2m_first_good1_11 : pairedGainOK 1 (gainA 11) (gainC 11) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 1) (code := 11)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row1_11_0
    · exact p2m_first_row1_11_1
    · exact p2m_first_row1_11_2
    · exact p2m_first_row1_11_3
    · exact p2m_first_row1_11_4
    · exact p2m_first_row1_11_5
    · exact p2m_first_row1_11_6
    · exact p2m_first_row1_11_7
    · exact p2m_first_row1_11_8
    · exact p2m_first_row1_11_9
private theorem p2m_first_row1_12_0 : pairedMarkedCaseOK 1 12 0 = true := by decide +kernel
private theorem p2m_first_row1_12_1 : pairedMarkedCaseOK 1 12 1 = true := by decide +kernel
private theorem p2m_first_row1_12_2 : pairedMarkedCaseOK 1 12 2 = true := by decide +kernel
private theorem p2m_first_row1_12_3 : pairedMarkedCaseOK 1 12 3 = true := by decide +kernel
private theorem p2m_first_row1_12_4 : pairedMarkedCaseOK 1 12 4 = true := by decide +kernel
private theorem p2m_first_row1_12_5 : pairedMarkedCaseOK 1 12 5 = true := by decide +kernel
private theorem p2m_first_row1_12_6 : pairedMarkedCaseOK 1 12 6 = true := by decide +kernel
private theorem p2m_first_row1_12_7 : pairedMarkedCaseOK 1 12 7 = true := by decide +kernel
private theorem p2m_first_good1_12 : pairedGainOK 1 (gainA 12) (gainC 12) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 1) (code := 12)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row1_12_0
    · exact p2m_first_row1_12_1
    · exact p2m_first_row1_12_2
    · exact p2m_first_row1_12_3
    · exact p2m_first_row1_12_4
    · exact p2m_first_row1_12_5
    · exact p2m_first_row1_12_6
    · exact p2m_first_row1_12_7
private theorem p2m_first_row1_22_0 : pairedMarkedCaseOK 1 22 0 = true := by decide +kernel
private theorem p2m_first_row1_22_1 : pairedMarkedCaseOK 1 22 1 = true := by decide +kernel
private theorem p2m_first_row1_22_2 : pairedMarkedCaseOK 1 22 2 = true := by decide +kernel
private theorem p2m_first_row1_22_3 : pairedMarkedCaseOK 1 22 3 = true := by decide +kernel
private theorem p2m_first_row1_22_4 : pairedMarkedCaseOK 1 22 4 = true := by decide +kernel
private theorem p2m_first_row1_22_5 : pairedMarkedCaseOK 1 22 5 = true := by decide +kernel
private theorem p2m_first_row1_22_6 : pairedMarkedCaseOK 1 22 6 = true := by decide +kernel
private theorem p2m_first_row1_22_7 : pairedMarkedCaseOK 1 22 7 = true := by decide +kernel
private theorem p2m_first_good1_22 : pairedGainOK 1 (gainA 22) (gainC 22) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 1) (code := 22)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row1_22_0
    · exact p2m_first_row1_22_1
    · exact p2m_first_row1_22_2
    · exact p2m_first_row1_22_3
    · exact p2m_first_row1_22_4
    · exact p2m_first_row1_22_5
    · exact p2m_first_row1_22_6
    · exact p2m_first_row1_22_7
private theorem p2m_first_good1_23 : pairedGainOK 1 (gainA 23) (gainC 23) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 23) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_33 : pairedGainOK 1 (gainA 33) (gainC 33) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 33) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_34 : pairedGainOK 1 (gainA 34) (gainC 34) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 34) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_36 : pairedGainOK 1 (gainA 36) (gainC 36) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 36) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_44 : pairedGainOK 1 (gainA 44) (gainC 44) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 44) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_55 : pairedGainOK 1 (gainA 55) (gainC 55) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 55) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_56 : pairedGainOK 1 (gainA 56) (gainC 56) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 56) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_59 : pairedGainOK 1 (gainA 59) (gainC 59) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 59) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_66 : pairedGainOK 1 (gainA 66) (gainC 66) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 66) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_67 : pairedGainOK 1 (gainA 67) (gainC 67) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 67) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_77 : pairedGainOK 1 (gainA 77) (gainC 77) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 77) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_78 : pairedGainOK 1 (gainA 78) (gainC 78) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 78) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_79 : pairedGainOK 1 (gainA 79) (gainC 79) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 79) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_88 : pairedGainOK 1 (gainA 88) (gainC 88) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 88) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_89 : pairedGainOK 1 (gainA 89) (gainC 89) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 89) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good1_99 : pairedGainOK 1 (gainA 99) (gainC 99) = true := by
  exact p2m_first_pairedGainOK_easy (t := 1) (code := 99) (by decide +kernel) (by decide +kernel)
theorem p2m_first_pairedChecked1 (code : Nat) (h : code ∈ pairedCodes1) :
    pairedGainOK 1 (gainA code) (gainC code) = true := by
  simp only [pairedCodes1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_first_good1_0
  · exact p2m_first_good1_1
  · exact p2m_first_good1_11
  · exact p2m_first_good1_12
  · exact p2m_first_good1_22
  · exact p2m_first_good1_23
  · exact p2m_first_good1_33
  · exact p2m_first_good1_34
  · exact p2m_first_good1_36
  · exact p2m_first_good1_44
  · exact p2m_first_good1_55
  · exact p2m_first_good1_56
  · exact p2m_first_good1_59
  · exact p2m_first_good1_66
  · exact p2m_first_good1_67
  · exact p2m_first_good1_77
  · exact p2m_first_good1_78
  · exact p2m_first_good1_79
  · exact p2m_first_good1_88
  · exact p2m_first_good1_89
  · exact p2m_first_good1_99

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_good2_0 : pairedGainOK 2 (gainA 0) (gainC 0) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 0) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_row2_1_0 : pairedMarkedCaseOK 2 1 0 = true := by decide +kernel
private theorem p2m_first_row2_1_1 : pairedMarkedCaseOK 2 1 1 = true := by decide +kernel
private theorem p2m_first_row2_1_2 : pairedMarkedCaseOK 2 1 2 = true := by decide +kernel
private theorem p2m_first_row2_1_3 : pairedMarkedCaseOK 2 1 3 = true := by decide +kernel
private theorem p2m_first_row2_1_4 : pairedMarkedCaseOK 2 1 4 = true := by decide +kernel
private theorem p2m_first_row2_1_5 : pairedMarkedCaseOK 2 1 5 = true := by decide +kernel
private theorem p2m_first_row2_1_6 : pairedMarkedCaseOK 2 1 6 = true := by decide +kernel
private theorem p2m_first_row2_1_7 : pairedMarkedCaseOK 2 1 7 = true := by decide +kernel
private theorem p2m_first_row2_1_8 : pairedMarkedCaseOK 2 1 8 = true := by decide +kernel
private theorem p2m_first_row2_1_9 : pairedMarkedCaseOK 2 1 9 = true := by decide +kernel
private theorem p2m_first_good2_1 : pairedGainOK 2 (gainA 1) (gainC 1) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 2) (code := 1)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row2_1_0
    · exact p2m_first_row2_1_1
    · exact p2m_first_row2_1_2
    · exact p2m_first_row2_1_3
    · exact p2m_first_row2_1_4
    · exact p2m_first_row2_1_5
    · exact p2m_first_row2_1_6
    · exact p2m_first_row2_1_7
    · exact p2m_first_row2_1_8
    · exact p2m_first_row2_1_9
private theorem p2m_first_row2_11_0 : pairedMarkedCaseOK 2 11 0 = true := by decide +kernel
private theorem p2m_first_row2_11_1 : pairedMarkedCaseOK 2 11 1 = true := by decide +kernel
private theorem p2m_first_row2_11_2 : pairedMarkedCaseOK 2 11 2 = true := by decide +kernel
private theorem p2m_first_row2_11_3 : pairedMarkedCaseOK 2 11 3 = true := by decide +kernel
private theorem p2m_first_row2_11_4 : pairedMarkedCaseOK 2 11 4 = true := by decide +kernel
private theorem p2m_first_row2_11_5 : pairedMarkedCaseOK 2 11 5 = true := by decide +kernel
private theorem p2m_first_row2_11_6 : pairedMarkedCaseOK 2 11 6 = true := by decide +kernel
private theorem p2m_first_row2_11_7 : pairedMarkedCaseOK 2 11 7 = true := by decide +kernel
private theorem p2m_first_row2_11_8 : pairedMarkedCaseOK 2 11 8 = true := by decide +kernel
private theorem p2m_first_row2_11_9 : pairedMarkedCaseOK 2 11 9 = true := by decide +kernel
private theorem p2m_first_good2_11 : pairedGainOK 2 (gainA 11) (gainC 11) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 2) (code := 11)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row2_11_0
    · exact p2m_first_row2_11_1
    · exact p2m_first_row2_11_2
    · exact p2m_first_row2_11_3
    · exact p2m_first_row2_11_4
    · exact p2m_first_row2_11_5
    · exact p2m_first_row2_11_6
    · exact p2m_first_row2_11_7
    · exact p2m_first_row2_11_8
    · exact p2m_first_row2_11_9
private theorem p2m_first_row2_12_0 : pairedMarkedCaseOK 2 12 0 = true := by decide +kernel
private theorem p2m_first_row2_12_1 : pairedMarkedCaseOK 2 12 1 = true := by decide +kernel
private theorem p2m_first_row2_12_2 : pairedMarkedCaseOK 2 12 2 = true := by decide +kernel
private theorem p2m_first_row2_12_3 : pairedMarkedCaseOK 2 12 3 = true := by decide +kernel
private theorem p2m_first_row2_12_4 : pairedMarkedCaseOK 2 12 4 = true := by decide +kernel
private theorem p2m_first_row2_12_5 : pairedMarkedCaseOK 2 12 5 = true := by decide +kernel
private theorem p2m_first_row2_12_6 : pairedMarkedCaseOK 2 12 6 = true := by decide +kernel
private theorem p2m_first_row2_12_7 : pairedMarkedCaseOK 2 12 7 = true := by decide +kernel
private theorem p2m_first_good2_12 : pairedGainOK 2 (gainA 12) (gainC 12) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 2) (code := 12)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row2_12_0
    · exact p2m_first_row2_12_1
    · exact p2m_first_row2_12_2
    · exact p2m_first_row2_12_3
    · exact p2m_first_row2_12_4
    · exact p2m_first_row2_12_5
    · exact p2m_first_row2_12_6
    · exact p2m_first_row2_12_7
private theorem p2m_first_row2_22_0 : pairedMarkedCaseOK 2 22 0 = true := by decide +kernel
private theorem p2m_first_row2_22_1 : pairedMarkedCaseOK 2 22 1 = true := by decide +kernel
private theorem p2m_first_row2_22_2 : pairedMarkedCaseOK 2 22 2 = true := by decide +kernel
private theorem p2m_first_row2_22_3 : pairedMarkedCaseOK 2 22 3 = true := by decide +kernel
private theorem p2m_first_row2_22_4 : pairedMarkedCaseOK 2 22 4 = true := by decide +kernel
private theorem p2m_first_row2_22_5 : pairedMarkedCaseOK 2 22 5 = true := by decide +kernel
private theorem p2m_first_row2_22_6 : pairedMarkedCaseOK 2 22 6 = true := by decide +kernel
private theorem p2m_first_row2_22_7 : pairedMarkedCaseOK 2 22 7 = true := by decide +kernel
private theorem p2m_first_good2_22 : pairedGainOK 2 (gainA 22) (gainC 22) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 2) (code := 22)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row2_22_0
    · exact p2m_first_row2_22_1
    · exact p2m_first_row2_22_2
    · exact p2m_first_row2_22_3
    · exact p2m_first_row2_22_4
    · exact p2m_first_row2_22_5
    · exact p2m_first_row2_22_6
    · exact p2m_first_row2_22_7
private theorem p2m_first_good2_23 : pairedGainOK 2 (gainA 23) (gainC 23) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 23) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_33 : pairedGainOK 2 (gainA 33) (gainC 33) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 33) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_34 : pairedGainOK 2 (gainA 34) (gainC 34) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 34) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_36 : pairedGainOK 2 (gainA 36) (gainC 36) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 36) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_38 : pairedGainOK 2 (gainA 38) (gainC 38) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 38) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_44 : pairedGainOK 2 (gainA 44) (gainC 44) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 44) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_55 : pairedGainOK 2 (gainA 55) (gainC 55) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 55) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_56 : pairedGainOK 2 (gainA 56) (gainC 56) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 56) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_58 : pairedGainOK 2 (gainA 58) (gainC 58) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 58) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_66 : pairedGainOK 2 (gainA 66) (gainC 66) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 66) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_67 : pairedGainOK 2 (gainA 67) (gainC 67) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 67) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_68 : pairedGainOK 2 (gainA 68) (gainC 68) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 68) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_77 : pairedGainOK 2 (gainA 77) (gainC 77) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 77) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_78 : pairedGainOK 2 (gainA 78) (gainC 78) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 78) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_88 : pairedGainOK 2 (gainA 88) (gainC 88) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 88) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_89 : pairedGainOK 2 (gainA 89) (gainC 89) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 89) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good2_99 : pairedGainOK 2 (gainA 99) (gainC 99) = true := by
  exact p2m_first_pairedGainOK_easy (t := 2) (code := 99) (by decide +kernel) (by decide +kernel)
theorem p2m_first_pairedChecked2 (code : Nat) (h : code ∈ pairedCodes2) :
    pairedGainOK 2 (gainA code) (gainC code) = true := by
  simp only [pairedCodes2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_first_good2_0
  · exact p2m_first_good2_1
  · exact p2m_first_good2_11
  · exact p2m_first_good2_12
  · exact p2m_first_good2_22
  · exact p2m_first_good2_23
  · exact p2m_first_good2_33
  · exact p2m_first_good2_34
  · exact p2m_first_good2_36
  · exact p2m_first_good2_38
  · exact p2m_first_good2_44
  · exact p2m_first_good2_55
  · exact p2m_first_good2_56
  · exact p2m_first_good2_58
  · exact p2m_first_good2_66
  · exact p2m_first_good2_67
  · exact p2m_first_good2_68
  · exact p2m_first_good2_77
  · exact p2m_first_good2_78
  · exact p2m_first_good2_88
  · exact p2m_first_good2_89
  · exact p2m_first_good2_99

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_good3_0 : pairedGainOK 3 (gainA 0) (gainC 0) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 0) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_row3_1_0 : pairedMarkedCaseOK 3 1 0 = true := by decide +kernel
private theorem p2m_first_row3_1_1 : pairedMarkedCaseOK 3 1 1 = true := by decide +kernel
private theorem p2m_first_row3_1_2 : pairedMarkedCaseOK 3 1 2 = true := by decide +kernel
private theorem p2m_first_row3_1_3 : pairedMarkedCaseOK 3 1 3 = true := by decide +kernel
private theorem p2m_first_row3_1_4 : pairedMarkedCaseOK 3 1 4 = true := by decide +kernel
private theorem p2m_first_row3_1_5 : pairedMarkedCaseOK 3 1 5 = true := by decide +kernel
private theorem p2m_first_row3_1_6 : pairedMarkedCaseOK 3 1 6 = true := by decide +kernel
private theorem p2m_first_row3_1_7 : pairedMarkedCaseOK 3 1 7 = true := by decide +kernel
private theorem p2m_first_row3_1_8 : pairedMarkedCaseOK 3 1 8 = true := by decide +kernel
private theorem p2m_first_row3_1_9 : pairedMarkedCaseOK 3 1 9 = true := by decide +kernel
private theorem p2m_first_good3_1 : pairedGainOK 3 (gainA 1) (gainC 1) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 3) (code := 1)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row3_1_0
    · exact p2m_first_row3_1_1
    · exact p2m_first_row3_1_2
    · exact p2m_first_row3_1_3
    · exact p2m_first_row3_1_4
    · exact p2m_first_row3_1_5
    · exact p2m_first_row3_1_6
    · exact p2m_first_row3_1_7
    · exact p2m_first_row3_1_8
    · exact p2m_first_row3_1_9
private theorem p2m_first_row3_11_0 : pairedMarkedCaseOK 3 11 0 = true := by decide +kernel
private theorem p2m_first_row3_11_1 : pairedMarkedCaseOK 3 11 1 = true := by decide +kernel
private theorem p2m_first_row3_11_2 : pairedMarkedCaseOK 3 11 2 = true := by decide +kernel
private theorem p2m_first_row3_11_3 : pairedMarkedCaseOK 3 11 3 = true := by decide +kernel
private theorem p2m_first_row3_11_4 : pairedMarkedCaseOK 3 11 4 = true := by decide +kernel
private theorem p2m_first_row3_11_5 : pairedMarkedCaseOK 3 11 5 = true := by decide +kernel
private theorem p2m_first_row3_11_6 : pairedMarkedCaseOK 3 11 6 = true := by decide +kernel
private theorem p2m_first_row3_11_7 : pairedMarkedCaseOK 3 11 7 = true := by decide +kernel
private theorem p2m_first_row3_11_8 : pairedMarkedCaseOK 3 11 8 = true := by decide +kernel
private theorem p2m_first_row3_11_9 : pairedMarkedCaseOK 3 11 9 = true := by decide +kernel
private theorem p2m_first_good3_11 : pairedGainOK 3 (gainA 11) (gainC 11) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 3) (code := 11)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row3_11_0
    · exact p2m_first_row3_11_1
    · exact p2m_first_row3_11_2
    · exact p2m_first_row3_11_3
    · exact p2m_first_row3_11_4
    · exact p2m_first_row3_11_5
    · exact p2m_first_row3_11_6
    · exact p2m_first_row3_11_7
    · exact p2m_first_row3_11_8
    · exact p2m_first_row3_11_9
private theorem p2m_first_row3_12_0 : pairedMarkedCaseOK 3 12 0 = true := by decide +kernel
private theorem p2m_first_row3_12_1 : pairedMarkedCaseOK 3 12 1 = true := by decide +kernel
private theorem p2m_first_row3_12_2 : pairedMarkedCaseOK 3 12 2 = true := by decide +kernel
private theorem p2m_first_row3_12_3 : pairedMarkedCaseOK 3 12 3 = true := by decide +kernel
private theorem p2m_first_row3_12_4 : pairedMarkedCaseOK 3 12 4 = true := by decide +kernel
private theorem p2m_first_row3_12_5 : pairedMarkedCaseOK 3 12 5 = true := by decide +kernel
private theorem p2m_first_row3_12_6 : pairedMarkedCaseOK 3 12 6 = true := by decide +kernel
private theorem p2m_first_row3_12_7 : pairedMarkedCaseOK 3 12 7 = true := by decide +kernel
private theorem p2m_first_good3_12 : pairedGainOK 3 (gainA 12) (gainC 12) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 3) (code := 12)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row3_12_0
    · exact p2m_first_row3_12_1
    · exact p2m_first_row3_12_2
    · exact p2m_first_row3_12_3
    · exact p2m_first_row3_12_4
    · exact p2m_first_row3_12_5
    · exact p2m_first_row3_12_6
    · exact p2m_first_row3_12_7
private theorem p2m_first_row3_22_0 : pairedMarkedCaseOK 3 22 0 = true := by decide +kernel
private theorem p2m_first_row3_22_1 : pairedMarkedCaseOK 3 22 1 = true := by decide +kernel
private theorem p2m_first_row3_22_2 : pairedMarkedCaseOK 3 22 2 = true := by decide +kernel
private theorem p2m_first_row3_22_3 : pairedMarkedCaseOK 3 22 3 = true := by decide +kernel
private theorem p2m_first_row3_22_4 : pairedMarkedCaseOK 3 22 4 = true := by decide +kernel
private theorem p2m_first_row3_22_5 : pairedMarkedCaseOK 3 22 5 = true := by decide +kernel
private theorem p2m_first_row3_22_6 : pairedMarkedCaseOK 3 22 6 = true := by decide +kernel
private theorem p2m_first_row3_22_7 : pairedMarkedCaseOK 3 22 7 = true := by decide +kernel
private theorem p2m_first_good3_22 : pairedGainOK 3 (gainA 22) (gainC 22) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 3) (code := 22)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row3_22_0
    · exact p2m_first_row3_22_1
    · exact p2m_first_row3_22_2
    · exact p2m_first_row3_22_3
    · exact p2m_first_row3_22_4
    · exact p2m_first_row3_22_5
    · exact p2m_first_row3_22_6
    · exact p2m_first_row3_22_7
private theorem p2m_first_good3_23 : pairedGainOK 3 (gainA 23) (gainC 23) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 23) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_33 : pairedGainOK 3 (gainA 33) (gainC 33) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 33) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_34 : pairedGainOK 3 (gainA 34) (gainC 34) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 34) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_36 : pairedGainOK 3 (gainA 36) (gainC 36) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 36) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_37 : pairedGainOK 3 (gainA 37) (gainC 37) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 37) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_44 : pairedGainOK 3 (gainA 44) (gainC 44) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 44) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_55 : pairedGainOK 3 (gainA 55) (gainC 55) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 55) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_56 : pairedGainOK 3 (gainA 56) (gainC 56) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 56) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_57 : pairedGainOK 3 (gainA 57) (gainC 57) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 57) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_66 : pairedGainOK 3 (gainA 66) (gainC 66) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 66) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_67 : pairedGainOK 3 (gainA 67) (gainC 67) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 67) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_77 : pairedGainOK 3 (gainA 77) (gainC 77) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 77) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_78 : pairedGainOK 3 (gainA 78) (gainC 78) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 78) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_88 : pairedGainOK 3 (gainA 88) (gainC 88) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 88) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_89 : pairedGainOK 3 (gainA 89) (gainC 89) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 89) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good3_99 : pairedGainOK 3 (gainA 99) (gainC 99) = true := by
  exact p2m_first_pairedGainOK_easy (t := 3) (code := 99) (by decide +kernel) (by decide +kernel)
theorem p2m_first_pairedChecked3 (code : Nat) (h : code ∈ pairedCodes3) :
    pairedGainOK 3 (gainA code) (gainC code) = true := by
  simp only [pairedCodes3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_first_good3_0
  · exact p2m_first_good3_1
  · exact p2m_first_good3_11
  · exact p2m_first_good3_12
  · exact p2m_first_good3_22
  · exact p2m_first_good3_23
  · exact p2m_first_good3_33
  · exact p2m_first_good3_34
  · exact p2m_first_good3_36
  · exact p2m_first_good3_37
  · exact p2m_first_good3_44
  · exact p2m_first_good3_55
  · exact p2m_first_good3_56
  · exact p2m_first_good3_57
  · exact p2m_first_good3_66
  · exact p2m_first_good3_67
  · exact p2m_first_good3_77
  · exact p2m_first_good3_78
  · exact p2m_first_good3_88
  · exact p2m_first_good3_89
  · exact p2m_first_good3_99

end Lean214.Numeric144

namespace Lean214.Numeric144
open Lean214.Numeric

private theorem p2m_first_row4_0_0 : pairedMarkedCaseOK 4 0 0 = true := by decide +kernel
private theorem p2m_first_row4_0_1 : pairedMarkedCaseOK 4 0 1 = true := by decide +kernel
private theorem p2m_first_row4_0_2 : pairedMarkedCaseOK 4 0 2 = true := by decide +kernel
private theorem p2m_first_row4_0_3 : pairedMarkedCaseOK 4 0 3 = true := by decide +kernel
private theorem p2m_first_row4_0_4 : pairedMarkedCaseOK 4 0 4 = true := by decide +kernel
private theorem p2m_first_row4_0_5 : pairedMarkedCaseOK 4 0 5 = true := by decide +kernel
private theorem p2m_first_row4_0_6 : pairedMarkedCaseOK 4 0 6 = true := by decide +kernel
private theorem p2m_first_row4_0_7 : pairedMarkedCaseOK 4 0 7 = true := by decide +kernel
private theorem p2m_first_row4_0_8 : pairedMarkedCaseOK 4 0 8 = true := by decide +kernel
private theorem p2m_first_row4_0_9 : pairedMarkedCaseOK 4 0 9 = true := by decide +kernel
private theorem p2m_first_good4_0 : pairedGainOK 4 (gainA 0) (gainC 0) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 4) (code := 0)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row4_0_0
    · exact p2m_first_row4_0_1
    · exact p2m_first_row4_0_2
    · exact p2m_first_row4_0_3
    · exact p2m_first_row4_0_4
    · exact p2m_first_row4_0_5
    · exact p2m_first_row4_0_6
    · exact p2m_first_row4_0_7
    · exact p2m_first_row4_0_8
    · exact p2m_first_row4_0_9
private theorem p2m_first_row4_1_0 : pairedMarkedCaseOK 4 1 0 = true := by decide +kernel
private theorem p2m_first_row4_1_1 : pairedMarkedCaseOK 4 1 1 = true := by decide +kernel
private theorem p2m_first_row4_1_2 : pairedMarkedCaseOK 4 1 2 = true := by decide +kernel
private theorem p2m_first_row4_1_3 : pairedMarkedCaseOK 4 1 3 = true := by decide +kernel
private theorem p2m_first_row4_1_4 : pairedMarkedCaseOK 4 1 4 = true := by decide +kernel
private theorem p2m_first_row4_1_5 : pairedMarkedCaseOK 4 1 5 = true := by decide +kernel
private theorem p2m_first_row4_1_6 : pairedMarkedCaseOK 4 1 6 = true := by decide +kernel
private theorem p2m_first_row4_1_7 : pairedMarkedCaseOK 4 1 7 = true := by decide +kernel
private theorem p2m_first_good4_1 : pairedGainOK 4 (gainA 1) (gainC 1) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 4) (code := 1)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row4_1_0
    · exact p2m_first_row4_1_1
    · exact p2m_first_row4_1_2
    · exact p2m_first_row4_1_3
    · exact p2m_first_row4_1_4
    · exact p2m_first_row4_1_5
    · exact p2m_first_row4_1_6
    · exact p2m_first_row4_1_7
private theorem p2m_first_row4_2_0 : pairedMarkedCaseOK 4 2 0 = true := by decide +kernel
private theorem p2m_first_row4_2_1 : pairedMarkedCaseOK 4 2 1 = true := by decide +kernel
private theorem p2m_first_row4_2_2 : pairedMarkedCaseOK 4 2 2 = true := by decide +kernel
private theorem p2m_first_row4_2_3 : pairedMarkedCaseOK 4 2 3 = true := by decide +kernel
private theorem p2m_first_row4_2_4 : pairedMarkedCaseOK 4 2 4 = true := by decide +kernel
private theorem p2m_first_row4_2_5 : pairedMarkedCaseOK 4 2 5 = true := by decide +kernel
private theorem p2m_first_row4_2_6 : pairedMarkedCaseOK 4 2 6 = true := by decide +kernel
private theorem p2m_first_row4_2_7 : pairedMarkedCaseOK 4 2 7 = true := by decide +kernel
private theorem p2m_first_good4_2 : pairedGainOK 4 (gainA 2) (gainC 2) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 4) (code := 2)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row4_2_0
    · exact p2m_first_row4_2_1
    · exact p2m_first_row4_2_2
    · exact p2m_first_row4_2_3
    · exact p2m_first_row4_2_4
    · exact p2m_first_row4_2_5
    · exact p2m_first_row4_2_6
    · exact p2m_first_row4_2_7
private theorem p2m_first_row4_11_0 : pairedMarkedCaseOK 4 11 0 = true := by decide +kernel
private theorem p2m_first_row4_11_1 : pairedMarkedCaseOK 4 11 1 = true := by decide +kernel
private theorem p2m_first_row4_11_2 : pairedMarkedCaseOK 4 11 2 = true := by decide +kernel
private theorem p2m_first_row4_11_3 : pairedMarkedCaseOK 4 11 3 = true := by decide +kernel
private theorem p2m_first_row4_11_4 : pairedMarkedCaseOK 4 11 4 = true := by decide +kernel
private theorem p2m_first_row4_11_5 : pairedMarkedCaseOK 4 11 5 = true := by decide +kernel
private theorem p2m_first_row4_11_6 : pairedMarkedCaseOK 4 11 6 = true := by decide +kernel
private theorem p2m_first_row4_11_7 : pairedMarkedCaseOK 4 11 7 = true := by decide +kernel
private theorem p2m_first_good4_11 : pairedGainOK 4 (gainA 11) (gainC 11) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 4) (code := 11)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row4_11_0
    · exact p2m_first_row4_11_1
    · exact p2m_first_row4_11_2
    · exact p2m_first_row4_11_3
    · exact p2m_first_row4_11_4
    · exact p2m_first_row4_11_5
    · exact p2m_first_row4_11_6
    · exact p2m_first_row4_11_7
private theorem p2m_first_good4_13 : pairedGainOK 4 (gainA 13) (gainC 13) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 13) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_row4_22_0 : pairedMarkedCaseOK 4 22 0 = true := by decide +kernel
private theorem p2m_first_row4_22_1 : pairedMarkedCaseOK 4 22 1 = true := by decide +kernel
private theorem p2m_first_row4_22_2 : pairedMarkedCaseOK 4 22 2 = true := by decide +kernel
private theorem p2m_first_row4_22_3 : pairedMarkedCaseOK 4 22 3 = true := by decide +kernel
private theorem p2m_first_row4_22_4 : pairedMarkedCaseOK 4 22 4 = true := by decide +kernel
private theorem p2m_first_row4_22_5 : pairedMarkedCaseOK 4 22 5 = true := by decide +kernel
private theorem p2m_first_row4_22_6 : pairedMarkedCaseOK 4 22 6 = true := by decide +kernel
private theorem p2m_first_row4_22_7 : pairedMarkedCaseOK 4 22 7 = true := by decide +kernel
private theorem p2m_first_good4_22 : pairedGainOK 4 (gainA 22) (gainC 22) = true := by
  apply p2m_first_pairedGainOK_of_cases (t := 4) (code := 22)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_first_row4_22_0
    · exact p2m_first_row4_22_1
    · exact p2m_first_row4_22_2
    · exact p2m_first_row4_22_3
    · exact p2m_first_row4_22_4
    · exact p2m_first_row4_22_5
    · exact p2m_first_row4_22_6
    · exact p2m_first_row4_22_7
private theorem p2m_first_good4_23 : pairedGainOK 4 (gainA 23) (gainC 23) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 23) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_33 : pairedGainOK 4 (gainA 33) (gainC 33) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 33) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_34 : pairedGainOK 4 (gainA 34) (gainC 34) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 34) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_36 : pairedGainOK 4 (gainA 36) (gainC 36) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 36) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_44 : pairedGainOK 4 (gainA 44) (gainC 44) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 44) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_55 : pairedGainOK 4 (gainA 55) (gainC 55) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 55) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_56 : pairedGainOK 4 (gainA 56) (gainC 56) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 56) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_66 : pairedGainOK 4 (gainA 66) (gainC 66) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 66) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_67 : pairedGainOK 4 (gainA 67) (gainC 67) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 67) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_77 : pairedGainOK 4 (gainA 77) (gainC 77) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 77) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_78 : pairedGainOK 4 (gainA 78) (gainC 78) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 78) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_88 : pairedGainOK 4 (gainA 88) (gainC 88) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 88) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_89 : pairedGainOK 4 (gainA 89) (gainC 89) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 89) (by decide +kernel) (by decide +kernel)
private theorem p2m_first_good4_99 : pairedGainOK 4 (gainA 99) (gainC 99) = true := by
  exact p2m_first_pairedGainOK_easy (t := 4) (code := 99) (by decide +kernel) (by decide +kernel)
theorem p2m_first_pairedChecked4 (code : Nat) (h : code ∈ pairedCodes4) :
    pairedGainOK 4 (gainA code) (gainC code) = true := by
  simp only [pairedCodes4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_first_good4_0
  · exact p2m_first_good4_1
  · exact p2m_first_good4_2
  · exact p2m_first_good4_11
  · exact p2m_first_good4_13
  · exact p2m_first_good4_22
  · exact p2m_first_good4_23
  · exact p2m_first_good4_33
  · exact p2m_first_good4_34
  · exact p2m_first_good4_36
  · exact p2m_first_good4_44
  · exact p2m_first_good4_55
  · exact p2m_first_good4_56
  · exact p2m_first_good4_66
  · exact p2m_first_good4_67
  · exact p2m_first_good4_77
  · exact p2m_first_good4_78
  · exact p2m_first_good4_88
  · exact p2m_first_good4_89
  · exact p2m_first_good4_99

end Lean214.Numeric144

theorem p2m_first_pairedNumericStage1 :
    (∀ code ∈ Lean214.Numeric144.pairedCodes1,
      Lean214.Numeric144.pairedGainOK 1 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 1 i j) := by
  refine ⟨Lean214.Numeric144.p2m_first_pairedChecked1, ?_⟩
  decide +kernel

theorem p2m_first_pairedNumericStage2 :
    (∀ code ∈ Lean214.Numeric144.pairedCodes2,
      Lean214.Numeric144.pairedGainOK 2 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 2 i j) := by
  refine ⟨Lean214.Numeric144.p2m_first_pairedChecked2, ?_⟩
  decide +kernel

theorem p2m_first_pairedNumericStage3 :
    (∀ code ∈ Lean214.Numeric144.pairedCodes3,
      Lean214.Numeric144.pairedGainOK 3 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 3 i j) := by
  refine ⟨Lean214.Numeric144.p2m_first_pairedChecked3, ?_⟩
  decide +kernel

theorem p2m_first_pairedNumericStage4 :
    (∀ code ∈ Lean214.Numeric144.pairedCodes4,
      Lean214.Numeric144.pairedGainOK 4 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 4 i j) := by
  refine ⟨Lean214.Numeric144.p2m_first_pairedChecked4, ?_⟩
  decide +kernel
theorem solution :
    ((∀ code ∈ Lean214.Numeric144.pairedCodes1,
      Lean214.Numeric144.pairedGainOK 1 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 1 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes2,
      Lean214.Numeric144.pairedGainOK 2 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 2 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes3,
      Lean214.Numeric144.pairedGainOK 3 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 3 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes4,
      Lean214.Numeric144.pairedGainOK 4 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 4 i j)) :=
  ⟨p2m_first_pairedNumericStage1, p2m_first_pairedNumericStage2, p2m_first_pairedNumericStage3, p2m_first_pairedNumericStage4⟩
