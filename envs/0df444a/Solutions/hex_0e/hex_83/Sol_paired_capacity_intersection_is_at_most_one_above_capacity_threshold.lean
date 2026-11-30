-- Prove2me | solution 1 for paired_capacity_intersection_is_at_most_one_above_capacity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:41:31.625762+00:00
-- url     : https://prove2.me/submissions/b9b0f215-2504-4001-9752-e18be9c0071e

import Definitions.hex_1e.hex_07.Def_B66S0308
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PairedCapacity

open scoped BigOperators
private def clip (c t : ℝ) : ℝ := max 0 (min c t)

private theorem clip_bounds {c t : ℝ} (hc : 0 ≤ c) : 0 ≤ clip c t ∧ clip c t ≤ c :=
  ⟨le_max_left _ _, max_le hc (min_le_left _ _)⟩

private theorem clip_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    clip (a+b) t = clip a t + clip b (t-a) := by
  rcases le_or_gt t 0 with ht|ht
  · simp [clip,min_eq_right (show t≤a+b by linarith),min_eq_right (show t≤a by linarith),
      min_eq_right (show t-a≤b by linarith),max_eq_left ht,max_eq_left (show t-a≤0 by linarith)]
  rcases le_or_gt t a with ht'|ht'
  · simp [clip,min_eq_right (show t≤a+b by linarith),min_eq_right ht',
      min_eq_right (show t-a≤b by linarith),max_eq_right ht.le,max_eq_left (show t-a≤0 by linarith)]
  rcases le_or_gt t (a+b) with ht''|ht''
  · simp [clip,min_eq_right ht'',min_eq_left ht'.le,min_eq_right (show t-a≤b by linarith),
      max_eq_right ha,max_eq_right ht.le,max_eq_right (show 0≤t-a by linarith)]
  · simp [clip,min_eq_left ht''.le,min_eq_left ht'.le,min_eq_left (show b≤t-a by linarith),
      max_eq_right ha,max_eq_right hb,max_eq_right (show 0≤a+b by linarith)]

private theorem clip_pos {c t : ℝ} (hc : 0 < c) : 0 < clip c t ↔ 0 < t := by
  simp [clip,hc]

private theorem clip_lt {c t : ℝ} (hc : 0 < c) : clip c t < c ↔ t < c := by
  simp [clip,hc]

private structure Layout {ι : Type*} (c : ι → ℝ) (s : Finset ι) where
  start : ι → ℝ
  lower : ∀ j∈s, 0 ≤ start j
  upper : ∀ j∈s, start j+c j ≤ ∑ i∈s,c i
  separate : ∀ j∈s, ∀ i∈s, j≠i → start j+c j ≤ start i ∨ start i+c i ≤ start j
  volume : ∀ t, (∑ j∈s,clip (c j) (t-start j))=clip (∑ j∈s,c j) t

private theorem lay {ι : Type*} (c : ι → ℝ) (hc : ∀ j,0≤c j) (s : Finset ι) :
    Nonempty (Layout c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => 0, by simp, by simp, by simp, ?_⟩⟩
    intro t
    simp [clip]
  | @insert j s hj ih =>
    obtain ⟨l⟩ := ih
    let f := fun i => if i=j then 0 else c j+l.start i
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [f]
      · have e : i≠j := fun e => hj (e ▸ hi)
        simpa [f,e] using add_nonneg (hc j) (l.lower _ hi)
    · intro i hi
      rw [Finset.sum_insert hj]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp only [f,if_pos rfl,zero_add,le_add_iff_nonneg_right]
        exact Finset.sum_nonneg (fun x _ => hc x)
      · have e : i≠j := fun e => hj (e ▸ hi)
        simp only [f,if_neg e]
        linarith [l.upper _ hi]
    · intro i hi b hb hne
      rcases Finset.mem_insert.mp hi with hi|hi
      · subst i
        have hb' : b∈s := (Finset.mem_insert.mp hb).resolve_left hne.symm
        exact Or.inl (by simpa [f,hne.symm] using l.lower _ hb')
      · have e : i≠j := fun e => hj (e ▸ hi)
        rcases Finset.mem_insert.mp hb with hb|hb
        · subst b
          exact Or.inr (by simpa [f,e] using l.lower _ hi)
        · have e' : b≠j := fun e => hj (e ▸ hb)
          rcases l.separate _ hi _ hb hne with H|H
          · exact Or.inl (by simp only [f,if_neg e,if_neg e']; linarith)
          · exact Or.inr (by simp only [f,if_neg e,if_neg e']; linarith)
    · intro t
      rw [Finset.sum_insert hj,Finset.sum_insert hj,
        clip_add (hc j) (Finset.sum_nonneg (fun x _ => hc x))]
      simp only [f,if_pos rfl,sub_zero]
      congr 1
      rw [←l.volume (t-c j)]
      apply Finset.sum_congr rfl
      intro i hi
      have e : i≠j := fun e => hj (e ▸ hi)
      simp only [if_neg e]
      congr 1
      ring

private theorem crossing {ι : Type*} (c : ι → ℝ) (hc : ∀ i,0≤c i)
    (s : Finset ι) (t : ℝ) (ht : 0<t) (hT : t≤∑ i∈s,c i) :
    ∃ u⊆s, ∃ b∈s, b∉u ∧ (∑ i∈u,c i)<t ∧ t≤(∑ i∈u,c i)+c b := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp at hT; linarith
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hT
    by_cases H : t≤c j
    · exact ⟨∅,Finset.empty_subset _,j,Finset.mem_insert_self _ _,by simp,by simpa using ht,by simpa using H⟩
    · obtain ⟨u,hu,b,hb,hbu,hs,hbc⟩ := ih (t-c j) (by linarith) (by linarith)
      have hju : j∉u := fun H => hj (hu H)
      have hbj : b≠j := fun e => hj (e ▸ hb)
      refine ⟨insert j u,Finset.insert_subset (Finset.mem_insert_self _ _) (hu.trans (Finset.subset_insert _ _)),
        b,Finset.mem_insert_of_mem hb,by simp [hbj,hbu],?_,?_⟩
      · rw [Finset.sum_insert hju]; linarith
      · rw [Finset.sum_insert hju]; linarith

private theorem upper_of_cover {n k : ℕ} (p : Instance n) (s w : Finset (Fin n))
    (hw : 0 < k) (hcard : w.card ≤ k+1) (hsw : Disjoint s w)
    (hs : (∑ j∈s,p.capacity j)≤p.total-p.quota)
    (hcover : p.quota≤(∑ j∈s,p.capacity j)+∑ j∈w,p.capacity j)
    (hq : p.quota≤p.total) :
    ∃ q : Instance n, Configuration p q ∧ q.intersectionSize≤k+1 := by
  classical
  let c := p.capacity
  have hc : ∀ j, 0≤c j := fun j => (p.capacity_pos j).le
  let r := (s∪w)ᶜ
  let C := ∑ j∈s,c j
  let W := ∑ j∈w,c j
  let R := ∑ j∈r,c j
  have partition (f : Fin n→ℝ) : (∑ j,f j)=(∑ j∈s,f j)+(∑ j∈w,f j)+∑ j∈r,f j := by
    rw [←Finset.sum_union hsw]
    exact (Finset.sum_add_sum_compl (s∪w) f).symm
  have P : C+W+R=p.total := (partition c).symm.trans p.total_capacity
  obtain ⟨ls⟩ := lay c hc s
  obtain ⟨lw⟩ := lay c hc w
  obtain ⟨lr⟩ := lay c hc r
  let o j := if j∈s then ls.start j else if j∈w then C+lw.start j else C+W+lr.start j
  have os {j} (hj : j∈s) : o j=ls.start j := if_pos hj
  have ow {j} (hj : j∈w) : o j=C+lw.start j :=
    if_neg (fun e => Finset.disjoint_left.mp hsw e hj) |>.trans (if_pos hj)
  have orr {j} (hj : j∈r) : o j=C+W+lr.start j := by
    have e : j∉s∪w := Finset.mem_compl.mp hj
    have es : j∉s := fun h => e (Finset.mem_union_left w h)
    have ew : j∉w := fun h => e (Finset.mem_union_right s h)
    simp only [o,if_neg es,if_neg ew]
  have vol (t : ℝ) : (∑ j,clip (c j) (t-o j))=clip p.total t := by
    rw [partition]
    have eS : (∑ j∈s,clip (c j) (t-o j))=clip C t := by
      rw [←ls.volume]; exact Finset.sum_congr rfl (fun j hj => by rw [os hj])
    have eW : (∑ j∈w,clip (c j) (t-o j))=clip W (t-C) := by
      rw [←lw.volume]
      apply Finset.sum_congr rfl; intro j hj; rw [ow hj]
      congr 1; ring
    have eR : (∑ j∈r,clip (c j) (t-o j))=clip R (t-(C+W)) := by
      rw [←lr.volume]
      apply Finset.sum_congr rfl; intro j hj; rw [orr hj]
      congr 1; ring
    have C0 : 0≤C := Finset.sum_nonneg (fun j _ => hc j)
    have W0 : 0≤W := Finset.sum_nonneg (fun j _ => hc j)
    have R0 : 0≤R := Finset.sum_nonneg (fun j _ => hc j)
    rw [eS,eW,eR,←clip_add C0 W0,←clip_add (add_nonneg C0 W0) R0,P]
  let A := p.quota
  let B := p.total-A
  have hBA : B < A := by dsimp [A,B]; linarith [p.above_half]
  have hB : 0≤B := sub_nonneg.mpr hq
  have hA : 0≤A := hB.trans hBA.le
  let x j := clip (c j) (A-o j)
  let y j := c j-clip (c j) (B-o j)
  let Q : Instance n := ⟨c,x,y,A,p.total,p.capacity_pos,
    fun j => clip_bounds (hc j),
    fun j => ⟨sub_nonneg.mpr (clip_bounds (t:=B-o j) (hc j)).2,
      sub_le_self _ (clip_bounds (t:=B-o j) (hc j)).1⟩,
    by
      have hAT : A≤p.total := hq
      change (∑ j,clip (c j) (A-o j))=A
      rw [vol]
      simp only [clip,min_eq_right hAT,max_eq_right hA],
    by
      change (∑ j,(c j-clip (c j) (B-o j)))=A
      have B'T : B≤p.total := by dsimp [B]; linarith
      rw [Finset.sum_sub_distrib,p.total_capacity,vol B]
      simp only [clip,min_eq_right B'T,max_eq_right hB]
      dsimp [A,B]
      ring,
    p.total_capacity,p.above_half⟩
  have xmem {j : Fin n} : j∈Q.sharedX ↔ o j<A ∧ B<o j+c j := by
    simp only [Instance.sharedX,Finset.mem_filter,Finset.mem_univ,true_and]
    change 0<clip (c j) (A-o j) ∧ 0<c j-clip (c j) (B-o j) ↔ _
    have H : 0<c j-clip (c j) (B-o j) ↔ clip (c j) (B-o j)<c j := sub_pos
    have cj : 0<c j := p.capacity_pos j
    rw [clip_pos cj,H,clip_lt cj]
    constructor <;> intro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  have ymem {j : Fin n} : j∈Q.sharedY ↔ o j<B ∧ A<o j+c j := by
    simp only [Instance.sharedY,Finset.mem_filter,Finset.mem_univ,true_and]
    change clip (c j) (A-o j)<c j ∧ c j-clip (c j) (B-o j)<c j ↔ _
    rw [clip_lt (p.capacity_pos j)]
    have H : c j-clip (c j) (B-o j)<c j ↔ 0<clip (c j) (B-o j) := by constructor <;> intro E <;> linarith
    rw [H,clip_pos (p.capacity_pos j)]
    constructor <;> intro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  have xcover : Q.sharedX⊆w := by
    intro j hj
    by_contra hjw
    have ⟨l,u⟩ := xmem.mp hj
    by_cases hjs : j∈s
    · rw [os hjs] at u
      linarith [ls.upper j hjs]
    · have hjr : j∈r := Finset.mem_compl.mpr (by simp [hjs,hjw])
      rw [orr hjr] at l
      linarith [lr.lower j hjr]
  refine ⟨Q,⟨rfl,rfl,rfl⟩,?_⟩
  unfold Instance.intersectionSize
  by_cases H : Q.sharedY.Nonempty
  · obtain ⟨j,hj⟩ := H
    have hjx : j∈Q.sharedX := xmem.mpr
      ⟨(ymem.mp hj).1.trans hBA,(ymem.mp hj).2.trans' hBA⟩
    have eq (i) (hi : i∈Q.sharedX) : i=j := by
      by_contra hij
      have l := lw.separate i (xcover hi) j (xcover hjx) hij
      have ⟨h1,h2⟩ := xmem.mp hi
      have ⟨h3,h4⟩ := ymem.mp hj
      rw [ow (xcover hi)] at h1 h2
      rw [ow (xcover hjx)] at h3 h4
      rcases l with l|l <;> linarith
    have eX : Q.sharedX⊆{j} := fun i hi => Finset.mem_singleton.mpr (eq i hi)
    have eY : Q.sharedY⊆{j} := fun i hi => Finset.mem_singleton.mpr (eq i
      (xmem.mpr ⟨(ymem.mp hi).1.trans hBA,(ymem.mp hi).2.trans' hBA⟩))
    have a := Finset.card_le_card eX
    have b := Finset.card_le_card eY
    simp at a b
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty,add_zero]
    exact (Finset.card_le_card xcover).trans hcard

private theorem lower {n k : ℕ} (p : Instance n) (need : CapacityThreshold p k) :
    k≤p.sharedX.card := by
  apply need
  rw [Instance.sharedX,Finset.sum_filter]
  have H (j) : p.left j+p.right j-p.capacity j ≤
      (if 0<p.left j ∧ 0<p.right j then p.capacity j else 0) := by
    split
    · linarith [(p.left_bounds j).2,(p.right_bounds j).2]
    · rename_i h
      push_neg at h
      by_cases e : 0<p.left j
      · linarith [h e,(p.left_bounds j).2]
      · linarith [(p.right_bounds j).2,le_of_not_gt e]
  have E : (∑ j,(p.left j+p.right j-p.capacity j))=deficit p := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,p.quota_left,p.quota_right,p.total_capacity,deficit]
    ring
  rw [←E]
  exact Finset.sum_le_sum (fun j _ => H j)

private theorem upper {n k : ℕ} (p : Instance n) (K : Finset (Fin n)) (hK : K.card=k)
    (hC : deficit p≤∑ j∈K,p.capacity j) :
    ∃ q : Instance n, Configuration p q ∧ q.intersectionSize≤k+1 := by
  have hk : 0<k := by
    by_contra h
    have H : K.card=0 := by omega
    rw [Finset.card_eq_zero.mp H,Finset.sum_empty] at hC
    unfold deficit at hC
    linarith [p.above_half]
  have hq : p.quota≤p.total := by
    rw [←p.quota_left,←p.total_capacity]
    exact Finset.sum_le_sum (fun j _ => (p.left_bounds j).2)
  by_cases h : p.quota≤∑ j∈K,p.capacity j
  · apply upper_of_cover p ∅ K hk (by omega) (by simp) (by simp [sub_nonneg.mpr hq]) _ hq
    simpa using h
  · obtain ⟨s,hs,b,hb,hn,hs',hb'⟩ := crossing p.capacity (fun j => (p.capacity_pos j).le) Kᶜ
        (p.quota-∑ j∈K,p.capacity j) (sub_pos.mpr (lt_of_not_ge h)) (by
          have E := Finset.sum_add_sum_compl K p.capacity
          rw [p.total_capacity] at E
          linarith)
    have hbK : b∉K := Finset.mem_compl.mp hb
    apply upper_of_cover p s (insert b K) hk (by rw [Finset.card_insert_of_notMem hbK,hK]) _ _ _ hq
    · apply Finset.disjoint_left.mpr
      intro j hj hj'
      rcases Finset.mem_insert.mp hj' with (rfl|hj')
      · exact hn hj
      · exact Finset.mem_compl.mp (hs hj) hj'
    · unfold deficit at hC; linarith
    · rw [Finset.sum_insert hbK]; linarith

private theorem sharp (k : ℕ) (hk : 0<k) :
    ∃ p : Instance (k+1), (∀ j,p.capacity j=1) ∧ p.quota=(k:ℝ)+1/4 ∧
      p.intersectionSize=k+1 ∧
      ∀ q : Instance (k+1), Configuration p q → k+1≤q.intersectionSize := by
  classical
  let u : ℝ := ((k:ℝ)+1/4)/((k:ℝ)+1)
  have D : 0<(k:ℝ)+1 := by positivity
  have ub : 0≤u ∧ u≤1 := by
    refine ⟨div_nonneg (by positivity) D.le,(div_le_iff₀ D).mpr ?_⟩
    linarith
  have half : (k:ℝ)+1/4 > ((k:ℝ)+1)/2 := by
    have h : 1≤(k:ℝ) := by exact_mod_cast hk
    linarith
  let p : Instance (k+1) := ⟨fun _ => 1,fun _ => u,fun _ => u,(k:ℝ)+1/4,(k:ℝ)+1,
    by simp,fun _ => ub,fun _ => ub,
    by simp [u,←mul_div_assoc,D.ne'],by simp [u,←mul_div_assoc,D.ne'],by simp,half⟩
  have noSmall (q : Instance (k+1)) (hq : Configuration p q) : k+1≤q.intersectionSize := by
    have e : q.sharedX=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      suffices E : ∀ (f : Fin (k+1)→ℝ), (∀ i,0≤f i ∧ f i≤q.capacity i) →
          (∑ i,f i)=q.quota → 0<f j from ⟨E q.left q.left_bounds q.quota_left,E q.right q.right_bounds q.quota_right⟩
      intro f hb fa
      by_contra! H
      have fj : f j=0 := le_antisymm H (hb j).1
      have he : (∑ i ∈ Finset.univ.erase j,f i)=q.quota := by
        have E := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ j)
        simpa [fj,fa] using E
      have hc : (∑ i ∈ Finset.univ.erase j, (1:ℝ))=(k:ℝ) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      have J := Finset.sum_le_sum (s:=Finset.univ.erase j) (fun i _ => by
        simpa [hq.1,p] using (hb i).2)
      rw [he,hc,hq.2.1] at J
      change (k:ℝ)+1/4≤k at J
      linarith
    simp [Instance.intersectionSize,e,Nat.le_add_right]
  let K : Finset (Fin (k+1)) := Finset.univ.erase 0
  have hK : K.card=k := by simp [K,Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (k+1)))]
  have hC : deficit p≤∑ j∈K,p.capacity j := by
    simp [p,deficit,hK]
    linarith
  obtain ⟨q,hq,H⟩ := upper p K hK hC
  refine ⟨q,?_,hq.2.1,le_antisymm H (noSmall q hq),?_⟩
  · intro j; rw [hq.1]
  · intro other ho
    exact noSmall other ⟨ho.1.trans hq.1,ho.2.1.trans hq.2.1,ho.2.2.trans hq.2.2⟩

private theorem need_invariant {n k : ℕ} {p q : Instance n}
    (h : Configuration p q) (need : CapacityThreshold p k) : CapacityThreshold q k := by
  obtain ⟨c,a,t⟩ := h
  intro s hs
  rw [deficit,a,t,c] at hs
  exact need s hs

end PairedCapacity

open PairedCapacity

theorem solution (n k : ℕ) (p : Instance n) (K : Finset (Fin n)) (hK : K.card=k)
    (hC : deficit p≤∑ j∈K,p.capacity j) (need : CapacityThreshold p k) :
    (∀ q : Instance n, Configuration p q → k≤q.intersectionSize) ∧
    (∃ q : Instance n, Configuration p q ∧ q.intersectionSize≤k+1) ∧
    (∀ k : ℕ, 0<k → ∃ p : Instance (k+1),
      (∀ j,p.capacity j=1) ∧ p.quota=(k:ℝ)+1/4 ∧ p.intersectionSize=k+1 ∧
      ∀ q : Instance (k+1), Configuration p q → k+1≤q.intersectionSize) := by
  exact ⟨fun q h => (lower q (need_invariant h need)).trans (Nat.le_add_right _ _),
    upper p K hK hC,sharp⟩
