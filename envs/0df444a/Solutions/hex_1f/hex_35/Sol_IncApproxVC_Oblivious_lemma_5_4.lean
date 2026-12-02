-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:07:35.96528+00:00
-- url     : https://prove2.me/submissions/daedb2fe-2288-4628-bab2-8dfcd61cac5b

import Definitions.hex_b0.hex_89.Def_IncApproxVC_Oblivious_Flow

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IncApproxVC.Oblivious.Dev.L54

open IncApproxVC.Oblivious

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem netIn_add (N : FlowNet V E) (f g : E → ℝ) (v : V) :
    N.netIn (f + g) v = N.netIn f v + N.netIn g v := by
  unfold FlowNet.netIn
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem netIn_smul (N : FlowNet V E) (a : ℝ) (f : E → ℝ) (v : V) :
    N.netIn (a • f) v = a * N.netIn f v := by
  unfold FlowNet.netIn
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

open Classical in
noncomputable def unit (ed : E) (x : ℝ) : E → ℝ := fun e => if e = ed then x else 0

theorem netIn_unit (N : FlowNet V E) (ed : E) (x : ℝ) (v : V) :
    N.netIn (unit ed x) v =
      x * (if N.head ed = v then 1 else 0) - x * (if N.tail ed = v then 1 else 0) := by
  classical
  unfold FlowNet.netIn unit
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_eq_single ed, Finset.sum_eq_single ed]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_netIn_set (N : FlowNet V E) (h : E → ℝ) (X : Finset V) :
    ∑ v ∈ X, N.netIn h v =
      ∑ e, ((if N.head e ∈ X then h e else 0) - (if N.tail e ∈ X then h e else 0)) := by
  unfold FlowNet.netIn
  simp only [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := X)]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp [Finset.sum_ite_eq]

end IncApproxVC.Oblivious.Dev.L54
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IncApproxVC.Oblivious.Dev.L54

open IncApproxVC.Oblivious

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def Feas (N : FlowNet V E) (h : E → ℝ) : Prop := ∀ e, 0 ≤ h e ∧ h e ≤ N.up e

theorem aug_step (N : FlowNet V E) (h : E → ℝ) (e0 : E) (s b y : V) (δ ρ : E → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε : 0 < ε) (hδ : Feas N (h + δ)) (hδe : 0 ≤ δ e0)
    (hδn : ∀ v, N.netIn δ v = c * ((if v = b then 1 else 0) - (if v = s then 1 else 0)))
    (hρ : Feas N (h + ρ)) (hρe : 0 ≤ ρ e0)
    (hρn : ∀ v, N.netIn ρ v = ε * ((if v = y then 1 else 0) - (if v = b then 1 else 0))) :
    ∃ δ' : E → ℝ, ∃ c' : ℝ, 0 < c' ∧ Feas N (h + δ') ∧ 0 ≤ δ' e0 ∧
      ∀ v, N.netIn δ' v = c' * ((if v = y then 1 else 0) - (if v = s then 1 else 0)) := by
  have hcε : 0 < c + ε := by linarith
  set w1 : ℝ := ε / (c + ε) with hw1
  set w2 : ℝ := c / (c + ε) with hw2
  have hw1p : 0 < w1 := by positivity
  have hw2p : 0 < w2 := by positivity
  have hw : w1 + w2 = 1 := by rw [hw1, hw2]; field_simp; ring
  refine ⟨w1 • δ + w2 • ρ, c * ε / (c + ε), by positivity, ?_, ?_, ?_⟩
  · intro e
    have a1 := hδ e
    have a2 := hρ e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
    have : h e + (w1 * δ e + w2 * ρ e) = w1 * (h e + δ e) + w2 * (h e + ρ e) := by
      have : h e = (w1 + w2) * h e := by rw [hw]; ring
      nlinarith
    rw [this]
    constructor
    · have := mul_nonneg hw1p.le a1.1
      have := mul_nonneg hw2p.le a2.1
      linarith
    · have h1 := mul_le_mul_of_nonneg_left a1.2 hw1p.le
      have h2 := mul_le_mul_of_nonneg_left a2.2 hw2p.le
      have : w1 * N.up e + w2 * N.up e = N.up e := by rw [← add_mul, hw, one_mul]
      linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := mul_nonneg hw1p.le hδe
    have := mul_nonneg hw2p.le hρe
    linarith
  · intro v
    rw [netIn_add, netIn_smul, netIn_smul, hδn, hρn]
    rw [hw1, hw2]
    field_simp
    ring

open Classical in
/-- residual arcs of `h`, never leaving `t` -/
def Res (N : FlowNet V E) (t : V) (h : E → ℝ) (a b : V) : Prop :=
  a ≠ t ∧ ((∃ ed, N.tail ed = a ∧ N.head ed = b ∧ h ed < N.up ed) ∨
    (∃ ed, N.head ed = a ∧ N.tail ed = b ∧ 0 < h ed))

theorem reach_aug (N : FlowNet V E) (h : E → ℝ) (hh : Feas N h) (e : E) (s t : V)
    (he : N.head e = t) (x : V) (hx : Relation.ReflTransGen (Res N t h) s x) :
    ∃ δ : E → ℝ, ∃ c : ℝ, 0 < c ∧ Feas N (h + δ) ∧ 0 ≤ δ e ∧
      ∀ v, N.netIn δ v = c * ((if v = x then 1 else 0) - (if v = s then 1 else 0)) := by
  classical
  induction hx with
  | refl =>
    refine ⟨0, 1, one_pos, by simpa using hh, le_refl _, fun v => ?_⟩
    unfold FlowNet.netIn; simp
  | @tail b y hab hbc ih =>
    obtain ⟨δ, c, hc, hδ, hδe, hδn⟩ := ih
    obtain ⟨hbt, hcase⟩ := hbc
    rcases hcase with ⟨ed, ht, hhd, hlt⟩ | ⟨ed, hhd, ht, hpos⟩
    · refine aug_step N h e s b y δ (unit ed (N.up ed - h ed)) c (N.up ed - h ed) hc
        (by linarith) hδ hδe hδn ?_ ?_ ?_
      · intro e'
        unfold unit
        by_cases h' : e' = ed
        · subst h'; have := hh e'; simp; linarith [this.1, this.2]
        · simpa [h'] using hh e'
      · unfold unit; by_cases h' : e = ed
        · simp [h']; linarith
        · simp [h']
      · intro v
        rw [netIn_unit, hhd, ht]
        simp only [@eq_comm _ y v, @eq_comm _ b v]
        ring
    · refine aug_step N h e s b y δ (unit ed (-(h ed))) c (h ed) hc hpos hδ hδe hδn ?_ ?_ ?_
      · intro e'
        unfold unit
        by_cases h' : e' = ed
        · subst h'; have := hh e'; simp; linarith [this.1, this.2]
        · simpa [h'] using hh e'
      · unfold unit; by_cases h' : e = ed
        · exfalso; subst h'; exact hbt (hhd.symm.trans he)
        · simp [h']
      · intro v
        rw [netIn_unit, hhd, ht]
        simp only [@eq_comm _ y v, @eq_comm _ b v]
        ring

end IncApproxVC.Oblivious.Dev.L54
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IncApproxVC.Oblivious.Dev.L54

open IncApproxVC.Oblivious

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def Kset (N : FlowNet V E) (s t : V) (f : E → ℝ) (e : E) : Set (E → ℝ) :=
  (⋂ e', {h | 0 ≤ h e' ∧ h e' ≤ N.up e'}) ∩ {h | f e ≤ h e} ∩
    ⋂ v, {h | N.netIn h v =
      N.netIn h t * ((if v = t then 1 else 0) - (if v = s then 1 else 0))}

theorem Kset_closed (N : FlowNet V E) (s t : V) (f : E → ℝ) (e : E) :
    IsClosed (Kset N s t f e) := by
  have hc : ∀ v, Continuous fun h : E → ℝ => N.netIn h v := by
    intro v; unfold FlowNet.netIn; fun_prop
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun e' => ?_) ?_)
    (isClosed_iInter fun v => ?_)
  · exact IsClosed.inter (isClosed_le continuous_const (continuous_apply e'))
      (isClosed_le (continuous_apply e') continuous_const)
  · exact isClosed_le continuous_const (continuous_apply e)
  · exact isClosed_eq (hc v) ((hc t).mul continuous_const)

theorem Kset_compact (N : FlowNet V E) (s t : V) (f : E → ℝ) (e : E) :
    IsCompact (Kset N s t f e) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun e' => isCompact_Icc (a := (0 : ℝ)) (b := N.up e')))
    (Kset_closed N s t f e) ?_
  intro h hk e' _
  exact Set.mem_iInter.1 hk.1.1 e'

theorem cut_bound (N : FlowNet V E) (s t : V) (hst : s ≠ t) (fs : E → ℝ) (Fs : ℝ)
    (hfs : Feas N fs) (X : Finset V) (hs : s ∈ X) (ht : t ∉ X)
    (hi : ∀ ed, N.tail ed ∈ X → N.head ed ∉ X → fs ed = N.up ed)
    (hii : ∀ ed, N.head ed ∈ X → N.tail ed ∉ X → fs ed = 0)
    (hfsF : ∀ v, N.netIn fs v = Fs * ((if v = t then 1 else 0) - (if v = s then 1 else 0)))
    (g : E → ℝ) (F' : ℝ) (hg : Feas N g)
    (hgF : ∀ v, N.netIn g v = F' * ((if v = t then 1 else 0) - (if v = s then 1 else 0))) :
    F' ≤ Fs := by
  classical
  have hsum : ∀ (h : E → ℝ) (F : ℝ),
      (∀ v, N.netIn h v = F * ((if v = t then 1 else 0) - (if v = s then 1 else 0))) →
      ∑ e, ((if N.head e ∈ X then h e else 0) - (if N.tail e ∈ X then h e else 0)) = -F := by
    intro h F hF
    rw [← sum_netIn_set, Finset.sum_congr rfl (fun v _ => hF v), ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [hs, ht]
  have h1 := hsum g F' hgF
  have h2 := hsum fs Fs hfsF
  have hterm : ∀ e, -(if N.tail e ∈ X ∧ N.head e ∉ X then N.up e else 0) ≤
      ((if N.head e ∈ X then g e else 0) - (if N.tail e ∈ X then g e else 0)) := by
    intro e
    have := hg e
    by_cases a : N.tail e ∈ X <;> by_cases b : N.head e ∈ X <;> simp [a, b] <;> linarith [this.1, this.2]
  have hterm2 : ∀ e, ((if N.head e ∈ X then fs e else 0) - (if N.tail e ∈ X then fs e else 0)) =
      -(if N.tail e ∈ X ∧ N.head e ∉ X then N.up e else 0) := by
    intro e
    by_cases a : N.tail e ∈ X <;> by_cases b : N.head e ∈ X <;> simp [a, b]
    · exact hi e a b
    · exact hii e b a
  have : ∑ e, -(if N.tail e ∈ X ∧ N.head e ∉ X then N.up e else 0) ≤
      ∑ e, ((if N.head e ∈ X then g e else 0) - (if N.tail e ∈ X then g e else 0)) :=
    Finset.sum_le_sum fun e _ => hterm e
  rw [h1, ← Finset.sum_congr rfl (fun e _ => hterm2 e), h2] at this
  linarith

end IncApproxVC.Oblivious.Dev.L54
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious

open Dev.L54 in
theorem chk_lemma_5_4 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (N : FlowNet V E)
    (hlow : ∀ e, N.low e = 0) (hup : ∀ e, 0 < N.up e) (s t : V) (F : ℝ)
    (hmax : N.MaxFlowAtLeast s t F) (e : E) (he : N.head e = t ∧ N.tail e ≠ t)
    (f : E → ℝ) (Ff : ℝ) (hf : N.IsSTFlow s t f Ff) :
    ∃ f' : E → ℝ, ∃ Ff' : ℝ, N.IsSTFlow s t f' Ff' ∧ F ≤ Ff' ∧ f e ≤ f' e := by
  classical
  obtain ⟨g, Fg, hFg, hg⟩ := hmax
  by_cases hst : s = t
  · subst hst
    refine ⟨f, max Ff F, ⟨hf.1, fun v => ?_⟩, le_max_right _ _, le_refl _⟩
    have := hf.2 v
    simpa using this
  have hfeas : ∀ h : E → ℝ, N.IsFlow h → Feas N h := by
    intro h hh e'
    have := hh e'
    rw [hlow e'] at this
    exact this
  have hts : ¬ t = s := fun h => hst h.symm
  have hfF : Feas N f := hfeas f hf.1
  have hfK : f ∈ Kset N s t f e := by
    refine ⟨⟨Set.mem_iInter.2 fun e' => hfF e', le_refl (f e)⟩, Set.mem_iInter.2 fun v => ?_⟩
    have ht' : N.netIn f t = Ff := by
      rw [hf.2 t]; simp [hts]
    show N.netIn f v = N.netIn f t * _
    rw [ht', hf.2 v]
  obtain ⟨fs, hfsK, hmaxOn⟩ := (Kset_compact N s t f e).exists_isMaxOn ⟨f, hfK⟩
    (by
      have : Continuous fun h : E → ℝ => N.netIn h t := by
        unfold FlowNet.netIn; fun_prop
      exact this.continuousOn)
  have hfsF : Feas N fs := fun e' => Set.mem_iInter.1 hfsK.1.1 e'
  have hfse : f e ≤ fs e := hfsK.1.2
  have hcons : ∀ v, N.netIn fs v =
      N.netIn fs t * ((if v = t then 1 else 0) - (if v = s then 1 else 0)) :=
    fun v => Set.mem_iInter.1 hfsK.2 v
  have hmx : ∀ h ∈ Kset N s t f e, N.netIn h t ≤ N.netIn fs t := fun h hh => hmaxOn hh
  set Fs := N.netIn fs t with hFs
  have hST : N.IsSTFlow s t fs Fs :=
    ⟨fun e' => ⟨by rw [hlow e']; exact (hfsF e').1, (hfsF e').2⟩, hcons⟩
  have hgF := hfeas g hg.1
  have hgc := hg.2
  by_cases hreach : Relation.ReflTransGen (Res N t fs) s t
  · exfalso
    obtain ⟨δ, c, hc, hδ, hδe, hδn⟩ := reach_aug N fs hfsF e s t he.1 t hreach
    have hmem : fs + δ ∈ Kset N s t f e := by
      refine ⟨⟨Set.mem_iInter.2 fun e' => hδ e', ?_⟩, Set.mem_iInter.2 fun v => ?_⟩
      · show f e ≤ (fs + δ) e
        simp only [Pi.add_apply]; linarith
      · show N.netIn (fs + δ) v = N.netIn (fs + δ) t * _
        rw [netIn_add, netIn_add, hδn, hδn, hcons v, hcons t]
        simp [hts]
        ring
    have := hmx _ hmem
    rw [netIn_add, hδn] at this
    simp [hts] at this
    rw [hFs] at this
    linarith
  · refine ⟨fs, Fs, hST, ?_, hfse⟩
    let X : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (Res N t fs) s v)
    have hsX : s ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    have htX : t ∉ X := by simpa [X] using hreach
    have hclosed : ∀ a ∈ X, ∀ b, Res N t fs a b → b ∈ X := by
      intro a ha b hab
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.tail hab
    have hat : ∀ a ∈ X, a ≠ t := fun a ha h => htX (h ▸ ha)
    have hi : ∀ ed, N.tail ed ∈ X → N.head ed ∉ X → fs ed = N.up ed := by
      intro ed h1 h2
      by_contra hne
      exact h2 (hclosed _ h1 _ ⟨hat _ h1, Or.inl ⟨ed, rfl, rfl,
        lt_of_le_of_ne (hfsF ed).2 hne⟩⟩)
    have hii : ∀ ed, N.head ed ∈ X → N.tail ed ∉ X → fs ed = 0 := by
      intro ed h1 h2
      by_contra hne
      exact h2 (hclosed _ h1 _ ⟨hat _ h1, Or.inr ⟨ed, rfl, rfl,
        lt_of_le_of_ne (hfsF ed).1 (Ne.symm hne)⟩⟩)
    have hbound := cut_bound N s t hst fs Fs hfsF X hsX htX hi hii hcons g Fg hgF hgc
    linarith

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_5_4 := @IncApproxVC.Oblivious.chk_lemma_5_4
