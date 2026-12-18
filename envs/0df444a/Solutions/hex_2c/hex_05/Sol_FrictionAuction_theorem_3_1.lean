-- Prove2me | solution 1 for FrictionAuction.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:56:31.855577+00:00
-- url     : https://prove2.me/submissions/fc02688d-13f6-48cb-8d3e-ae9bbabad6d9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c8.hex_71.Thm_FrictionAuction_theorem_4_4
import Theorems.hex_6c.hex_12.Thm_FrictionAuction_theorem_4_3
import Theorems.hex_5f.hex_2d.Thm_FrictionAuction_proposition_5_1
import Theorems.hex_ed.hex_dc.Thm_FrictionAuction_proposition_5_3
open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩
open Filter

private lemma unboundedPayment (q : ℝ → ℝ) (hin : StrictMonoOn q (Set.Ici 0))
    (hpl : IsPiecewiseLinear q) : Tendsto q atTop atTop := by
  obtain ⟨K,b,a,c,b0,hm,H⟩ := hpl
  let k := Fin.last K
  have hlast (t) (ht : b k ≤ t) : q t = a k * t + c k := H k t ht (fun h => by simp [k] at h)
  have hb : 0 ≤ b k := b0 ▸ hm.monotone (Fin.zero_le k)
  have h := hin hb (show b k + 1 ∈ Set.Ici 0 by exact add_nonneg hb zero_le_one) (by linarith : b k < b k + 1)
  rw [hlast _ le_rfl,hlast _ (by linarith)] at h
  have ha : 0 < a k := by linarith
  apply (tendsto_atTop_add_const_right atTop (c k) (tendsto_id.const_mul_atTop ha)).congr'
  filter_upwards [eventually_ge_atTop (b k)] with t ht
  exact (hlast _ ht).symm

private lemma stepBdd {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) (hn : (posSupp d).Nonempty) :
    BddAbove (stepSet mk p d) := by
  classical
  have high (i : N) (j : M) : ∀ᶠ e : ℝ in atTop, j ∈ posSupp d →
      mk.v i mk.s < mk.q i j ((p + e • d) j) := by
    by_cases hj : j ∈ posSupp d
    · have hpos : 0 < d j := (mem_filter.mp hj).2
      have ht : Tendsto (fun e : ℝ => p j + e * d j) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hpos)
      have h := ((unboundedPayment _ (mk.q_strictMono i j) (mk.q_pl i j)).comp ht).eventually_gt_atTop (mk.v i mk.s)
      exact h.mono fun e he _ => he
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hall := eventually_all.mpr (fun i => eventually_all.mpr (high i))
  obtain ⟨e,he0,he⟩ := ((eventually_ge_atTop (0:ℝ)).and hall).exists
  let r := p + e • d
  have hq (i : N) (j : M) : 0 ≤ mk.q i j (r j) := by
    have hr : 0 ≤ r j := add_nonneg (hp j) (mul_nonneg he0 (hd j))
    exact (mk.q_zero i j) ▸ (mk.q_strictMono i j).monotoneOn (by exact (le_refl (0:ℝ))) hr hr
  have hz (i : N) (x) (hx : x ∈ demand mk i r) (j) (hj : j ∈ posSupp d) : x j = 0 := by
    have hxj := (hx.1 j).1
    by_contra h
    have hone : (1:ℝ) ≤ x j := by exact_mod_cast (show (1:ℤ) ≤ x j by omega)
    have hc := single_le_sum (s := univ) (f := fun j => mk.q i j (r j) * (x j : ℝ))
      (fun k _ => mul_nonneg (hq i k) (by exact_mod_cast (hx.1 k).1)) (mem_univ j)
    have hv := mk.v_mono i _ hx.1 mk.s (fun k => ⟨mk.s_nonneg k,le_rfl⟩) (fun k => (hx.1 k).2)
    have hu := hx.2 0 (fun k => ⟨le_rfl,mk.s_nonneg k⟩)
    simp [utility,mk.v_zero] at hu
    linarith [he i j hj, mul_le_mul_of_nonneg_left hone (hq i j)]
  have hreq i : req mk i (posSupp d) r = 0 := by
    obtain ⟨x,hx,hit⟩ := (req_spec mk r i _).1
    exact hit.trans (sum_eq_zero fun j hj => hz i x hx j hj)
  have hemp i : req mk i ∅ r = 0 := by
    obtain ⟨x,_,hit⟩ := (req_spec mk r i ∅).1
    simpa [setSum] using hit
  refine ⟨e,fun lam hlam => ?_⟩
  by_contra! h
  have hm := hlam.2 e he0 h
  have hle : overDemand mk (posSupp d) r ≤ overDemand mk ∅ r := by
    simp [overDemand,hreq,hemp,setSum,sum_nonneg (fun j (_ : j ∈ posSupp d) => mk.s_nonneg j)]
  have hsub := hm.2 ∅ (fun B => (hm.1 B).trans hle)
  exact hn.ne_empty (Finset.subset_empty.mp hsub)

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M) :
    ∃ (T : ℕ) (P D : ℕ → M → ℝ), IsRun mk T P D ∧
      ∀ t < T, IsAlg2Output mk (P t) (posSupp (D t)) (D t) := by
  classical
  let Price := {p : M → ℝ // 0 ≤ p}
  have next (p : Price) : ∃ (r : Price) (d : M → ℝ), IsAlg2Output mk p (posSupp d) d ∧
      (¬ IsMinMaxOverDemanded mk p ∅ → IsIteration mk p d r) := by
    obtain ⟨z,hz,_⟩ := (theorem_4_3 mk p p.property).2
    let X := univ.filter (fun j => (ofLex (z j)).1 = 1)
    let d := fun j => if j ∈ X then Real.exp (ofLex (z j)).2 else 0
    have hs : posSupp d = X := by ext j; by_cases h : j ∈ X <;> simp [posSupp,d,h,Real.exp_pos]
    have ho : IsAlg2Output mk p (posSupp d) d := hs ▸ ⟨z,hz,rfl,fun _ => rfl⟩
    have hl := theorem_4_4 mk p p.property _ _ ho
    by_cases stop : IsMinMaxOverDemanded mk p ∅
    · exact ⟨p,d,ho,fun h => (h stop).elim⟩
    have hn : (posSupp d).Nonempty := by
      obtain ⟨δ,hδ,H⟩ := hl.2
      apply nonempty_iff_ne_empty.mpr
      intro hem
      apply stop
      simpa [hem] using H 0 le_rfl hδ
    have h0 : 0 ∈ stepSet mk p d := ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
    have hc := isLUB_csSup ⟨0,h0⟩ (stepBdd mk p d p.property hl.1 hn)
    have hc0 := hc.1 h0
    exact ⟨⟨p.val + sSup (stepSet mk p d) • d,fun j => add_nonneg (p.property j)
      (mul_nonneg hc0 (hl.1 j))⟩,d,ho,fun _ => ⟨hl,hn,_,hc,rfl⟩⟩
  choose R dir H using next
  let seq := fun t : ℕ => Nat.rec (motive := fun _ => Price) ⟨0,le_rfl⟩ (fun _ p => R p) t
  let P := fun t => (seq t).val
  let D := fun t => dir (seq t)
  have hd (t) : IsAlg2Output mk (P t) (posSupp (D t)) (D t) := (H _).1
  have hit (t) : ¬ IsMinMaxOverDemanded mk (P t) ∅ → IsIteration mk (P t) (D t) (P (t+1)) :=
    (H _).2
  have reaches : ∃ t, IsMinMaxOverDemanded mk (P t) ∅ := by
    by_contra! never
    have partialRun (T) : IsPartialRun mk T P D := ⟨rfl,fun t _ => hit t (never t)⟩
    let A := fun t => (range t).filter (EndsWithEventA mk P D)
    let f := fun t => ((A t).card : ℤ)
    have hb : BddAbove (Set.range f) := by
      refine ⟨(∑ j, mk.s j) * ((Fintype.card M : ℤ) + 1) * (Fintype.card N : ℤ),?_⟩
      rintro a ⟨t,rfl⟩
      exact proposition_5_1 mk t P D (partialRun t)
    obtain ⟨m,⟨t₀,rfl⟩,hm⟩ := hb.exists_isGreatest_of_nonempty (Set.range_nonempty f)
    apply (proposition_5_3 mk).2 ⟨P,D,t₀,partialRun,hd,?_⟩
    intro t ht hA
    have hs : A t₀ ⊆ A t := filter_subset_filter _ (range_mono ht)
    have hlt : A t ⊂ A (t+1) := by
      apply Finset.ssubset_iff_of_subset (filter_subset_filter _ (range_mono (Nat.le_succ t))) |>.2
      exact ⟨t,by simp [A,hA],by simp [A]⟩
    have hcard := (card_le_card hs).trans_lt (card_lt_card hlt)
    have hbound := hm (Set.mem_range_self (t+1) : f (t+1) ∈ Set.range f)
    exact (not_le_of_gt (show f t₀ < f (t+1) by dsimp [f]; exact_mod_cast hcard)) hbound
  exact ⟨Nat.find reaches,P,D,⟨⟨rfl,fun t ht => hit t (Nat.find_min reaches ht)⟩,
    Nat.find_spec reaches⟩,fun t _ => hd t⟩
