-- Prove2me | solution 1 for FrictionAuction.proposition_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:00:33.428433+00:00
-- url     : https://prove2.me/submissions/2ac8f958-53c3-46bc-b150-d99f5a848708

import Theorems.hex_f7.hex_a6.Thm_FrictionAuction_proposition_3_8
import Theorems.hex_46.hex_17.Thm_FrictionAuction_theorem_3_10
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

private lemma rankSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, rankMax mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, setSum x S ≤ rankMax mk i S p := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ FrictionAuction.box mk.s := by
    simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have memF (x) : x ∈ F ↔ x ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have extend (x) (hx : x ∈ demand mk i p) : ∃ y ∈ maxDemand mk i p, x ≤ y := by
    obtain ⟨y,hxy,hm⟩ := F.exists_le_maximal ((memF _).2 hx)
    exact ⟨y,⟨(memF _).1 hm.1,fun z hz h => le_antisymm (hm.2 ((memF _).2 hz) h) h⟩,hxy⟩
  let G := (boxFin mk.s).filter (fun x => x ∈ maxDemand mk i p)
  have memG (x) : x ∈ G ↔ x ∈ maxDemand mk i p := by
    simp only [G,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := extend x hx
  have hn : G.Nonempty := ⟨y,(memG _).2 hy⟩
  have he : rankMax mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  refine ⟨⟨z,((memG _).1 hz).1,hit⟩,fun v hv => ?_⟩
  obtain ⟨w,hw,hle⟩ := extend v hv
  exact (sum_le_sum (fun j (_ : j ∈ S) => hle j)).trans (G.le_sup' _ ((memG _).2 hw))

open Filter Topology
private lemma closedGood {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    IsClosed {e : ℝ | ∀ S, 0 ≤ underDemand mk S (p + max e 0 • d)} := by
  classical
  apply isClosed_iff_frequently.mpr
  intro c hc
  let P := fun e : ℝ => p + (max e 0) • d
  have hP (e : ℝ) (j : M) : 0 ≤ P e j := add_nonneg (hp j) (mul_nonneg (le_max_right ..) (hd j))
  have hcont (i : N) (x : M → ℤ) : Continuous (fun e => utility mk i x (P e)) := by
    apply continuous_const.sub
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul _ continuous_const
    apply (mk.q_cont i j).comp_continuous
    · change Continuous (fun e : ℝ => p j + max e 0 * d j)
      fun_prop
    · exact fun e => hP e j
  have keep (i : N) (x : M → ℤ) : ∀ᶠ e in 𝓝 c, x ∈ demand mk i (P e) → x ∈ demand mk i (P c) := by
    by_cases hx : x ∈ demand mk i (P c)
    · exact Eventually.of_forall fun _ _ => hx
    by_cases hb : x ∈ FrictionAuction.box mk.s
    · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ FrictionAuction.box mk.s, utility mk i x (P c) < utility mk i y (P c) := by
        by_contra! h
        exact hx ⟨hb,h⟩
      filter_upwards [(hcont i x).continuousAt.eventually_lt (hcont i y).continuousAt hlt] with e he hx'
      exact (he.not_ge (hx'.2 y hy)).elim
    · exact Eventually.of_forall fun _ h => (hb h.1).elim
  have hall : ∀ᶠ e in 𝓝 c, ∀ i : N, ∀ x ∈ boxFin mk.s,
      x ∈ demand mk i (P e) → x ∈ demand mk i (P c) :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun x _ => keep i x

  obtain ⟨r,hgood,hinc⟩ := (hc.and_eventually hall).exists
  intro S
  have hle (i : N) : rankMax mk i S (P r) ≤ rankMax mk i S (P c) := by
    obtain ⟨x,hx,hit⟩ := (rankSpec mk (P r) i S).1
    rw [hit]
    apply (rankSpec mk (P c) i S).2
    apply hinc i x _ hx
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using hx.1
  exact (hgood S).trans (sub_le_sub_right (sum_le_sum (fun i _ => hle i)) _)

private lemma localGood {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hl : LSC mk p d) (hg : ∀ S, 0 ≤ underDemand mk S p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e < δ → ∀ S, 0 ≤ underDemand mk S (p + e • d) := by
  classical
  obtain ⟨a,ha,H⟩ := proposition_3_8 mk p d hp hl.1
  obtain ⟨b,hb,Hb⟩ := hl.2
  have hX : IsMinMaxOverDemanded mk p (posSupp d) := by simpa using Hb 0 le_rfl hb
  obtain ⟨c,hc,C⟩ := theorem_3_10 mk p d hp hl.1 _ hX rfl
  refine ⟨min a c,lt_min ha hc,fun e he he' S => ?_⟩
  let A := S ∩ posSupp d
  let B := S \ posSupp d
  have hAB : A ∪ B = S := by ext j; by_cases h : j ∈ posSupp d <;> simp [A,B,h]
  have hA : A ⊆ posSupp d := inter_subset_right
  have hB : B ⊆ univ \ posSupp d := sdiff_subset_sdiff_left _ (subset_univ _)
  have h := (H e he (he'.trans_le (min_le_left ..))).2.1 A B hA hB
  have hA' : setSum mk.s A ≤ rankMinTot mk A (p + e • d) := by
    by_cases hn : A.Nonempty
    · obtain ⟨C1,C2⟩ := C e he (he'.trans_le (min_le_right ..))
      exact (C2.mp (C1.mp hl) A hA hn).le
    · have h0 := not_nonempty_iff_eq_empty.mp hn
      simp only [h0,rankMinTot,setSum,sum_empty]
      apply sum_nonneg
      intro i _
      unfold rankMin finMax
      split
      · rename_i h
        obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' h (fun x => setSum x ∅)
        simp [hx,setSum]
      · exact le_rfl
  have dis : Disjoint A B := disjoint_left.mpr (fun j hj h => (mem_sdiff.mp h).2 (mem_inter.mp hj).2)
  have hs : setSum mk.s S = setSum mk.s A + setSum mk.s B := hAB ▸ sum_union dis
  unfold underDemand at *
  rw [← hAB,h.2,hAB,hs]
  linarith [hg B]

private lemma segmentGood {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) (c : ℝ) (hc : IsLUB (stepSet mk p d) c)
    (hg : ∀ S, 0 ≤ underDemand mk S p) :
    ∀ r ∈ Set.Icc 0 c, ∀ S, 0 ≤ underDemand mk S (p + r • d) := by
  let G := {e : ℝ | ∀ S, 0 ≤ underDemand mk S (p + max e 0 • d)}
  have closed : IsClosed (G ∩ Set.Icc 0 c) := (closedGood mk p d hp hd).inter isClosed_Icc
  have h0 : 0 ∈ G := by simpa [G] using hg
  have allG : Set.Icc 0 c ⊆ G := by
    apply closed.Icc_subset_of_forall_exists_gt h0
    rintro r ⟨gr,hr,hrc⟩ y hyr
    have stable : LSC mk (p + r • d) d := by
      refine ⟨hd,c-r,sub_pos.mpr hrc,fun e he he' => ?_⟩
      obtain ⟨lam,hlam,hlt⟩ := (lt_isLUB_iff hc).1 (show r+e < c by linarith)
      simpa [add_smul,add_assoc] using hlam.2 (r+e) (add_nonneg hr he) hlt
    have pos : 0 ≤ p + r • d := fun j => add_nonneg (hp j) (mul_nonneg hr (hd j))
    obtain ⟨δ,hδ,H⟩ := localGood mk _ _ pos stable (by simpa [G,max_eq_left hr] using gr)
    obtain ⟨e,he,hb⟩ := exists_between (lt_min hδ (sub_pos.mpr hyr))
    have hey := hb.trans_le (min_le_right ..)
    refine ⟨r+e,?_,by exact lt_add_of_pos_right _ he,by linarith⟩
    simpa [G,max_eq_left (add_nonneg hr he.le),add_smul,add_assoc] using H e he (hb.trans_le (min_le_left ..))
  exact fun r hr => by simpa [G,max_eq_left hr.1] using allG hr

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (T : ℕ) (P D : ℕ → M → ℝ) (hrun : IsPartialRun mk T P D) :
    (∀ t ≤ T, ∀ X : Finset M, 0 ≤ underDemand mk X (P t)) ∧
      ∀ t < T, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ X : Finset M,
        0 ≤ underDemand mk X (P t + θ • (P (t + 1) - P t)) := by
  classical
  have init (S : Finset M) : 0 ≤ underDemand mk S 0 := by
    have hS : 0 ≤ setSum mk.s S := sum_nonneg (fun j _ => mk.s_nonneg j)
    have each (i : N) : setSum mk.s S ≤ rankMax mk i S 0 := by
      apply (rankSpec mk 0 i S).2
      have hb : mk.s ∈ FrictionAuction.box mk.s := fun j => ⟨mk.s_nonneg j,le_rfl⟩
      refine ⟨hb,fun y hy => ?_⟩
      simpa [utility,mk.q_zero] using mk.v_mono i y hy _ hb (fun j => (hy j).2)
    have hi : Nonempty N := Fintype.card_pos_iff.mp (by linarith [mk.two_le_card])
    have h := single_le_sum (s := univ) (f := fun i => rankMax mk i S 0) (fun i _ => hS.trans (each i))
      (mem_univ (Classical.choice hi))
    exact sub_nonneg.mpr ((each _).trans h)
  have inv (t : ℕ) (ht : t ≤ T) : 0 ≤ P t ∧ ∀ S, 0 ≤ underDemand mk S (P t) := by
    induction t with
    | zero => rw [hrun.1]; exact ⟨le_rfl,init⟩
    | succ t ih =>
      obtain ⟨hp,hg⟩ := ih (by omega)
      obtain ⟨hl,_,c,hc,hp'⟩ := hrun.2 t (by omega)
      have hc0 : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
      rw [hp']
      exact ⟨fun j => add_nonneg (hp j) (mul_nonneg hc0 (hl.1 j)),
        segmentGood mk _ _ hp hl.1 c hc hg c ⟨hc0,le_rfl⟩⟩
  refine ⟨fun t ht => (inv t ht).2,fun t ht θ hθ h1 => ?_⟩
  obtain ⟨hp,hg⟩ := inv t ht.le
  obtain ⟨hl,_,c,hc,hp'⟩ := hrun.2 t ht
  have hc0 : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
  rw [hp',add_sub_cancel_left,smul_smul]
  exact segmentGood mk _ _ hp hl.1 c hc hg _ ⟨mul_nonneg hθ hc0,by simpa using mul_le_mul_of_nonneg_right h1 hc0⟩
