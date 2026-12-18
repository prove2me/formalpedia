-- Prove2me | solution 2 for FrictionAuction.proposition_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:51.149637+00:00
-- url     : https://prove2.me/submissions/749a1e7f-9ef6-417e-9977-5a46c024f2a9

import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Theorems.hex_df.hex_80.Thm_DiscreteConvex_MConvexFunctions_mnat_convex_iff_exchange_axiom
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset DiscreteConvex.MConvexFunctions
open DiscreteConvex.EconomicEquilibrium

private noncomputable def costNeg (x : WithBot ℝ) : WithTop ℝ :=
  x.recBotCoe ⊤ (fun r => ((-r : ℝ) : WithTop ℝ))
private lemma costNeg_add (x y : WithBot ℝ) : costNeg (x+y) = costNeg x + costNeg y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp [costNeg, -WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithBot.coe_add, ← WithTop.coe_add,add_comm]
private lemma costNeg_anti {x y : WithBot ℝ} (h : x ≤ y) : costNeg y ≤ costNeg x := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;> simp_all [costNeg,-WithTop.LinearOrderedAddCommGroup.coe_neg]
private lemma costNeg_max (x y : WithBot ℝ) : costNeg (max x y) = min (costNeg x) (costNeg y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (costNeg_anti h)]
  · rw [max_eq_left h,min_eq_left (costNeg_anti h)]
private lemma costNeg_sup {α : Type} (S : Finset α) (f : α → WithBot ℝ) :
    costNeg (S.sup f) = S.inf (fun j => costNeg (f j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => simp [sup_insert,inf_insert,costNeg_max,ih]

private def pad {M : Type} [Fintype M] (x : M → ℤ) : Option M → ℤ :=
  fun j => j.elim (-(∑ k, x k)) x

private lemma liftExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (x y : M → ℤ) (hx : x ∈ FrictionAuction.box mk.s) (hy : y ∈ FrictionAuction.box mk.s)
    (j : Option M) (hj : pad y j < pad x j) :
    ∃ k : Option M, pad x k < pad y k ∧
      let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
      let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
      x' ∈ FrictionAuction.box mk.s ∧ y' ∈ FrictionAuction.box mk.s ∧
        mk.v i x + mk.v i y ≤ mk.v i x' + mk.v i y' ∧
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  classical
  let U := fun z => if z ∈ FrictionAuction.box mk.s then ((mk.v i z : ℝ) : WithBot ℝ) else ⊥
  let f := fun z => costNeg (U z)
  have hu : MNaturalConcave U := mk.v_mnat i
  have dom : DomZ f = UDom U := by
    ext z
    by_cases h : z ∈ FrictionAuction.box mk.s <;> simp [DomZ,UDom,f,U,h,costNeg]
  have hm : MNaturalConvex f := by
    apply (mnat_convex_iff_exchange_axiom f (dom ▸ hu.1)).mpr
    intro x hx y hy j hj
    rw [dom] at hx hy
    have H := costNeg_anti (hu.2 x hx y hy j hj)
    simp only [costNeg_max,costNeg_sup,costNeg_add] at H
    exact H
  have val (z) (hz : z ∈ FrictionAuction.box mk.s) :
      LiftedFunction f (pad z) = ((-mk.v i z : ℝ) : WithTop ℝ) := by
    simp [LiftedFunction,pad,f,U,hz,costNeg,Option.elim]
  obtain ⟨k,hk,H⟩ := hm (pad x) (by simp [DomZ,val x hx]) (pad y) (by simp [DomZ,val y hy])
    j (by simpa [SuppPos] using hj)
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  let X := fun w => pad x w - CharVec j w + CharVec k w
  let Y := fun w => pad y w + CharVec j w - CharVec k w
  change LiftedFunction f X + LiftedFunction f Y ≤ _ at H
  rw [val x hx,val y hy,← WithTop.coe_add] at H
  have finX : LiftedFunction f X ≠ ⊤ := fun eq => by simp [eq] at H
  have finY : LiftedFunction f Y ≠ ⊤ := fun eq => by simp [eq] at H
  have unpack (Z : Option M → ℤ) (hz : LiftedFunction f Z ≠ ⊤) :
      (fun w => Z (some w)) ∈ FrictionAuction.box mk.s ∧ pad (fun w => Z (some w)) = Z := by
    unfold LiftedFunction at hz
    split at hz
    · rename_i eq
      constructor
      · by_contra h
        simp [f,U,h,costNeg] at hz
      · ext w
        cases w <;> simp [pad,Option.elim,eq]
    · contradiction
  obtain ⟨hX,hpX⟩ := unpack X finX
  obtain ⟨hY,hpY⟩ := unpack Y finY
  refine ⟨hX,hY,?_,hpX,hpY⟩
  rw [← hpX,← hpY,val _ hX,val _ hY,← WithTop.coe_add,WithTop.coe_le_coe] at H
  change -(mk.v i _) + -(mk.v i _) ≤ -(mk.v i x) + -(mk.v i y) at H
  change mk.v i x + mk.v i y ≤ mk.v i (fun w => X (some w)) + mk.v i (fun w => Y (some w))
  linarith

private lemma sumChar {M : Type} [Fintype M] [DecidableEq M] (q : M → ℝ) (j : Option M) :
    (∑ w, q w * (CharVec j (some w) : ℝ)) = j.elim 0 q := by
  cases j with
  | none => simp [CharVec,Option.elim]
  | some u => simp [CharVec,Option.elim,ite_mul,mul_ite]

private lemma demandExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p r : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ r) (x y : M → ℤ)
    (hx : x ∈ demand mk i p) (hy : y ∈ demand mk i r)
    (j : Option M) (hj : pad y j < pad x j) (heq : j.elim 0 p = j.elim 0 r) :
    ∃ k : Option M, pad x k < pad y k ∧ ∃ x' ∈ demand mk i p, ∃ y' ∈ demand mk i r,
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  obtain ⟨k,hk,hx',hy',hv,hX,hY⟩ := liftExchange mk i x y hx.1 hy.1 j hj
  let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
  let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
  have he (v : Option M) : v.elim 0 (fun w => mk.q i w (p w)) ≤ v.elim 0 (fun w => mk.q i w (r w)) := by
    cases v with
    | none => exact le_rfl
    | some k => exact (mk.q_strictMono i k).monotoneOn (hp k) ((hp k).trans (hle k)) (hle k)
  have hjq : j.elim 0 (fun w => mk.q i w (p w)) = j.elim 0 (fun w => mk.q i w (r w)) := by
    cases j with
    | none => rfl
    | some j => exact congrArg (mk.q i j) heq
  have H : utility mk i x p + utility mk i y r ≤ utility mk i x' p + utility mk i y' r := by
    unfold utility
    dsimp only [x',y']
    simp only [Int.cast_add,Int.cast_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sumChar]
    linarith [he k]
  have h1 := hx.2 x' hx'
  have h2 := hy.2 y' hy'
  refine ⟨k,hk,x',⟨hx',fun z hz => (hx.2 z hz).trans (by linarith)⟩,
    y',⟨hy',fun z hz => (hy.2 z hz).trans (by linarith)⟩,hX,hY⟩

private def deficit {M : Type} [Fintype M] (x y : M → ℤ) : ℤ := ∑ w, max (pad x w - pad y w) 0

private lemma deficit_step {M : Type} [Fintype M] [DecidableEq M] (x y x' y' : M → ℤ)
    (j k : Option M) (hj : pad y j < pad x j) (hk : pad x k < pad y k)
    (hx : pad x' = fun w => pad x w - CharVec j w + CharVec k w)
    (hy : pad y' = fun w => pad y w + CharVec j w - CharVec k w) :
    deficit x' y < deficit x y ∧ deficit x y' < deficit x y := by
  have hne : j ≠ k := fun eq => (eq ▸ hj).not_gt hk
  have he (w : Option M) : max (pad x' w - pad y w) 0 = max (pad x w - pad y w) 0 - CharVec j w ∧
      max (pad x w - pad y' w) 0 = max (pad x w - pad y w) 0 - CharVec j w := by
    rw [hx,hy]
    by_cases hw : w = j
    · subst w; simp [CharVec,hne]; omega
    · by_cases hw' : w = k
      · subst w; simp [CharVec,hw]; omega
      · simp [CharVec,hw,hw']
  have hsum : ∑ w, CharVec j w = 1 := by simp [CharVec]
  unfold deficit
  simp_rw [fun w => (he w).1,fun w => (he w).2,sum_sub_distrib,hsum]
  omega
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

private def optInd {M : Type} [DecidableEq M] (X : Finset M) (k : Option M) : ℤ :=
  k.elim 0 (fun j => if j ∈ X then 1 else 0)
private lemma char_sum {M : Type} [DecidableEq M] (X : Finset M) (k : Option M) :
    (∑ w ∈ X, CharVec k (some w)) = optInd X k := by
  cases k <;> simp [optInd,CharVec,Option.elim]

private lemma mixDemand {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) (S : Finset M) (n : ℤ)
    (hfix : ∀ z ∈ demand mk i p, setSum z S = n)
    (x y : M → ℤ) (hx : x ∈ demand mk i p) (hy : y ∈ demand mk i p) :
    ∃ z ∈ demand mk i p, (∀ j ∈ S, z j = x j) ∧ ∀ j ∉ S, z j = y j := by
  classical
  let F := (boxFin mk.s).filter (fun z => z ∈ demand mk i p ∧ ∀ j ∉ S, z j = y j)
  have hm z : z ∈ F ↔ z ∈ demand mk i p ∧ ∀ j ∉ S, z j = y j := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨z,hz,H⟩ := F.exists_min_image (deficit x) ⟨y,(hm _).2 ⟨hy,fun _ _ => rfl⟩⟩
  obtain ⟨hz',hout⟩ := (hm _).1 hz
  have ge (j) (hj : j ∈ S) : x j ≤ z j := by
    by_contra! h
    have hpz : pad z (some j) < pad x (some j) := h
    obtain ⟨k,hk,x',hx',z',hnew,hX,hZ⟩ := demandExchange mk i p p hp le_rfl x z hx hz' (some j) hpz rfl
    have hc w : z' w = z w + CharVec (some j) (some w) - CharVec k (some w) := congrFun hZ (some w)
    have sumZ : setSum z' S = setSum z S + 1 - optInd S k := by
      simp [setSum,hc,sum_sub_distrib,sum_add_distrib,char_sum,optInd,Option.elim,hj]
    have hk1 : optInd S k = 1 := by linarith [hfix z' hnew,hfix z hz']
    have hF : z' ∈ F := by
      refine (hm _).2 ⟨hnew,fun w hw => ?_⟩
      cases k with
      | none => simp [optInd,Option.elim] at hk1
      | some k =>
        have hkS : k ∈ S := by simpa [optInd,Option.elim] using hk1
        have hwj : w ≠ j := fun e => hw (e ▸ hj)
        have hwk : w ≠ k := fun e => hw (e ▸ hkS)
        simp [hc,CharVec,hwj,hwk,hout w hw]
    exact (deficit_step x z x' z' _ _ hpz hk hX hZ).2.not_ge (H z' hF)
  refine ⟨z,hz',fun j hj => le_antisymm ?_ (ge j hj),hout⟩
  by_contra! h
  have lt := sum_lt_sum ge ⟨j,hj,h⟩
  exact lt.ne ((hfix x hx).trans (hfix z hz').symm)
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
  obtain ⟨a,ha,H⟩ := active_requirement_after_perturbation mk p d hp hl.1
  obtain ⟨b,hb,Hb⟩ := hl.2
  refine ⟨min a b,lt_min ha hb,fun e he he' S => ?_⟩
  let q := p + e • d
  let X := posSupp d
  let A := S ∩ X
  let B := S \ X
  let C := X \ A
  have hAX : A ⊆ X := inter_subset_right
  have part (x : M → ℤ) : setSum x C + setSum x A = setSum x X := sum_sdiff hAX
  have hAB : A ∪ B = S := by ext j; by_cases h : j ∈ X <;> simp [A,B,h]
  have dis : Disjoint A B := disjoint_left.mpr (fun j hj h => (mem_sdiff.mp h).2 (mem_inter.mp hj).2)
  have joinAB (x : M → ℤ) : setSum x S = setSum x A + setSum x B := hAB ▸ sum_union dis
  have hle : p ≤ q := fun j => le_add_of_nonneg_right (mul_nonneg he.le (hl.1 j))
  have hq : 0 ≤ q := hp.trans hle
  have touch : ∀ j ∈ B, p j = q j := by
    intro j hj
    have hn := (mem_sdiff.mp hj).2
    have eq : d j = 0 := le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))) (hl.1 j)
    simp [q,eq]
  have each (i : N) : req mk i X q - req mk i C q + rankMax mk i B p ≤ rankMax mk i S q := by
    obtain ⟨x,hx,hit⟩ := (req_spec mk q i C).1
    obtain ⟨y,hy,rank⟩ := (rankSpec mk q i B).1
    obtain ⟨z,hz,hza,hzb⟩ := mixDemand mk q hq i X _ (fun w hw => (H e he (he'.trans_le (min_le_left ..)) i w hw).2) x y hx hy
    have hzA : setSum z A = setSum x A := sum_congr rfl (fun j hj => hza j (hAX hj))
    have hzB : setSum z B = setSum y B := sum_congr rfl (fun j hj => hzb j (mem_sdiff.mp hj).2)
    have hmo := (proposition_3_6 mk p q hp hle B touch i).1.2
    linarith [joinAB z,part x,(req_spec mk q i X).2 x hx,(rankSpec mk q i S).2 z hz]
  have hO := (Hb e he.le (he'.trans_le (min_le_right ..))).1 C
  change overDemand mk C q ≤ overDemand mk X q at hO
  unfold overDemand at hO
  have Hsum := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_sub_distrib] at Hsum
  have hB := hg B
  unfold underDemand rankMaxTot at hB ⊢
  linarith [part mk.s,joinAB mk.s]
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
