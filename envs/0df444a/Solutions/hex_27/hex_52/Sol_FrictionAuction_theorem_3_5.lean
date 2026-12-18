-- Prove2me | solution 1 for FrictionAuction.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:05:50.607711+00:00
-- url     : https://prove2.me/submissions/001fc17f-5ac5-4eff-b17f-1ccc82a33c34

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

private def extreme {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (lo : Bool)
    (mk : Market N M) (i : N) (p : M → ℝ) (x : M → ℤ) : Prop :=
  x ∈ demand mk i p ∧ ∀ y ∈ demand mk i p,
    if lo then setSum x univ ≤ setSum y univ else setSum y univ ≤ setSum x univ

private lemma minExtreme {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (hp : 0 ≤ p) (x : M → ℤ) : x ∈ minDemand mk i p ↔ extreme true mk i p x := by
  constructor
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    change setSum x univ ≤ setSum y univ
    by_contra! h
    have hlt : pad x none < pad y none := neg_lt_neg h
    obtain ⟨k,hk,y',hy',x',hx',_,H⟩ := demandExchange mk i p p hp le_rfl y x hy hx.1 none hlt rfl
    cases k with
    | none => exact hk.not_gt hlt
    | some k =>
      have he w := congrFun H (some w)
      simp [pad,CharVec,Option.elim] at he
      have eq := hx.2 x' hx' (fun w => by by_cases hw : w = k <;> simp [he,hw])
      have hh := he k
      simp [eq] at hh <;> omega
  · rintro ⟨hx,H⟩
    refine ⟨hx,fun y hy hyx => ?_⟩
    by_contra hn
    obtain ⟨k,hk⟩ : ∃ k, y k < x k := by
      by_contra! h; exact hn (le_antisymm hyx h)
    have h := sum_lt_sum (s := univ) (fun j _ => hyx j) ⟨k,mem_univ _,hk⟩
    exact h.not_ge (H y hy)

private lemma maxExtreme {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (hp : 0 ≤ p) (x : M → ℤ) : x ∈ maxDemand mk i p ↔ extreme false mk i p x := by
  constructor
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    change setSum y univ ≤ setSum x univ
    by_contra! h
    have hlt : pad y none < pad x none := neg_lt_neg h
    obtain ⟨k,hk,x',hx',y',hy',H,_⟩ := demandExchange mk i p p hp le_rfl x y hx.1 hy none hlt rfl
    cases k with
    | none => exact hk.not_gt hlt
    | some k =>
      have he w := congrFun H (some w)
      simp [pad,CharVec,Option.elim] at he
      have eq := hx.2 x' hx' (fun w => by by_cases hw : w = k <;> simp [he,hw])
      have hh := he k
      simp [eq] at hh <;> omega
  · rintro ⟨hx,H⟩
    refine ⟨hx,fun y hy hxy => ?_⟩
    by_contra hn
    obtain ⟨k,hk⟩ : ∃ k, x k < y k := by
      by_contra! h; exact hn (le_antisymm h hxy)
    have h := sum_lt_sum (s := univ) (fun j _ => hxy j) ⟨k,mem_univ _,hk⟩
    exact h.not_ge (H y hy)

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

private lemma pick {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (lo : Bool) (g : (M → ℤ) → ℤ) :
    ∃ x, extreme lo mk i p x ∧ ∀ z, extreme lo mk i p z → g x ≤ g z := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ FrictionAuction.box mk.s := by
    simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have hm (x) : x ∈ F ↔ x ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  obtain ⟨w,hw,_⟩ := (req_spec mk p i ∅).1
  obtain ⟨b,hb',H⟩ := F.exists_min_image (fun x => if lo then setSum x univ else -setSum x univ)
    ⟨w,(hm _).2 hw⟩
  have he : extreme lo mk i p b := by
    refine ⟨(hm _).1 hb',fun z hz => ?_⟩
    have hh := H z ((hm _).2 hz)
    cases lo <;> simpa using hh
  let G := F.filter (extreme lo mk i p)
  have hG z : z ∈ G ↔ extreme lo mk i p z := by
    simp only [G,mem_filter,hm,and_iff_right_iff_imp]
    exact fun h => h.1
  obtain ⟨x,hx,H⟩ := G.exists_min_image g ⟨b,(hG _).2 he⟩
  exact ⟨x,(hG x).1 hx,fun z hz => H z ((hG z).2 hz)⟩

private lemma matching {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p r : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ r) (lo : Bool) (x y : M → ℤ)
    (hx : extreme lo mk i p x) (hy : extreme lo mk i r y)
    (hmin : ∀ x' y', extreme lo mk i p x' → extreme lo mk i r y' →
      deficit x y ≤ deficit x' y ∨ deficit x y ≤ deficit x y') :
    (∀ j, p j = r j → x j ≤ y j) ∧ setSum y univ ≤ setSum x univ := by
  have good (j : Option M) (he : j.elim 0 p = j.elim 0 r) : pad x j ≤ pad y j := by
    by_contra! hj
    obtain ⟨k,hk,x',hx',y',hy',hX,hY⟩ := demandExchange mk i p r hp hle x y hx.1 hy.1 j hj he
    have cX := congrFun hX none
    have cY := congrFun hY none
    change -setSum x' univ = -setSum x univ - _ + _ at cX
    change -setSum y' univ = -setSum y univ + _ - _ at cY
    have hn := hx.2 x' hx'
    have hn' := hy.2 y' hy'
    have same : setSum x' univ = setSum x univ ∧ setSum y' univ = setSum y univ := by
      cases lo <;> simp only [Bool.false_eq_true,if_false,if_true] at hn hn' <;> omega
    have ex : extreme lo mk i p x' := ⟨hx',fun z hz => same.1 ▸ hx.2 z hz⟩
    have ey : extreme lo mk i r y' := ⟨hy',fun z hz => same.2 ▸ hy.2 z hz⟩
    obtain ⟨hlt,hlt'⟩ := deficit_step _ _ _ _ _ _ hj hk hX hY
    exact (hmin x' y' ex ey).elim hlt.not_ge hlt'.not_ge
  exact ⟨fun j hj => good (some j) hj,neg_le_neg_iff.mp (good none rfl)⟩

private lemma both {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p r : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ r) (i : N) (lo : Bool) :
    (∀ x, extreme lo mk i p x → ∃ y, extreme lo mk i r y ∧
      (∀ j, p j = r j → x j ≤ y j) ∧ setSum y univ ≤ setSum x univ) ∧
    (∀ y, extreme lo mk i r y → ∃ x, extreme lo mk i p x ∧
      (∀ j, p j = r j → x j ≤ y j) ∧ setSum y univ ≤ setSum x univ) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,H⟩ := pick mk i r lo (deficit x)
    exact ⟨y,hy,matching mk i p r hp hle lo x y hx hy (fun _ y' _ hy' => Or.inr (H y' hy'))⟩
  · intro y hy
    obtain ⟨x,hx,H⟩ := pick mk i p lo (fun x => deficit x y)
    exact ⟨x,hx,matching mk i p r hp hle lo x y hx hy (fun x' _ hx' _ => Or.inl (H x' hx'))⟩

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p p' : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hpp' : p ≤ p') (i : N) :
    (∀ x ∈ minDemand mk i p, ∃ x' ∈ minDemand mk i p',
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x ∈ maxDemand mk i p, ∃ x' ∈ maxDemand mk i p',
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x' ∈ minDemand mk i p', ∃ x ∈ minDemand mk i p,
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x' ∈ maxDemand mk i p', ∃ x ∈ maxDemand mk i p,
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) := by
  have hr : 0 ≤ p' := (show 0 ≤ p from hp).trans hpp'
  simp only [minExtreme mk i p hp,minExtreme mk i p' hr,maxExtreme mk i p hp,maxExtreme mk i p' hr]
  have hm := both mk p p' hp hpp' i true
  have hM := both mk p p' hp hpp' i false
  exact ⟨hm.1,hM.1,hm.2,hM.2⟩
