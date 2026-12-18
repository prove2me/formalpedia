-- Prove2me | solution 1 for FrictionAuction.active_requirement_after_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:54.327032+00:00
-- url     : https://prove2.me/submissions/6d545270-656e-4e7a-9df4-4441ce2a301b

import Theorems.hex_5e.hex_41.Thm_FrictionAuction_lemma_3_7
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

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ i : N, ∀ x ∈ demand mk i (p + e • d),
        x ∈ demand mk i p ∧ setSum x (posSupp d) = req mk i (posSupp d) p := by
  classical
  obtain ⟨δ,hδ,H⟩ := lemma_3_7 mk p d hp hd
  refine ⟨δ,hδ,fun e he heδ i x hx => ?_⟩
  let r := p + e • d
  let X := posSupp d
  have hx0 := (H e he heδ i).1 hx
  refine ⟨hx0,?_⟩
  let F := (boxFin mk.s).filter (fun y => y ∈ demand mk i p ∧ setSum y X = req mk i X p)
  have memF y : y ∈ F ↔ y ∈ demand mk i p ∧ setSum y X = req mk i X p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨z,hz,hit⟩ := (req_spec mk p i X).1
  obtain ⟨y,hy,hm⟩ := F.exists_min_image (deficit x) ⟨z,(memF _).2 ⟨hz,hit.symm⟩⟩
  obtain ⟨hy0,hyX⟩ := (memF _).1 hy
  apply le_antisymm _ ((req_spec mk p i X).2 x hx0)
  by_contra! h
  obtain ⟨j,hj,hxy⟩ : ∃ j ∈ X, y j < x j := by
    by_contra! hh
    exact h.not_ge (hyX ▸ sum_le_sum hh)
  have hpad : pad y (some j) < pad x (some j) := hxy
  obtain ⟨k,hk,x',hx',y',hy',hX,hY⟩ := demandExchange mk i p p hp le_rfl x y hx0 hy0 (some j) hpad rfl
  have dd := (deficit_step x y x' y' _ _ hpad hk hX hY).2
  have hyt : setSum y' X = setSum y X + 1 - optInd X k := by
    have hh (w : M) : y' w = y w + CharVec (some j) (some w) - CharVec k (some w) := congrFun hY (some w)
    simp [setSum,hh,sum_sub_distrib,sum_add_distrib,char_sum,optInd,Option.elim,hj]
  have hin : optInd X k ≠ 1 := by
    intro hh
    have hmem := (memF y').2 ⟨hy',by omega⟩
    exact dd.not_ge (hm _ hmem)
  let Q := fun w => mk.q i w (p w)
  let R := fun w => mk.q i w (r w)
  have hk0 : k.elim 0 R = k.elim 0 Q := by
    cases k with
    | none => rfl
    | some u =>
      have hnu : u ∉ X := fun hu => hin (by simp [optInd,Option.elim,hu])
      have hdu : d u = 0 := le_antisymm (not_lt.mp (fun h => hnu (mem_filter.mpr ⟨mem_univ _,h⟩))) (hd u)
      simp [R,Q,r,hdu,Option.elim]
  have hqj : Q j < R j := by
    have hp' : p j < r j := lt_add_of_pos_right _ (mul_pos he ((mem_filter.mp hj).2))
    exact mk.q_strictMono i j (hp j) ((hp j).trans hp'.le) hp'
  have pay (S : M → ℝ) : (∑ w, S w * (x' w : ℝ)) = (∑ w, S w * (x w : ℝ)) - S j + k.elim 0 S := by
    have hh (w : M) : x' w = x w - CharVec (some j) (some w) + CharVec k (some w) := congrFun hX (some w)
    simp only [hh,Int.cast_add,Int.cast_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sumChar]
    rfl
  have u0 := hx'.2 x hx0.1
  have u1 := hx.2 x' hx'.1
  change mk.v i x - _ ≤ mk.v i x' - ∑ w, Q w * (x' w : ℝ) at u0
  change mk.v i x' - (∑ w, R w * (x' w : ℝ)) ≤ mk.v i x - _ at u1
  rw [pay] at u0 u1
  change mk.v i x - (∑ w, Q w * (x w : ℝ)) ≤ _ at u0
  change _ ≤ mk.v i x - (∑ w, R w * (x w : ℝ)) at u1
  linarith
