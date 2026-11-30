-- Prove2me | solution 1 for BunkbedAux.cancel_on_X
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-12T02:27:17.953987+00:00
-- url     : https://prove2.me/submissions/af8044ac-506a-46ae-a728-4599d06e1dec

import Definitions.hex_66.hex_4c.Def_BunkbedWZSurgery
open Bunkbed Bunkbed.Hyper Finset SimpleGraph


/-- which pairs of a triple a state joins -/
def joinsAB (σ : WZ) : Prop := σ = .abc ∨ σ = .ab_c
def joinsBC (σ : WZ) : Prop := σ = .abc ∨ σ = .a_bc
def joinsAC (σ : WZ) : Prop := σ = .abc ∨ σ = .ac_b

/-- The edges a state contributes, as a three-way alternative. -/
lemma mem_edges_iff {V : Type*} [DecidableEq V] (σ : WZ) (a b c : V) (l : Fin 2)
    (u v : V × Fin 2) :
    s(u, v) ∈ σ.edges (a, b, c) l ↔
      (joinsAB σ ∧ s(u, v) = s(((a, l) : V × Fin 2), (b, l)))
      ∨ (joinsBC σ ∧ s(u, v) = s(((b, l) : V × Fin 2), (c, l)))
      ∨ (joinsAC σ ∧ s(u, v) = s(((a, l) : V × Fin 2), (c, l))) := by
  cases σ <;>
    simp only [WZ.edges, joinsAB, joinsBC, joinsAC, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, reduceCtorEq, false_or, or_false, true_or, or_true, true_and,
      false_and, and_true, and_false] <;> tauto

-- the mirror forms of Proposition 3.7, also finite checks
lemma prop37_mirror_i : ∀ q : WZExt, WZExt.inLamSq q = true → (WZExt.toPair q).2 = WZ.abc →
    ((WZExt.toPair (WZExt.eta q)).2 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).2 = WZ.ab_c) ∧
    ((WZExt.toPair (WZExt.eta q)).1 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).1 = WZ.ac_b) := by
  decide
lemma prop37_mirror_ii : ∀ q : WZExt, WZExt.inLamSq q = true →
    ((WZExt.toPair q).2 = WZ.abc ∨ (WZExt.toPair q).2 = WZ.ab_c) →
    ((WZExt.toPair (WZExt.eta q)).2 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).2 = WZ.ab_c) := by
  decide
lemma prop37_mirror_iii : ∀ q : WZExt, WZExt.inLamSq q = true →
    ((WZExt.toPair q).2 = WZ.abc ∨ (WZExt.toPair q).2 = WZ.ac_b) →
    ((WZExt.toPair (WZExt.eta q)).1 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).1 = WZ.ac_b) := by
  decide
-- Lambda^2_+ is closed under the level swap
lemma inLamSq_rho : ∀ q : WZExt, WZExt.inLamSq q = true → WZExt.inLamSq (WZExt.rho q) = true := by
  decide
-- inside Lambda^2_+ the state a|bc never occurs, so joinsBC forces abc
lemma no_a_bc : ∀ q : WZExt, WZExt.inLamSq q = true →
    (WZExt.toPair q).1 ≠ WZ.a_bc ∧ (WZExt.toPair q).2 ≠ WZ.a_bc := by decide

lemma htri : ∀ i : Fin 6, hollomTriple i = (hollomTr i, hollomPath i.castSucc, hollomPath i.succ) := by decide

private lemma mem_posts {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V)
    (u v : V × Fin 2) :
    s(u, v) ∈ posts T ↔ u.1 = v.1 ∧ u.1 ∈ T ∧ u.2 ≠ v.2 := by
  obtain ⟨a, i⟩ := u; obtain ⟨b, j⟩ := v
  simp only [posts, mem_image, Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)⟩ <;> simp_all
  · rintro ⟨rfl, hT, hij⟩
    exact ⟨a, hT, by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma wzadj {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (t : ι → (V × V × V)) (T : Finset V) (ψ : ι × Fin 2 → WZ)
    (u v : V × Fin 2) :
    (wzGraph t T ψ).Adj u v ↔
      ((∃ p : ι × Fin 2, s(u, v) ∈ (ψ p).edges (t p.1) p.2)
        ∨ (u.1 = v.1 ∧ u.1 ∈ T ∧ u.2 ≠ v.2)) ∧ u ≠ v := by
  rw [wzGraph, ofEdges, fromEdgeSet_adj]
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_biUnion,
    Finset.mem_univ, true_and, mem_posts]


lemma distinct_ab : ∀ i : Fin 6, hollomTr i ≠ hollomPath i.castSucc := by decide
lemma distinct_ac : ∀ i : Fin 6, hollomTr i ≠ hollomPath i.succ := by decide
lemma distinct_bc : ∀ i : Fin 6, hollomPath i.castSucc ≠ hollomPath i.succ := by decide
lemma flip_ne : ∀ l : Fin 2, l ≠ lvlSwap l := by decide

lemma adjAB (ψ : Fin 6 × Fin 2 → WZ) (i : Fin 6) (l : Fin 2) (h : joinsAB (ψ (i, l))) :
    (wzGraph hollomTriple hollomT ψ).Adj (hollomTr i, l) (hollomPath i.castSucc, l) := by
  rw [wzadj]
  refine ⟨Or.inl ⟨(i, l), ?_⟩, ?_⟩
  · rw [mem_edges_iff (a := (hollomTriple i).1) (b := (hollomTriple i).2.1)
        (c := (hollomTriple i).2.2)]
    · exact Or.inl ⟨h, by rw [htri]⟩
  · simp only [ne_eq, Prod.mk.injEq, not_and]
    exact fun hc => absurd hc (distinct_ab i)

lemma adjBC (ψ : Fin 6 × Fin 2 → WZ) (i : Fin 6) (l : Fin 2) (h : joinsBC (ψ (i, l))) :
    (wzGraph hollomTriple hollomT ψ).Adj (hollomPath i.castSucc, l) (hollomPath i.succ, l) := by
  rw [wzadj]
  refine ⟨Or.inl ⟨(i, l), ?_⟩, ?_⟩
  · rw [mem_edges_iff (a := (hollomTriple i).1) (b := (hollomTriple i).2.1)
        (c := (hollomTriple i).2.2)]
    · exact Or.inr (Or.inl ⟨h, by rw [htri]⟩)
  · simp only [ne_eq, Prod.mk.injEq, not_and]
    exact fun hc => absurd hc (distinct_bc i)

lemma adjAC (ψ : Fin 6 × Fin 2 → WZ) (i : Fin 6) (l : Fin 2) (h : joinsAC (ψ (i, l))) :
    (wzGraph hollomTriple hollomT ψ).Adj (hollomTr i, l) (hollomPath i.succ, l) := by
  rw [wzadj]
  refine ⟨Or.inl ⟨(i, l), ?_⟩, ?_⟩
  · rw [mem_edges_iff (a := (hollomTriple i).1) (b := (hollomTriple i).2.1)
        (c := (hollomTriple i).2.2)]
    · exact Or.inr (Or.inr ⟨h, by rw [htri]⟩)
  · simp only [ne_eq, Prod.mk.injEq, not_and]
    exact fun hc => absurd hc (distinct_ac i)

lemma adjPost (ψ : Fin 6 × Fin 2 → WZ) (t : Fin 10) (ht : t ∈ hollomT) (l : Fin 2) :
    (wzGraph hollomTriple hollomT ψ).Adj (t, l) (t, lvlSwap l) := by
  rw [wzadj]
  refine ⟨Or.inr ⟨rfl, ht, flip_ne l⟩, ?_⟩
  simp only [ne_eq, Prod.mk.injEq, not_and]
  exact fun _ => flip_ne l


lemma fmap_tr (e : Fin 6) (i : Fin 6) (l : Fin 2) : surgeryMap e (hollomTr i, l) = (hollomTr i, l) := by
  have : reflected e (hollomTr i) = false := by revert e i; decide
  simp [surgeryMap, this]

lemma fmap_pth_of_lt (e : Fin 6) (j : Fin 7) (hj : e.val < j.val) (l : Fin 2) :
    surgeryMap e (hollomPath j, l) = (hollomPath j, lvlSwap l) := by
  have : reflected e (hollomPath j) = true := by
    simp only [reflected, decide_eq_true_eq]; exact ⟨j, rfl, hj⟩
  simp [surgeryMap, this]

lemma fmap_pth_of_ge (e : Fin 6) (j : Fin 7) (hj : ¬ e.val < j.val) (l : Fin 2) :
    surgeryMap e (hollomPath j, l) = (hollomPath j, l) := by
  have : reflected e (hollomPath j) = false := by
    revert hj; revert e j; decide
  simp [surgeryMap, this]

lemma toPair_rho : ∀ q : WZExt,
    WZExt.toPair (WZExt.rho q) = ((WZExt.toPair q).2, (WZExt.toPair q).1) := by decide

lemma cfg0 (Ψ : Fin 6 → WZExt) (h : Fin 6) : wzOfExt Ψ (h, 0) = (WZExt.toPair (Ψ h)).1 := rfl
lemma cfg1 (Ψ : Fin 6 → WZExt) (h : Fin 6) : wzOfExt Ψ (h, 1) = (WZExt.toPair (Ψ h)).2 := rfl

lemma cfg_lt (e : Fin 6) (Ψ : Fin 6 → WZExt) (h : Fin 6) (hlt : h.val < e.val) (l : Fin 2) :
    wzOfExt (phiExt e Ψ) (h, l) = wzOfExt Ψ (h, l) := by
  simp [wzOfExt, phiExt, hlt]

lemma cfg_gt (e : Fin 6) (Ψ : Fin 6 → WZExt) (h : Fin 6) (hgt : e.val < h.val) (l : Fin 2) :
    wzOfExt (phiExt e Ψ) (h, l) = wzOfExt Ψ (h, lvlSwap l) := by
  have hne : h ≠ e := fun hc => by simp [hc] at hgt
  have hnlt : ¬ h.val < e.val := by omega
  fin_cases l <;>
    simp [wzOfExt, phiExt, hne, hnlt, toPair_rho, lvlSwap]

lemma cfg_eq (e : Fin 6) (Ψ : Fin 6 → WZExt) (l : Fin 2) :
    wzOfExt (phiExt e Ψ) (e, l) = wzOfExt (fun _ => WZExt.eta (Ψ e)) (e, l) := by
  fin_cases l <;> simp [wzOfExt, phiExt]

lemma prop37_i : ∀ q : WZExt, WZExt.inLamSq q = true → (WZExt.toPair q).1 = WZ.abc →
    ((WZExt.toPair (WZExt.eta q)).1 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).1 = WZ.ab_c) ∧
    ((WZExt.toPair (WZExt.eta q)).2 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).2 = WZ.ac_b) := by
  decide
lemma prop37_ii : ∀ q : WZExt, WZExt.inLamSq q = true →
    ((WZExt.toPair q).1 = WZ.abc ∨ (WZExt.toPair q).1 = WZ.ab_c) →
    ((WZExt.toPair (WZExt.eta q)).1 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).1 = WZ.ab_c) := by
  decide
lemma prop37_iii : ∀ q : WZExt, WZExt.inLamSq q = true →
    ((WZExt.toPair q).1 = WZ.abc ∨ (WZExt.toPair q).1 = WZ.ac_b) →
    ((WZExt.toPair (WZExt.eta q)).2 = WZ.abc ∨ (WZExt.toPair (WZExt.eta q)).2 = WZ.ac_b) := by
  decide

lemma tr_mem : ∀ i : Fin 6, hollomTr i ∈ hollomT := by decide

lemma flip0 : lvlSwap 0 = 1 := by decide
lemma flip1 : lvlSwap 1 = 0 := by decide
lemma flipflip : ∀ l : Fin 2, lvlSwap (lvlSwap l) = l := by decide

section
variable (e : Fin 6) (Ψ : Fin 6 → WZExt)

lemma transAB (he : WZExt.inLamSq (Ψ e) = true) (i : Fin 6) (l : Fin 2)
    (h : joinsAB (wzOfExt Ψ (i, l))) :
    (wzGraph hollomTriple hollomT (wzOfExt (phiExt e Ψ))).Reachable (surgeryMap e (hollomTr i, l)) (surgeryMap e (hollomPath i.castSucc, l)) := by
  rw [fmap_tr]
  rcases lt_trichotomy i.val e.val with hlt | heq | hgt
  · rw [fmap_pth_of_ge e i.castSucc (by simp only [Fin.val_castSucc]; omega) l]
    exact (adjAB _ i l (by rw [cfg_lt e Ψ i hlt]; exact h)).reachable
  · have hie : i = e := Fin.ext heq
    rw [hie] at h ⊢
    rw [fmap_pth_of_ge e e.castSucc (by simp only [Fin.val_castSucc]; omega) l]
    refine (adjAB _ e l ?_).reachable
    rw [cfg_eq e Ψ l]
    fin_cases l
    · exact prop37_ii _ he h
    · exact prop37_mirror_ii _ he h
  · rw [fmap_pth_of_lt e i.castSucc (by simp only [Fin.val_castSucc]; omega) l]
    have hstate : joinsAB (wzOfExt (phiExt e Ψ) (i, lvlSwap l)) := by
      rw [cfg_gt e Ψ i hgt, flipflip]; exact h
    exact ((adjPost _ (hollomTr i) (tr_mem i) l).reachable).trans
      (adjAB _ i (lvlSwap l) hstate).reachable

lemma transAC (he : WZExt.inLamSq (Ψ e) = true) (i : Fin 6) (l : Fin 2)
    (h : joinsAC (wzOfExt Ψ (i, l))) :
    (wzGraph hollomTriple hollomT (wzOfExt (phiExt e Ψ))).Reachable (surgeryMap e (hollomTr i, l)) (surgeryMap e (hollomPath i.succ, l)) := by
  rw [fmap_tr]
  rcases lt_trichotomy i.val e.val with hlt | heq | hgt
  · rw [fmap_pth_of_ge e i.succ (by simp only [Fin.val_succ]; omega) l]
    exact (adjAC _ i l (by rw [cfg_lt e Ψ i hlt]; exact h)).reachable
  · have hie : i = e := Fin.ext heq
    rw [hie] at h ⊢
    rw [fmap_pth_of_lt e e.succ (by simp only [Fin.val_succ]; omega) l]
    refine ((adjPost _ (hollomTr e) (tr_mem e) l).reachable).trans
      (adjAC _ e (lvlSwap l) ?_).reachable
    rw [cfg_eq e Ψ (lvlSwap l)]
    fin_cases l
    · exact prop37_iii _ he h
    · exact prop37_mirror_iii _ he h
  · rw [fmap_pth_of_lt e i.succ (by simp only [Fin.val_succ]; omega) l]
    refine ((adjPost _ (hollomTr i) (tr_mem i) l).reachable).trans
      (adjAC _ i (lvlSwap l) ?_).reachable
    rw [cfg_gt e Ψ i hgt, flipflip]; exact h

lemma transBC (he : WZExt.inLamSq (Ψ e) = true) (i : Fin 6) (l : Fin 2)
    (h : joinsBC (wzOfExt Ψ (i, l))) :
    (wzGraph hollomTriple hollomT (wzOfExt (phiExt e Ψ))).Reachable (surgeryMap e (hollomPath i.castSucc, l)) (surgeryMap e (hollomPath i.succ, l)) := by
  rcases lt_trichotomy i.val e.val with hlt | heq | hgt
  · rw [fmap_pth_of_ge e i.castSucc (by simp only [Fin.val_castSucc]; omega) l,
        fmap_pth_of_ge e i.succ (by simp only [Fin.val_succ]; omega) l]
    exact (adjBC _ i l (by rw [cfg_lt e Ψ i hlt]; exact h)).reachable
  · have hie : i = e := Fin.ext heq
    rw [hie] at h ⊢
    rw [fmap_pth_of_ge e e.castSucc (by simp only [Fin.val_castSucc]; omega) l,
        fmap_pth_of_lt e e.succ (by simp only [Fin.val_succ]; omega) l]
    -- inside Lambda^2_+ the state a|bc is absent, so joinsBC forces abc
    have habc : wzOfExt Ψ (e, l) = WZ.abc := by
      rcases h with h1 | h2
      · exact h1
      · exfalso
        fin_cases l
        · exact (no_a_bc _ he).1 (by rw [← cfg0 Ψ e]; exact h2)
        · exact (no_a_bc _ he).2 (by rw [← cfg1 Ψ e]; exact h2)
    fin_cases l
    · obtain ⟨hAB, hAC⟩ := prop37_i _ he habc
      exact ((adjAB _ e 0 (by rw [cfg_eq e Ψ 0]; exact hAB)).reachable.symm).trans
        (((adjPost _ (hollomTr e) (tr_mem e) 0).reachable).trans
          (adjAC _ e 1 (by rw [cfg_eq e Ψ 1]; exact hAC)).reachable)
    · obtain ⟨hAB, hAC⟩ := prop37_mirror_i _ he habc
      exact ((adjAB _ e 1 (by rw [cfg_eq e Ψ 1]; exact hAB)).reachable.symm).trans
        (((adjPost _ (hollomTr e) (tr_mem e) 1).reachable).trans
          (adjAC _ e 0 (by rw [cfg_eq e Ψ 0]; exact hAC)).reachable)
  · rw [fmap_pth_of_lt e i.castSucc (by simp only [Fin.val_castSucc]; omega) l,
        fmap_pth_of_lt e i.succ (by simp only [Fin.val_succ]; omega) l]
    exact (adjBC _ i (lvlSwap l) (by rw [cfg_gt e Ψ i hgt, flipflip]; exact h)).reachable

end

lemma fmap_src : ∀ e : Fin 6, surgeryMap e ((0 : Fin 10), (0 : Fin 2)) = ((0 : Fin 10), (0 : Fin 2)) := by decide
lemma fmap_tgt : ∀ e : Fin 6, surgeryMap e ((9 : Fin 10), (0 : Fin 2)) = ((9 : Fin 10), (1 : Fin 2)) := by decide

lemma swp_T : ∀ (e : Fin 6) (t : Fin 10), t ∈ hollomT → reflected e t = false := by decide
lemma fmap_T (e : Fin 6) (t : Fin 10) (ht : t ∈ hollomT) (l : Fin 2) :
    surgeryMap e (t, l) = (t, l) := by simp [surgeryMap, swp_T e t ht]
lemma fin2_ne : ∀ a b : Fin 2, a ≠ b → b = lvlSwap a := by decide

lemma surgery_edge (e : Fin 6) (Ψ : Fin 6 → WZExt) (he : WZExt.inLamSq (Ψ e) = true)
    (x y : Fin 10 × Fin 2)
    (hadj : (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Adj x y) :
    (wzGraph hollomTriple hollomT (wzOfExt (phiExt e Ψ))).Reachable (surgeryMap e x) (surgeryMap e y) := by
  rw [wzadj] at hadj
  obtain ⟨hor, hne⟩ := hadj
  rcases hor with ⟨⟨i, l⟩, hmem⟩ | ⟨h1, hT, h2⟩
  · rw [htri, mem_edges_iff] at hmem
    rcases hmem with ⟨hj, heq⟩ | ⟨hj, heq⟩ | ⟨hj, heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact transAB e Ψ he i l hj
      · rw [hx, hy]; exact (transAB e Ψ he i l hj).symm
    · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact transBC e Ψ he i l hj
      · rw [hx, hy]; exact (transBC e Ψ he i l hj).symm
    · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact transAC e Ψ he i l hj
      · rw [hx, hy]; exact (transAC e Ψ he i l hj).symm
  · obtain ⟨xa, xl⟩ := x; obtain ⟨ya, yl⟩ := y
    simp only at h1 h2
    subst h1
    rw [fmap_T e xa hT, fmap_T e xa hT, fin2_ne xl yl h2]
    exact (adjPost _ xa hT xl).reachable

lemma surgery_reach (e : Fin 6) (Ψ : Fin 6 → WZExt) (he : WZExt.inLamSq (Ψ e) = true)
    {x y : Fin 10 × Fin 2}
    (hr : (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Reachable x y) :
    (wzGraph hollomTriple hollomT (wzOfExt (phiExt e Ψ))).Reachable (surgeryMap e x) (surgeryMap e y) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Reachable.refl _
  | cons hadj p ih => exact (surgery_edge e Ψ he _ _ hadj).trans ih

lemma legal_rho : ∀ q : WZExt, WZExt.legal q = true → WZExt.legal (WZExt.rho q) = true := by
  decide
lemma lam_legal : ∀ q : WZExt, WZExt.inLamSq q = true → WZExt.legal q = true := by decide
lemma eta_inv : ∀ q : WZExt, WZExt.inLamSq q = true → WZExt.eta (WZExt.eta q) = q := by decide
lemma eta_lam : ∀ q : WZExt, WZExt.inLamSq q = true → WZExt.inLamSq (WZExt.eta q) = true := by
  decide
lemma rho_inv : ∀ q : WZExt, WZExt.rho (WZExt.rho q) = q := by decide
lemma wt_rho (P : WZ → ℚ) : ∀ q : WZExt, WZExt.wt P (WZExt.rho q) = WZExt.wt P q := by
  intro q
  rcases q with ⟨a, b⟩ | i
  · cases a <;> cases b <;> simp only [WZExt.wt, WZExt.rho] <;> ring
  · fin_cases i <;> simp only [WZExt.wt, WZExt.rho] <;> ring
lemma wt_eta (P : WZ → ℚ) : ∀ q : WZExt, WZExt.inLamSq q = true →
    WZExt.wt P (WZExt.eta q) = WZExt.wt P q := by
  intro q hq
  rcases q with ⟨a, b⟩ | i
  · cases a <;> cases b <;> simp_all [WZExt.wt, WZExt.eta, WZExt.inLamSq] <;> ring
  · fin_cases i <;> simp_all [WZExt.wt, WZExt.eta, WZExt.inLamSq] <;> ring


lemma smap_src : ∀ e : Fin 6,
    surgeryMap e ((0 : Fin 10), (0 : Fin 2)) = ((0 : Fin 10), (0 : Fin 2)) := by decide
lemma smap_t0 : ∀ e : Fin 6,
    surgeryMap e ((9 : Fin 10), (0 : Fin 2)) = ((9 : Fin 10), (1 : Fin 2)) := by decide
lemma smap_t1 : ∀ e : Fin 6,
    surgeryMap e ((9 : Fin 10), (1 : Fin 2)) = ((9 : Fin 10), (0 : Fin 2)) := by decide

private lemma phi_legal (e : Fin 6) (Ψ : Fin 6 → WZExt)
    (hleg : ∀ h, WZExt.legal (Ψ h) = true) (he : WZExt.inLamSq (Ψ e) = true) :
    ∀ h, WZExt.legal (phiExt e Ψ h) = true := by
  intro h
  by_cases h1 : h.val < e.val
  · simpa [phiExt, h1] using hleg h
  · by_cases h2 : h = e
    · rw [h2]
      have : phiExt e Ψ e = WZExt.eta (Ψ e) := by simp [phiExt]
      rw [this]; exact lam_legal _ (eta_lam _ he)
    · simpa [phiExt, h1, h2] using legal_rho _ (hleg h)

private lemma phi_inv (e : Fin 6) (Ψ : Fin 6 → WZExt) (he : WZExt.inLamSq (Ψ e) = true) :
    phiExt e (phiExt e Ψ) = Ψ := by
  funext h
  by_cases h1 : h.val < e.val
  · simp [phiExt, h1]
  · by_cases h2 : h = e
    · rw [h2]
      have hlt : ¬ (e.val < e.val) := lt_irrefl _
      simp only [phiExt, hlt, if_false, if_pos rfl]
      exact eta_inv _ he
    · simp only [phiExt, h1, if_false, if_neg h2]
      exact rho_inv _

private lemma phi_wt (P : WZ → ℚ) (e : Fin 6) (Ψ : Fin 6 → WZExt)
    (he : WZExt.inLamSq (Ψ e) = true) :
    (∏ h, WZExt.wt P (phiExt e Ψ h)) = ∏ h, WZExt.wt P (Ψ h) := by
  refine Finset.prod_congr rfl (fun h _ => ?_)
  by_cases h1 : h.val < e.val
  · simp [phiExt, h1]
  · by_cases h2 : h = e
    · rw [h2]
      have : phiExt e Ψ e = WZExt.eta (Ψ e) := by simp [phiExt]
      rw [this]; exact wt_eta P _ he
    · simp only [phiExt, h1, if_false, if_neg h2]
      exact wt_rho P _

private def piv (Ψ : Fin 6 → WZExt) : Fin 6 :=
  if WZExt.inLamSq (Ψ 0) = true then 0
  else if WZExt.inLamSq (Ψ 1) = true then 1
  else if WZExt.inLamSq (Ψ 2) = true then 2
  else if WZExt.inLamSq (Ψ 3) = true then 3
  else if WZExt.inLamSq (Ψ 4) = true then 4
  else 5

private lemma piv_spec (Ψ : Fin 6 → WZExt) (hex : ∃ k, WZExt.inLamSq (Ψ k) = true) :
    WZExt.inLamSq (Ψ (piv Ψ)) = true
    ∧ ∀ k : Fin 6, k.val < (piv Ψ).val → WZExt.inLamSq (Ψ k) = false := by
  obtain ⟨j, hj⟩ := hex
  unfold piv
  split_ifs with h0 h1 h2 h3 h4
  · exact ⟨h0, by intro k hk; simp at hk⟩
  · refine ⟨h1, ?_⟩
    intro k hk
    have : k = 0 := by omega
    simpa [this] using h0
  · refine ⟨h2, ?_⟩
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  · refine ⟨h3, ?_⟩
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp_all
  · refine ⟨h4, ?_⟩
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp_all
  · refine ⟨?_, ?_⟩
    · have : j = 5 := by
        fin_cases j <;> simp_all
      simpa [this] using hj
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all

private lemma piv_eq_of (Ψ : Fin 6 → WZExt) (e : Fin 6)
    (he : WZExt.inLamSq (Ψ e) = true)
    (hmin : ∀ k : Fin 6, k.val < e.val → WZExt.inLamSq (Ψ k) = false) : piv Ψ = e := by
  obtain ⟨he', hmin'⟩ := piv_spec Ψ ⟨e, he⟩
  rcases lt_trichotomy (piv Ψ).val e.val with h | h | h
  · exact absurd he' (by simp [hmin _ h])
  · exact Fin.ext h
  · exact absurd he (by simp [hmin' _ h])

private lemma piv_phi (Ψ : Fin 6 → WZExt) (hex : ∃ k, WZExt.inLamSq (Ψ k) = true) :
    piv (phiExt (piv Ψ) Ψ) = piv Ψ := by
  obtain ⟨he, hmin⟩ := piv_spec Ψ hex
  refine piv_eq_of _ _ ?_ ?_
  · have h : phiExt (piv Ψ) Ψ (piv Ψ) = WZExt.eta (Ψ (piv Ψ)) := by simp [phiExt]
    rw [h]; exact eta_lam _ he
  · intro k hk
    have h : phiExt (piv Ψ) Ψ k = Ψ k := by simp [phiExt, hk]
    rw [h]; exact hmin k hk

set_option maxHeartbeats 1000000 in
/-- **The configurations meeting `Λ²₊` cancel.** -/
theorem solution (P : WZ → ℚ) :
    ∑ Ψ ∈ Finset.univ.filter (fun Ψ : Fin 6 → WZExt =>
        (∀ h, WZExt.legal (Ψ h) = true) ∧ ∃ k, WZExt.inLamSq (Ψ k) = true),
        (∏ h, WZExt.wt P (Ψ h)) *
          (if (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Reachable
              ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (0 : Fin 2)) then (1 : ℚ) else 0)
      = ∑ Ψ ∈ Finset.univ.filter (fun Ψ : Fin 6 → WZExt =>
        (∀ h, WZExt.legal (Ψ h) = true) ∧ ∃ k, WZExt.inLamSq (Ψ k) = true),
        (∏ h, WZExt.wt P (Ψ h)) *
          (if (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Reachable
              ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (1 : Fin 2)) then (1 : ℚ) else 0) := by
  have hmem : ∀ Ψ ∈ Finset.univ.filter (fun Ψ : Fin 6 → WZExt =>
      (∀ h, WZExt.legal (Ψ h) = true) ∧ ∃ k, WZExt.inLamSq (Ψ k) = true),
      phiExt (piv Ψ) Ψ ∈ Finset.univ.filter (fun Ψ : Fin 6 → WZExt =>
        (∀ h, WZExt.legal (Ψ h) = true) ∧ ∃ k, WZExt.inLamSq (Ψ k) = true) := by
    intro Ψ hΨ
    obtain ⟨-, hleg, hex⟩ := Finset.mem_filter.mp hΨ
    obtain ⟨he, -⟩ := piv_spec Ψ hex
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, phi_legal _ Ψ hleg he, piv Ψ, ?_⟩
    have h : phiExt (piv Ψ) Ψ (piv Ψ) = WZExt.eta (Ψ (piv Ψ)) := by simp [phiExt]
    rw [h]; exact eta_lam _ he
  have hinv : ∀ Ψ ∈ Finset.univ.filter (fun Ψ : Fin 6 → WZExt =>
      (∀ h, WZExt.legal (Ψ h) = true) ∧ ∃ k, WZExt.inLamSq (Ψ k) = true),
      phiExt (piv (phiExt (piv Ψ) Ψ)) (phiExt (piv Ψ) Ψ) = Ψ := by
    intro Ψ hΨ
    obtain ⟨-, hleg, hex⟩ := Finset.mem_filter.mp hΨ
    obtain ⟨he, -⟩ := piv_spec Ψ hex
    rw [piv_phi Ψ hex]
    exact phi_inv _ Ψ he
  refine Finset.sum_nbij' (fun Ψ => phiExt (piv Ψ) Ψ) (fun Ψ => phiExt (piv Ψ) Ψ)
    hmem hmem hinv hinv ?_
  intro Ψ hΨ
  obtain ⟨-, hleg, hex⟩ := Finset.mem_filter.mp hΨ
  obtain ⟨he, -⟩ := piv_spec Ψ hex
  rw [phi_wt P _ Ψ he]
  congr 1
  have hfwd : (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Reachable
      ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (0 : Fin 2)) →
      (wzGraph hollomTriple hollomT (wzOfExt (phiExt (piv Ψ) Ψ))).Reachable
      ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (1 : Fin 2)) := by
    intro hr
    have h := surgery_reach (piv Ψ) Ψ he hr
    rwa [smap_src (piv Ψ), smap_t0 (piv Ψ)] at h
  have hbwd : (wzGraph hollomTriple hollomT (wzOfExt (phiExt (piv Ψ) Ψ))).Reachable
      ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (1 : Fin 2)) →
      (wzGraph hollomTriple hollomT (wzOfExt Ψ)).Reachable
      ((0 : Fin 10), (0 : Fin 2)) ((9 : Fin 10), (0 : Fin 2)) := by
    intro hr
    have hePhi : WZExt.inLamSq (phiExt (piv Ψ) Ψ (piv Ψ)) = true := by
      have h : phiExt (piv Ψ) Ψ (piv Ψ) = WZExt.eta (Ψ (piv Ψ)) := by simp [phiExt]
      rw [h]; exact eta_lam _ he
    have h := surgery_reach (piv Ψ) (phiExt (piv Ψ) Ψ) hePhi hr
    rwa [smap_src (piv Ψ), smap_t1 (piv Ψ), phi_inv _ Ψ he] at h
  exact if_congr ⟨hfwd, hbwd⟩ rfl rfl
