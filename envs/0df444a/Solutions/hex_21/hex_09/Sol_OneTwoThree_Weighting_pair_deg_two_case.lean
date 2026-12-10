-- Prove2me | solution 1 for OneTwoThree.Weighting.pair_deg_two_case
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:59:51.730599+00:00
-- url     : https://prove2.me/submissions/854fb8aa-5c76-4e66-a93c-7bd75216dced

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_37.hex_af.Thm_OneTwoThree_Weighting_lemma_2
import Theorems.hex_7f.hex_d2.Thm_OneTwoThree_Weighting_lemma_7
import Theorems.hex_aa.hex_dd.Thm_OneTwoThree_Weighting_lemma_8

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortPair2

private def auxGraph {W : Type*} (G'' : SimpleGraph W) (z : W) : SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some u, some v => G''.Adj u v
    | none, some v => v = z
    | some u, none => u = z
    | none, none => False
  symm := ⟨fun a b hab => by cases a <;> cases b <;> first | exact hab | exact hab.symm⟩
  loopless := ⟨fun a h => by
    cases a with | none => exact h | some u => exact G''.loopless.irrefl u h⟩

private lemma auxGraph_wdeg_some {W : Type*} [Fintype W] [DecidableEq W]
    (G'' : SimpleGraph W) [DecidableRel G''.Adj] (z : W)
    [DecidableRel (auxGraph G'' z).Adj] (ωt : Sym2 (Option W) → ℕ) (v : W) :
    wdeg (auxGraph G'' z) ωt (some v) =
      wdeg G'' (fun e => ωt (Sym2.map Option.some e)) v +
        if v = z then ωt s(none, some z) else 0 := by
  classical
  let Gtilde := auxGraph G'' z
  have hsplit : Gtilde.neighborFinset (some v) =
      ((Gtilde.neighborFinset (some v)).filter (· ≠ none)) ∪
      ((Gtilde.neighborFinset (some v)).filter (· = none)) := by
    ext a; simp; tauto
  have hd : Disjoint ((Gtilde.neighborFinset (some v)).filter (· ≠ none))
      ((Gtilde.neighborFinset (some v)).filter (· = none)) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpart1 : ∑ a ∈ (Gtilde.neighborFinset (some v)).filter (· ≠ none), ωt s(some v, a) =
      wdeg G'' (fun e => ωt (Sym2.map Option.some e)) v := by
    unfold wdeg
    refine Finset.sum_bij
      (fun a ha => Option.get a (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp ha).2))
      ?_ ?_ ?_ ?_
    · intro a ha; cases a with
      | none => simp at ha
      | some u => rw [Finset.mem_filter, Gtilde.mem_neighborFinset] at ha; exact (G''.mem_neighborFinset v u).mpr ha.1
    · intro a₁ ha₁ a₂ ha₂ heq; cases a₁ <;> cases a₂
      all_goals try (simp at ha₁)
      all_goals try (simp at ha₂)
      exact congr_arg Option.some heq
    · intro u hu; rw [G''.mem_neighborFinset] at hu
      exact ⟨some u, Finset.mem_filter.mpr ⟨(Gtilde.mem_neighborFinset (some v) (some u)).mpr hu, Option.some_ne_none u⟩, rfl⟩
    · intro a ha; cases a with
      | none => simp at ha
      | some u => rfl
  have hpart2 : ∑ a ∈ (Gtilde.neighborFinset (some v)).filter (· = none), ωt s(some v, a) =
      if v = z then ωt s(none, some z) else 0 := by
    by_cases hv : v = z
    · subst hv
      have hsing : (Gtilde.neighborFinset (some v)).filter (· = none) = {none} := by
        ext a; simp only [Finset.mem_filter, Gtilde.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [hsing, Finset.sum_singleton, Sym2.eq_swap]; simp
    · have hempty : (Gtilde.neighborFinset (some v)).filter (· = none) = ∅ := by
        ext a; simp only [Finset.mem_filter, Gtilde.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hv h1
      simp [hempty, hv]
  change ∑ a ∈ Gtilde.neighborFinset (some v), ωt s(some v, a) = _
  rw [hsplit, Finset.sum_union hd, hpart1, hpart2]

private lemma exists_other_neighbor_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 2) :
    ∃ z : V, z ≠ y ∧ G.Adj x z ∧ G.neighborFinset x = {y, z} := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_two] at hx
  obtain ⟨a, b, hab, hset⟩ := hx
  have hym : y ∈ ({a, b} : Finset V) := hset ▸ (G.mem_neighborFinset x y).mpr hxy
  rw [Finset.mem_insert, Finset.mem_singleton] at hym
  rcases hym with rfl | rfl
  · refine ⟨b, hab.symm, (G.mem_neighborFinset x b).mp (hset ▸ by simp), hset⟩
  · refine ⟨a, hab, (G.mem_neighborFinset x a).mp (hset ▸ by simp), by rw [hset, Finset.pair_comm]⟩

end OneTwoThreePortPair2

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx : G.degree x = 2) (hy : G.degree y = 2) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  obtain ⟨zx, hzx_ney, hzx, hxN⟩ := OneTwoThreePortPair2.exists_other_neighbor_of_deg_two hxy hx
  obtain ⟨zy, hzy_nex, hzy, hyN⟩ := OneTwoThreePortPair2.exists_other_neighbor_of_deg_two hxy.symm hy
  let V'' : Finset V := ({x, y} : Finset V)ᶜ
  have hV''_coe : (V'' : Set V) = ({x, y}ᶜ : Set V) := by ext v; simp [V'']; tauto
  let G'' : SimpleGraph ↥V'' := G.induce (V'' : Set V)
  have hG''_conn : G''.Connected := by
    have hiso : G.induce ({x, y}ᶜ : Set V) ≃g G'' :=
      { toFun := fun v => ⟨v.1, by rw [← Finset.mem_coe, hV''_coe]; exact v.2⟩
        invFun := fun v => ⟨v.1, by rw [← hV''_coe]; exact v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hiso.connected_iff.mp hconn
  have hzxV'' : zx ∈ V'' := by simp [V'', hzx.ne.symm, hzx_ney]
  have hzyV'' : zy ∈ V'' := by simp [V'', hzy_nex, hzy.ne.symm]
  have hx_notV'' : x ∉ V'' := by simp [V'']
  have hy_notV'' : y ∉ V'' := by simp [V'']
  have hG_conn : G.Connected := by
    refine @SimpleGraph.Connected.mk _ G (fun a b => ?_) ⟨x⟩
    suffices hreach : ∀ v : V, G.Reachable zx v from (hreach a).symm.trans (hreach b)
    intro v
    by_cases hvx : v = x
    · subst hvx; exact hzx.symm.reachable
    · by_cases hvy : v = y
      · subst hvy; exact hzx.symm.reachable.trans hxy.reachable
      · have hvV'' : v ∈ V'' := by simp [V'', hvx, hvy]
        exact (hG''_conn ⟨zx, hzxV''⟩ ⟨v, hvV''⟩).map (SimpleGraph.Embedding.induce _).toHom
  obtain ⟨R₀, hR₀_ind, hR₀_conn, _, hzxR₀⟩ :=
    OneTwoThree.Weighting.lemma_2 G'' hG''_conn (SimpleGraph.Walk.nil (u := (⟨zx, hzxV''⟩ : ↥V'')))
      (by simp) true
  simp only [iff_true] at hzxR₀
  let R : Finset V := R₀.image Subtype.val
  let B : Finset V := R₀ᶜ.image Subtype.val
  have hxR : x ∉ R := fun h => by obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact hx_notV'' (hu ▸ u.2)
  have hyR : y ∉ R := fun h => by obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact hy_notV'' (hu ▸ u.2)
  have hxB : x ∉ B := fun h => by obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact hx_notV'' (hu ▸ u.2)
  have hyB : y ∉ B := fun h => by obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact hy_notV'' (hu ▸ u.2)
  have hdisj : Disjoint R B := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_compl.mp hu₂) (Subtype.ext heq ▸ hu₁)
  have hunion : R ∪ B = V'' := by
    ext v; simp only [R, B, Finset.mem_union, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact u.2
    · intro hv
      by_cases h : (⟨v, hv⟩ : ↥V'') ∈ R₀
      · exact Or.inl ⟨⟨v, hv⟩, h, rfl⟩
      · exact Or.inr ⟨⟨v, hv⟩, h, rfl⟩
  have hR_ind : G.IsIndepSet (R : Set V) := fun u hu v hv huv => by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hR₀_ind hu' hv' fun h => huv (congr_arg Subtype.val h)
  have hzxR : zx ∈ R := Finset.mem_image.mpr ⟨⟨zx, hzxV''⟩, hzxR₀, rfl⟩
  have hzy_ind : zy ∉ R → G.IsIndepSet ((insert y R : Finset V) : Set V) := fun hzyNR => by
    rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hR_ind, fun u huR _ => ?_⟩
    have hna : ¬ G.Adj y u := fun hadj => by
      have hm : u ∈ G.neighborFinset y := (G.mem_neighborFinset y u).mpr hadj
      rw [hyN, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hxR (Finset.mem_coe.mp huR)
      · exact hzyNR (Finset.mem_coe.mp huR)
    exact ⟨hna, fun h => hna h.symm⟩
  have hlift_reach : ∀ {R' B' U' : Finset V} (hRR : R ⊆ R') (hBB : B ⊆ B') (hVU : V'' ⊆ U')
      (a b : ↥V''), ((G.between (R' : Set V) (B' : Set V)).induce (U' : Set V)).Reachable
        ⟨a.1, hVU a.2⟩ ⟨b.1, hVU b.2⟩ := by
    intro R' B' U' hRR hBB hVU a b
    let φ : G''.between (R₀ : Set ↥V'') (R₀ : Set ↥V'')ᶜ →g
        (G.between (R' : Set V) (B' : Set V)).induce (U' : Set V) :=
      { toFun := fun u => ⟨u.1, hVU u.2⟩
        map_rel' := fun {u v} huv => by
          refine ⟨huv.1, ?_⟩
          rcases huv.2 with ⟨huR, hvNR⟩ | ⟨huNR, hvR⟩
          · exact Or.inl ⟨hRR (Finset.mem_image.mpr ⟨u, huR, rfl⟩),
              hBB (Finset.mem_image.mpr ⟨v, Finset.mem_compl.mpr hvNR, rfl⟩)⟩
          · exact Or.inr ⟨hBB (Finset.mem_image.mpr ⟨u, Finset.mem_compl.mpr huNR, rfl⟩),
              hRR (Finset.mem_image.mpr ⟨v, hvR, rfl⟩)⟩ }
    exact (hR₀_conn a b).map φ
  by_cases hBeven : Even #B
  · by_cases hzyR : zy ∈ R
    · -- Subcase 1: |B| even, zy ∈ R -> add x, y to B, apply Lemma 7
      let B' : Finset V := insert x (insert y B)
      have hunion' : R ∪ B' = univ := by
        ext v; simp only [B', Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases hvx : v = x
        · exact Or.inr (Or.inl hvx)
        · by_cases hvy : v = y
          · exact Or.inr (Or.inr (Or.inl hvy))
          · have hvV'' : v ∈ R ∪ B := by rw [hunion]; simp [V'', hvx, hvy]
            rcases Finset.mem_union.mp hvV'' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
      have hdisj' : Disjoint R B' :=
        Finset.disjoint_insert_right.mpr ⟨hxR, Finset.disjoint_insert_right.mpr ⟨hyR, hdisj⟩⟩
      have hBeven' : Even #B' := by
        rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxB]), Finset.card_insert_of_notMem hyB]
        exact hBeven.add ⟨1, rfl⟩
      have hconn' : ((G.between (R : Set V) (B' : Set V)).induce ((R ∪ B' : Finset V) : Set V)).Connected := by
        let H := (G.between (R : Set V) (B' : Set V)).induce ((R ∪ B' : Finset V) : Set V)
        have hVU : V'' ⊆ R ∪ B' := by rw [hunion']; exact Finset.subset_univ _
        have hBB : B ⊆ B' := (Finset.subset_insert y B).trans (Finset.subset_insert x _)
        refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨zx, hVU hzxV''⟩⟩
        suffices hreach : ∀ v : ↥((R ∪ B' : Finset V) : Set V), H.Reachable ⟨zx, hVU hzxV''⟩ v from
          (hreach a).symm.trans (hreach b)
        intro ⟨v, hv⟩
        by_cases hvx : v = x
        · subst hvx
          exact SimpleGraph.Adj.reachable ⟨hzx.symm, Or.inl ⟨hzxR, Finset.mem_insert_self v _⟩⟩
        · by_cases hvy : v = y
          · subst hvy
            exact (hlift_reach (Finset.Subset.refl R) hBB hVU ⟨zx, hzxV''⟩ ⟨zy, hzyV''⟩).trans
              (SimpleGraph.Adj.reachable
                ⟨hzy.symm, Or.inl ⟨hzyR, Finset.mem_insert_of_mem (Finset.mem_insert_self v B)⟩⟩)
          · have hvV'' : v ∈ V'' := by simp [V'', hvx, hvy]
            exact hlift_reach (Finset.Subset.refl R) hBB hVU ⟨zx, hzxV''⟩ ⟨v, hvV''⟩
      obtain ⟨ω, h1, h2, _⟩ := OneTwoThree.Weighting.lemma_7 G hG_conn R B' ⟨hdisj', hunion', hR_ind, hconn', hBeven'⟩
      exact ⟨ω, h1, h2⟩
    · -- Subcase 2: |B| even, zy ∈ B -> put y in R, apply Lemma 8 at x
      have hzyB : zy ∈ B := (Finset.mem_union.mp (hunion ▸ hzyV'')).resolve_left hzyR
      let R' : Finset V := insert y R
      have hdisj' : Disjoint R' B := Finset.disjoint_insert_left.mpr ⟨hyB, hdisj⟩
      have hunion' : R' ∪ B = ({x} : Finset V)ᶜ := by
        ext v; simp only [R', Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro ((rfl | hvR) | hvB)
          · exact hxy.ne.symm
          · have := hunion ▸ Finset.mem_union_left B hvR; simp [V''] at this; exact this.1
          · have := hunion ▸ Finset.mem_union_right R hvB; simp [V''] at this; exact this.1
        · intro hvx
          by_cases hvy : v = y
          · exact Or.inl (Or.inl hvy)
          · have hvV'' : v ∈ R ∪ B := by rw [hunion]; simp [V'', hvx, hvy]
            rcases Finset.mem_union.mp hvV'' with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
      have hVU : V'' ⊆ R' ∪ B := by rw [hunion']; intro v hv; simp [V''] at hv; simp [hv.1]
      have hconn' : ((G.between (R' : Set V) (B : Set V)).induce ((R' ∪ B : Finset V) : Set V)).Connected := by
        let H := (G.between (R' : Set V) (B : Set V)).induce ((R' ∪ B : Finset V) : Set V)
        refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨zy, hVU hzyV''⟩⟩
        suffices hreach : ∀ v : ↥((R' ∪ B : Finset V) : Set V), H.Reachable ⟨zy, hVU hzyV''⟩ v from
          (hreach a).symm.trans (hreach b)
        intro ⟨v, hv⟩
        have hvx : v ≠ x := by rw [Finset.mem_coe, hunion'] at hv; simpa using hv
        by_cases hvy : v = y
        · subst hvy
          exact SimpleGraph.Adj.reachable ⟨hzy.symm, Or.inr ⟨hzyB, Finset.mem_insert_self v R⟩⟩
        · have hvV'' : v ∈ V'' := by simp [V'', hvx, hvy]
          exact hlift_reach (Finset.subset_insert y R) (Finset.Subset.refl B) hVU ⟨zy, hzyV''⟩ ⟨v, hvV''⟩
      have hconn_x : (G.induce ({x}ᶜ : Set V)).Connected := by
        let hiso : (G.between (R' : Set V) (B : Set V)).induce ((R' ∪ B : Finset V) : Set V) →g
            G.induce ({x}ᶜ : Set V) :=
          { toFun := fun u => ⟨u.1, by
              have hmem : u.1 ∈ ({x} : Finset V)ᶜ := hunion' ▸ Finset.mem_coe.mp u.2
              simpa using hmem⟩
            map_rel' := fun h => h.1 }
        refine @SimpleGraph.Connected.mk _ (G.induce ({x}ᶜ : Set V)) (fun a b => ?_) ⟨⟨y, hxy.ne.symm⟩⟩
        have ha : a.1 ∈ ((R' ∪ B : Finset V) : Set V) := by
          rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]
          exact a.2
        have hb : b.1 ∈ ((R' ∪ B : Finset V) : Set V) := by
          rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]
          exact b.2
        simpa [hiso] using (hconn' ⟨a.1, ha⟩ ⟨b.1, hb⟩).map hiso
      have hinter : G.neighborFinset x ∩ R' = {y, zx} := by
        ext v; simp only [Finset.mem_inter, hxN, R', Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr rfl, Or.inr hzxR⟩
      exact OneTwoThree.Weighting.lemma_8 G x hconn_x R' B
        ⟨hdisj', hunion', hzy_ind hzyR, hconn', hBeven⟩
        (by rw [hinter, Finset.card_pair hzx_ney.symm])
        (Or.inl (by rw [hinter, Finset.card_pair hzx_ney.symm]; exact ⟨1, rfl⟩))
  · by_cases hzyR : zy ∈ R
    · -- Subcase 4: |B| odd, zy ∈ R -> auxiliary graph Gtilde = Option V'' with pendant none ~ zx
      let zx'' : ↥V'' := ⟨zx, hzxV''⟩
      let Gtilde := OneTwoThreePortPair2.auxGraph G'' zx''
      let Rtilde : Finset (Option ↥V'') := R₀.image Option.some
      let Btilde : Finset (Option ↥V'') := insert none (R₀ᶜ.image Option.some)
      have hB_card : #B = #R₀ᶜ := Finset.card_image_of_injective _ Subtype.val_injective
      have hGtilde_conn : Gtilde.Connected := by
        refine @SimpleGraph.Connected.mk _ Gtilde (fun a b => ?_) ⟨none⟩
        suffices hreach : ∀ w : Option ↥V'', Gtilde.Reachable (some zx'') w from
          (hreach a).symm.trans (hreach b)
        rintro (_ | u)
        · exact SimpleGraph.Adj.reachable (show Gtilde.Adj (some zx'') none from rfl)
        · exact (hG''_conn zx'' u).map ⟨Option.some, fun h => h⟩
      have hgood_tilde : IsGoodPartition Gtilde univ Rtilde Btilde := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine Finset.disjoint_insert_right.mpr ⟨?_, Finset.disjoint_left.mpr fun a h1 h2 => ?_⟩
          · simp [Rtilde]
          · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp h2
            exact (Finset.mem_compl.mp hu₂) (Option.some.inj heq ▸ hu₁)
        · ext a; simp only [Rtilde, Btilde, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
            Finset.mem_compl, Finset.mem_univ, iff_true]
          cases a with
          | none => exact Or.inr (Or.inl rfl)
          | some u =>
            by_cases hu : u ∈ R₀
            · exact Or.inl ⟨u, hu, rfl⟩
            · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
        · intro a ha b hb hab
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact hR₀_ind hu hv fun h => hab (congr_arg Option.some h)
        · let H := (Gtilde.between (Rtilde : Set (Option ↥V'')) (Btilde : Set (Option ↥V''))).induce
            ((Rtilde ∪ Btilde : Finset (Option ↥V'')) : Set (Option ↥V''))
          have hzx_mem : (some zx'' : Option ↥V'') ∈ ((Rtilde ∪ Btilde : Finset (Option ↥V'')) : Set (Option ↥V'')) :=
            Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨zx'', hzxR₀, rfl⟩))
          refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨some zx'', hzx_mem⟩⟩
          have hreach : ∀ w : ↥((Rtilde ∪ Btilde : Finset (Option ↥V'')) : Set (Option ↥V'')),
              H.Reachable ⟨some zx'', hzx_mem⟩ w := by
            rintro ⟨_ | u, hw⟩
            · exact SimpleGraph.Adj.reachable ⟨show Gtilde.Adj (some zx'') none from rfl,
                Or.inl ⟨Finset.mem_image.mpr ⟨zx'', hzxR₀, rfl⟩, Finset.mem_insert_self none _⟩⟩
            · let φ : G''.between (R₀ : Set ↥V'') (R₀ : Set ↥V'')ᶜ →g H :=
                { toFun := fun v => ⟨some v, by
                    rw [Finset.mem_coe]
                    by_cases hv : v ∈ R₀
                    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
                        (Finset.mem_image.mpr ⟨v, Finset.mem_compl.mpr hv, rfl⟩))⟩
                  map_rel' := fun {a b} hab => by
                    refine ⟨hab.1, ?_⟩
                    rcases hab.2 with ⟨haR, hbNR⟩ | ⟨haNR, hbR⟩
                    · exact Or.inl ⟨Finset.mem_image.mpr ⟨a, haR, rfl⟩,
                        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr hbNR, rfl⟩)⟩
                    · exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr haNR, rfl⟩),
                        Finset.mem_image.mpr ⟨b, hbR, rfl⟩⟩ }
              exact (hR₀_conn zx'' u).map φ
          exact (hreach a).symm.trans (hreach b)
        · have hnone_not : (none : Option ↥V'') ∉ R₀ᶜ.image Option.some := by simp
          rw [Finset.card_insert_of_notMem hnone_not,
            Finset.card_image_of_injective _ (Option.some_injective _), ← hB_card]
          exact (Nat.not_even_iff_odd.mp hBeven).add_one
      obtain ⟨ωt, hωt_bd, hωt_col, hpar_t⟩ :=
        OneTwoThree.Weighting.lemma_7 Gtilde hGtilde_conn Rtilde Btilde hgood_tilde
      let ω'' : Sym2 ↥V'' → ℕ := fun e => ωt (Sym2.map Option.some e)
      have hnone_deg : wdeg Gtilde ωt none = ωt s(none, some zx'') := by
        unfold wdeg
        have hsing : Gtilde.neighborFinset none = {some zx''} := by
          ext a; rw [Gtilde.mem_neighborFinset, Finset.mem_singleton]
          cases a with
          | none => simp [Gtilde, OneTwoThreePortPair2.auxGraph]
          | some u => simp [Gtilde, OneTwoThreePortPair2.auxGraph]
        rw [hsing, Finset.sum_singleton]
      have hnone_odd : Odd (ωt s(none, some zx'')) := by
        rw [← hnone_deg]
        exact Nat.not_even_iff_odd.mp ((hpar_t none).not.mpr (by simp [Rtilde]))
      have hsome_deg : ∀ v : ↥V'', wdeg Gtilde ωt (some v) =
          wdeg G'' ω'' v + if v = zx'' then ωt s(none, some zx'') else 0 := fun v =>
        OneTwoThreePortPair2.auxGraph_wdeg_some G'' zx'' ωt v
      have hzx_odd : Odd (wdeg G'' ω'' zx'') := by
        have hev : Even (wdeg Gtilde ωt (some zx'')) :=
          (hpar_t (some zx'')).mpr (Finset.mem_image.mpr ⟨zx'', hzxR₀, rfl⟩)
        rw [hsome_deg zx'', if_pos rfl] at hev
        by_contra hnot
        exact (Nat.not_even_iff_odd.mpr ((Nat.not_odd_iff_even.mp hnot).add_odd hnone_odd)) hev
      have hpar_ne : ∀ {v : ↥V''}, v ≠ zx'' → (Even (wdeg G'' ω'' v) ↔ v ∈ R₀) := fun {v} hv => by
        have heq := hsome_deg v; rw [if_neg hv, add_zero] at heq
        rw [← heq, hpar_t (some v)]; simp [Rtilde]
      -- Glue ω'' with weights on {x, zx}=1, {y, zy}=2, {x, y}=c_xy
      let S_zx : ℕ := wdeg G'' ω'' zx'' + 1 + if zx = zy then 2 else 0
      let c_xy : ℕ := if S_zx = 2 then 3 else 1
      let wPair : V → V → ℕ := fun u v =>
        if hu : u ∈ V'' then
          if hv : v ∈ V'' then ω'' s(⟨u, hu⟩, ⟨v, hv⟩)
          else if v = x then 1 else 2
        else if u = x then (if v = y then c_xy else 1)
        else if v = x then c_xy else 2
      have hnotV''_xy : ∀ v : V, v ∉ V'' → v = x ∨ v = y := fun v hv => by
        by_contra h
        push Not at h
        exact hv (by simp [V'', h.1, h.2])
      have hwPair_symm : ∀ u v, wPair u v = wPair v u := fun u v => by
        dsimp only [wPair]
        by_cases hu : u ∈ V'' <;> by_cases hv : v ∈ V''
        · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
        · have hvxy : v = x ∨ v = y := hnotV''_xy v hv
          have hux : u ≠ x := fun h => hx_notV'' (h ▸ hu)
          have huy : u ≠ y := fun h => hy_notV'' (h ▸ hu)
          rcases hvxy with rfl | rfl
          · simp only [hu, hv, huy, ↓reduceDIte, ↓reduceIte]
          · simp only [hu, hv, hux, hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
        · have huxy : u = x ∨ u = y := hnotV''_xy u hu
          have hvx : v ≠ x := fun h => hx_notV'' (h ▸ hv)
          have hvy : v ≠ y := fun h => hy_notV'' (h ▸ hv)
          rcases huxy with rfl | rfl
          · simp only [hu, hv, hvy, ↓reduceDIte, ↓reduceIte]
          · simp only [hu, hv, hvx, hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
        · have huxy : u = x ∨ u = y := hnotV''_xy u hu
          have hvxy : v = x ∨ v = y := hnotV''_xy v hv
          rcases huxy with rfl | rfl <;> rcases hvxy with rfl | rfl
          · simp only [hu, ↓reduceDIte, ↓reduceIte]
          · simp only [hu, hv, hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
          · simp only [hu, hv, hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
          · simp only [hu, hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
      let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
      have hω_bd : IsWeighting G 3 ω := by
        intro e he; induction e using Sym2.ind with | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp he
        change wPair u v ∈ Finset.Icc 1 3; dsimp only [wPair]
        by_cases hu : u ∈ V'' <;> by_cases hv : v ∈ V''
        · simp only [hu, hv, ↓reduceDIte]
          exact hωt_bd _ (Gtilde.mem_edgeSet.mpr hadj)
        · simp only [hu, hv, ↓reduceDIte]; split_ifs <;> simp
        · simp only [hu, ↓reduceDIte]; dsimp only [c_xy]; split_ifs <;> simp
        · simp only [hu, ↓reduceDIte]; dsimp only [c_xy]; split_ifs <;> simp
      have hω_x : wdeg G ω x = c_xy + 1 := by
        unfold wdeg; rw [hxN, Finset.sum_pair hzx_ney.symm]
        have h1 : ω s(x, y) = c_xy := by change wPair x y = c_xy; simp only [wPair, hx_notV'', ↓reduceDIte, ↓reduceIte]
        have h2 : ω s(x, zx) = 1 := by change wPair x zx = 1; simp only [wPair, hx_notV'', hzx_ney, ↓reduceDIte, ↓reduceIte]
        rw [h1, h2]
      have hω_y : wdeg G ω y = c_xy + 2 := by
        unfold wdeg; rw [hyN, Finset.sum_pair hzy_nex.symm]
        have h1 : ω s(y, x) = c_xy := by change wPair y x = c_xy; simp only [wPair, hy_notV'', hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
        have h2 : ω s(y, zy) = 2 := by change wPair y zy = 2; simp only [wPair, hy_notV'', hxy.ne.symm, hzy_nex, ↓reduceDIte, ↓reduceIte]
        rw [h1, h2]
      have hω_x_even : Even (wdeg G ω x) := by
        rw [hω_x]; dsimp only [c_xy]; split_ifs
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
      have hω_y_odd : Odd (wdeg G ω y) := by
        rw [hω_y]; dsimp only [c_xy]; split_ifs
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
      have hω_V'' : ∀ (v : V) (hv : v ∈ V''),
          wdeg G ω v = wdeg G'' ω'' ⟨v, hv⟩ + (if v = zx then 1 else 0) + (if v = zy then 2 else 0) := by
        intro v hv
        have hsplit : G.neighborFinset v =
            ((G.neighborFinset v).filter (· ∈ V'')) ∪
            (((G.neighborFinset v).filter (· = x)) ∪ ((G.neighborFinset v).filter (· = y))) := by
          ext w; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
          constructor
          · intro hadj
            by_cases hwx : w = x
            · exact Or.inr (Or.inl ⟨hadj, hwx⟩)
            · by_cases hwy : w = y
              · exact Or.inr (Or.inr ⟨hadj, hwy⟩)
              · exact Or.inl ⟨hadj, by simp [V'', hwx, hwy]⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hd1 : Disjoint ((G.neighborFinset v).filter (· ∈ V''))
            (((G.neighborFinset v).filter (· = x)) ∪ ((G.neighborFinset v).filter (· = y))) :=
          Finset.disjoint_left.mpr fun w h1 h2 => by
            have hwV := (Finset.mem_filter.mp h1).2
            rcases Finset.mem_union.mp h2 with h | h
            · exact hx_notV'' ((Finset.mem_filter.mp h).2 ▸ hwV)
            · exact hy_notV'' ((Finset.mem_filter.mp h).2 ▸ hwV)
        have hd2 : Disjoint ((G.neighborFinset v).filter (· = x)) ((G.neighborFinset v).filter (· = y)) :=
          Finset.disjoint_left.mpr fun w h1 h2 => hxy.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hp1 : ∑ w ∈ (G.neighborFinset v).filter (· ∈ V''), ω s(v, w) = wdeg G'' ω'' ⟨v, hv⟩ := by
          unfold wdeg
          refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_
            (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
          · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
            exact (G''.mem_neighborFinset ⟨v, hv⟩ ⟨w, hw.2⟩).mpr hw.1
          · intro u hu; rw [G''.mem_neighborFinset] at hu
            exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu, u.2⟩, rfl⟩
          · intro w hw; change wPair v w = _; simp only [wPair, hv, (Finset.mem_filter.mp hw).2, ↓reduceDIte]
        have hp2 : ∑ w ∈ (G.neighborFinset v).filter (· = x), ω s(v, w) = if v = zx then 1 else 0 := by
          by_cases hvz : v = zx
          · subst hvz
            have hsing : (G.neighborFinset v).filter (· = x) = {x} := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hzx.symm, rfl⟩⟩
            rw [hsing, Finset.sum_singleton]; change wPair v x = _; simp only [wPair, hv, hx_notV'', ↓reduceDIte, ↓reduceIte]
          · have hempty : (G.neighborFinset v).filter (· = x) = ∅ := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
              rintro ⟨hadj, hwx⟩
              rw [hwx] at hadj
              have hm : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hadj.symm
              rw [hxN, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hy_notV'' hv
              · exact hvz rfl
            simp [hempty, hvz]
        have hp3 : ∑ w ∈ (G.neighborFinset v).filter (· = y), ω s(v, w) = if v = zy then 2 else 0 := by
          by_cases hvz : v = zy
          · subst hvz
            have hsing : (G.neighborFinset v).filter (· = y) = {y} := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hzy.symm, rfl⟩⟩
            rw [hsing, Finset.sum_singleton]; change wPair v y = _; simp only [wPair, hv, hy_notV'', hxy.ne.symm, ↓reduceDIte, ↓reduceIte]
          · have hempty : (G.neighborFinset v).filter (· = y) = ∅ := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
              rintro ⟨hadj, hwy⟩
              rw [hwy] at hadj
              have hm : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hadj.symm
              rw [hyN, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hx_notV'' hv
              · exact hvz rfl
            simp [hempty, hvz]
        change ∑ w ∈ G.neighborFinset v, ω s(v, w) = _
        rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, hp1, hp2, hp3, add_assoc]
      have hω_zx : wdeg G ω zx = S_zx := by simpa [S_zx] using hω_V'' zx hzxV''
      have hω_par : ∀ (v : V) (hv : v ∈ V''), Even (wdeg G ω v) ↔ ⟨v, hv⟩ ∈ R₀ := fun v hv => by
        rw [hω_V'' v hv]
        by_cases hvzx : v = zx
        · subst hvzx; simp only [↓reduceIte]
          have h1 : Even (wdeg G'' ω'' zx'' + 1) := hzx_odd.add_odd ⟨0, rfl⟩
          refine ⟨fun _ => hzxR₀, fun _ => ?_⟩
          split_ifs
          · exact h1.add ⟨1, rfl⟩
          · exact h1.add ⟨0, rfl⟩
        · simp only [hvzx, ↓reduceIte, add_zero]
          have hiff := hpar_ne (fun h => hvzx (congr_arg Subtype.val h) : (⟨v, hv⟩ : ↥V'') ≠ zx'')
          by_cases hvzy : v = zy
          · subst hvzy; simp only [↓reduceIte, Nat.even_add]
            exact ⟨fun h => hiff.mp (h.mpr ⟨1, rfl⟩), fun h => ⟨fun _ => ⟨1, rfl⟩, fun _ => hiff.mpr h⟩⟩
          · simp only [hvzy, ↓reduceIte, add_zero, hiff]
      have hω_B_eq : ∀ (v : V) (hv : v ∈ V''), (⟨v, hv⟩ : ↥V'') ∉ R₀ →
          wdeg G ω v = wdeg Gtilde ωt (some ⟨v, hv⟩) := fun v hv hvR₀ => by
        have hvzx : v ≠ zx := fun h => hvR₀ (by subst h; exact hzxR₀)
        have hvzy : v ≠ zy := fun h => hvR₀ <| by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hzyR
          exact (Subtype.ext (heq.trans h.symm) : u = ⟨v, hv⟩) ▸ hu
        have heq := hsome_deg ⟨v, hv⟩
        rw [if_neg (fun h => hvzx (congr_arg Subtype.val h)), add_zero] at heq
        rw [hω_V'' v hv, if_neg hvzx, if_neg hvzy, add_zero, add_zero, heq]
      have hcol_aux : ∀ {a b : V}, G.Adj a b → (a = x ∨ a = y ∨ a ∈ R) → wdeg G ω a ≠ wdeg G ω b := by
        intro a b hab ha
        rcases ha with rfl | rfl | haR
        · by_cases hby : b = y
          · subst hby; exact fun h => (Nat.not_even_iff_odd.mpr hω_y_odd) (h ▸ hω_x_even)
          · have hbz : b = zx := by
              have hm : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
              rw [hxN, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left hby
            rw [hbz, hω_x, hω_zx]; dsimp only [c_xy]; split_ifs <;> omega
        · by_cases hbx : b = x
          · subst hbx; exact fun h => (Nat.not_even_iff_odd.mpr hω_y_odd) (h.symm ▸ hω_x_even)
          · have hbz : b = zy := by
              have hm : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
              rw [hyN, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left hbx
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hzyR
            have hev : Even (wdeg G ω b) :=
              hbz ▸ (hω_par zy hzyV'').mpr ((Subtype.ext heq : u = ⟨zy, hzyV''⟩) ▸ hu)
            exact fun h => (Nat.not_even_iff_odd.mpr hω_y_odd) (h ▸ hev)
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp haR
          have ha_ev : Even (wdeg G ω u.1) := (hω_par u.1 u.2).mpr hu
          by_cases hbx : b = x
          · subst hbx
            have haz : u.1 = zx := by
              have hm : u.1 ∈ G.neighborFinset b := (G.mem_neighborFinset b u.1).mpr hab.symm
              rw [hxN, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left fun h => hyR (h ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩)
            rw [haz, hω_x, hω_zx]; dsimp only [c_xy]; split_ifs <;> omega
          · by_cases hby : b = y
            · subst hby; exact fun h => (Nat.not_even_iff_odd.mpr hω_y_odd) (h.symm ▸ ha_ev)
            · have hbV'' : b ∈ V'' := by simp [V'', hbx, hby]
              by_cases hbR₀ : (⟨b, hbV''⟩ : ↥V'') ∈ R₀
              · exact absurd hab (hR₀_ind hu hbR₀ fun h => hab.ne (congr_arg Subtype.val h))
              · exact fun h => absurd (h ▸ ha_ev) ((hω_par b hbV'').not.mpr hbR₀)
      refine ⟨ω, hω_bd, fun u v huv => ?_⟩
      by_cases hu : u = x ∨ u = y ∨ u ∈ R
      · exact hcol_aux huv hu
      · by_cases hv : v = x ∨ v = y ∨ v ∈ R
        · exact (hcol_aux huv.symm hv).symm
        · have huV'' : u ∈ V'' := by simp [V'', show u ≠ x from fun h => hu (Or.inl h), show u ≠ y from fun h => hu (Or.inr (Or.inl h))]
          have hvV'' : v ∈ V'' := by simp [V'', show v ≠ x from fun h => hv (Or.inl h), show v ≠ y from fun h => hv (Or.inr (Or.inl h))]
          have huR₀ : (⟨u, huV''⟩ : ↥V'') ∉ R₀ := fun h => hu (Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨u, huV''⟩, h, rfl⟩)))
          have hvR₀ : (⟨v, hvV''⟩ : ↥V'') ∉ R₀ := fun h => hv (Or.inr (Or.inr (Finset.mem_image.mpr ⟨⟨v, hvV''⟩, h, rfl⟩)))
          rw [hω_B_eq u huV'' huR₀, hω_B_eq v hvV'' hvR₀]
          exact hωt_col (some ⟨u, huV''⟩) (some ⟨v, hvV''⟩) huv
    · -- Subcase 3: |B| odd, zy ∈ B -> add y to R, x to B, apply Lemma 7 to G
      have hzyB : zy ∈ B := (Finset.mem_union.mp (hunion ▸ hzyV'')).resolve_left hzyR
      let R' : Finset V := insert y R
      let B' : Finset V := insert x B
      have hdisj' : Disjoint R' B' := Finset.disjoint_insert_left.mpr
        ⟨fun h => (Finset.mem_insert.mp h).elim hxy.ne.symm hyB,
         Finset.disjoint_insert_right.mpr ⟨hxR, hdisj⟩⟩
      have hunion' : R' ∪ B' = univ := by
        ext v; simp only [R', B', Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases hvx : v = x
        · exact Or.inr (Or.inl hvx)
        · by_cases hvy : v = y
          · exact Or.inl (Or.inl hvy)
          · have hvV'' : v ∈ R ∪ B := by rw [hunion]; simp [V'', hvx, hvy]
            rcases Finset.mem_union.mp hvV'' with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
      have hBeven' : Even #B' := by
        rw [Finset.card_insert_of_notMem hxB]; exact (Nat.not_even_iff_odd.mp hBeven).add_one
      have hconn' : ((G.between (R' : Set V) (B' : Set V)).induce ((R' ∪ B' : Finset V) : Set V)).Connected := by
        let H := (G.between (R' : Set V) (B' : Set V)).induce ((R' ∪ B' : Finset V) : Set V)
        have hVU : V'' ⊆ R' ∪ B' := by rw [hunion']; exact Finset.subset_univ _
        refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨zx, hVU hzxV''⟩⟩
        suffices hreach : ∀ v : ↥((R' ∪ B' : Finset V) : Set V), H.Reachable ⟨zx, hVU hzxV''⟩ v from
          (hreach a).symm.trans (hreach b)
        intro ⟨v, hv⟩
        by_cases hvx : v = x
        · subst hvx
          exact SimpleGraph.Adj.reachable ⟨hzx.symm, Or.inl ⟨Finset.mem_insert_of_mem hzxR, Finset.mem_insert_self v B⟩⟩
        · by_cases hvy : v = y
          · subst hvy
            exact (hlift_reach (Finset.subset_insert v R) (Finset.subset_insert x B) hVU ⟨zx, hzxV''⟩ ⟨zy, hzyV''⟩).trans
              (SimpleGraph.Adj.reachable ⟨hzy.symm, Or.inr ⟨Finset.mem_insert_of_mem hzyB, Finset.mem_insert_self v R⟩⟩)
          · have hvV'' : v ∈ V'' := by simp [V'', hvx, hvy]
            exact hlift_reach (Finset.subset_insert y R) (Finset.subset_insert x B) hVU ⟨zx, hzxV''⟩ ⟨v, hvV''⟩
      obtain ⟨ω, h1, h2, _⟩ := OneTwoThree.Weighting.lemma_7 G hG_conn R' B'
        ⟨hdisj', hunion', hzy_ind hzyR, hconn', hBeven'⟩
      exact ⟨ω, h1, h2⟩
