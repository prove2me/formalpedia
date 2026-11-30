-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_separated_superadd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:12:46.917514+00:00
-- url     : https://prove2.me/submissions/acad625d-a2e9-4a12-999a-08f81856989c

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (δS δT lam : ℝ) (hlam : 0 ≤ lam)
    (hdS : ∀ a ∈ S, ∀ b ∈ S, d a b ≤ δS) (hdT : ∀ a ∈ T, ∀ b ∈ T, d a b ≤ δT)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δS + δT + lam ≤ d s t) :
    cutLP d S + cutLP d T + lam ≤ cutLP d (S ∪ T) := by
  classical
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => rw [hcmk]; exact hdn u v
  have hne : ∀ W : Finset (Fin n), ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e}).Nonempty := by
    intro W
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ W, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges W A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  -- one side: redirect the cross edges of `P` to a hub `p0 ∈ P`
  have side : ∀ (P Q : Finset (Fin n)) (p0 : Fin n) (δ : ℝ), Disjoint P Q → p0 ∈ P → Q.Nonempty →
      (∀ a ∈ P, ∀ b ∈ P, d a b ≤ δ) → ∀ x : Sym2 (Fin n) → ℝ, IsCutFeasible (P ∪ Q) x →
      cutLP d P ≤ ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * x e +
        δ * ∑ p ∈ P, ∑ q ∈ Q, x s(p, q) := by
    intro P Q p0 δ hPQ hp0 hQne hδ x hx
    have hδ0 : 0 ≤ δ := le_trans (hdn p0 p0) (hδ p0 hp0 p0 hp0)
    set X : Fin n → ℝ := fun p => ∑ q ∈ Q, x s(p, q) with hX
    have hX0 : ∀ p, 0 ≤ X p := fun p => Finset.sum_nonneg (fun q _ => hx.1 _)
    let R : Sym2 (Fin n) → ℝ := fun e => ∑ p ∈ P, (if e = s(p, p0) then X p else 0)
    let xP : Sym2 (Fin n) → ℝ := fun e => (if e ∈ pairsIn P then x e else 0) + R e
    have hR0 : ∀ e, 0 ≤ R e := fun e => Finset.sum_nonneg (fun p _ => by split_ifs; exact hX0 p; exact le_refl 0)
    have hRsum : ∀ C : Finset (Sym2 (Fin n)), ∑ e ∈ C, R e =
        ∑ p ∈ P, (if s(p, p0) ∈ C then X p else 0) := by
      intro C
      simp only [R]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_ite_eq']
    have hcutP : ∀ A, A ⊆ P → cutEdges P A ⊆ pairsIn P := by
      intro A hA e he
      unfold cutEdges at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_sdiff] at hab
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
      exact ⟨⟨hA hab.1, hab.2.1⟩, fun h => hab.2.2 (h ▸ hab.1)⟩
    have hfeas : IsCutFeasible P xP := by
      refine ⟨fun e => add_nonneg (by split_ifs; exact hx.1 e; exact le_refl 0) (hR0 e),
        fun A hA hAne hAP => ?_⟩
      have hxPcut : ∑ e ∈ cutEdges P A, xP e =
          ∑ e ∈ cutEdges P A, x e + ∑ p ∈ P, (if s(p, p0) ∈ cutEdges P A then X p else 0) := by
        simp only [xP]
        rw [Finset.sum_add_distrib, hRsum]
        congr 1
        exact Finset.sum_congr rfl (fun e he => if_pos (hcutP A hA he))
      rw [hxPcut]
      -- the cut A' of P ∪ Q
      obtain ⟨b, hbP, hbA⟩ : ∃ b ∈ P, b ∉ A := by
        by_contra h; push Not at h; exact hAP (Finset.Subset.antisymm hA h)
      obtain ⟨q0, hq0⟩ := hQne
      have hqP : ∀ q ∈ Q, q ∉ P := fun q hq hqP => Finset.disjoint_left.mp hPQ hqP hq
      set A' : Finset (Fin n) := if p0 ∈ A then A ∪ Q else A with hA'
      have hA'sub : A' ⊆ P ∪ Q := by
        simp only [hA']; split_ifs
        · exact Finset.union_subset_union hA (le_refl Q)
        · exact hA.trans Finset.subset_union_left
      have hA'ne : A'.Nonempty := by
        simp only [hA']; split_ifs
        · exact hAne.mono Finset.subset_union_left
        · exact hAne
      have hA'ne' : A' ≠ P ∪ Q := by
        simp only [hA']; split_ifs
        · intro h
          have : b ∈ A ∪ Q := h ▸ Finset.mem_union_left Q hbP
          rcases Finset.mem_union.mp this with h1 | h1
          · exact hbA h1
          · exact hqP b h1 hbP
        · intro h
          have : q0 ∈ A := h ▸ Finset.mem_union_right P hq0
          exact hqP q0 hq0 (hA this)
      have hc1 := hx.2 A' hA'sub hA'ne hA'ne'
      refine hc1.trans ?_
      -- split the cut of A' into P-internal and cross parts
      set C := cutEdges (P ∪ Q) A' with hC
      have hcross : C \ cutEdges P A ⊆
          ((P ×ˢ Q).filter (fun pq => s(pq.1, p0) ∈ cutEdges P A)).image (fun pq => s(pq.1, pq.2)) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        obtain ⟨heC, henot⟩ := he
        rw [hC] at heC
        unfold cutEdges at heC
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp heC
        simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_union] at hpq
        obtain ⟨hpA', hqU, hqA'⟩ := hpq
        by_cases h0 : p0 ∈ A
        · simp only [hA', if_pos h0, Finset.mem_union] at hpA' hqA'
          push Not at hqA'
          have hqP' : q ∈ P := by rcases hqU with h | h; exact h; exact absurd h hqA'.2
          rcases hpA' with hpA | hpQ
          · exfalso; apply henot; unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
              ⟨hpA, Finset.mem_sdiff.mpr ⟨hqP', hqA'.1⟩⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hqP', hpQ⟩, ?_⟩, Sym2.eq_swap⟩
            unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p0, q), Finset.mem_product.mpr
              ⟨h0, Finset.mem_sdiff.mpr ⟨hqP', hqA'.1⟩⟩, Sym2.eq_swap⟩
        · simp only [hA', if_neg h0] at hpA' hqA'
          rcases hqU with hqP' | hqQ
          · exfalso; apply henot; unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
              ⟨hpA', Finset.mem_sdiff.mpr ⟨hqP', hqA'⟩⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hA hpA', hqQ⟩, ?_⟩, rfl⟩
            unfold cutEdges
            exact Finset.mem_image.mpr ⟨(p, p0), Finset.mem_product.mpr
              ⟨hpA', Finset.mem_sdiff.mpr ⟨hp0, h0⟩⟩, rfl⟩
      have hsplit : ∑ e ∈ C, x e ≤ ∑ e ∈ cutEdges P A, x e + ∑ e ∈ C \ cutEdges P A, x e := by
        rw [← Finset.sum_inter_add_sum_sdiff C (cutEdges P A)]
        gcongr
        · exact fun e _ _ => hx.1 e
        · exact Finset.inter_subset_right
      refine hsplit.trans (add_le_add_right ?_ _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcross (fun e _ _ => hx.1 e)).trans ?_
      refine (Finset.sum_image_le_of_nonneg (fun e _ => hx.1 e)).trans (le_of_eq ?_)
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp [X]
    refine (csInf_le (hbdd P) ⟨xP, hfeas, rfl⟩).trans ?_
    have hcost : ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * xP e =
        ∑ e ∈ pairsIn P, DoublingMST.edgeCost d e * x e +
          ∑ p ∈ P, (if s(p, p0) ∈ pairsIn P then DoublingMST.edgeCost d s(p, p0) * X p else 0) := by
      simp only [xP, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl (fun e he => by rw [if_pos he])
      · simp only [R, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
    rw [hcost]
    refine add_le_add_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    split_ifs
    · rw [hcmk]; exact mul_le_mul_of_nonneg_right (hδ p hp p0 hp0) (hX0 p)
    · exact mul_nonneg hδ0 (hX0 p)
  -- main argument
  refine le_csInf (hne _) ?_
  rintro t ⟨x, hx, rfl⟩
  obtain ⟨s0, hs0⟩ := hSne
  obtain ⟨t0, ht0⟩ := hTne
  set X := ∑ p ∈ S, ∑ q ∈ T, x s(p, q) with hXdef
  have h1 := side S T s0 δS hST hs0 ⟨t0, ht0⟩ hdS x hx
  have hxTS : IsCutFeasible (T ∪ S) x := by rw [Finset.union_comm]; exact hx
  have h2 := side T S t0 δT hST.symm ht0 ⟨s0, hs0⟩ hdT x hxTS
  have hXsym : ∑ p ∈ T, ∑ q ∈ S, x s(p, q) = X := by
    rw [hXdef, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by rw [Sym2.eq_swap]))
  rw [hXsym] at h2
  -- X ≥ 1: the cut S of S ∪ T
  have hX1 : 1 ≤ X := by
    have hne' : S ≠ S ∪ T := by
      intro h
      have : t0 ∈ S := h ▸ Finset.mem_union_right S ht0
      exact Finset.disjoint_left.mp hST this ht0
    have hcut := hx.2 S Finset.subset_union_left ⟨s0, hs0⟩ hne'
    refine hcut.trans ?_
    unfold cutEdges
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hx.1 e)).trans (le_of_eq ?_)
    rw [Finset.union_sdiff_cancel_left hST, Finset.sum_product]
  -- objective on S ∪ T splits
  have hcross_inj : Set.InjOn (fun pq : Fin n × Fin n => s(pq.1, pq.2)) ↑(S ×ˢ T) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hab'
    simp only at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · exfalso; rw [h1] at hab; exact Finset.disjoint_left.mp hST hab.1 hab'.2
  set Cr := (S ×ˢ T).image (fun pq : Fin n × Fin n => s(pq.1, pq.2)) with hCr
  have hsubU : pairsIn S ∪ pairsIn T ∪ Cr ⊆ pairsIn (S ∪ T) := by
    intro e he
    simp only [Finset.mem_union] at he
    rcases he with (he | he) | he
    · simp only [pairsIn, Finset.mem_filter] at he ⊢
      exact ⟨Finset.sym2_mono Finset.subset_union_left he.1, he.2⟩
    · simp only [pairsIn, Finset.mem_filter] at he ⊢
      exact ⟨Finset.sym2_mono Finset.subset_union_right he.1, he.2⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product] at hab
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
        Finset.mem_union]
      exact ⟨⟨Or.inl hab.1, Or.inr hab.2⟩, fun h => Finset.disjoint_left.mp hST hab.1 (h ▸ hab.2)⟩
  have hdisj1 : Disjoint (pairsIn S) (pairsIn T) := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e with
    | _ a b =>
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff] at he he'
      exact Finset.disjoint_left.mp hST he.1.1 he'.1.1
  have hdisj2 : Disjoint (pairsIn S ∪ pairsIn T) Cr := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he'
    simp only [Finset.mem_product] at hab
    simp only [Finset.mem_union, pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff] at he
    rcases he with h | h
    · exact Finset.disjoint_left.mp hST h.1.2 hab.2
    · exact Finset.disjoint_left.mp hST hab.1 h.1.1
  have hobj : ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e +
      ∑ e ∈ pairsIn T, DoublingMST.edgeCost d e * x e +
      ∑ p ∈ S, ∑ q ∈ T, d p q * x s(p, q) ≤
      ∑ e ∈ pairsIn (S ∪ T), DoublingMST.edgeCost d e * x e := by
    have hCrsum : ∑ e ∈ Cr, DoublingMST.edgeCost d e * x e = ∑ p ∈ S, ∑ q ∈ T, d p q * x s(p, q) := by
      rw [hCr, Finset.sum_image hcross_inj, Finset.sum_product]
      exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by rw [hcmk]))
    rw [← hCrsum, ← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubU (fun e _ _ => mul_nonneg (hc e) (hx.1 e))
  have hcrossLB : (δS + δT + lam) * X ≤ ∑ p ∈ S, ∑ q ∈ T, d p q * x s(p, q) := by
    rw [hXdef, Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hsep p hp q hq) (hx.1 _))
  have hlamX : lam ≤ lam * X := by nlinarith
  nlinarith
