-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:27:49.636601+00:00
-- url     : https://prove2.me/submissions/643bf46c-c200-454a-a1d8-e692d97b0656

import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv

set_option autoImplicit false

open Classical
open BipartiteVRM.Competitive

namespace L31

/-! ## Path weights in the residual graph -/

noncomputable def pw (D : Edge → ℝ) (γ : ℝ) (L : List Vertex) : ℝ :=
  ((L.zip L.tail).map (fun uv => arcWeight D γ uv.1 uv.2)).sum

variable {A : Finset Vertex} {M : Matching} {D : Edge → ℝ} {γ : ℝ}

theorem pw_single (u : Vertex) : pw D γ [u] = 0 := by simp [pw]

theorem pw_cons_cons (u v : Vertex) (L : List Vertex) :
    pw D γ (u :: v :: L) = arcWeight D γ u v + pw D γ (v :: L) := by
  simp [pw]

theorem pw_split : ∀ (L1 : List Vertex) (x : Vertex) (L2 : List Vertex),
    pw D γ (L1 ++ x :: L2) = pw D γ (L1 ++ [x]) + pw D γ (x :: L2)
  | [], x, L2 => by simp [pw_single]
  | [a], x, L2 => by simp [pw_cons_cons, pw_single]
  | a :: b :: L1, x, L2 => by
    have h := pw_split (b :: L1) x L2
    simp only [List.cons_append] at h ⊢
    rw [pw_cons_cons, pw_cons_cons, h]
    ring

theorem chain_lb (π : Vertex → ℝ)
    (hred : ∀ u v, residualArc A M u v → π u - π v ≤ arcWeight D γ u v) :
    ∀ (L : List Vertex) (u w : Vertex), (u :: L).IsChain (residualArc A M) →
      (u :: L).getLast? = some w → π u - π w ≤ pw D γ (u :: L)
  | [], u, w, _, h => by simp at h; subst h; simp [pw_single]
  | v :: L, u, w, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h
    have h1 := chain_lb π hred L v w hc.2 h
    have h2 := hred _ _ hc.1
    rw [pw_cons_cons]
    linarith

theorem chain_mem : ∀ (L : List Vertex) (u : Vertex), (u :: L).IsChain (residualArc A M) →
    L ≠ [] → ∀ x ∈ u :: L, x ∈ A
  | [], u, _, h, _, _ => absurd rfl h
  | v :: L, u, hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc.1.1
    · by_cases hL : L = []
      · subst hL; simp at hx; subst hx; exact hc.1.2.1
      · exact chain_mem L v hc.2 hL x hx

theorem chain_zip {R : Vertex → Vertex → Prop} : ∀ (L : List Vertex), L.IsChain R →
    ∀ p ∈ L.zip L.tail, R p.1 p.2
  | [], _, p, hp => by simp at hp
  | [u], _, p, hp => by simp at hp
  | u :: v :: L, hc, p, hp => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hc.1
    · exact chain_zip (v :: L) hc.2 p (by simpa using hp)

/-- Shortcutting a residual walk to a simple path, using nonnegative reduced costs. -/
theorem shortcut (π : Vertex → ℝ)
    (hred : ∀ u v, residualArc A M u v → π u - π v ≤ arcWeight D γ u v) :
    ∀ (n : ℕ) (Q : List Vertex), Q.length ≤ n → Q ≠ [] → Q.IsChain (residualArc A M) →
    ∃ Q' : List Vertex, Q'.Nodup ∧ Q'.IsChain (residualArc A M) ∧ Q'.head? = Q.head? ∧
      Q'.getLast? = Q.getLast? ∧ (∀ x ∈ Q', x ∈ Q) ∧ pw D γ Q' ≤ pw D γ Q
  | 0, Q, hl, hne, _ => by
    cases Q with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hl
  | n + 1, [], _, hne, _ => absurd rfl hne
  | n + 1, [u], _, _, hc => ⟨[u], by simp, hc, rfl, rfl, fun x hx => hx, le_refl _⟩
  | n + 1, u :: v :: L, hl, _, hc => by
    by_cases hu : u ∈ v :: L
    · obtain ⟨R1, R2, hR⟩ := List.append_of_mem hu
      have hQ : u :: v :: L = (u :: R1) ++ u :: R2 := by rw [hR]; rfl
      have hlen' : (v :: L).length = R1.length + (R2.length + 1) := by
        rw [hR]; simp
      rw [hQ] at hc ⊢
      have hc2 : (u :: R2).IsChain (residualArc A M) := hc.right_of_append
      have hc1 : ((u :: R1) ++ [u]).IsChain (residualArc A M) := by
        have : (u :: R1) ++ u :: R2 = ((u :: R1) ++ [u]) ++ R2 := by simp
        rw [this] at hc
        exact hc.left_of_append
      have hlen : (u :: R2).length ≤ n := by
        simp only [List.length_cons] at hl hlen' ⊢; omega
      obtain ⟨Q', h1, h2, h3, h4, h5, h6⟩ := shortcut π hred n (u :: R2) hlen (by simp) hc2
      have hcyc : 0 ≤ pw D γ ((u :: R1) ++ [u]) := by
        have := chain_lb π hred (R1 ++ [u]) u u hc1 (by rw [← List.cons_append, List.getLast?_append]; rfl)
        rw [sub_self] at this
        exact this
      refine ⟨Q', h1, h2, ?_, ?_, ?_, ?_⟩
      · rw [h3]; simp
      · rw [h4]
        rw [List.getLast?_append]
        cases h : (u :: R2).getLast? <;> simp_all
      · intro x hx; exact List.mem_append_right _ (h5 x hx)
      · rw [pw_split (u :: R1) u R2]; linarith
    · have hc' := (List.isChain_cons_cons.mp hc)
      obtain ⟨R', h1, h2, h3, h4, h5, h6⟩ :=
        shortcut π hred n (v :: L) (by simp only [List.length_cons] at hl ⊢; omega) (by simp) hc'.2
      cases R' with
      | nil => simp at h3
      | cons w R'' =>
        simp only [List.head?_cons, Option.some.injEq] at h3
        subst h3
        refine ⟨u :: w :: R'', ?_, ?_, rfl, ?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨fun hx => hu (h5 u hx), h1⟩
        · exact List.isChain_cons_cons.mpr ⟨hc'.1, h2⟩
        · rw [List.getLast?_cons_cons, h4, List.getLast?_cons_cons]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (h5 x hx)
        · rw [pw_cons_cons, pw_cons_cons]; linarith

/-! ## Edge bookkeeping -/

theorem pairEdge_spec (u v : Vertex) (e : Edge) (h : pairEdge u v = some e) :
    (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1) := by
  rcases u with r | s <;> rcases v with r' | s' <;> simp [pairEdge] at h <;> subst h <;> simp

theorem mem_pathEdges (L : List Vertex) (e : Edge) (he : e ∈ pathEdges L) :
    (Sum.inl e.1 : Vertex) ∈ L ∧ (Sum.inr e.2 : Vertex) ∈ L := by
  unfold pathEdges at he
  rw [List.mem_toFinset, List.mem_filterMap] at he
  obtain ⟨⟨a, b⟩, hab, hpe⟩ := he
  have ha : a ∈ L := (List.of_mem_zip hab).1
  have hb : b ∈ L := List.mem_of_mem_tail (List.of_mem_zip hab).2
  rcases pairEdge_spec a b e hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩

theorem mem_pathEdges_zip (L : List Vertex) (e : Edge) (he : e ∈ pathEdges L) :
    ∃ p ∈ L.zip L.tail, pairEdge p.1 p.2 = some e := by
  unfold pathEdges at he
  rw [List.mem_toFinset, List.mem_filterMap] at he
  exact he

theorem pathEdges_cons_cons (u v : Vertex) (rest : List Vertex) (e : Edge)
    (h : pairEdge u v = some e) :
    pathEdges (u :: v :: rest) = insert e (pathEdges (v :: rest)) := by
  unfold pathEdges
  simp [h]

theorem pw_eq_netCost : ∀ (L : List Vertex) (u : Vertex), (u :: L).Nodup →
    (u :: L).IsChain (residualArc A M) → pw D γ (u :: L) = netCost D γ M (u :: L)
  | [], u, _, _ => by simp [pw, netCost, pathEdges]
  | v :: L, u, hnd, hc => by
    rw [List.isChain_cons_cons] at hc
    have hnd' : (v :: L).Nodup := (List.nodup_cons.mp hnd).2
    have hu : u ∉ v :: L := (List.nodup_cons.mp hnd).1
    have ih := pw_eq_netCost L v hnd' hc.2
    rw [pw_cons_cons, ih]
    obtain ⟨_, _, harc⟩ := hc.1
    rcases u with r | s <;> rcases v with r' | s'
    · exact harc.elim
    · have hpe : pairEdge (.inl r) (.inr s') = some (r, s') := rfl
      have hnot : (r, s') ∉ pathEdges (Sum.inr s' :: L) := by
        intro hm; exact hu (mem_pathEdges _ _ hm).1
      have harc' : (r, s') ∉ M := harc
      unfold netCost
      rw [pathEdges_cons_cons _ _ _ _ hpe, Finset.insert_sdiff_of_notMem _ harc',
        Finset.insert_inter_of_notMem harc',
        Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp h).1)]
      simp only [arcWeight]
      ring
    · have hpe : pairEdge (.inr s) (.inl r') = some (r', s) := rfl
      have hnot : (r', s) ∉ pathEdges (Sum.inl r' :: L) := by
        intro hm; exact hu (mem_pathEdges _ _ hm).2
      have harc' : (r', s) ∈ M := harc
      unfold netCost
      rw [pathEdges_cons_cons _ _ _ _ hpe, Finset.insert_sdiff_of_mem _ harc',
        Finset.insert_inter_of_mem harc',
        Finset.sum_insert (fun h => hnot (Finset.mem_inter.mp h).1)]
      simp only [arcWeight]
      ring
    · exact harc.elim

/-! ## Dual feasibility and shortest-path potentials -/

def Feas (A : Finset Vertex) (M : Matching) (D : Edge → ℝ) (γ : ℝ) : Prop :=
  ∃ z : Vertex → ℝ,
    (∀ r s : ℕ, (Sum.inl r : Vertex) ∈ A → (Sum.inr s : Vertex) ∈ A →
      z (.inl r) + z (.inr s) ≤ γ * D (r, s)) ∧
    ∀ e ∈ M, z (.inl e.1) + z (.inr e.2) = D e

def pot (z : Vertex → ℝ) : Vertex → ℝ
  | .inl r => z (.inl r)
  | .inr s => -z (.inr s)

theorem pot_red (z : Vertex → ℝ)
    (hz1 : ∀ r s : ℕ, (Sum.inl r : Vertex) ∈ A → (Sum.inr s : Vertex) ∈ A →
      z (.inl r) + z (.inr s) ≤ γ * D (r, s))
    (hz2 : ∀ e ∈ M, z (.inl e.1) + z (.inr e.2) = D e) :
    ∀ u v, residualArc A M u v → pot z u - pot z v ≤ arcWeight D γ u v := by
  intro u v h
  obtain ⟨hu, hv, harc⟩ := h
  rcases u with r | s <;> rcases v with r' | s'
  · exact harc.elim
  · have := hz1 r s' hu hv
    simp only [pot, arcWeight]; linarith
  · have := hz2 (r', s) harc
    simp only [pot, arcWeight]; simp only at this; linarith
  · exact harc.elim

def TPset (A : Finset Vertex) (M : Matching) (v : Vertex) : Set (List Vertex) :=
  {Q | Q.Nodup ∧ Q.head? = some v ∧ Q.IsChain (residualArc A M) ∧ (∀ x ∈ Q, x ∈ A) ∧
    ∃ s, Q.getLast? = some (.inr s) ∧ ¬ saturated M (.inr s)}

noncomputable def ell (A : Finset Vertex) (M : Matching) (D : Edge → ℝ) (γ : ℝ) (v : Vertex) : ℝ :=
  sInf (pw D γ '' TPset A M v)

theorem tp_bdd (π : Vertex → ℝ)
    (hred : ∀ u v, residualArc A M u v → π u - π v ≤ arcWeight D γ u v) (v : Vertex) :
    BddBelow (pw D γ '' TPset A M v) := by
  refine ⟨π v - ∑ w ∈ A, |π w|, ?_⟩
  rintro _ ⟨Q, ⟨hnd, hhd, hch, hA, s, hls, -⟩, rfl⟩
  cases Q with
  | nil => simp at hhd
  | cons u L =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have h1 := chain_lb π hred L u _ hch hls
    have hw : (Sum.inr s : Vertex) ∈ A := hA _ (List.mem_of_getLast? hls)
    have h2 : |π (.inr s)| ≤ ∑ w ∈ A, |π w| :=
      Finset.single_le_sum (f := fun w => |π w|) (fun _ _ => abs_nonneg _) hw
    have h3 := le_abs_self (π (.inr s))
    linarith

theorem ell_le (π : Vertex → ℝ)
    (hred : ∀ u v, residualArc A M u v → π u - π v ≤ arcWeight D γ u v) {v : Vertex}
    {Q : List Vertex} (hQ : Q ∈ TPset A M v) : ell A M D γ v ≤ pw D γ Q :=
  csInf_le (tp_bdd π hred v) ⟨Q, hQ, rfl⟩

theorem le_ell {v : Vertex} (hne : (TPset A M v).Nonempty) {c : ℝ}
    (h : ∀ Q ∈ TPset A M v, c ≤ pw D γ Q) : c ≤ ell A M D γ v :=
  le_csInf (hne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ)

theorem tp_nonempty (hMA : ∀ e ∈ M, (Sum.inl e.1 : Vertex) ∈ A ∧ (Sum.inr e.2 : Vertex) ∈ A)
    (s0 : ℕ) (hs0 : (Sum.inr s0 : Vertex) ∈ A) (hs0f : ¬ saturated M (.inr s0))
    (v : Vertex) (hv : v ∈ A) : (TPset A M v).Nonempty := by
  have hs0M : ∀ r, (r, s0) ∉ M := by
    intro r hr; apply hs0f; simp only [saturated]; exact Finset.mem_image.mpr ⟨_, hr, rfl⟩
  rcases v with r | s
  · refine ⟨[.inl r, .inr s0], by simp, rfl, ?_, ?_, s0, rfl, hs0f⟩
    · exact List.isChain_cons_cons.mpr ⟨⟨hv, hs0, hs0M r⟩, List.isChain_singleton _⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · by_cases hsat : saturated M (.inr s)
    · simp only [saturated, Finset.mem_image] at hsat
      obtain ⟨e, he, hes⟩ := hsat
      have hne : s ≠ s0 := by
        intro h; subst h; apply hs0f; simp only [saturated]
        exact Finset.mem_image.mpr ⟨e, he, hes⟩
      refine ⟨[.inr s, .inl e.1, .inr s0], ?_, rfl, ?_, ?_, s0, rfl, hs0f⟩
      · simp [hne]
      · refine List.isChain_cons_cons.mpr ⟨⟨hv, (hMA e he).1, ?_⟩,
          List.isChain_cons_cons.mpr ⟨⟨(hMA e he).1, hs0, hs0M e.1⟩, List.isChain_singleton _⟩⟩
        show (e.1, s) ∈ M
        rw [← hes]; exact he
      · intro x hx; simp at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact (hMA e he).1
        · exact hs0
    · refine ⟨[.inr s], by simp, rfl, List.isChain_singleton _, ?_, s, rfl, hsat⟩
      intro x hx; simp at hx; subst hx; exact hv

section Potentials

variable (z : Vertex → ℝ)
    (hz1 : ∀ r s : ℕ, (Sum.inl r : Vertex) ∈ A → (Sum.inr s : Vertex) ∈ A →
      z (.inl r) + z (.inr s) ≤ γ * D (r, s))
    (hz2 : ∀ e ∈ M, z (.inl e.1) + z (.inr e.2) = D e)
    (hMA : ∀ e ∈ M, (Sum.inl e.1 : Vertex) ∈ A ∧ (Sum.inr e.2 : Vertex) ∈ A)
    (s0 : ℕ) (hs0 : (Sum.inr s0 : Vertex) ∈ A) (hs0f : ¬ saturated M (.inr s0))

include hz1 hz2 hMA hs0 hs0f in
theorem triangle {u v : Vertex} (huv : residualArc A M u v) :
    ell A M D γ u ≤ arcWeight D γ u v + ell A M D γ v := by
  have hred := pot_red z hz1 hz2
  have hne := tp_nonempty hMA s0 hs0 hs0f v huv.2.1
  have : ell A M D γ u - arcWeight D γ u v ≤ ell A M D γ v := by
    apply le_ell hne
    intro Q hQ
    obtain ⟨hnd, hhd, hch, hA, s, hls, hsf⟩ := hQ
    cases Q with
    | nil => simp at hhd
    | cons w Q0 =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hW : (u :: w :: Q0).IsChain (residualArc A M) :=
        List.isChain_cons_cons.mpr ⟨huv, hch⟩
      obtain ⟨Q', h1, h2, h3, h4, h5, h6⟩ :=
        shortcut (pot z) hred _ (u :: w :: Q0) le_rfl (by simp) hW
      have hQ' : Q' ∈ TPset A M u := by
        refine ⟨h1, by rw [h3]; rfl, h2, ?_, s, ?_, hsf⟩
        · intro x hx
          rcases List.mem_cons.mp (h5 x hx) with rfl | hx'
          · exact huv.1
          · exact hA x hx'
        · rw [h4, List.getLast?_cons_cons]; exact hls
      have := ell_le (pot z) hred hQ'
      rw [pw_cons_cons] at h6
      linarith
  linarith

include hz1 hz2 hMA hs0 hs0f in
theorem ell_matched (hM2 : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') (e : Edge) (he : e ∈ M) :
    ell A M D γ (.inl e.1) - ell A M D γ (.inr e.2) = D e := by
  have hred := pot_red z hz1 hz2
  have hsat : saturated M (.inr e.2) := by
    simp only [saturated]; exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  have h1 : ell A M D γ (.inr e.2) ≤ arcWeight D γ (.inr e.2) (.inl e.1) + ell A M D γ (.inl e.1) :=
    triangle z hz1 hz2 hMA s0 hs0 hs0f
      (u := .inr e.2) (v := .inl e.1) ⟨(hMA e he).2, (hMA e he).1, by simpa using he⟩
  have h2 : -D e + ell A M D γ (.inl e.1) ≤ ell A M D γ (.inr e.2) := by
    apply le_ell (tp_nonempty hMA s0 hs0 hs0f _ (hMA e he).2)
    intro Q hQ
    obtain ⟨hnd, hhd, hch, hA, s, hls, hsf⟩ := hQ
    cases Q with
    | nil => simp at hhd
    | cons w Q0 =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases Q0 with
      | nil =>
        simp at hls; rw [← hls] at hsf; exact absurd hsat hsf
      | cons x Q1 =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨_, _, harc⟩ := hch.1
        rcases x with r' | s'
        · have hr'M : (r', e.2) ∈ M := harc
          have heq := hM2 _ hr'M e he rfl
          have hr' : r' = e.1 := by rw [← heq]
          subst hr'
          have hT : (Sum.inl e.1 :: Q1) ∈ TPset A M (.inl e.1) := by
            refine ⟨(List.nodup_cons.mp hnd).2, rfl, hch.2, fun y hy => hA y (List.mem_cons_of_mem _ hy),
              s, ?_, hsf⟩
            rw [List.getLast?_cons_cons] at hls; exact hls
          have := ell_le (pot z) hred hT
          rw [pw_cons_cons]
          have hw : arcWeight D γ (.inr e.2) (.inl e.1) = -D e := by
            simp only [arcWeight]
          rw [hw]; linarith
        · exact harc.elim
  have hw : arcWeight D γ (.inr e.2) (.inl e.1) = -D e := by simp [arcWeight]
  rw [hw] at h1
  linarith

include hz1 hz2 hMA hs0 hs0f in
theorem chain_acc : ∀ (L : List Vertex) (u w : Vertex), (u :: L).IsChain (residualArc A M) →
    (u :: L).getLast? = some w → ell A M D γ u ≤ pw D γ (u :: L) + ell A M D γ w
  | [], u, w, _, h => by simp at h; subst h; simp [pw_single]
  | v :: L, u, w, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h
    have h1 := chain_acc L v w hc.2 h
    have h2 := triangle z hz1 hz2 hMA s0 hs0 hs0f hc.1
    rw [pw_cons_cons]; linarith

include hz1 hz2 hMA hs0 hs0f in
theorem tight : ∀ (L : List Vertex) (u w : Vertex), (u :: L).IsChain (residualArc A M) →
    (u :: L).getLast? = some w → pw D γ (u :: L) + ell A M D γ w ≤ ell A M D γ u →
    ∀ p ∈ (u :: L).zip L, ell A M D γ p.1 = arcWeight D γ p.1 p.2 + ell A M D γ p.2
  | [], u, w, _, _, _, p, hp => by simp at hp
  | v :: L, u, w, hc, h, hle, p, hp => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h
    have h1 := chain_acc z hz1 hz2 hMA s0 hs0 hs0f L v w hc.2 h
    have h2 := triangle z hz1 hz2 hMA s0 hs0 hs0f hc.1
    rw [pw_cons_cons] at hle
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · linarith
    · exact tight L v w hc.2 h (by linarith) p hp

end Potentials

/-- Appendix A: an augmentation along a minimum augmenting path preserves relaxed dual
feasibility with tight matched edges. -/
theorem aug_feas (hγ : 1 ≤ γ) (hD : ∀ e, 0 ≤ D e)
    (hMA : ∀ e ∈ M, (Sum.inl e.1 : Vertex) ∈ A ∧ (Sum.inr e.2 : Vertex) ∈ A)
    (hM2 : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')
    (hF : Feas A M D γ) (r0 : ℕ) (P : List Vertex) (hP : Augmenting A M r0 P)
    (hmin : ∀ Q, Augmenting A M r0 Q → netCost D γ M P ≤ netCost D γ M Q)
    (hM'1 : ∀ e ∈ augment M P, ∀ e' ∈ augment M P, e.1 = e'.1 → e = e') :
    Feas A (augment M P) D γ := by
  obtain ⟨z, hz1, hz2⟩ := hF
  have hred := pot_red z hz1 hz2
  obtain ⟨hnd, hhd, hr0f, ⟨s0, hls, hs0f⟩, hch, hlen⟩ := hP
  cases P with
  | nil => simp at hhd
  | cons u L =>
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  have hL : L ≠ [] := by rintro rfl; simp at hlen
  have hPA := chain_mem L _ hch hL
  have hs0 : (Sum.inr s0 : Vertex) ∈ A := hPA _ (List.mem_of_getLast? hls)
  set ℓ := ell A M D γ with hℓ
  -- ℓ(r0) = weight of P
  have hPT : (Sum.inl r0 :: L) ∈ TPset A M (.inl r0) := ⟨hnd, rfl, hch, hPA, s0, hls, hs0f⟩
  have hℓP : ℓ (.inl r0) = pw D γ (Sum.inl r0 :: L) := by
    apply le_antisymm (ell_le (pot z) hred hPT)
    apply le_ell ⟨_, hPT⟩
    intro Q hQ
    obtain ⟨qnd, qhd, qch, qA, s, qls, qsf⟩ := hQ
    cases Q with
    | nil => simp at qhd
    | cons w Q0 =>
      simp only [List.head?_cons, Option.some.injEq] at qhd
      subst qhd
      have hQaug : Augmenting A M r0 (Sum.inl r0 :: Q0) := by
        refine ⟨qnd, rfl, hr0f, ⟨s, qls, qsf⟩, qch, ?_⟩
        cases Q0 with
        | nil => simp at qls
        | cons _ _ => simp
      have := hmin _ hQaug
      rw [← pw_eq_netCost L _ hnd hch, ← pw_eq_netCost Q0 _ qnd qch] at this
      exact this
  have hlast : ℓ (.inr s0) ≤ 0 := by
    have := ell_le (pot z) hred (v := .inr s0) (Q := [.inr s0])
      ⟨by simp, rfl, List.isChain_singleton _, by simpa using hs0, s0, rfl, hs0f⟩
    rwa [pw_single] at this
  have htP := tight z hz1 hz2 hMA s0 hs0 hs0f L _ _ hch hls (by linarith)
  -- forward edges of P are tight
  have hfwd : ∀ e ∈ pathEdges (Sum.inl r0 :: L) \ M,
      ℓ (.inl e.1) = γ * D e + ℓ (.inr e.2) := by
    intro e he
    obtain ⟨heP, heM⟩ := Finset.mem_sdiff.mp he
    obtain ⟨p, hp, hpe⟩ := mem_pathEdges_zip _ e heP
    have harc := chain_zip _ hch p hp
    have ht := htP p (by simpa using hp)
    rcases pairEdge_spec p.1 p.2 e hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at ht
      simpa [arcWeight] using ht
    · obtain ⟨_, _, harc'⟩ := harc
      rw [h1, h2] at harc'
      exact absurd (by simpa using harc') heM
  -- the new duals
  let c : ℕ → ℝ := fun r =>
    (γ - 1) * ∑ e ∈ (pathEdges (Sum.inl r0 :: L) \ M).filter (fun e => e.1 = r), D e
  have hc0 : ∀ r, 0 ≤ c r := fun r =>
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun e _ => hD e))
  let z' : Vertex → ℝ := fun v => match v with
    | .inl r => ℓ (.inl r) - c r
    | .inr s => -ℓ (.inr s)
  refine ⟨z', ?_, ?_⟩
  · intro r s hr hs
    show ℓ (.inl r) - c r + -ℓ (.inr s) ≤ γ * D (r, s)
    have := hc0 r
    by_cases hrs : (r, s) ∈ M
    · have h := ell_matched z hz1 hz2 hMA s0 hs0 hs0f hM2 (r, s) hrs
      have h2 : D (r, s) ≤ γ * D (r, s) := by nlinarith [hD (r, s)]
      simp only at h
      linarith
    · have h := triangle z hz1 hz2 hMA s0 hs0 hs0f (u := .inl r) (v := .inr s) ⟨hr, hs, hrs⟩
      simp only [arcWeight] at h
      linarith
  · intro e he
    show ℓ (.inl e.1) - c e.1 + -ℓ (.inr e.2) = D e
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨heM, heP⟩ := Finset.mem_sdiff.mp he1
      have hc : c e.1 = 0 := by
        have : (pathEdges (Sum.inl r0 :: L) \ M).filter (fun x => x.1 = e.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hx1
          have := hM'1 e he x (Finset.mem_union_right _ hx) hx1.symm
          rw [this] at heP
          exact heP (Finset.mem_sdiff.mp hx).1
        simp only [c, this, Finset.sum_empty, mul_zero]
      have h := ell_matched z hz1 hz2 hMA s0 hs0 hs0f hM2 e heM
      rw [hc]; linarith
    · have hc : c e.1 = (γ - 1) * D e := by
        have : (pathEdges (Sum.inl r0 :: L) \ M).filter (fun x => x.1 = e.1) = {e} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hx1⟩
            exact hM'1 x (Finset.mem_union_right _ hx) e he hx1
          · rintro rfl; exact ⟨he2, rfl⟩
        simp only [c, this, Finset.sum_singleton]
      have h := hfwd e he2
      rw [hc, h]; ring

end L31

namespace L31E

theorem state_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    state I γ tie (n + 1) = if halted I γ (state I γ tie n) then state I γ tie n
      else step I γ tie (history I γ tie n) (state I γ tie n) := by
  unfold state
  rw [history]
  split_ifs <;> simp

theorem prepared_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) :
    ∃ c : View, prepared I γ b = reveal I c ∧ b.clock ≤ c.clock ∧ c.inserted = b.inserted ∧
      c.off = b.off ∧ c.output = b.output ∧ c.cache = b.cache := by
  unfold prepared
  simp only
  split_ifs with h
  · exact ⟨b, rfl, le_refl _, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨b, rfl, le_refl _, rfl, rfl, rfl, rfl⟩
    · rename_i t _
      refine ⟨{ reveal I b with clock := max (reveal I b).clock t }, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [reveal]

theorem freeRequests_congr (b c : View) (h1 : b.inserted = c.inserted) (h2 : b.off = c.off) :
    b.freeRequests = c.freeRequests := by
  unfold View.freeRequests; rw [h1, h2]

theorem mem_listsUpTo_of (A : Finset Vertex) : ∀ (n : ℕ) (P : List Vertex),
    P.length ≤ n → (∀ v ∈ P, v ∈ A) → P ∈ listsUpTo A n
  | 0, P, hl, _ => by cases P <;> simp_all [listsUpTo]
  | n + 1, [], _, _ => by simp [listsUpTo]
  | n + 1, v :: Q, hl, hA => by
    simp only [listsUpTo, Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or,
      Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq]
    refine ⟨v, Q, ⟨hA v (by simp), mem_listsUpTo_of A n Q (by simp at hl; omega)
      (fun w hw => hA w (List.mem_cons_of_mem _ hw))⟩, rfl, rfl⟩

theorem aug_mem {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (hP : Augmenting A M r P) : ∀ v ∈ P, v ∈ A := by
  obtain ⟨-, hhd, -, -, hch, hlen⟩ := hP
  cases P with
  | nil => simp at hlen
  | cons u L => exact L31.chain_mem L u hch (by rintro rfl; simp at hlen)

theorem mem_augmentingPaths_of {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (hP : Augmenting A M r P) : P ∈ augmentingPaths A M r := by
  unfold augmentingPaths
  simp only [Finset.mem_filter]
  refine ⟨mem_listsUpTo_of A _ P ?_ (aug_mem hP), hP⟩
  have hsub : P.toFinset ⊆ A := fun v hv => aug_mem hP v (List.mem_toFinset.1 hv)
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hP.1).symm
    _ ≤ A.card := Finset.card_le_card hsub

theorem netCost_congr {D D' : Edge → ℝ} (γ : ℝ) (M : Matching) (P : List Vertex)
    (h : ∀ e ∈ pathEdges P, D e = D' e) : netCost D γ M P = netCost D' γ M P := by
  unfold netCost
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun e he => h e (Finset.mem_sdiff.mp he).1)
  · exact Finset.sum_congr rfl (fun e he => h e (Finset.mem_inter.mp he).1)

/-- Each engine step either keeps the offline matching, or augments it along a minimum
(true-distance) augmenting path without changing the inserted set. -/
theorem step31 {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    (state I γ tie (n + 1)).off = (state I γ tie n).off ∨
    ∃ (r : ℕ) (P : List Vertex),
      Augmenting (state I γ tie n).inserted (state I γ tie n).off r P ∧
      (∀ Q, Augmenting (state I γ tie n).inserted (state I γ tie n).off r Q →
        netCost (edgeDistance I) γ (state I γ tie n).off P ≤
          netCost (edgeDistance I) γ (state I γ tie n).off Q) ∧
      (state I γ tie (n + 1)).off = augment (state I γ tie n).off P ∧
      (state I γ tie (n + 1)).inserted = (state I γ tie n).inserted := by
  obtain ⟨hSV, hCV, hdat, hdist, -, -⟩ := Proof.engine_inv I γ hγ tie n
  rw [state_succ]
  set b := state I γ tie n with hb
  by_cases hh : halted I γ b
  · left; simp [hh]
  rw [if_neg hh]
  obtain ⟨c, hp, hclk, hins, hoff, hout, hcache⟩ := prepared_eq I γ b
  have hpins : (prepared I γ b).inserted = b.inserted := by rw [hp]; simp [reveal, hins]
  have hpoff : (prepared I γ b).off = b.off := by rw [hp]; simp [reveal, hoff]
  have hpcache : (prepared I γ b).cache = b.cache := by rw [hp]; simp [reveal, hcache]
  -- b.edgeTA agrees with edgeDistance on inserted edges
  have hTA : ∀ e : Edge, (Sum.inl e.1 : Vertex) ∈ b.inserted → (Sum.inr e.2 : Vertex) ∈ b.inserted →
      b.edgeTA e = edgeDistance I e := by
    intro e h1 h2
    simp only [View.edgeTA, edgeDistance, taDistance]
    rw [hdist _ h1 _ h2, (hdat _ h1).2, (hdat _ h2).2]
  have hnetQ : ∀ (r : ℕ) (Q : List Vertex), Augmenting b.inserted b.off r Q →
      netCost b.edgeTA γ b.off Q = netCost (edgeDistance I) γ b.off Q := by
    intro r Q hQ
    apply netCost_congr
    intro e he
    obtain ⟨h1, h2⟩ := L31.mem_pathEdges Q e he
    exact hTA e (aug_mem hQ _ h1) (aug_mem hQ _ h2)
  unfold step
  simp only
  set p := prepared I γ b with hpdef
  split_ifs with hne
  swap
  · left; exact hpoff
  generalize hev : (tie.event (history I γ tie n) p (choices γ p) hne) = ev
  obtain ⟨e, he⟩ := ev
  simp only
  rcases e with v | r
  · rcases v with r | s
    · left; simp [applyEvent, hpoff]
    · left; simp [applyEvent, recache, hpoff]
  · have hr : r ∈ p.freeRequests ∧ p.ready γ r := by
      simp only [choices, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
      rcases he with ⟨_, _, h⟩ | ⟨r', hr', h⟩
      · cases h
      · cases h; exact hr'
    cases hc : p.cache r with
    | none => left; simp [applyEvent, hc, hpoff]
    | some P =>
      cases ht : terminal P with
      | none => left; simp [applyEvent, hc, ht, hpoff]
      | some s =>
        right
        have hfree : r ∈ b.freeRequests := by
          rw [← freeRequests_congr p b (by rw [hpins]) (by rw [hpoff])]; exact hr.1
        have hcb : b.cache r = some P := by rw [← hpcache]; exact hc
        have hmin := (hCV r hfree).2 P hcb
        unfold minimumPaths at hmin
        simp only [Finset.mem_filter] at hmin
        have hAug : Augmenting b.inserted b.off r P := by
          have := hmin.1
          unfold augmentingPaths at this; simp only [Finset.mem_filter] at this; exact this.2
        refine ⟨r, P, hAug, ?_, ?_, ?_⟩
        · intro Q hQ
          have := hmin.2 Q (mem_augmentingPaths_of hQ)
          rwa [hnetQ r P hAug, hnetQ r Q hQ] at this
        · simp [applyEvent, hc, ht, recache, hpoff]
        · simp [applyEvent, hc, ht, recache, hpins]

theorem edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem feas_state {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    L31.Feas (state I γ tie n).inserted (state I γ tie n).off (edgeDistance I) γ := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro r s hr; simp [state, history, initialView] at hr
    · intro e he; simp [state, history, initialView] at he
  | succ n ih =>
    obtain ⟨hSV, -, -, -, -, -⟩ := Proof.engine_inv I γ hγ tie n
    obtain ⟨hSV', -, -, -, -, -⟩ := Proof.engine_inv I γ hγ tie (n + 1)
    have hMA := hSV.2.2.2.1
    have hMm := hSV.2.2.1
    have hMm' := hSV'.2.2.1
    rcases step31 I γ hγ tie n with hoff | ⟨r, P, hP, hmin, hoff, hins⟩
    · obtain ⟨z, hz1, hz2⟩ := ih
      set A := (state I γ tie n).inserted
      let K : ℝ := ∑ v ∈ A, |z v|
      have hK : ∀ v ∈ A, |z v| ≤ K := fun v hv =>
        Finset.single_le_sum (f := fun w => |z w|) (fun _ _ => abs_nonneg _) hv
      have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      refine ⟨fun v => if v ∈ A then z v else -K, ?_, ?_⟩
      · intro r s _ _
        have hD := edgeDistance_nonneg I (r, s)
        have hγD : 0 ≤ γ * edgeDistance I (r, s) := mul_nonneg (by linarith) hD
        by_cases h1 : (Sum.inl r : Vertex) ∈ A <;> by_cases h2 : (Sum.inr s : Vertex) ∈ A <;>
          simp only [h1, h2, if_true, if_false]
        · exact hz1 r s h1 h2
        · have := hK _ h1; have := neg_abs_le (z (.inl r)); have := le_abs_self (z (.inl r))
          linarith
        · have := hK _ h2; have := le_abs_self (z (.inr s)); linarith
        · linarith
      · intro e he
        rw [hoff] at he
        have h := hMA e he
        simp only [h.1, h.2, if_true]
        exact hz2 e he
    · rw [hins, hoff]
      rw [hoff] at hMm'
      exact L31.aug_feas hγ.le (edgeDistance_nonneg I) hMA hMm.2.2 ih r P hP hmin hMm'.2.1

end L31E

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (n : ℕ) :
    ∀ C : List Vertex, DirectedCycle (state I γ tie n).inserted (state I γ tie n).off C →
      0 ≤ cycleWeight (edgeDistance I) γ C := by
  obtain ⟨z, hz1, hz2⟩ := L31E.feas_state I γ hγ tie n
  have hred := L31.pot_red z hz1 hz2
  intro C ⟨hlen, _, hch⟩
  cases C with
  | nil => simp at hlen
  | cons c C' =>
    have hcw : cycleWeight (edgeDistance I) γ (c :: C') = L31.pw (edgeDistance I) γ (c :: (C' ++ [c])) := by
      simp [cycleWeight, L31.pw]
    have hch' : (c :: (C' ++ [c])).IsChain
        (residualArc (state I γ tie n).inserted (state I γ tie n).off) := by
      simpa using hch
    have := L31.chain_lb (L31.pot z) hred (C' ++ [c]) c c hch'
      (by rw [← List.cons_append, List.getLast?_append]; rfl)
    rw [hcw]; linarith
