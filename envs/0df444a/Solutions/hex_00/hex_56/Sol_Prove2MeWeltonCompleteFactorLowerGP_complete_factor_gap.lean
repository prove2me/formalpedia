-- Prove2me | solution 1 for Prove2MeWeltonCompleteFactorLowerGP.complete_factor_gap
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:16:12.831139+00:00
-- url     : https://prove2.me/submissions/72d61b67-0ed2-45e6-b90f-c19b0ed8d308

import Definitions.hex_62.hex_e4.Def_Prove2MeWeltonCompleteFactorLowerGP

open Prove2MeWeltonCompleteFactorLowerGP

namespace CompleteFactorConstruction

variable {V : Type} {G : SimpleGraph V} {u v w : V} {k M : ℕ}

private lemma stationary (G : SimpleGraph V) (x : V) : Walk G x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩

private lemma prepend (huv : G.Adj u v) (h : Walk G v w k) : Walk G u w (k+1) := by
  obtain ⟨x, hx, hy, he⟩ := h
  let y : Fin (k+2) → V := Fin.cons u x
  have ys (i : Fin (k+1)) : y i.succ = x i := Fin.cons_succ ..
  have yz : y 0 = u := Fin.cons_zero ..
  refine ⟨y, yz, (ys (Fin.last k)).trans hy, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change G.Adj (y 0) (y (0 : Fin (k+1)).succ)
    rwa [yz, ys, hx]
  | succ i =>
    change G.Adj (y i.castSucc.succ) (y i.succ.succ)
    rw [ys, ys]
    exact he i

private lemma oneStep (h : G.Adj u v) : Walk G u v 1 := prepend h (stationary G v)

private lemma positiveLength (h : u ≠ v) (p : Walk G u v k) : 0 < k := by
  cases k with
  | zero =>
    obtain ⟨x, hx, hy, _⟩ := p
    exact (h (hx.symm.trans hy)).elim
  | succ => exact Nat.succ_pos _

private lemma completeSize (S : Finset (Fin M)) (h : MaximalGP ⊤ S) : S.card = M := by
  have hall : GP (⊤ : SimpleGraph (Fin M)) Finset.univ := by
    rintro a _ b _ c _ hab hac hbc ⟨i, j, hi, hj, hmin⟩
    have h1 := positiveLength hab hi
    have h2 := positiveLength hbc hj
    have h3 := hmin 1 (oneStep ((SimpleGraph.top_adj a c).mpr hac))
    omega
  rw [← h.2 Finset.univ (Finset.subset_univ _) hall]
  simp

-- A distance formula is certified directly on the Fin-indexed walks of the statement.
private structure Distances (G : SimpleGraph V) (d : V → V → ℕ) : Prop where
  self : ∀ x, d x x = 0
  step : ∀ x y z, G.Adj y z → d x z ≤ d x y + 1
  attained : ∀ x y, Walk G x y (d x y)

private lemma Distances.lower {d : V → V → ℕ} (h : Distances G d)
    (p : Walk G u v k) : d u v ≤ k := by
  obtain ⟨x, hx, hy, he⟩ := p
  have bound (i : Fin (k+1)) : d u (x i) ≤ i.val := by
    induction i using Fin.induction with
    | zero => simp [hx, h.self]
    | succ i ih => exact (h.step u _ _ (he i)).trans (Nat.succ_le_succ ih)
  simpa [hy] using bound (Fin.last k)

private lemma Distances.criterion {d : V → V → ℕ} (h : Distances G d) (S : Finset V) :
    GP G S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      d a c < d a b + d b c := by
  constructor
  · intro gp a ha b hb c hc hab hac hbc
    by_contra! hle
    exact gp a ha b hb c hc hab hac hbc
      ⟨_, _, h.attained a b, h.attained b c, fun _ p => hle.trans (h.lower p)⟩
  · rintro hlt a ha b hb c hc hab hac hbc ⟨i, j, pi, pj, hmin⟩
    exact (hlt a ha b hb c hc hab hac hbc).not_ge
      ((Nat.add_le_add (h.lower pi) (h.lower pj)).trans (hmin _ (h.attained a c)))

-- The six core vertices form three pairs. The remaining labels record an owner and a copy index.
private abbrev Core := Fin 3 × Bool
private abbrev Label (M : ℕ) := Core ⊕ (Core × Fin M)

private def near : Label M → Label M → Prop
  | .inl p, .inl q => p.1 = q.1 ∨ p.1 = 1 ∨ q.1 = 1
  | .inl p, .inr x => p = x.1
  | .inr x, .inl p => p = x.1
  | .inr _, .inr _ => True

private instance (x y : Label M) : Decidable (near x y) := by
  cases x <;> cases y <;> unfold near <;> infer_instance

private lemma nearRefl (x : Label M) : near x x := by cases x <;> simp [near]

private lemma nearSym {x y : Label M} (h : near x y) : near y x := by
  cases x <;> cases y <;> simp only [near] at * <;> grind

private lemma twoSteps (i : Fin M) (x y : Label M) : ∃ z, near x z ∧ near z y := by
  rcases x with p | x <;> rcases y with q | y
  · exact ⟨.inl (1, false), Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  · exact ⟨.inr (p, i), rfl, trivial⟩
  · exact ⟨.inr (q, i), trivial, rfl⟩
  · exact ⟨.inr x, trivial, trivial⟩

variable (e : Label M ≃ V)

private def graph : SimpleGraph V where
  Adj a b := a ≠ b ∧ near (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, nearSym h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma edge {x y : Label M} (h : x ≠ y) (hn : near x y) :
    (graph e).Adj (e x) (e y) := by
  refine ⟨e.injective.ne h, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hn

private lemma connected (i : Fin M) : (graph e).Connected := by
  have reach (x y : Label M) (h : near x y) : (graph e).Reachable (e x) (e y) := by
    rcases eq_or_ne x y with rfl | hne
    · exact .rfl
    · exact (edge e hne h).reachable
  have : Nonempty V := ⟨e (.inl (0, false))⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  obtain ⟨z, hx, hy⟩ := twoSteps i x y
  exact (reach x z hx).trans (reach z y hy)

private def gap (x y : Label M) : ℕ := if x = y then 0 else if near x y then 1 else 2
private def dist (u v : V) : ℕ := gap (e.symm u) (e.symm v)

private lemma distances (i : Fin M) : Distances (graph e) (dist e) := by
  constructor
  · intro u; simp [dist, gap]
  · intro a b c h
    have hbc : near (e.symm b) (e.symm c) := h.2
    unfold dist gap
    by_cases hab : e.symm a = e.symm b
    · rw [hab, if_pos rfl, if_pos hbc]
      split <;> omega
    · rw [if_neg hab]
      split_ifs <;> omega
  · intro a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    simp only [dist, Equiv.symm_apply_apply, gap]
    split_ifs with h hn
    · subst y; exact stationary _ _
    · exact oneStep (edge e h hn)
    · obtain ⟨z, hx, hy⟩ := twoSteps i x y
      have hxz : x ≠ z := by rintro rfl; exact hn hy
      have hzy : z ≠ y := by rintro rfl; exact hn hx
      exact prepend (edge e hxz hx) (oneStep (edge e hzy hy))

-- In a graph of diameter at most two, GP means closed adjacency is transitive on the set.
private lemma transitiveOn (i : Fin M) (S : Finset V) :
    GP (graph e) S ↔ ∀ x y z, e x ∈ S → e y ∈ S → e z ∈ S →
      near x y → near y z → near x z := by
  rw [(distances e i).criterion]
  constructor
  · intro h x y z hx hy hz hxy hyz
    rcases eq_or_ne x y with rfl | nxy
    · exact hyz
    rcases eq_or_ne y z with rfl | nyz
    · exact hxy
    rcases eq_or_ne x z with rfl | nxz
    · exact nearRefl _
    have ht := h _ hx _ hy _ hz (e.injective.ne nxy) (e.injective.ne nxz) (e.injective.ne nyz)
    by_contra hn
    simp [dist, gap, nxy, nxz, nyz, hn, hxy, hyz] at ht
  · intro h a ha b hb c hc hab hac hbc
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨z, rfl⟩ := e.surjective c
    have ht := h x y z ha hb hc
    simp only [dist, Equiv.symm_apply_apply, gap, if_neg (mt (congrArg e) hab),
      if_neg (mt (congrArg e) hac), if_neg (mt (congrArg e) hbc)]
    split_ifs <;> first | omega | tauto

private lemma forced (i : Fin M) {S : Finset V} (hs : MaximalGP (graph e) S) (x : Label M)
    (hx : ∀ a b, e a ∈ S → e b ∈ S → near x a → (near x b ↔ near a b)) : e x ∈ S := by
  classical
  have hin : GP (graph e) (insert (e x) S) := by
    apply (transitiveOn e i _).mpr
    intro a b c ha hb hc hab hbc
    simp only [Finset.mem_insert, Equiv.apply_eq_iff_eq] at ha hb hc
    rcases ha with rfl | ha
    · rcases hc with rfl | hc
      · exact nearRefl _
      rcases hb with rfl | hb
      · exact hbc
      exact (hx _ _ hb hc hab).mpr hbc
    rcases hc with rfl | hc
    · rcases hb with rfl | hb
      · exact hab
      exact nearSym ((hx _ _ hb ha (nearSym hbc)).mpr (nearSym hab))
    rcases hb with rfl | hb
    · exact (hx _ _ ha hc (nearSym hab)).mp hbc
    exact (transitiveOn e i S).mp hs.1 _ _ _ ha hb hc hab hbc
  have hmem := Finset.mem_insert_self (e x) S
  rwa [hs.2 _ (Finset.subset_insert _ _) hin] at hmem

private lemma factorSize (i : Fin M) (S : Finset V) (hs : MaximalGP (graph e) S) : M ≤ S.card := by
  have ht := (transitiveOn e i S).mp hs.1
  by_cases h : ∃ p j, e (.inr (p, j)) ∈ S
  · obtain ⟨p, j, hj⟩ := h
    have allCopies (k : Fin M) : e (.inr (p, k)) ∈ S := by
      apply forced e i hs
      intro a b ha hb hka
      have twin (z : Label M) : near (.inr (p, k)) z ↔ near (.inr (p, j)) z := by
        cases z <;> rfl
      rw [twin] at hka ⊢
      exact ⟨ht _ _ _ ha hj hb (nearSym hka), ht _ _ _ hj ha hb hka⟩
    rw [← Finset.card_fin M]
    refine Finset.card_le_card_of_injOn (fun k => e (.inr (p, k))) (fun k _ => allCopies k) ?_
    intro k _ l _ hkl
    exact congrArg Prod.snd (Sum.inr.inj (e.injective hkl))
  · have missing : ∃ p, e (.inl p) ∉ S := by
      by_contra! full
      have bad := ht _ _ _ (full (0, false)) (full (1, false)) (full (2, false))
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      simp [near] at bad
    obtain ⟨p, hp⟩ := missing
    exfalso
    apply h
    refine ⟨p, i, forced e i hs _ ?_⟩
    rintro (q | ⟨q, j⟩) b ha _ hnear
    · change q = p at hnear
      exact (hp (hnear ▸ ha)).elim
    · exact (h ⟨q, j, ha⟩).elim

private def productDist (a b : Fin M × V) : ℕ :=
  (if a.1 = b.1 then 0 else 1) + dist e a.2 b.2

private lemma productDistances (i : Fin M) :
    Distances (Cart ⊤ (graph e)) (productDist e) := by
  have hd := distances e i
  constructor
  · intro a; simp [productDist, hd.self]
  · intro a b c h
    unfold productDist
    rcases h.2 with ⟨he, hadj⟩ | ⟨_, he⟩
    · rw [he, Nat.add_assoc]
      exact Nat.add_le_add_left (hd.step a.2 _ _ hadj) _
    · rw [he]
      split_ifs <;> omega
  · rintro ⟨g, u⟩ ⟨j, v⟩
    have lift : Walk (Cart (⊤ : SimpleGraph (Fin M)) (graph e)) (j, u) (j, v) (dist e u v) := by
      obtain ⟨x, hx, hy, he⟩ := hd.attained u v
      refine ⟨fun l => (j, x l), by simp [hx], by simp [hy], ?_⟩
      intro l
      exact ⟨fun h => (he l).ne (congrArg Prod.snd h), Or.inl ⟨rfl, he l⟩⟩
    by_cases h : g = j
    · subst g; simpa [productDist] using lift
    · have first : (Cart ⊤ (graph e)).Adj (g, u) (j, u) :=
        ⟨fun h' => h (congrArg Prod.fst h'), Or.inr ⟨(SimpleGraph.top_adj _ _).mpr h, rfl⟩⟩
      simpa [productDist, h, Nat.add_comm] using prepend first lift

private def row (hM : 7 ≤ M) (t : Fin 3) : Fin M := ⟨t.val, by omega⟩

private def selected (hM : 7 ≤ M) (p : Core) : Fin M × V := (row hM p.1, e (.inl p))

private lemma selectedInj (hM : 7 ≤ M) : Function.Injective (selected e hM) := by
  intro p q hpq
  exact Sum.inl.inj (e.injective (congrArg Prod.snd hpq))

-- Between distinct selected points, the cost depends only on their two rows.
private def cost (a b : Fin 3) : ℕ :=
  (if a = b then 0 else 1) + if a = b ∨ a = 1 ∨ b = 1 then 1 else 2

private lemma strictCost : ∀ a b c : Fin 3, cost a c < cost a b + cost b c := by decide

private lemma selectedDist (hM : 7 ≤ M) {p q : Core} (h : p ≠ q) :
    productDist e (selected e hM p) (selected e hM q) = cost p.1 q.1 := by
  have rowEq : row hM p.1 = row hM q.1 ↔ p.1 = q.1 := by simp [row, Fin.ext_iff]
  simp [productDist, selected, dist, gap, h, near, cost, rowEq]

private lemma blocker (y : Label M) : ∃ p q : Core, p ≠ q ∧ p.1 = q.1 ∧
    gap y (.inl q) = gap y (.inl p) + 1 := by
  let flip (p : Core) : Core := (p.1, !p.2)
  have ne (p : Core) : p ≠ flip p := by rcases p with ⟨a, _ | _⟩ <;> simp [flip]
  rcases y with p | ⟨p, j⟩
  · refine ⟨p, flip p, ne p, rfl, ?_⟩
    simp [gap, ne p, near, show p.1 = (flip p).1 from rfl]
  · refine ⟨p, flip p, ne p, rfl, ?_⟩
    simp [gap, near, (ne p).symm]

private lemma productSet (i : Fin M) (hM : 7 ≤ M) :
    ∃ S : Finset (Fin M × V), MaximalGP (Cart ⊤ (graph e)) S ∧ S.card = 6 := by
  classical
  let S := Finset.univ.image (selected e hM)
  have hs (p : Core) : selected e hM p ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have crit := (productDistances e i).criterion
  refine ⟨S, ⟨(crit S).mpr ?_, ?_⟩, ?_⟩
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
    rw [selectedDist e hM (mt (congrArg (selected e hM)) hac),
      selectedDist e hM (mt (congrArg (selected e hM)) hab),
      selectedDist e hM (mt (congrArg (selected e hM)) hbc)]
    exact strictCost _ _ _
  · intro T hST hT
    apply Finset.Subset.antisymm _ hST
    rintro ⟨g, v⟩ hv
    obtain ⟨y, rfl⟩ := e.surjective v
    by_contra hn
    obtain ⟨p, q, hpq, hrow, hgap⟩ := blocker y
    have diff (r : Core) : (g, e y) ≠ selected e hM r := fun h => hn (h.symm ▸ hs r)
    have ht := (crit T).mp hT _ hv _ (hST (hs p)) _ (hST (hs q))
      (diff p) (diff q) ((selectedInj e hM).ne hpq)
    rw [selectedDist e hM hpq, hrow, show cost q.1 q.1 = 1 by simp [cost]] at ht
    simp only [productDist, selected, dist, Equiv.symm_apply_apply, hrow, hgap, Nat.add_assoc] at ht
    exact (lt_irrefl _) ht
  · rw [Finset.card_image_of_injective _ (selectedInj e hM)]
    simp [Core]

end CompleteFactorConstruction

open CompleteFactorConstruction

theorem solution (M : ℕ) (hM : 7 ≤ M) :
    ∃ H : SimpleGraph (Fin (6+6*M)), H.Connected ∧
      (∀ S : Finset (Fin M), MaximalGP (⊤ : SimpleGraph (Fin M)) S → S.card=M) ∧
      (∀ S : Finset (Fin (6+6*M)), MaximalGP H S → M ≤ S.card) ∧
      ∃ S : Finset (Fin M × Fin (6+6*M)), MaximalGP (Cart ⊤ H) S ∧ S.card=6 := by
  let e : Label M ≃ Fin (6+6*M) := Fintype.equivFinOfCardEq (by simp [Label, Core])
  let i : Fin M := ⟨0, by omega⟩
  exact ⟨graph e, connected e i, completeSize, factorSize e i, productSet e i hM⟩
