-- Prove2me | solution 1 for MixedEFM.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:39.577643+00:00
-- url     : https://prove2.me/submissions/954133bf-ae89-45a1-bae7-8a88691b56fe

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

open MixedEFM
noncomputable section

variable {Agent : Type} [Fintype Agent] {k : ℕ}

private theorem vle (w : Agent → Fin k → ℝ) (v : Agent → ℝ) (F : CoverMatching k Agent)
    (p : Fin k) : matchingValue w F + v (F.recipient p) ≤ V w v := by
  have hf : Finite (CoverMatching k Agent) := Finite.of_injective CoverMatching.recipient
    (by rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
  unfold V
  refine le_csSup ?_ ⟨F,p,rfl⟩
  apply Set.Finite.bddAbove
  refine (Set.finite_range (fun z : CoverMatching k Agent × Fin k =>
    matchingValue w z.1 + v (z.1.recipient z.2))).subset ?_
  rintro x ⟨G,q,rfl⟩
  exact ⟨(G,q),rfl⟩

private theorem switchPath (w w' : Agent → Fin k → ℝ) (q₀ : Fin k) (v : Agent → ℝ)
    (hw : ∀ a q, q ≠ q₀ → w' a q = w a q) (F G : CoverMatching k Agent)
    (p r : Fin k) (P : Fin k → Prop) (h₀ : ¬ P q₀) (hp : P p) (hr : ¬ P r)
    (h : ∀ x y, G.recipient x = F.recipient y → (P x ↔ P y)) :
    matchingValue w' F + matchingValue w G + v (F.recipient p) + v (F.recipient r) ≤
      V w' v + V w v := by
  classical
  let H : CoverMatching k Agent :=
    ⟨fun x => if P x then G.recipient x else F.recipient x, by
      intro x y e
      dsimp at e
      split_ifs at e with hx hy hy
      · exact G.injective_recipient e
      · exact (hy ((h x y e).mp hx)).elim
      · exact (hx ((h y x e.symm).mp hy)).elim
      · exact F.injective_recipient e⟩
  let K : CoverMatching k Agent :=
    ⟨fun x => if P x then F.recipient x else G.recipient x, by
      intro x y e
      dsimp at e
      split_ifs at e with hx hy hy
      · exact F.injective_recipient e
      · exact (hy ((h y x e.symm).mpr hx)).elim
      · exact (hx ((h x y e).mpr hy)).elim
      · exact G.injective_recipient e⟩
  have heq : matchingValue w' H + matchingValue w K = matchingValue w' F + matchingValue w G := by
    unfold matchingValue
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x
    · have hne : x ≠ q₀ := fun e => h₀ (e ▸ hx)
      simp [H,K,hx,hw _ _ hne,add_comm]
    · simp [H,K,hx]
  have h1 := vle w' v H r
  have h2 := vle w v K p
  rw [show H.recipient r = F.recipient r by simp [H,hr]] at h1
  rw [show K.recipient p = F.recipient p by simp [K,hp]] at h2
  linarith

private theorem separate (F G : CoverMatching k Agent) (p r q₀ : Fin k) (hne : p ≠ r)
    (hp : ∀ x, G.recipient x ≠ F.recipient p) (hr : ∀ x, G.recipient x ≠ F.recipient r) :
    ∃ P : Fin k → Prop, ¬ P q₀ ∧ (P p ∧ ¬ P r ∨ P r ∧ ¬ P p) ∧
      ∀ x y, G.recipient x = F.recipient y → (P x ↔ P y) := by
  let R := fun x y => G.recipient x = F.recipient y
  have stable (a : Fin k) (ha : ∀ x, ¬ R x a) (x y : Fin k) (e : R x y) :
      Relation.ReflTransGen R a x ↔ Relation.ReflTransGen R a y := by
    refine ⟨fun z => z.tail e, fun z => ?_⟩
    rcases z.cases_tail with hy | ⟨b,hb,eb⟩
    · subst y; exact (ha x e).elim
    · have : x = b := G.injective_recipient (Eq.trans e (Eq.symm eb))
      exact this.symm ▸ hb
  have hpr : ¬ Relation.ReflTransGen R p r := by
    intro z
    rcases z.cases_tail with h | ⟨b,_,e⟩
    · exact hne h.symm
    · exact hr b e
  have hrp : ¬ Relation.ReflTransGen R r p := by
    intro z
    rcases z.cases_tail with h | ⟨b,_,e⟩
    · exact hne h
    · exact hp b e
  by_cases hq : Relation.ReflTransGen R p q₀
  · refine ⟨Relation.ReflTransGen R r, ?_, Or.inr ⟨.refl,hrp⟩,stable r hr⟩
    clear hpr
    induction hq with
    | refl => exact hrp
    | tail _ e ih => exact fun z => ih ((stable r hr _ _ e).mpr z)
  · exact ⟨Relation.ReflTransGen R p, hq, Or.inl ⟨.refl,hpr⟩,stable p hp⟩

theorem solution {Agent : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
    {k : ℕ} (w what : Agent → Fin k → ℝ) (q0 : Fin k) (v : Agent → ℝ)
    (F : CoverMatching k Agent) (i j : Agent)
    (hk : 1 ≤ k) (hkn : k < Fintype.card Agent)
    (hweights : ∀ a q, q ≠ q0 → what a q = w a q)
    (hv : ∀ a, 0 ≤ v a) (hij : i ≠ j)
    (hi : ∃ q, F.recipient q = i) (hj : ∃ q, F.recipient q = j) :
    matchingValue what F + v i + v j ≤ V what v + V w v - OPT w := by
  obtain ⟨p,rfl⟩ := hi
  obtain ⟨r,rfl⟩ := hj
  rw [le_sub_iff_add_le, add_comm _ (OPT w), ← le_sub_iff_add_le]
  apply csSup_le
  · exact ⟨_, F, rfl⟩
  rintro _ ⟨G,rfl⟩
  by_cases hp : ∃ x, G.recipient x = F.recipient p
  · obtain ⟨x,hx⟩ := hp
    have hw := vle w v G x
    rw [hx] at hw
    linarith [vle what v F r]
  by_cases hr : ∃ x, G.recipient x = F.recipient r
  · obtain ⟨x,hx⟩ := hr
    have hw := vle w v G x
    rw [hx] at hw
    linarith [vle what v F p]
  obtain ⟨P,h0,hpr,hs⟩ := separate F G p r q0 (fun e => hij (congrArg F.recipient e))
    (not_exists.mp hp) (not_exists.mp hr)
  rcases hpr with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · linarith [switchPath w what q0 v hweights F G p r P h0 h1 h2 hs]
  · linarith [switchPath w what q0 v hweights F G r p P h0 h1 h2 hs]
