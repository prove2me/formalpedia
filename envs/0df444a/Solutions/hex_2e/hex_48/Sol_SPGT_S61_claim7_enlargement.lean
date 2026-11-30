-- Prove2me | solution 1 for SPGT.S61.claim7_enlargement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.200513+00:00
-- url     : https://prove2.me/submissions/61444e6b-899d-4513-8244-2d97c0bc1496

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Theorems.hex_36.hex_05.Thm_SPGT_Tools_isInducedPath_reverse
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace S61h
def oi (s t : Fin 3) : Fin 3 := 2 * (s + t)
def oj (s t : Fin 3) : Fin 3 := 2 * (s - t)
theorem oinj : ∀ s t s' t' : Fin 3, oi s t = oi s' t' → oj s t = oj s' t' → s = s' ∧ t = t' := by
  unfold oi oj; decide
theorem oadj : ∀ s t s' t' : Fin 3, ¬(s = s' ∧ t = t') →
    ((oi s t = oi s' t' ∨ oj s t = oj s' t') ↔ ¬(s = s' ∨ t = t')) := by
  unfold oi oj; decide
theorem o0 : ∀ s : Fin 3, oj s 0 = oi s 0 := by unfold oi oj; decide
theorem o2 : ∀ s : Fin 3, oj s 2 = oi s 2 + 1 := by unfold oi oj; decide
theorem o1 : ∀ s : Fin 3, oj s 1 = oi s 1 + 2 := by unfold oi oj; decide
def Kp : SimpleGraph (Fin 3 ⊕ Fin 3) := K33 ⊔ SimpleGraph.edge (.inr 1) (.inr 2)
theorem Kp_ll (s s' : Fin 3) : ¬ Kp.Adj (.inl s) (.inl s') := by
  simp [Kp, SimpleGraph.edge_adj]
theorem Kp_lr (s t : Fin 3) : Kp.Adj (.inl s) (.inr t) := by
  simp [Kp]
theorem Kp_rl (s t : Fin 3) : Kp.Adj (.inr t) (.inl s) := by
  simp [Kp]
theorem Kp_rr (t t' : Fin 3) : Kp.Adj (.inr t) (.inr t') ↔ (t = 1 ∧ t' = 2 ∨ t = 2 ∧ t' = 1) := by
  simp only [Kp, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · simp at h
    · simpa using h
  · rintro h; right
    refine ⟨by simpa using h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
def R2 {V : Type*} (ν : Fin 3 → Fin 3 → V) (Q : List V) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V
  | .inl s, .inr t => [ν s t]
  | .inr t, .inl s => [ν s t]
  | .inr t, .inr t' => if t = 2 ∧ t' = 1 then Q else if t = 1 ∧ t' = 2 then Q.reverse else []
  | .inl _, .inl _ => []
theorem R2_21 {V : Type*} (ν : Fin 3 → Fin 3 → V) (Q : List V) : R2 ν Q (.inr 2) (.inr 1) = Q := by
  simp [R2]
theorem R2_12 {V : Type*} (ν : Fin 3 → Fin 3 → V) (Q : List V) :
    R2 ν Q (.inr 1) (.inr 2) = Q.reverse := by
  simp [R2]
theorem singleton_ip {V : Type*} (H : SimpleGraph V) (x : V) : IsInducedPath H [x] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  have hi : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
  have hj : j.val = 0 := by have := j.isLt; simp only [List.length_singleton] at this; omega
  have : i = j := Fin.ext (by omega)
  subst this
  simp
theorem fin3_zero : ∀ t : Fin 3, t ≠ 1 → t ≠ 2 → t = 0 := by decide
theorem cls {V : Type*} (ν : Fin 3 → Fin 3 → V) (Q : List V) {u v : Fin 3 ⊕ Fin 3}
    (hadj : Kp.Adj u v) :
    (∃ s t, (u = .inl s ∧ v = .inr t ∨ u = .inr t ∧ v = .inl s) ∧ R2 ν Q u v = [ν s t]) ∨
    (u = .inr 2 ∧ v = .inr 1 ∧ R2 ν Q u v = Q) ∨
    (u = .inr 1 ∧ v = .inr 2 ∧ R2 ν Q u v = Q.reverse) := by
  rcases u with s | t <;> rcases v with s' | t'
  · exact absurd hadj (Kp_ll _ _)
  · exact Or.inl ⟨s, t', Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨s', t, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rw [Kp_rr] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, R2_12 ν Q⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, R2_21 ν Q⟩)
section
variable {V : Type*} (G : SimpleGraph V) (ν : Fin 3 → Fin 3 → V) (Q : List V)
theorem f1 (hQ : IsInducedPath Gᶜ Q) (hQr : IsInducedPath Gᶜ Q.reverse) :
    ∀ u v, Kp.Adj u v → IsInducedPath Gᶜ (R2 ν Q u v) ∧ R2 ν Q v u = (R2 ν Q u v).reverse := by
  rintro (s | t) (s' | t') h
  · exact absurd h (Kp_ll _ _)
  · exact ⟨singleton_ip _ _, by simp [R2]⟩
  · exact ⟨singleton_ip _ _, by simp [R2]⟩
  · rw [Kp_rr] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [R2_12, R2_21]; exact ⟨hQr, by simp⟩
    · rw [R2_12, R2_21]; exact ⟨hQ, rfl⟩
theorem f2 (hνinj : ∀ s t s' t', ν s t = ν s' t' → s = s' ∧ t = t') (hQν : ∀ s t, ν s t ∉ Q) :
    ∀ u v w x, Kp.Adj u v → Kp.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R2 ν Q u v, y ∉ R2 ν Q w x := by
  intro u v w x h1 h2 hne y hy hy'
  rcases cls ν Q h1 with ⟨s, t, huv, hR⟩ | ⟨rfl, rfl, hR⟩ | ⟨rfl, rfl, hR⟩ <;>
  rcases cls ν Q h2 with ⟨s', t', hwx, hR'⟩ | ⟨rfl, rfl, hR'⟩ | ⟨rfl, rfl, hR'⟩ <;>
  rw [hR] at hy <;> rw [hR'] at hy' <;>
  (try simp only [List.mem_singleton, List.mem_reverse] at hy hy')
  · subst hy; obtain ⟨rfl, rfl⟩ := hνinj _ _ _ _ hy'
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hwx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hne rfl | exact hne Sym2.eq_swap
  all_goals first
    | exact hne rfl
    | exact hne Sym2.eq_swap
    | (subst hy; exact hQν _ _ hy')
    | (subst hy'; exact hQν _ _ hy)
theorem f3 (hGC : ∀ s t s' t', ¬(s = s' ∧ t = t') → (Gᶜ.Adj (ν s t) (ν s' t') ↔ (s = s' ∨ t = t')))
    (hX : ∀ s, ∀ z ∈ Q, ¬ Gᶜ.Adj (ν s 0) z) :
    ∀ u v w x, Kp.Adj u v → Kp.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
      ∀ y ∈ R2 ν Q u v, ∀ z ∈ R2 ν Q w x, ¬ Gᶜ.Adj y z := by
  intro u v w x h1 h2 a b c d y hy z hz
  rcases cls ν Q h1 with ⟨s, t, huv, hR⟩ | ⟨rfl, rfl, hR⟩ | ⟨rfl, rfl, hR⟩ <;>
  rcases cls ν Q h2 with ⟨s', t', hwx, hR'⟩ | ⟨rfl, rfl, hR'⟩ | ⟨rfl, rfl, hR'⟩ <;>
  rw [hR] at hy <;> rw [hR'] at hz <;>
  (try simp only [List.mem_singleton, List.mem_reverse] at hy hz)
  · subst hy; subst hz
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hwx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at a b c d <;>
      rw [hGC _ _ _ _ (by tauto)] <;> tauto
  · subst hy
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain rfl := fin3_zero t (fun h => by subst h; simp at a b c d)
        (fun h => by subst h; simp at a b c d) <;> exact hX _ _ hz
  · subst hy
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain rfl := fin3_zero t (fun h => by subst h; simp at a b c d)
        (fun h => by subst h; simp at a b c d) <;> exact hX _ _ hz
  · subst hz
    rcases hwx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain rfl := fin3_zero t' (fun h => by subst h; simp at a b c d)
        (fun h => by subst h; simp at a b c d) <;> exact fun hh => hX _ _ hy hh.symm
  all_goals first
    | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c | exact absurd rfl d
    | (subst hz
       rcases hwx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         obtain rfl := fin3_zero t' (fun h => by subst h; simp at a b c d)
           (fun h => by subst h; simp at a b c d) <;> exact fun hh => hX _ _ hy hh.symm)
theorem f4 (hGC : ∀ s t s' t', ¬(s = s' ∧ t = t') → (Gᶜ.Adj (ν s t) (ν s' t') ↔ (s = s' ∨ t = t')))
    (hX1 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 2) z ↔ Q.head? = some z))
    (hX2 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 1) z ↔ Q.reverse.head? = some z)) :
    ∀ u v w, Kp.Adj u v → Kp.Adj u w → v ≠ w → ∀ y ∈ R2 ν Q u v, ∀ z ∈ R2 ν Q u w,
      (Gᶜ.Adj y z ↔ (R2 ν Q u v).head? = some y ∧ (R2 ν Q u w).head? = some z) := by
  intro u v w h1 h2 hvw y hy z hz
  rcases cls ν Q h1 with ⟨s, t, huv, hR⟩ | ⟨rfl, rfl, hR⟩ | ⟨rfl, rfl, hR⟩ <;>
  rcases cls ν Q h2 with ⟨s', t', huw, hR'⟩ | ⟨hu', rfl, hR'⟩ | ⟨hu', rfl, hR'⟩ <;>
  (try simp only [hR, hR', List.mem_singleton, List.mem_reverse] at hy hz ⊢)
  · subst hy; subst hz
    simp only [List.head?_cons, Option.some.injEq, eq_self_iff_true, and_self, iff_true]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huw with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> cases h <;>
      simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hvw <;>
      rw [hGC _ _ _ _ (by tauto)] <;> tauto
  · subst hu'; subst hy
    rcases huv with ⟨h, -⟩ | ⟨h, rfl⟩ <;> cases h
    simp only [List.head?_cons, Option.some.injEq, eq_self_iff_true, true_and]
    exact hX1 s z hz
  · subst hu'; subst hy
    rcases huv with ⟨h, -⟩ | ⟨h, rfl⟩ <;> cases h
    simp only [List.head?_cons, Option.some.injEq, eq_self_iff_true, true_and]
    exact hX2 s z hz
  · subst hz
    rcases huw with ⟨h, -⟩ | ⟨h, rfl⟩ <;> cases h
    simp only [List.head?_cons, Option.some.injEq, eq_self_iff_true, and_true]
    rw [SimpleGraph.adj_comm]; exact hX1 s' y hy
  · exact absurd rfl hvw
  · exact absurd hu' (by decide)
  · subst hz
    rcases huw with ⟨h, -⟩ | ⟨h, rfl⟩ <;> cases h
    simp only [List.head?_cons, Option.some.injEq, eq_self_iff_true, and_true]
    rw [SimpleGraph.adj_comm]; exact hX2 s' y hy
  · exact absurd hu' (by decide)
  · exact absurd rfl hvw
theorem f5 (hev : Even Q.length) :
    ∃ col : Fin 3 ⊕ Fin 3 → ZMod 2, ∀ u v, Kp.Adj u v → col u + col v = ((R2 ν Q u v).length : ZMod 2) := by
  refine ⟨fun u => Sum.elim (fun _ => 0) (fun _ => 1) u, ?_⟩
  obtain ⟨k, hk⟩ := hev
  have h11 : (1 : ZMod 2) + 1 = ((k + k : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  rintro (s | t) (s' | t') h
  · exact absurd h (Kp_ll _ _)
  · show (0 : ZMod 2) + 1 = (([ν s t'].length : ℕ) : ZMod 2); simp
  · show (1 : ZMod 2) + 0 = (([ν s' t].length : ℕ) : ZMod 2); simp
  · rw [Kp_rr] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [R2_12, List.length_reverse, hk]; exact h11
    · rw [R2_21, hk]; exact h11
theorem app (hQ : IsInducedPath Gᶜ Q) (hQr : IsInducedPath Gᶜ Q.reverse) (hev : Even Q.length)
    (hνinj : ∀ s t s' t', ν s t = ν s' t' → s = s' ∧ t = t')
    (hGC : ∀ s t s' t', ¬(s = s' ∧ t = t') → (Gᶜ.Adj (ν s t) (ν s' t') ↔ (s = s' ∨ t = t')))
    (hQν : ∀ s t, ν s t ∉ Q)
    (hX : ∀ s, ∀ z ∈ Q, ¬ Gᶜ.Adj (ν s 0) z)
    (hX1 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 2) z ↔ Q.head? = some z))
    (hX2 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 1) z ↔ Q.reverse.head? = some z)) :
    IsAppearance Kp Gᶜ (R2 ν Q) :=
  ⟨f1 G ν Q hQ hQr, f2 ν Q hνinj hQν, f3 G ν Q hGC hX, f4 G ν Q hGC hX1 hX2, f5 ν Q hev⟩
end
end S61h
namespace S61h
theorem app_comap {α β V : Type*} (K : SimpleGraph α) (G : SimpleGraph V) (R : α → α → List V)
    (e : β ≃ α) (h : IsAppearance K G R) :
    IsAppearance (K.comap e) G (fun a b => R (e a) (e b)) := by
  obtain ⟨h1, h2, h3, h4, ⟨col, h5⟩⟩ := h
  refine ⟨fun u v huv => h1 _ _ huv, ?_, ?_, ?_, ⟨fun u => col (e u), fun u v huv => h5 _ _ huv⟩⟩
  · intro u v w x huv hwx hne
    refine h2 _ _ _ _ huv hwx ?_
    intro heq
    apply hne
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [e.injective ha, e.injective hb]
    · rw [e.injective ha, e.injective hb]; exact Sym2.eq_swap
  · intro u v w x huv hwx a b c d
    exact h3 _ _ _ _ huv hwx (fun h => a (e.injective h)) (fun h => b (e.injective h))
      (fun h => c (e.injective h)) (fun h => d (e.injective h))
  · intro u v w huv huw hvw
    exact h4 _ _ _ huv huw (fun h => hvw (e.injective h))
abbrev eF : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (finSumFinEquiv (m := 3) (n := 3)).symm
abbrev Jp : SimpleGraph (Fin 6) := Kp.comap eF
theorem K33_le_Kp {a b : Fin 3 ⊕ Fin 3} (h : K33.Adj a b) : Kp.Adj a b := by
  simp only [Kp, SimpleGraph.sup_adj]; exact Or.inl h
theorem Jp_three : IsThreeConn Jp := by
  refine ⟨by simp, ?_⟩
  intro S hS
  have hl : ∃ i : Fin 3, eF.symm (Sum.inl i) ∉ S := by
    by_contra h; push Not at h
    have : (Finset.univ.map ⟨fun i => eF.symm (Sum.inl i),
        fun a b hab => Sum.inl_injective (eF.symm.injective hab)⟩) ⊆ S := by
      intro z hz; simp only [Finset.mem_map] at hz; obtain ⟨i, -, rfl⟩ := hz; exact h i
    have := Finset.card_le_card this; simp at this; omega
  have hr : ∃ i : Fin 3, eF.symm (Sum.inr i) ∉ S := by
    by_contra h; push Not at h
    have : (Finset.univ.map ⟨fun i => eF.symm (Sum.inr i),
        fun a b hab => Sum.inr_injective (eF.symm.injective hab)⟩) ⊆ S := by
      intro z hz; simp only [Finset.mem_map] at hz; obtain ⟨i, -, rfl⟩ := hz; exact h i
    have := Finset.card_le_card this; simp at this; omega
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  let a0 : ↥((↑S : Set (Fin 6))ᶜ) := ⟨eF.symm (Sum.inl i), by simpa using hi⟩
  let b0 : ↥((↑S : Set (Fin 6))ᶜ) := ⟨eF.symm (Sum.inr j), by simpa using hj⟩
  haveI : Nonempty (↥((↑S : Set (Fin 6))ᶜ)) := ⟨a0⟩
  have adjc : ∀ p q : ↥((↑S : Set (Fin 6))ᶜ), K33.Adj (eF p.1) (eF q.1) →
      (Jp.induce ((↑S : Set (Fin 6))ᶜ)).Adj p q := by
    intro p q h
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    exact K33_le_Kp h
  have hab : (Jp.induce ((↑S : Set (Fin 6))ᶜ)).Adj a0 b0 := adjc _ _ (by simp [a0, b0])
  have key : ∀ z, (Jp.induce ((↑S : Set (Fin 6))ᶜ)).Reachable z a0 := by
    rintro ⟨z, hz⟩
    rcases hzz : eF z with k | k
    · have h1 : (Jp.induce ((↑S : Set (Fin 6))ᶜ)).Adj ⟨z, hz⟩ b0 :=
        adjc _ _ (by rw [hzz]; simp [b0])
      exact h1.reachable.trans hab.symm.reachable
    · have h1 : (Jp.induce ((↑S : Set (Fin 6))ᶜ)).Adj ⟨z, hz⟩ a0 :=
        adjc _ _ (by rw [hzz]; simp [a0])
      exact h1.reachable
  exact ⟨fun a b => (key a).trans (key b).symm⟩
theorem enl {W : Type*} (J : SimpleGraph W) (φ : Fin 3 ⊕ Fin 3 → W) (hφ : Function.Bijective φ)
    (hadj : ∀ i j, J.Adj (φ i) (φ j) ↔ K33.Adj i j) : IsEnlargement J Jp := by
  let pinv := (Equiv.ofBijective φ hφ).symm
  have hp : ∀ w, φ (pinv w) = w := fun w => (Equiv.ofBijective φ hφ).apply_symm_apply w
  have hJ : ∀ u v, J.Adj u v ↔ K33.Adj (pinv u) (pinv v) := by
    intro u v; rw [← hadj, hp, hp]
  let ψ : W → Fin 6 := fun w => eF.symm (pinv w)
  have hψ : Function.Injective ψ := fun a b h => pinv.injective (eF.symm.injective h)
  refine ⟨Jp_three, ψ, fun u v => [ψ u, ψ v], hψ, ?_, ?_, ?_⟩
  · intro u v huv
    have hne : ψ u ≠ ψ v := fun h => J.ne_of_adj huv (hψ h)
    refine ⟨⟨by simp, by simp [hne], ?_⟩, by simp, by simp, by simp, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    show Kp.Adj (eF (eF.symm (pinv u))) (eF (eF.symm (pinv v)))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact K33_le_Kp ((hJ u v).mp huv)
  · intro u v w x _ _ _ z hz; simp at hz
  · refine ⟨eF.symm (Sum.inr 1), eF.symm (Sum.inr 2), ?_, ?_⟩
    · show Kp.Adj (eF (eF.symm _)) (eF (eF.symm _))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Kp_rr]; simp
    · intro u v huv t ht
      have hK := (hJ u v).mp huv
      simp only [List.length_cons, List.length_nil] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.some.injEq, zero_add]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have e1 := eF.symm.injective h1; have e2 := eF.symm.injective h2
        rw [e1, e2] at hK; simp at hK
      · have e1 := eF.symm.injective h1; have e2 := eF.symm.injective h2
        rw [e1, e2] at hK; simp at hK
end S61h
namespace S61h
theorem head_only {V : Type*} (G : SimpleGraph V) (L : List V) (x : V)
    (htail : ∀ z ∈ L.tail, G.Adj x z) (hnot : ¬ ∀ z ∈ L, G.Adj x z) (hx : x ∉ L) :
    ∀ z ∈ L, (Gᶜ.Adj x z ↔ L.head? = some z) := by
  cases L with
  | nil => simp
  | cons q rest =>
    simp only [List.tail_cons] at htail
    have hq : ¬ G.Adj x q := by
      intro h; apply hnot; intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact htail z hz
    intro z hz
    simp only [List.head?_cons, Option.some.injEq, SimpleGraph.compl_adj]
    by_cases hzq : z = q
    · subst hzq
      refine ⟨fun _ => rfl, fun _ => ⟨fun h => hx (h ▸ List.mem_cons_self), hq⟩⟩
    · have hzr : z ∈ rest := by
        rcases List.mem_cons.mp hz with h | h
        · exact absurd h hzq
        · exact h
      refine ⟨fun h => absurd (htail z hzr) h.2, fun h => absurd h.symm hzq⟩
end S61h
open S61h in
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (hK : ConfigK33 G J R Q) :
    IsK33Graph J ∧ IsDegenerateApp J R ∧ EnlargementAppears J Gᶜ := by
  obtain ⟨-, -, hA, hQ, hQ2, hmaj, -, -, -⟩ := hS
  obtain ⟨φ, hφ, hadj, ε, hε, hcfg⟩ := hK
  obtain ⟨A1, A2, A3, A4, -⟩ := hA
  have hK33 : IsK33Graph J := by
    let e := Equiv.ofBijective φ hφ
    refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
    intro a b
    have ha : a = φ (e.symm a) := (e.apply_symm_apply a).symm
    have hb : b = φ (e.symm b) := (e.apply_symm_apply b).symm
    show K33.Adj (e.symm a) (e.symm b) ↔ J.Adj a b
    conv_rhs => rw [ha, hb]
    exact (hadj _ _).symm
  have kLR : ∀ i j : Fin 3, J.Adj (φ (.inl i)) (φ (.inr j)) := fun i j => (hadj _ _).mpr (by simp)
  have kRL : ∀ i j : Fin 3, J.Adj (φ (.inr j)) (φ (.inl i)) := fun i j => (kLR i j).symm
  have hRL : ∀ i j, R (φ (.inr j)) (φ (.inl i)) = [ε i j] := by
    intro i j; rw [(A1 _ _ (kLR i j)).2, hε]; rfl
  have hdeg : IsDegenerateApp J R := by
    right
    refine ⟨?_, hK33, ?_⟩
    · rintro ⟨iso⟩
      have h1 := Fintype.card_congr iso.toEquiv
      have h2 := Fintype.card_of_bijective hφ
      simp at h1 h2; omega
    · intro u v huv
      obtain ⟨a, rfl⟩ := hφ.2 u
      obtain ⟨b, rfl⟩ := hφ.2 v
      have hab := (hadj a b).mp huv
      rcases a with i | j <;> rcases b with i' | j'
      · simp at hab
      · rw [hε]; rfl
      · rw [hRL]; rfl
      · simp at hab
  refine ⟨hK33, hdeg, ?_⟩
  have φinj := hφ.1
  have εinj : ∀ i j i' j', ε i j = ε i' j' → i = i' ∧ j = j' := by
    intro i j i' j' h
    by_contra hne
    have hs : s(φ (.inl i), φ (.inr j)) ≠ s(φ (.inl i'), φ (.inr j')) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne ⟨Sum.inl_injective (φinj h1), Sum.inr_injective (φinj h2)⟩
      · have := φinj h1; simp at this
    exact A2 _ _ _ _ (kLR i j) (kLR i' j') hs (ε i j) (by rw [hε]; simp) (by rw [hε, h]; simp)
  have εadj : ∀ i j i' j', ¬(i = i' ∧ j = j') → (G.Adj (ε i j) (ε i' j') ↔ (i = i' ∨ j = j')) := by
    intro i j i' j' hne
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun h => hne ⟨rfl, h⟩
      have := A4 _ _ _ (kLR i j) (kLR i j') (fun h => hj (Sum.inr_injective (φinj h)))
        (ε i j) (by rw [hε]; simp) (ε i j') (by rw [hε]; simp)
      rw [hε, hε] at this; simp at this; simp [this]
    by_cases hj : j = j'
    · subst hj
      have := A4 _ _ _ (kRL i j) (kRL i' j) (fun h => hi (Sum.inl_injective (φinj h)))
        (ε i j) (by rw [hRL]; simp) (ε i' j) (by rw [hRL]; simp)
      rw [hRL, hRL] at this; simp at this; simp [this]
    · have := A3 _ _ _ _ (kLR i j) (kLR i' j')
        (fun h => hi (Sum.inl_injective (φinj h))) (fun h => by simpa using φinj h)
        (fun h => by simpa using φinj h) (fun h => hj (Sum.inr_injective (φinj h)))
        (ε i j) (by rw [hε]; simp) (ε i' j') (by rw [hε]; simp)
      simp [this, hi, hj]
  have εQ : ∀ i j, ε i j ∉ Q := by
    intro i j hq
    exact (hmaj _ hq).1 ⟨_, _, kLR i j, by show ε i j ∈ R _ _; rw [hε]; simp⟩
  let ν : Fin 3 → Fin 3 → V := fun s t => ε (oi s t) (oj s t)
  have hνinj : ∀ s t s' t', ν s t = ν s' t' → s = s' ∧ t = t' := by
    intro s t s' t' h
    obtain ⟨h1, h2⟩ := εinj _ _ _ _ h
    exact oinj _ _ _ _ h1 h2
  have hGC : ∀ s t s' t', ¬(s = s' ∧ t = t') →
      (Gᶜ.Adj (ν s t) (ν s' t') ↔ (s = s' ∨ t = t')) := by
    intro s t s' t' hne
    have hne' : ¬(oi s t = oi s' t' ∧ oj s t = oj s' t') := fun h => hne (oinj _ _ _ _ h.1 h.2)
    have hd : ν s t ≠ ν s' t' := fun h => hne (hνinj _ _ _ _ h)
    rw [SimpleGraph.compl_adj, εadj _ _ _ _ hne', oadj _ _ _ _ hne]
    simp only [not_not]; exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  have hQν : ∀ s t, ν s t ∉ Q := fun s t => εQ _ _
  have hX : ∀ s, ∀ z ∈ Q, ¬ Gᶜ.Adj (ν s 0) z := by
    intro s z hz h
    have hc := (hcfg (oi s 0)).1
    have : ν s 0 = ε (oi s 0) (oi s 0) := by simp only [ν, o0]
    rw [this] at h
    exact ((SimpleGraph.compl_adj G _ _).mp h).2 (hc z hz)
  have hX1 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 2) z ↔ Q.head? = some z) := by
    intro s
    have hc := (hcfg (oi s 2)).2.1
    have : ν s 2 = ε (oi s 2) (oi s 2 + 1) := by simp only [ν, o2]
    rw [this]
    exact head_only G Q _ (fun z hz => hc.1 z hz) (fun h => hc.2 h) (εQ _ _)
  have hX2 : ∀ s, ∀ z ∈ Q, (Gᶜ.Adj (ν s 1) z ↔ Q.reverse.head? = some z) := by
    intro s z hz
    have hc := (hcfg (oi s 1)).2.2
    have : ν s 1 = ε (oi s 1) (oi s 1 + 2) := by simp only [ν, o1]
    rw [this]
    refine head_only G Q.reverse _ ?_ ?_ (by simpa using εQ _ _) z (by simpa using hz)
    · intro z hz; rw [List.tail_reverse, List.mem_reverse] at hz; exact hc.1 z hz
    · intro h; exact hc.2 (fun z hz => h z (by simpa using hz))
  have hQr : IsInducedPath Gᶜ Q.reverse := (SPGT.Tools.isInducedPath_reverse Gᶜ Q).mpr hQ
  have hev : Even Q.length := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have happ := app G ν Q hQ hQr hev hνinj hGC hQν hX hX1 hX2
  exact ⟨6, Jp, fun a b => R2 ν Q (eF a) (eF b), enl J φ hφ hadj, app_comap Kp Gᶜ _ eF happ⟩
