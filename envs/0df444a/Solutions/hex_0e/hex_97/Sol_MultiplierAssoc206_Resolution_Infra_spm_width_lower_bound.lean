-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.Infra.spm_width_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:07.481297+00:00
-- url     : https://prove2.me/submissions/f4583733-0a1a-4ad0-90b5-d0fd8c70b79d

import Mathlib
import Definitions.hex_03.hex_50.Def_MultiplierAssoc206_Resolution_Graph
namespace ISSAux
open Classical
theorem aug_step {U V : Type} [Fintype U] [Fintype V]
    (E : Finset (U × V)) (A : Finset U) (L : U → V) (hL : ∀ a ∈ A, (a, L a) ∈ E)
    (hLinj : Set.InjOn L A) (F : V → U) (hFinj : Function.Injective F)
    (hFE : ∀ v, (F v, v) ∈ E) (a1 : U) (ha1 : a1 ∈ A) (ha1F : ∀ v, F v ≠ a1) :
    ∃ G : V → U, Function.Injective G ∧ (∀ v, (G v, v) ∈ E) ∧ G (L a1) = a1 ∧
      ∀ a ∈ A, (∃ v, F v = a) → ∃ v, G v = a := by
  set n : U → U := fun u => F (L u) with hn
  set p : ℕ → U := fun k => n^[k] a1 with hp
  have hpsucc : ∀ k, p (k + 1) = F (L (p k)) := by
    intro k; simp only [hp, Function.iterate_succ_apply']; rfl
  have hp0 : p 0 = a1 := rfl
  have desc : ∀ i j, i < j → (∀ t < j, p t ∈ A) → p i ≠ p j := by
    intro i
    induction i with
    | zero =>
      intro j hj _ h
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hpsucc, hp0] at h
      exact ha1F _ h.symm
    | succ i ih =>
      intro j hj hA h
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hpsucc, hpsucc] at h
      have := hLinj (hA i (by omega)) (hA j' (by omega)) (hFinj h)
      exact ih j' (by omega) (fun t ht => hA t (by omega)) this
  have hex : ∃ k, 1 ≤ k ∧ p k ∉ A := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, p k ∈ A := by
      intro k; rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ha1
      · exact hcon k hk
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite p
    rcases lt_or_gt_of_ne hij with h | h
    · exact desc i j h (fun t _ => hall t) heq
    · exact desc j i h (fun t _ => hall t) heq.symm
  let k := Nat.find hex
  have hk1 : 1 ≤ k := (Nat.find_spec hex).1
  have hkA : p k ∉ A := (Nat.find_spec hex).2
  have hbefore : ∀ t < k, p t ∈ A := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · exact ha1
    · by_contra hc; exact Nat.find_min hex ht ⟨htpos, hc⟩
  have pinj : ∀ i j, i < k → j < k → p i = p j → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact desc i j h' (fun t ht => hbefore t (by omega)) h
    · exact desc j i h' (fun t ht => hbefore t (by omega)) h.symm
  have Lpinj : ∀ i j, i < k → j < k → L (p i) = L (p j) → i = j := by
    intro i j hi hj h
    exact pinj i j hi hj (hLinj (hbefore i hi) (hbefore j hj) h)
  let G : V → U := fun v => if h : ∃ i, i < k ∧ L (p i) = v then p (Nat.find h) else F v
  have Gred : ∀ i, i < k → G (L (p i)) = p i := by
    intro i hi
    have h : ∃ i', i' < k ∧ L (p i') = L (p i) := ⟨i, hi, rfl⟩
    simp only [G, dif_pos h]
    have hs := Nat.find_spec h
    rw [Lpinj _ _ hs.1 hi hs.2]
  have Gnot : ∀ v, (¬ ∃ i, i < k ∧ L (p i) = v) → G v = F v := by
    intro v h; simp only [G, dif_neg h]
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : ∃ i, i < k ∧ L (p i) = v
    · obtain ⟨i, hi, rfl⟩ := hv
      by_cases hw : ∃ j, j < k ∧ L (p j) = w
      · obtain ⟨j, hj, rfl⟩ := hw
        rw [Gred i hi, Gred j hj] at hvw
        rw [pinj i j hi hj hvw]
      · rw [Gred i hi, Gnot w hw] at hvw
        exfalso
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact ha1F w (hvw.symm.trans hp0)
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          rw [hpsucc] at hvw
          exact hw ⟨i', by omega, hFinj hvw⟩
    · by_cases hw : ∃ j, j < k ∧ L (p j) = w
      · obtain ⟨j, hj, rfl⟩ := hw
        rw [Gred j hj, Gnot v hv] at hvw
        exfalso
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact ha1F v (hvw.trans hp0)
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [hpsucc] at hvw
          exact hv ⟨j', by omega, (hFinj hvw).symm⟩
      · rw [Gnot v hv, Gnot w hw] at hvw
        exact hFinj hvw
  · intro v
    by_cases hv : ∃ i, i < k ∧ L (p i) = v
    · obtain ⟨i, hi, rfl⟩ := hv
      rw [Gred i hi]; exact hL _ (hbefore i hi)
    · rw [Gnot v hv]; exact hFE v
  · have := Gred 0 (by omega); rwa [hp0] at this
  · intro a haA ⟨v, hv⟩
    by_cases hvr : ∃ i, i < k ∧ L (p i) = v
    · obtain ⟨i, hi, rfl⟩ := hvr
      have hpa : p (i + 1) = a := by rw [hpsucc]; exact hv
      have hik : i + 1 < k := by
        by_contra hc
        have : i + 1 = k := by omega
        rw [this] at hpa; exact hkA (hpa ▸ haA)
      exact ⟨L (p (i + 1)), by rw [Gred _ hik, hpa]⟩
    · exact ⟨v, by rw [Gnot v hvr, hv]⟩
theorem combine {U V : Type} [Fintype U] [Fintype V]
    (E : Finset (U × V)) (A : Finset U) (L : U → V) (hL : ∀ a ∈ A, (a, L a) ∈ E)
    (hLinj : Set.InjOn L A) :
    ∀ F : V → U, Function.Injective F → (∀ v, (F v, v) ∈ E) →
      ∃ G : V → U, Function.Injective G ∧ (∀ v, (G v, v) ∈ E) ∧ ∀ a ∈ A, ∃ v, G v = a := by
  suffices h : ∀ N, ∀ F : V → U, (A.filter (fun a => ∀ v, F v ≠ a)).card = N →
      Function.Injective F → (∀ v, (F v, v) ∈ E) →
      ∃ G : V → U, Function.Injective G ∧ (∀ v, (G v, v) ∈ E) ∧ ∀ a ∈ A, ∃ v, G v = a by
    intro F hF hFE; exact h _ F rfl hF hFE
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro F hN hF hFE
    by_cases hall : ∀ a ∈ A, ∃ v, F v = a
    · exact ⟨F, hF, hFE, hall⟩
    · push Not at hall
      obtain ⟨a1, ha1, ha1F⟩ := hall
      obtain ⟨G, hG, hGE, hGa1, hGcov⟩ := aug_step E A L hL hLinj F hF hFE a1 ha1 ha1F
      refine ih (A.filter (fun a => ∀ v, G v ≠ a)).card ?_ G rfl hG hGE
      rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a1, Finset.mem_filter.2 ⟨ha1, ha1F⟩, ?_⟩
        simp only [Finset.mem_filter, not_and, not_forall, not_not]
        intro _; exact ⟨L a1, hGa1⟩
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        refine ⟨ha.1, ?_⟩
        intro v hv
        obtain ⟨v', hv'⟩ := hGcov a ha.1 ⟨v, hv⟩
        exact ha.2 v' hv'
end ISSAux
namespace ISSAux
open Classical MultiplierAssoc206.Resolution
variable {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V))
def ext (x : Edge E → Bool) : ExtVar E → Bool
  | Sum.inl e => x e
  | Sum.inr ⟨_, f⟩ => f (fun e => x e.1)
noncomputable def sel (x : Edge E → Bool) (w : U ⊕ V) : Finset (Edge E) :=
  (star E w).filter (fun e => x e = true)
def AMO (x : Edge E → Bool) : Prop := ∀ w, (sel E x w).card ≤ 1
def EO (x : Edge E → Bool) (w : U ⊕ V) : Prop := (sel E x w).card = 1
def Imp (S : Finset (U ⊕ V)) (C : Clause (ExtVar E)) : Prop :=
  ∀ x, AMO E x → (∀ w ∈ S, EO E x w) → ClauseSat (ext E x) C
noncomputable def uPart (S : Finset (U ⊕ V)) : Finset U :=
  Finset.univ.filter (fun u => Sum.inl u ∈ S)
def InT (v : V) : ExtVar E → Prop
  | Sum.inl e => e.1.2 = v
  | Sum.inr ⟨w, _⟩ => w = Sum.inr v ∨ ∃ u, w = Sum.inl u ∧ (u, v) ∈ E
theorem mem_star {w : U ⊕ V} {e : Edge E} : e ∈ star E w ↔ Incident w e := by
  unfold MultiplierAssoc206.Resolution.star; simp
theorem uPart_singleton_card (w : U ⊕ V) : (uPart ({w} : Finset (U ⊕ V))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [uPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha hb
  exact Sum.inl_injective (ha.trans hb.symm)
theorem uPart_union (S₁ S₂ : Finset (U ⊕ V)) :
    (uPart (S₁ ∪ S₂)).card ≤ (uPart S₁).card + (uPart S₂).card := by
  have : uPart (S₁ ∪ S₂) = uPart S₁ ∪ uPart S₂ := by
    ext u; simp [uPart]
  rw [this]; exact Finset.card_union_le _ _
theorem axiom_imp (C : Clause (ExtVar E)) (hC : C ∈ SPM E) :
    ∃ S, Imp E S C ∧ (uPart S).card ≤ 1 := by
  simp only [SPM, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hC
  obtain ⟨w, hC | ⟨f, hC⟩⟩ := hC
  · refine ⟨{w}, ?_, uPart_singleton_card w⟩
    intro x _ hEO
    have hw := hEO w (Finset.mem_singleton_self w)
    simp only [CNF.rename, Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    simp only [exactOne, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hC0
    rcases hC0 with rfl | ⟨p, ⟨⟨hp1, hp2⟩, hne⟩, rfl⟩
    · obtain ⟨e, he⟩ := Finset.card_eq_one.1 hw
      have hes : e ∈ sel E x w := by rw [he]; exact Finset.mem_singleton_self e
      simp only [sel, Finset.mem_filter] at hes
      refine ⟨(Sum.inl e, true), ?_, ?_⟩
      · simp only [Finset.mem_image]
        exact ⟨(e, true), ⟨e, hes.1, rfl⟩, rfl⟩
      · simp [LitSat, ext, hes.2]
    · by_cases h1 : x p.1 = true
      · have h2 : x p.2 = false := by
          by_contra h2
          simp only [Bool.not_eq_false] at h2
          have : ({p.1, p.2} : Finset (Edge E)) ⊆ sel E x w := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · simp [sel, hp1, h1]
            · simp [sel, hp2, h2]
          have := Finset.card_le_card this
          rw [Finset.card_pair hne, hw] at this
          omega
        refine ⟨(Sum.inl p.2, false), ?_, ?_⟩
        · simp
        · simp [LitSat, ext, h2]
      · refine ⟨(Sum.inl p.1, false), ?_, ?_⟩
        · simp
        · simp only [Bool.not_eq_true] at h1; simp [LitSat, ext, h1]
  · refine ⟨∅, ?_, by simp [uPart]⟩
    intro x _ _
    simp only [defZ, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨β, rfl⟩ := hC
    by_cases hβ : (fun e : {e // e ∈ star E w} => x e.1) = β
    · refine ⟨(Sum.inr ⟨w, f⟩, f β), Finset.mem_insert_self _ _, ?_⟩
      simp [LitSat, ext, hβ]
    · obtain ⟨e, he⟩ : ∃ e, x e.1 ≠ β e := by
        by_contra h; push Not at h; exact hβ (funext h)
      refine ⟨(Sum.inl e.1, !β e), ?_, ?_⟩
      · simp only [defClause, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨e, rfl⟩
      · simp only [LitSat, ext]
        cases h : β e <;> cases h' : x e.1 <;> simp_all
theorem resolvent_imp {S₁ S₂ : Finset (U ⊕ V)} {C₁ C₂ R : Clause (ExtVar E)}
    (h₁ : Imp E S₁ C₁) (h₂ : Imp E S₂ C₂) (hR : IsResolvent C₁ C₂ R) :
    Imp E (S₁ ∪ S₂) R := by
  intro x hx hS
  obtain ⟨y, hy1, hy2, rfl⟩ := hR
  obtain ⟨l, hl, hls⟩ := h₁ x hx (fun w hw => hS w (Finset.mem_union_left _ hw))
  by_cases hl' : l = (y, true)
  · subst hl'
    obtain ⟨l2, hl2, hl2s⟩ := h₂ x hx (fun w hw => hS w (Finset.mem_union_right _ hw))
    have : l2 ≠ (y, false) := by
      rintro rfl; simp only [LitSat] at hls hl2s; rw [hls] at hl2s; exact absurd hl2s (by simp)
    exact ⟨l2, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨this, hl2⟩), hl2s⟩
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hl', hl⟩), hls⟩
theorem diff_lemma (v : V) (C : Clause (ExtVar E)) (x x' : Edge E → Bool)
    (hagree : ∀ e : Edge E, e.1.2 ≠ v → x e = x' e)
    (hx : ¬ ClauseSat (ext E x) C) (hx' : ClauseSat (ext E x') C) :
    ∃ l ∈ C, InT E v l.1 := by
  obtain ⟨l, hl, hls⟩ := hx'
  have hne : ext E x l.1 ≠ ext E x' l.1 := by
    intro h; exact hx ⟨l, hl, by simp only [LitSat] at hls ⊢; rw [h]; exact hls⟩
  refine ⟨l, hl, ?_⟩
  rcases hlv : l.1 with e | ⟨w, f⟩
  · rw [hlv] at hne
    simp only [ext] at hne
    simp only [InT]
    by_contra h; exact hne (hagree e h)
  · rw [hlv] at hne
    simp only [ext] at hne
    obtain ⟨e, he⟩ : ∃ e : {e // e ∈ star E w}, x e.1 ≠ x' e.1 := by
      by_contra h; push Not at h; exact hne (congrArg f (funext h))
    have hev : e.1.1.2 = v := by by_contra h; exact he (hagree _ h)
    have hinc := (mem_star E).1 e.2
    simp only [InT]
    rcases w with u | v'
    · right; refine ⟨u, rfl, ?_⟩
      simp only [Incident] at hinc
      have : e.1.1 = (u, v) := Prod.ext hinc hev
      rw [← this]; exact e.1.2
    · left; simp only [Incident] at hinc; rw [← hinc, hev]
theorem count_lemma (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : MaxDegLE E Δ) (C : Clause (ExtVar E))
    (B : Finset V) (hB : ∀ v ∈ B, ∃ l ∈ C, InT E v l.1) : B.card ≤ Δ * C.card := by
  have hsub : B ⊆ C.biUnion (fun l => Finset.univ.filter (fun v => InT E v l.1)) := by
    intro v hv
    obtain ⟨l, hl, hT⟩ := hB v hv
    exact Finset.mem_biUnion.2 ⟨l, hl, by simp [hT]⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [mul_comm]
  apply Finset.sum_le_card_nsmul
  intro l _
  rcases hl : l.1 with e | ⟨w, f⟩
  · have : Finset.univ.filter (fun v => InT E v (Sum.inl e)) ⊆ {e.1.2} := by
      intro v hv; have hv' := (Finset.mem_filter.1 hv).2; simp only [InT] at hv'; simp [hv']
    exact (Finset.card_le_card this).trans (by simpa using hΔ)
  · rcases w with u | v'
    · have : Finset.univ.filter (fun v => InT E v (Sum.inr ⟨Sum.inl u, f⟩)) ⊆
          (star E (Sum.inl u)).image (fun e => e.1.2) := by
        intro v hv
        have hv' := (Finset.mem_filter.1 hv).2
        simp only [InT] at hv'
        rcases hv' with h | ⟨u', h, huv⟩
        · exact absurd h (by simp)
        · simp only [Sum.inl.injEq] at h; subst h
          simp only [Finset.mem_image]
          exact ⟨⟨(u, v), huv⟩, (mem_star E).2 (by simp [Incident]), rfl⟩
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (hdeg _))
    · have : Finset.univ.filter (fun v => InT E v (Sum.inr ⟨Sum.inr v', f⟩)) ⊆ {v'} := by
        intro v hv
        have hv' := (Finset.mem_filter.1 hv).2
        simp only [InT] at hv'
        rcases hv' with h | ⟨u', h, _⟩
        · simp only [Sum.inr.injEq] at h; simp [h]
        · exact absurd h (by simp)
      exact (Finset.card_le_card this).trans (by simpa using hΔ)
end ISSAux
namespace ISSAux
open Classical MultiplierAssoc206.Resolution
variable {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V))
theorem mem_star_inl {u : U} {e : Edge E} : e ∈ star E (Sum.inl u) ↔ e.1.1 = u := by
  rw [mem_star]; rfl
theorem mem_star_inr {v : V} {e : Edge E} : e ∈ star E (Sum.inr v) ↔ e.1.2 = v := by
  rw [mem_star]; rfl
theorem mem_sel {x : Edge E → Bool} {w : U ⊕ V} {e : Edge E} :
    e ∈ sel E x w ↔ e ∈ star E w ∧ x e = true := by
  simp [sel]
theorem eo_of_mem {x : Edge E → Bool} {w : U ⊕ V} {e : Edge E} (he : e ∈ sel E x w)
    (h : (sel E x w).card ≤ 1) : EO E x w :=
  le_antisymm h (Finset.card_pos.2 ⟨e, he⟩)
theorem sel_congr {x x' : Edge E → Bool} {w : U ⊕ V}
    (h : ∀ e ∈ star E w, x' e = x e) : sel E x' w = sel E x w := by
  ext e; simp only [mem_sel]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h e h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h e h1).symm ▸ h2⟩
theorem sel_single {x : Edge E → Bool} {w : U ⊕ V} {e1 : Edge E} (h1 : e1 ∈ star E w)
    (hx1 : x e1 = true) (h : ∀ e ∈ star E w, e ≠ e1 → x e = false) : sel E x w = {e1} := by
  ext e; simp only [mem_sel, Finset.mem_singleton]; constructor
  · rintro ⟨h2, h3⟩; by_contra hne; rw [h e h2 hne] at h3; exact absurd h3 (by simp)
  · rintro rfl; exact ⟨h1, hx1⟩
theorem small_sat (r Γ : ℝ) (hΓ : 1 ≤ Γ) (hexp : IsBoundaryExpander E r Γ)
    (hmatch : HasMatchingCoveringV E) (S : Finset (U ⊕ V)) (hS : ((uPart S).card : ℝ) ≤ r) :
    ∃ x, AMO E x ∧ ∀ w ∈ S, EO E x w := by
  set A := uPart S with hAdef
  obtain ⟨M, hM, hcov⟩ := hmatch
  choose eM heM heM2 using hcov
  let F : V → U := fun v => (eM v).1
  have hFE : ∀ v, (F v, v) ∈ E := by
    intro v
    have : (F v, v) = eM v := Prod.ext rfl (heM2 v).symm
    rw [this]; exact hM.1 (heM v)
  have hFinj : Function.Injective F := by
    intro v w h
    have := hM.2 (eM v) (heM v) (eM w) (heM w) (Or.inl h)
    rw [← heM2 v, ← heM2 w, this]
  obtain ⟨G, hGinj, hGE, hGcov⟩ : ∃ G : V → U, Function.Injective G ∧ (∀ v, (G v, v) ∈ E) ∧
      ∀ a ∈ A, ∃ v, G v = a := by
    by_cases hA : A = ∅
    · exact ⟨F, hFinj, hFE, by simp [hA]⟩
    obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.2 hA
    let t : A → Finset V := fun a => Finset.univ.filter (fun v => (a.1, v) ∈ E)
    have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
      intro s
      let B : Finset U := s.map (Function.Embedding.subtype _)
      have hBc : B.card = s.card := Finset.card_map _
      have hBA : B ⊆ A := by
        intro u hu; simp only [B, Finset.mem_map, Function.Embedding.coe_subtype] at hu
        obtain ⟨a, _, rfl⟩ := hu; exact a.2
      have hBr : (B.card : ℝ) ≤ r := le_trans (by exact_mod_cast Finset.card_le_card hBA) hS
      have h1 := hexp B hBr
      have hsub : boundary E B ⊆ s.biUnion t := by
        intro v hv
        simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hv
        have hu' : u ∈ B.filter (fun u => (u, v) ∈ E) := by rw [hu]; exact Finset.mem_singleton_self u
        rw [Finset.mem_filter] at hu'
        simp only [B, Finset.mem_map, Function.Embedding.coe_subtype] at hu'
        obtain ⟨⟨a, has, rfl⟩, huv⟩ := hu'
        exact Finset.mem_biUnion.2 ⟨a, has, by simp [t, huv]⟩
      have h2 : ((boundary E B).card : ℝ) ≤ (s.biUnion t).card := by
        exact_mod_cast Finset.card_le_card hsub
      have h3 : (B.card : ℝ) ≤ Γ * B.card := by
        have : (0 : ℝ) ≤ B.card := by positivity
        nlinarith
      have : (s.card : ℝ) ≤ (s.biUnion t).card := by rw [← hBc]; linarith
      exact_mod_cast this
    obtain ⟨L0, hL0inj, hL0⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    let L : U → V := fun u => if h : u ∈ A then L0 ⟨u, h⟩ else L0 ⟨a0, ha0⟩
    have hL : ∀ a ∈ A, (a, L a) ∈ E := by
      intro a ha
      have := hL0 ⟨a, ha⟩
      simp only [L, dif_pos ha]
      simpa [t] using this
    have hLinj : Set.InjOn L A := by
      intro a ha b hb hab
      simp only [L, dif_pos (show a ∈ A from ha), dif_pos (show b ∈ A from hb)] at hab
      exact congrArg Subtype.val (hL0inj hab)
    exact combine E A L hL hLinj F hFinj hFE
  let x : Edge E → Bool := fun e => decide (G e.1.2 = e.1.1)
  have hAMO : AMO E x := by
    intro w
    rw [Finset.card_le_one]
    intro e he e' he'
    rw [mem_sel] at he he'
    simp only [x, decide_eq_true_eq] at he he'
    rcases w with u | v
    · rw [mem_star_inl] at he he'
      have h2 : e.1.2 = e'.1.2 := hGinj (by rw [he.2, he'.2, he.1, he'.1])
      exact Subtype.ext (Prod.ext (he.1.trans he'.1.symm) h2)
    · rw [mem_star_inr] at he he'
      have h2 : e.1.2 = e'.1.2 := he.1.trans he'.1.symm
      exact Subtype.ext (Prod.ext (by rw [← he.2, ← he'.2, h2]) h2)
  refine ⟨x, hAMO, ?_⟩
  intro w hw
  rcases w with u | v
  · have huA : u ∈ A := by simp [hAdef, uPart, hw]
    obtain ⟨v, hv⟩ := hGcov u huA
    have hmem : (⟨(u, v), hv ▸ hGE v⟩ : Edge E) ∈ sel E x (Sum.inl u) := by
      rw [mem_sel, mem_star_inl]; simp [x, hv]
    exact eo_of_mem E hmem (hAMO _)
  · have hmem : (⟨(G v, v), hGE v⟩ : Edge E) ∈ sel E x (Sum.inr v) := by
      rw [mem_sel, mem_star_inr]; simp [x]
    exact eo_of_mem E hmem (hAMO _)
end ISSAux
namespace ISSAux
open Classical MultiplierAssoc206.Resolution
variable {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V))
theorem boundary_hit (S : Finset (U ⊕ V)) (C : Clause (ExtVar E)) (hImp : Imp E S C)
    (hmin : ∀ S', Imp E S' C → (uPart S).card ≤ (uPart S').card) (v : V)
    (hv : v ∈ boundary E (uPart S)) : ∃ l ∈ C, InT E v l.1 := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hv
  have hu' : u ∈ (uPart S).filter (fun u => (u, v) ∈ E) := by
    rw [hu]; exact Finset.mem_singleton_self u
  rw [Finset.mem_filter] at hu'
  obtain ⟨huA, huv⟩ := hu'
  have huniq : ∀ u' ∈ uPart S, (u', v) ∈ E → u' = u := by
    intro u' h1 h2
    have : u' ∈ (uPart S).filter (fun u => (u, v) ∈ E) := Finset.mem_filter.2 ⟨h1, h2⟩
    rw [hu] at this; exact Finset.mem_singleton.1 this
  have huS : Sum.inl u ∈ S := by simpa [uPart] using huA
  have hlt : (uPart (S.erase (Sum.inl u))).card < (uPart S).card := by
    have : uPart (S.erase (Sum.inl u)) = (uPart S).erase u := by
      ext u'; simp [uPart, and_comm]
    rw [this]; exact Finset.card_erase_lt_of_mem huA
  have hnot : ¬ Imp E (S.erase (Sum.inl u)) C := fun h => absurd (hmin _ h) (not_le.2 hlt)
  simp only [Imp, not_forall] at hnot
  obtain ⟨x, hxA, hxS, hxC⟩ := hnot
  have hnEO : ¬ EO E x (Sum.inl u) := by
    intro h; apply hxC; apply hImp x hxA
    intro w hw
    by_cases hwu : w = Sum.inl u
    · rw [hwu]; exact h
    · exact hxS w (Finset.mem_erase.2 ⟨hwu, hw⟩)
  have hzero : ∀ e ∈ star E (Sum.inl u), x e = false := by
    have h0 : (sel E x (Sum.inl u)).card = 0 := by
      have := hxA (Sum.inl u); unfold EO at hnEO; omega
    intro e he
    by_contra hx
    simp only [Bool.not_eq_false] at hx
    have : e ∈ sel E x (Sum.inl u) := (mem_sel E).2 ⟨he, hx⟩
    rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact absurd this (Finset.notMem_empty _)
  let fE : Edge E := ⟨(u, v), huv⟩
  have hfEu : fE ∈ star E (Sum.inl u) := (mem_star_inl E).2 rfl
  have hfEv : fE ∈ star E (Sum.inr v) := (mem_star_inr E).2 rfl
  have hxf : x fE = false := hzero fE hfEu
  by_cases hsome : ∃ e0 ∈ star E (Sum.inr v), x e0 = true
  · obtain ⟨e0, he0v, hxe0⟩ := hsome
    have he0ne : e0 ≠ fE := by rintro rfl; rw [hxf] at hxe0; exact absurd hxe0 (by simp)
    have hv0 : e0.1.2 = v := (mem_star_inr E).1 he0v
    set u0 := e0.1.1 with hu0def
    have he0E : (u0, v) ∈ E := by
      have : (u0, v) = e0.1 := Prod.ext rfl hv0.symm
      rw [this]; exact e0.2
    have hu0 : u0 ≠ u := by
      intro h; apply he0ne; exact Subtype.ext (Prod.ext h hv0)
    have hu0S : Sum.inl u0 ∉ S := by
      intro h
      have : u0 ∈ uPart S := by simp [uPart, h]
      exact hu0 (huniq u0 this he0E)
    have hselv : ∀ e ∈ star E (Sum.inr v), e ≠ e0 → x e = false := by
      intro e he hne
      by_contra hx
      simp only [Bool.not_eq_false] at hx
      have h1 : e ∈ sel E x (Sum.inr v) := (mem_sel E).2 ⟨he, hx⟩
      have h2 : e0 ∈ sel E x (Sum.inr v) := (mem_sel E).2 ⟨he0v, hxe0⟩
      exact hne (Finset.card_le_one.1 (hxA _) e h1 e0 h2)
    let x' : Edge E → Bool := Function.update (Function.update x fE true) e0 false
    have hx'f : x' fE = true := by
      simp [x', Function.update_of_ne he0ne.symm]
    have hx'e0 : x' e0 = false := by simp [x']
    have hx'o : ∀ e, e ≠ fE → e ≠ e0 → x' e = x e := by
      intro e h1 h2; simp [x', Function.update_of_ne h1, Function.update_of_ne h2]
    have hfst : ∀ w, fE ∈ star E w → sel E x' w = {fE} := by
      intro w hw
      apply sel_single E hw hx'f
      intro e he hne
      by_cases he0 : e = e0
      · rw [he0]; exact hx'e0
      rw [hx'o e hne he0]
      rcases w with u'' | v''
      · have : u'' = u := ((mem_star_inl E).1 hw).symm
        subst this; exact hzero e he
      · have : v'' = v := ((mem_star_inr E).1 hw).symm
        subst this; exact hselv e he he0
    have hother : ∀ w, fE ∉ star E w → e0 ∉ star E w → sel E x' w = sel E x w := by
      intro w h1 h2
      apply sel_congr
      intro e he
      exact hx'o e (by rintro rfl; exact h1 he) (by rintro rfl; exact h2 he)
    have hu0w : ∀ w, fE ∉ star E w → e0 ∈ star E w → w = Sum.inl u0 := by
      intro w h1 h2
      rcases w with u'' | v''
      · rw [hu0def, (mem_star_inl E).1 h2]
      · have : v'' = v := ((mem_star_inr E).1 h2).symm.trans hv0
        subst this; exact absurd hfEv h1
    have hAMO' : AMO E x' := by
      intro w
      by_cases h1 : fE ∈ star E w
      · rw [hfst w h1]; simp
      by_cases h2 : e0 ∈ star E w
      · refine le_trans (Finset.card_le_card ?_) (hxA w)
        intro e he
        rw [mem_sel] at he ⊢
        refine ⟨he.1, ?_⟩
        have hne1 : e ≠ fE := by rintro rfl; exact h1 he.1
        have hne2 : e ≠ e0 := by rintro rfl; rw [hx'e0] at he; exact absurd he.2 (by simp)
        rw [← hx'o e hne1 hne2]; exact he.2
      · rw [hother w h1 h2]; exact hxA w
    have hEO' : ∀ w ∈ S, EO E x' w := by
      intro w hw
      by_cases h1 : fE ∈ star E w
      · unfold EO; rw [hfst w h1]; simp
      by_cases h2 : e0 ∈ star E w
      · exact absurd (hu0w w h1 h2 ▸ hw) hu0S
      · unfold EO; rw [hother w h1 h2]
        have hwu : w ≠ Sum.inl u := by rintro rfl; exact h1 hfEu
        exact hxS w (Finset.mem_erase.2 ⟨hwu, hw⟩)
    apply diff_lemma E v C x x' _ hxC (hImp x' hAMO' hEO')
    intro e he
    have h1 : e ≠ fE := by rintro rfl; exact he rfl
    have h2 : e ≠ e0 := by rintro rfl; exact he hv0
    exact (hx'o e h1 h2).symm
  · push Not at hsome
    have hnone : ∀ e ∈ star E (Sum.inr v), x e = false := by
      intro e he; simpa using hsome e he
    let x' : Edge E → Bool := Function.update x fE true
    have hx'f : x' fE = true := by simp [x']
    have hx'o : ∀ e, e ≠ fE → x' e = x e := by
      intro e h1; simp [x', Function.update_of_ne h1]
    have hfst : ∀ w, fE ∈ star E w → sel E x' w = {fE} := by
      intro w hw
      apply sel_single E hw hx'f
      intro e he hne
      rw [hx'o e hne]
      rcases w with u'' | v''
      · have : u'' = u := ((mem_star_inl E).1 hw).symm
        subst this; exact hzero e he
      · have : v'' = v := ((mem_star_inr E).1 hw).symm
        subst this; exact hnone e he
    have hother : ∀ w, fE ∉ star E w → sel E x' w = sel E x w := by
      intro w h1
      apply sel_congr
      intro e he
      exact hx'o e (by rintro rfl; exact h1 he)
    have hAMO' : AMO E x' := by
      intro w
      by_cases h1 : fE ∈ star E w
      · rw [hfst w h1]; simp
      · rw [hother w h1]; exact hxA w
    have hEO' : ∀ w ∈ S, EO E x' w := by
      intro w hw
      by_cases h1 : fE ∈ star E w
      · unfold EO; rw [hfst w h1]; simp
      · unfold EO; rw [hother w h1]
        have hwu : w ≠ Sum.inl u := by rintro rfl; exact h1 hfEu
        exact hxS w (Finset.mem_erase.2 ⟨hwu, hw⟩)
    apply diff_lemma E v C x x' _ hxC (hImp x' hAMO' hEO')
    intro e he
    have h1 : e ≠ fE := by rintro rfl; exact he rfl
    exact (hx'o e h1).symm
end ISSAux
namespace ISSAux
open Classical MultiplierAssoc206.Resolution
theorem card_le_derivWidth {α : Type} (π : List (Clause α)) (C : Clause α) (h : C ∈ π) :
    C.card ≤ derivWidth π := by
  induction π with
  | nil => simp at h
  | cons D π ih =>
    simp only [derivWidth, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
end ISSAux
open Classical MultiplierAssoc206.Resolution ISSAux in
theorem solution {U V : Type} [Fintype U] [Fintype V]
    (hUV : Fintype.card V < Fintype.card U) (E : Finset (U × V)) (Δ : ℕ) (r Γ : ℝ)
    (hΓ : 1 ≤ Γ) (hr : 2 ≤ r) (hdeg : MaxDegLE E Δ) (hexp : IsBoundaryExpander E r Γ)
    (hmatch : HasMatchingCoveringV E) (π : List (Clause (ExtVar E)))
    (hπ : IsRefutation (SPM E) π) :
    Γ * r ≤ 2 * Δ * (derivWidth π : ℝ) := by
  have hΔ : 1 ≤ Δ := by
    obtain ⟨u0⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
    have h1 := hexp {u0} (by simp; linarith)
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
    obtain ⟨v, hv⟩ : (boundary E {u0}).Nonempty := by
      rw [← Finset.card_pos]; have : (0:ℝ) < (boundary E {u0}).card := by linarith
      exact_mod_cast this
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hv
    have hu' : u ∈ ({u0} : Finset U).filter (fun u => (u, v) ∈ E) := by
      rw [hu]; exact Finset.mem_singleton_self u
    rw [Finset.mem_filter, Finset.mem_singleton] at hu'
    obtain ⟨rfl, huv⟩ := hu'
    have hmem : (⟨(u, v), huv⟩ : Edge E) ∈ star E (Sum.inl u) := (mem_star_inl E).2 rfl
    exact le_trans (Finset.card_pos.2 ⟨_, hmem⟩) (hdeg _)
  obtain ⟨hder, hlast⟩ := hπ
  have hne : π ≠ [] := by rintro rfl; simp at hlast
  set cl : ℕ → Clause (ExtVar E) := fun k => π.getD k ∅ with hcl
  have hcl_eq : ∀ k (hk : k < π.length), cl k = π[k] := by
    intro k hk; simp [hcl, List.getElem?_eq_getElem hk]
  let P : ℕ → Prop := fun k => ∃ S, Imp E S (cl k) ∧ ((uPart S).card : ℝ) ≤ r / 2
  have hlen : 0 < π.length := List.length_pos_iff.2 hne
  have hclL : cl (π.length - 1) = ∅ := by
    rw [hcl_eq _ (by omega)]
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some_inj.1 hlast
  have hnotP_empty : ∀ S, Imp E S ∅ → r < (uPart S).card := by
    intro S hS
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hxS⟩ := small_sat E r Γ hΓ hexp hmatch S hc
    obtain ⟨l, hl, _⟩ := hS x hx hxS
    simp at hl
  have hex : ∃ k, k < π.length ∧ ¬ P k := by
    refine ⟨π.length - 1, by omega, ?_⟩
    rintro ⟨S, hS, hc⟩
    rw [hclL] at hS
    have := hnotP_empty S hS
    linarith
  let k0 := Nat.find hex
  have hk0 : k0 < π.length ∧ ¬ P k0 := Nat.find_spec hex
  have hPbefore : ∀ i < k0, P i := by
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi ⟨by omega, hc⟩
  obtain ⟨S0, hS0, hS0c⟩ : ∃ S, Imp E S (cl k0) ∧ ((uPart S).card : ℝ) ≤ r := by
    rcases hder k0 hk0.1 with hax | ⟨i, j, hi, hj, hres⟩
    · obtain ⟨S, hS, hc⟩ := axiom_imp E _ hax
      exfalso; apply hk0.2
      refine ⟨S, by rw [hcl_eq _ hk0.1]; exact hS, ?_⟩
      have : ((uPart S).card : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith
    · obtain ⟨S1, hS1, hc1⟩ := hPbefore i hi
      obtain ⟨S2, hS2, hc2⟩ := hPbefore j hj
      rw [hcl_eq i (by omega)] at hS1
      rw [hcl_eq j (by omega)] at hS2
      refine ⟨S1 ∪ S2, by rw [hcl_eq _ hk0.1]; exact resolvent_imp E hS1 hS2 hres, ?_⟩
      have := uPart_union S1 S2
      have : ((uPart (S1 ∪ S2)).card : ℝ) ≤ (uPart S1).card + (uPart S2).card := by
        exact_mod_cast this
      linarith
  have hexS : ∃ c, ∃ S, Imp E S (cl k0) ∧ (uPart S).card = c := ⟨_, S0, hS0, rfl⟩
  obtain ⟨S, hS, hSc⟩ := Nat.find_spec hexS
  have hmin : ∀ S', Imp E S' (cl k0) → (uPart S).card ≤ (uPart S').card := by
    intro S' hS'; rw [hSc]; exact Nat.find_min' hexS ⟨S', hS', rfl⟩
  have hSle : ((uPart S).card : ℝ) ≤ r := by
    have := hmin S0 hS0
    have : ((uPart S).card : ℝ) ≤ (uPart S0).card := by exact_mod_cast this
    linarith
  have hSgt : r / 2 < ((uPart S).card : ℝ) := by
    by_contra hc; push Not at hc; exact hk0.2 ⟨S, hS, hc⟩
  have hbd := hexp (uPart S) hSle
  have hcount : (boundary E (uPart S)).card ≤ Δ * (cl k0).card :=
    count_lemma E Δ hΔ hdeg (cl k0) _ (fun v hv => boundary_hit E S (cl k0) hS hmin v hv)
  have hw : (cl k0).card ≤ derivWidth π := by
    apply card_le_derivWidth
    rw [hcl_eq _ hk0.1]; exact List.getElem_mem _
  have h1 : ((boundary E (uPart S)).card : ℝ) ≤ Δ * (derivWidth π : ℝ) := by
    have : (boundary E (uPart S)).card ≤ Δ * derivWidth π :=
      le_trans hcount (Nat.mul_le_mul_left _ hw)
    exact_mod_cast this
  have h2 : Γ * (r / 2) ≤ Γ * ((uPart S).card : ℝ) :=
    mul_le_mul_of_nonneg_left hSgt.le (by linarith)
  nlinarith
