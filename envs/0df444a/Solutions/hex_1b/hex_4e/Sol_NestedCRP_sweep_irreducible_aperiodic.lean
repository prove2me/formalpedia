-- Prove2me | solution 1 for NestedCRP.sweep_irreducible_aperiodic
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:03:10.467945+00:00
-- url     : https://prove2.me/submissions/ccda6491-bf9c-4a39-8153-5b011fe21054

import Mathlib
import Definitions.hex_41.hex_2c.Def_mm_countable
import Definitions.hex_7f.hex_a6.Def_NestedCRP_sweep
import Theorems.hex_41.hex_48.Thm_NestedCRP_level_conditional
import Theorems.hex_3a.hex_1b.Thm_NestedCRP_path_conditional
import Theorems.hex_3a.hex_74.Thm_NestedCRP_sweep_invariant

open MarkovMixing NestedCRP

namespace NestedCRPSolM13

open Classical

lemma stochastic_le_one {S : Type*} [Countable S] [DecidableEq S] {P : S → S → ℝ}
    (hP : IsStochasticC P) (x y : S) : P x y ≤ 1 := by
  have h1 := (hP.2 x).summable.le_tsum y (fun z _ => hP.1 x z)
  rwa [(hP.2 x).tsum_eq] at h1

lemma compK_summable {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q) (x y : S) :
    Summable (fun z => P x z * Q z y) := by
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (hP.1 x z) (hQ.1 z y)) (fun z => ?_)
    (hP.2 x).summable
  have hle := stochastic_le_one hQ z y
  nlinarith [hP.1 x z]

lemma compK_pos_of_pos {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q) {x z y : S}
    (hp : 0 < P x z) (hq : 0 < Q z y) : 0 < compK P Q x y := by
  unfold compK
  have hs := compK_summable hP hQ x y
  exact lt_of_lt_of_le (mul_pos hp hq)
    (hs.le_tsum z fun w _ => mul_nonneg (hP.1 x w) (hQ.1 w y))

lemma hasSum_sigma_of_nonneg {α : Type*} {β : α → Type*} {f : (Σ a, β a) → ℝ}
    {g : α → ℝ} {s : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : HasSum g s)
    (hfib : ∀ a, HasSum (fun b => f ⟨a, b⟩) (g a)) :
    HasSum f s := by
  have hnn : ∀ a, 0 ≤ g a := fun a => (hfib a).nonneg fun b => hf ⟨a, b⟩
  have hsum : Summable f := by
    apply summable_of_sum_le (c := s) hf
    intro F
    have h1 : ∑ p ∈ F, f p = ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) f).symm
    rw [h1]
    calc ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p
        ≤ ∑ a ∈ F.image Sigma.fst, g a := by
          apply Finset.sum_le_sum
          intro a _
          let Fa := F.filter (fun p => p.1 = a)
          let φ : {p // p ∈ Fa} → β a := fun p =>
            Eq.rec (motive := fun x _ => β x) p.1.2 (Finset.mem_filter.mp p.2).2
          have hφ_inj : Set.InjOn φ (Fa.attach : Set {p // p ∈ Fa}) := by
            intro ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨⟨a₂, b₂⟩, h₂⟩ _ heq
            have ha1 : a₁ = a := (Finset.mem_filter.mp h₁).2
            have ha2 : a₂ = a := (Finset.mem_filter.mp h₂).2
            subst ha1; subst ha2
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
          have hsum_eq : ∑ b ∈ Fa.attach.image φ, f ⟨a, b⟩ = ∑ p ∈ Fa, f p := by
            rw [Finset.sum_image hφ_inj, ← Finset.sum_attach Fa f]
            apply Finset.sum_congr rfl
            rintro ⟨⟨a', b'⟩, hp⟩ _
            have ha' : a' = a := (Finset.mem_filter.mp hp).2
            subst ha'; rfl
          rw [← hsum_eq]
          exact sum_le_hasSum (Fa.attach.image φ) (fun b _ => hf ⟨a, b⟩) (hfib a)
      _ ≤ s := sum_le_hasSum (F.image Sigma.fst) (fun a _ => hnn a) hg
  exact HasSum.sigma_of_hasSum hg hfib hsum

lemma compK_stochastic {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q) : IsStochasticC (compK P Q) := by
  refine ⟨fun x y => tsum_nonneg fun z => mul_nonneg (hP.1 x z) (hQ.1 z y), fun x => ?_⟩
  have hprod : HasSum (fun p : S × S => P x p.1 * Q p.1 p.2) 1 := by
    have hs : HasSum (fun p : Σ _ : S, S => P x p.1 * Q p.1 p.2) 1 := by
      refine hasSum_sigma_of_nonneg (fun p => mul_nonneg (hP.1 x p.1) (hQ.1 p.1 p.2)) (hP.2 x) ?_
      intro z
      have h := (hQ.2 z).mul_left (P x z)
      rwa [mul_one] at h
    exact (Equiv.sigmaEquivProd S S).hasSum_iff.mp hs
  have hswap : HasSum (fun p : Σ _ : S, S => P x p.2 * Q p.2 p.1) 1 := by
    let e : (Σ _ : S, S) ≃ (S × S) :=
      { toFun := fun p => (p.2, p.1)
        invFun := fun p => ⟨p.2, p.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact (e.hasSum_iff).mpr hprod
  exact hswap.sigma fun y => (compK_summable hP hQ x y).hasSum

lemma idK_stochastic {S : Type*} [Countable S] [DecidableEq S] :
    IsStochasticC (idK : S → S → ℝ) := by
  refine ⟨fun x y => by unfold idK; split_ifs <;> norm_num, fun x => ?_⟩
  unfold idK
  convert hasSum_ite_eq x (1 : ℝ) using 1
  funext y; split_ifs <;> rfl

lemma foldl_compK_stochastic_and_pos {S : Type*} [Countable S] [DecidableEq S] {α : Type*}
    (step : α → S → S → ℝ) (hstep : ∀ a, IsStochasticC (step a))
    (K₀ : S → S → ℝ) (hK₀ : IsStochasticC K₀) :
    ∀ l : List α,
      IsStochasticC (l.foldl (fun K a => compK K (step a)) K₀) ∧
      ∀ (x y : S) (mid : Fin (l.length + 1) → S),
        0 < K₀ x (mid 0) →
        (∀ i : Fin l.length, 0 < step (l[i.1]) (mid i.castSucc) (mid i.succ)) →
        mid (Fin.last l.length) = y →
        0 < l.foldl (fun K a => compK K (step a)) K₀ x y := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨hK₀, fun x y mid h0 _ hlast => ?_⟩
    simpa [← hlast] using h0
  | append_singleton l a ih =>
    rw [List.foldl_concat]
    refine ⟨compK_stochastic ih.1 (hstep a), fun x y mid h0 hsteps hlast => ?_⟩
    let mid' : Fin (l.length + 1) → S := fun i => mid (i.castLT (by simp))
    have h0' : 0 < K₀ x (mid' 0) := h0
    have hsteps' : ∀ i : Fin l.length, 0 < step l[i.1] (mid' i.castSucc) (mid' i.succ) := by
      intro i
      have hi : i.1 < (l ++ [a]).length := by simp
      have h := hsteps ⟨i.1, hi⟩
      have hget : (l ++ [a])[i.1]'hi = l[i.1] := List.getElem_append_left i.2
      rw [hget] at h
      exact h
    have hprev : 0 < l.foldl (fun K a => compK K (step a)) K₀ x (mid' (Fin.last l.length)) :=
      ih.2 x (mid' (Fin.last l.length)) mid' h0' hsteps' rfl
    have hlen : l.length < (l ++ [a]).length := by simp
    have hlast_step : 0 < step a (mid' (Fin.last l.length)) y := by
      have h := hsteps ⟨l.length, hlen⟩
      have hget : (l ++ [a])[l.length]'hlen = a := by simp
      rw [hget] at h
      have heq2 : (⟨l.length, hlen⟩ : Fin (l ++ [a]).length).succ = Fin.last (l ++ [a]).length := by
        ext; simp
      rw [heq2, hlast] at h
      exact h
    exact compK_pos_of_pos ih.1 (hstep a) hprev hlast_step

lemma pathKernel_pos {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) (d : Fin D)
    {x y : C.State} (h2 : y.2 = x.2) (hAg : x.1.AgreesOff d y.1) :
    0 < pathKernel H C d x y := by
  unfold pathKernel
  rw [if_pos ⟨h2, hAg⟩]
  have hpc := path_conditional H C x.2 d x.1
  exact div_pos (hpc.1 y.1) hpc.2.2.1

lemma levelKernel_pos {V D : ℕ} (H : Hyper) (C : Corpus V D) (s₀ : C.Site)
    {x y : C.State} (h1 : y.1 = x.1)
    (h2 : ∀ s : C.Site, s ≠ s₀ → y.2 s.1 s.2 = x.2 s.1 s.2) :
    0 < levelKernel H C s₀ x y := by
  unfold levelKernel
  rw [if_pos ⟨h1, h2⟩]
  have hlc := level_conditional H C x s₀
  exact div_pos (hlc.1 _) hlc.2.2.1

lemma docKernel_stochastic_and_pos {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) (d : Fin D) :
    IsStochasticC (docKernel H C d) ∧
    ∀ {x y : C.State}, x.1.AgreesOff d y.1 → (∀ e : Fin D, e ≠ d → y.2 e = x.2 e) →
      0 < docKernel H C d x y := by
  have hinv := sweep_invariant H C
  have hf := foldl_compK_stochastic_and_pos
    (fun n => levelKernel H C ⟨d, n⟩) (fun n => (hinv.2.1 ⟨d, n⟩).1)
    (pathKernel H C d) (hinv.1 d).1 (List.finRange (C.N d))
  refine ⟨hf.1, fun {x y} hAg hlev => ?_⟩
  let l := List.finRange (C.N d)
  let mid : Fin (l.length + 1) → C.State := fun i =>
    (y.1, fun e n => if e = d ∧ n.1 < i.1 then y.2 e n else x.2 e n)
  refine hf.2 x y mid ?_ ?_ ?_
  · refine pathKernel_pos H C d ?_ hAg
    funext e n
    simp [mid]
  · intro i
    refine levelKernel_pos H C ⟨d, l[i.1]⟩ rfl fun s hs => ?_
    by_cases hed : s.1 = d
    · rcases s with ⟨e, n⟩
      dsimp only at hed ⊢
      subst hed
      have hne_n : n.1 ≠ i.1 := by
        intro heq
        apply hs
        ext
        · rfl
        · exact heq_of_eq (Fin.ext (by simp [l, heq]))
      have hiff : n.1 < i.1 + 1 ↔ n.1 < i.1 := by omega
      simp [mid, hiff]
    · simp [mid, hed]
  · refine Prod.ext rfl ?_
    funext e n
    by_cases hed : e = d
    · subst hed
      simp [mid, l]
    · simp [mid, hed, hlev e hed]

/-- The flat tree where all tourists sit at the root (level 0) and are separated at all levels `≥ 1`. -/
def flatTree (D : ℕ) : NestedCRP.Tree D where
  part ℓ := if ℓ = 0 then ⊤ else ⊥
  root := by simp
  antitone := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  separated := ⟨1, by simp⟩

def sepPrefixSetoid {D : ℕ} (T : NestedCRP.Tree D) (k ℓ : ℕ) : Setoid (Fin D) where
  r a b := a = b ∨ (k ≤ a.1 ∧ k ≤ b.1 ∧ T.Rel ℓ a b)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨ha, hb, hab⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, (T.part ℓ).symm hab⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, (T.part ℓ).trans hab hbc⟩ }

/-- Tree where tourists with index `< k` are separated at levels `≥ 1`, while tourists `≥ k`
retain their relations from `T`. -/
def sepPrefix {D : ℕ} (T : NestedCRP.Tree D) (k : ℕ) : NestedCRP.Tree D where
  part ℓ := if ℓ = 0 then ⊤ else sepPrefixSetoid T k ℓ
  root := by simp
  antitone := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      rintro x y (rfl | ⟨hx, hy, hxy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hy, T.antitone hab hxy⟩
  separated := by
    refine ⟨max 1 T.sepLevel, le_bot_iff.mp fun a b hab => ?_⟩
    have h0 : max 1 T.sepLevel ≠ 0 := by omega
    have hpart : (if max 1 T.sepLevel = 0 then ⊤ else sepPrefixSetoid T k (max 1 T.sepLevel)) =
        sepPrefixSetoid T k (max 1 T.sepLevel) := if_neg h0
    rw [hpart] at hab
    rcases hab with rfl | ⟨_, _, hrel⟩
    · rfl
    · have hbot : T.part (max 1 T.sepLevel) = ⊥ :=
        le_bot_iff.mp ((T.antitone (le_max_right 1 T.sepLevel)).trans (Nat.find_spec T.separated).le)
      change (T.part (max 1 T.sepLevel)).r a b at hrel
      rw [hbot] at hrel
      exact hrel

lemma sepPrefix_rel_of_ne_zero {D : ℕ} (T : NestedCRP.Tree D) (k : ℕ) {ℓ : ℕ} (h0 : ℓ ≠ 0)
    (a b : Fin D) :
    (sepPrefix T k).Rel ℓ a b ↔ a = b ∨ (k ≤ a.1 ∧ k ≤ b.1 ∧ T.Rel ℓ a b) := by
  have hpart : (sepPrefix T k).part ℓ = sepPrefixSetoid T k ℓ := by simp [sepPrefix, h0]
  change ((sepPrefix T k).part ℓ).r a b ↔ _
  rw [hpart]; rfl

lemma flatTree_rel_of_ne_zero {D : ℕ} {ℓ : ℕ} (h0 : ℓ ≠ 0) (a b : Fin D) :
    (flatTree D).Rel ℓ a b ↔ a = b := by
  have hpart : (flatTree D).part ℓ = ⊥ := by simp [flatTree, h0]
  change ((flatTree D).part ℓ).r a b ↔ _
  rw [hpart]; rfl

lemma sepPrefix_zero {D : ℕ} (T : NestedCRP.Tree D) : sepPrefix T 0 = T := by
  apply Tree.ext
  funext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [(sepPrefix T 0).root, T.root]
  · apply Setoid.ext
    intro a b
    change (sepPrefix T 0).Rel ℓ a b ↔ T.Rel ℓ a b
    rw [sepPrefix_rel_of_ne_zero T 0 h0]
    constructor
    · rintro (rfl | ⟨_, _, h⟩)
      · exact (T.part ℓ).refl a
      · exact h
    · intro h
      exact Or.inr ⟨Nat.zero_le _, Nat.zero_le _, h⟩

lemma sepPrefix_D {D : ℕ} (T : NestedCRP.Tree D) : sepPrefix T D = flatTree D := by
  apply Tree.ext
  funext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [(sepPrefix T D).root, (flatTree D).root]
  · apply Setoid.ext
    intro a b
    change (sepPrefix T D).Rel ℓ a b ↔ (flatTree D).Rel ℓ a b
    rw [sepPrefix_rel_of_ne_zero T D h0, flatTree_rel_of_ne_zero h0]
    have ha : ¬ D ≤ a.1 := not_le.mpr a.2
    simp [ha]

lemma sepPrefix_agreesOff {D : ℕ} (T : NestedCRP.Tree D) (i : Fin D) :
    (sepPrefix T i.1).AgreesOff i (sepPrefix T (i.1 + 1)) := by
  intro ℓ a b ha hb
  by_cases h0 : ℓ = 0
  · subst h0
    change ((sepPrefix T i.1).part 0).r a b ↔ ((sepPrefix T (i.1 + 1)).part 0).r a b
    rw [(sepPrefix T i.1).root, (sepPrefix T (i.1 + 1)).root]
  · rw [sepPrefix_rel_of_ne_zero T i.1 h0, sepPrefix_rel_of_ne_zero T (i.1 + 1) h0]
    have hane : a.1 ≠ i.1 := fun h => ha (Fin.ext h)
    have hbne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
    have hia : i.1 ≤ a.1 ↔ i.1 + 1 ≤ a.1 := by omega
    have hib : i.1 ≤ b.1 ↔ i.1 + 1 ≤ b.1 := by omega
    rw [hia, hib]

def buildPrefixSetoid {D : ℕ} (T : NestedCRP.Tree D) (k ℓ : ℕ) : Setoid (Fin D) where
  r a b := a = b ∨ (a.1 < k ∧ b.1 < k ∧ T.Rel ℓ a b)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨ha, hb, hab⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, (T.part ℓ).symm hab⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, (T.part ℓ).trans hab hbc⟩ }

/-- Tree where tourists with index `< k` have their relations from `T`, while tourists `≥ k`
are separated at levels `≥ 1`. -/
def buildPrefix {D : ℕ} (T : NestedCRP.Tree D) (k : ℕ) : NestedCRP.Tree D where
  part ℓ := if ℓ = 0 then ⊤ else buildPrefixSetoid T k ℓ
  root := by simp
  antitone := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      rintro x y (rfl | ⟨hx, hy, hxy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hy, T.antitone hab hxy⟩
  separated := by
    refine ⟨max 1 T.sepLevel, le_bot_iff.mp fun a b hab => ?_⟩
    have h0 : max 1 T.sepLevel ≠ 0 := by omega
    have hpart : (if max 1 T.sepLevel = 0 then ⊤ else buildPrefixSetoid T k (max 1 T.sepLevel)) =
        buildPrefixSetoid T k (max 1 T.sepLevel) := if_neg h0
    rw [hpart] at hab
    rcases hab with rfl | ⟨_, _, hrel⟩
    · rfl
    · have hbot : T.part (max 1 T.sepLevel) = ⊥ :=
        le_bot_iff.mp ((T.antitone (le_max_right 1 T.sepLevel)).trans (Nat.find_spec T.separated).le)
      change (T.part (max 1 T.sepLevel)).r a b at hrel
      rw [hbot] at hrel
      exact hrel

lemma buildPrefix_rel_of_ne_zero {D : ℕ} (T : NestedCRP.Tree D) (k : ℕ) {ℓ : ℕ} (h0 : ℓ ≠ 0)
    (a b : Fin D) :
    (buildPrefix T k).Rel ℓ a b ↔ a = b ∨ (a.1 < k ∧ b.1 < k ∧ T.Rel ℓ a b) := by
  have hpart : (buildPrefix T k).part ℓ = buildPrefixSetoid T k ℓ := by simp [buildPrefix, h0]
  change ((buildPrefix T k).part ℓ).r a b ↔ _
  rw [hpart]; rfl

lemma buildPrefix_zero {D : ℕ} (T : NestedCRP.Tree D) : buildPrefix T 0 = flatTree D := by
  apply Tree.ext
  funext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [(buildPrefix T 0).root, (flatTree D).root]
  · apply Setoid.ext
    intro a b
    change (buildPrefix T 0).Rel ℓ a b ↔ (flatTree D).Rel ℓ a b
    rw [buildPrefix_rel_of_ne_zero T 0 h0, flatTree_rel_of_ne_zero h0]
    simp

lemma buildPrefix_D {D : ℕ} (T : NestedCRP.Tree D) : buildPrefix T D = T := by
  apply Tree.ext
  funext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [(buildPrefix T D).root, T.root]
  · apply Setoid.ext
    intro a b
    change (buildPrefix T D).Rel ℓ a b ↔ T.Rel ℓ a b
    rw [buildPrefix_rel_of_ne_zero T D h0]
    constructor
    · rintro (rfl | ⟨_, _, h⟩)
      · exact (T.part ℓ).refl a
      · exact h
    · intro h
      exact Or.inr ⟨a.2, b.2, h⟩

lemma buildPrefix_agreesOff {D : ℕ} (T : NestedCRP.Tree D) (i : Fin D) :
    (buildPrefix T i.1).AgreesOff i (buildPrefix T (i.1 + 1)) := by
  intro ℓ a b ha hb
  by_cases h0 : ℓ = 0
  · subst h0
    change ((buildPrefix T i.1).part 0).r a b ↔ ((buildPrefix T (i.1 + 1)).part 0).r a b
    rw [(buildPrefix T i.1).root, (buildPrefix T (i.1 + 1)).root]
  · rw [buildPrefix_rel_of_ne_zero T i.1 h0, buildPrefix_rel_of_ne_zero T (i.1 + 1) h0]
    have hane : a.1 ≠ i.1 := fun h => ha (Fin.ext h)
    have hbne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
    have hia : a.1 < i.1 ↔ a.1 < i.1 + 1 := by omega
    have hib : b.1 < i.1 ↔ b.1 < i.1 + 1 := by omega
    rw [hia, hib]

lemma sweep_pos_self {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) (x : C.State) :
    0 < sweep H C x x := by
  have hf := foldl_compK_stochastic_and_pos
    (docKernel H C) (fun d => (docKernel_stochastic_and_pos H C d).1)
    idK idK_stochastic (List.finRange D)
  refine hf.2 x x (fun _ => x) (by simp [idK]) (fun i => ?_) rfl
  exact (docKernel_stochastic_and_pos H C _).2 (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => rfl)

lemma sweep_pos_to_flat {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) (x : C.State) :
    0 < sweep H C x (flatTree D, x.2) := by
  let l := List.finRange D
  have hf := foldl_compK_stochastic_and_pos
    (docKernel H C) (fun d => (docKernel_stochastic_and_pos H C d).1)
    idK idK_stochastic l
  let mid : Fin (l.length + 1) → C.State := fun i => (sepPrefix x.1 i.1, x.2)
  refine hf.2 x (flatTree D, x.2) mid ?_ ?_ ?_
  · have h0 : mid 0 = x := Prod.ext (sepPrefix_zero x.1) rfl
    rw [h0]; simp [idK]
  · intro i
    have hi : i.1 < D := by simpa [l] using i.2
    have hget : l[i.1] = ⟨i.1, hi⟩ := by apply Fin.ext; simp [l]
    rw [hget]
    exact (docKernel_stochastic_and_pos H C _).2
      (sepPrefix_agreesOff x.1 ⟨i.1, hi⟩) (fun _ _ => rfl)
  · refine Prod.ext ?_ rfl
    change sepPrefix x.1 l.length = flatTree D
    simpa [l] using sepPrefix_D x.1

lemma sweep_pos_from_flat {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D)
    (z₀ : C.Levels) (y : C.State) :
    0 < sweep H C (flatTree D, z₀) y := by
  let l := List.finRange D
  have hf := foldl_compK_stochastic_and_pos
    (docKernel H C) (fun d => (docKernel_stochastic_and_pos H C d).1)
    idK idK_stochastic l
  let mid : Fin (l.length + 1) → C.State := fun i =>
    (buildPrefix y.1 i.1, fun e => if e.1 < i.1 then y.2 e else z₀ e)
  refine hf.2 (flatTree D, z₀) y mid ?_ ?_ ?_
  · have h0 : mid 0 = (flatTree D, z₀) := by
      refine Prod.ext (buildPrefix_zero y.1) ?_
      funext e; simp [mid]
    rw [h0]; simp [idK]
  · intro i
    have hi : i.1 < D := by simpa [l] using i.2
    have hget : l[i.1] = ⟨i.1, hi⟩ := by apply Fin.ext; simp [l]
    rw [hget]
    refine (docKernel_stochastic_and_pos H C ⟨i.1, hi⟩).2
      (buildPrefix_agreesOff y.1 ⟨i.1, hi⟩) fun e he => ?_
    have hne : e.1 ≠ i.1 := fun h => he (Fin.ext h)
    have hiff : e.1 < i.1 + 1 ↔ e.1 < i.1 := by omega
    simp [mid, hiff]
  · refine Prod.ext ?_ ?_
    · change buildPrefix y.1 l.length = y.1
      simpa [l] using buildPrefix_D y.1
    · funext e
      have hlt : e.1 < l.length := by simp [l]
      simp [mid, hlt]

lemma stepPow_one {S : Type*} [Countable S] [DecidableEq S] (P : S → S → ℝ) (x y : S) :
    stepPow P 1 x y = P x y := by
  simp only [stepPow]
  have hfn : (fun z => (if z = x then (1 : ℝ) else 0) * P z y) =
      fun z => if z = x then P x y else 0 := by
    funext z
    by_cases h : z = x
    · subst h; simp
    · simp [h]
  rw [hfn, tsum_ite_eq]

lemma stepPow_two {S : Type*} [Countable S] [DecidableEq S] (P : S → S → ℝ) (x y : S) :
    stepPow P 2 x y = compK P P x y := by
  change (∑' z, stepPow P 1 x z * P z y) = ∑' z, P x z * P z y
  congr 1; funext z
  rw [stepPow_one]

end NestedCRPSolM13

theorem solution {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) :
    IrreducibleC (sweep H C) ∧ AperiodicC (sweep H C) := by
  have hstoch : IsStochasticC (sweep H C) := (sweep_invariant H C).2.2.1
  constructor
  · intro x y
    refine ⟨2, ?_⟩
    rw [NestedCRPSolM13.stepPow_two]
    exact NestedCRPSolM13.compK_pos_of_pos hstoch hstoch
      (NestedCRPSolM13.sweep_pos_to_flat H C x)
      (NestedCRPSolM13.sweep_pos_from_flat H C x.2 y)
  · intro x
    unfold periodC
    have hself : 0 < stepPow (sweep H C) 1 x x := by
      rw [NestedCRPSolM13.stepPow_one]
      exact NestedCRPSolM13.sweep_pos_self H C x
    have hset : {d : ℕ | ∀ t : ℕ, 1 ≤ t → 0 < stepPow (sweep H C) t x x → d ∣ t} = {1} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hd
        exact Nat.dvd_one.mp (hd 1 le_rfl hself)
      · rintro rfl t _ _
        exact one_dvd t
    rw [hset, csSup_singleton]
