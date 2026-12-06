-- Prove2me | solution 1 for DworczakDACC.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:21:10.591825+00:00
-- url     : https://prove2.me/submissions/13af38bd-8c7e-4970-bacb-fc222a09dce4

import Mathlib
import Definitions.hex_c6.hex_cd.Def_RuralHospitals_Market
import Definitions.hex_89.hex_77.Def_DworczakDACC_State
import Definitions.hex_5f.hex_65.Def_DworczakDACC_Stopped
import Definitions.hex_c4.hex_97.Def_DworczakDACC_run

set_option linter.unusedSectionVars false

namespace DworczakDACC.BudgetInv

open RuralHospitals DworczakDACC

variable {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

def Inv (s : State D H) : Prop :=
  ∀ d h, (h ∈ s.budM d ∨ d ∈ s.budW h) ∧ (s.mateM d = some h → h ∈ s.budM d ∧ d ∈ s.budW h) ∧
    (s.mateM d = some h ↔ s.mateW h = some d)

lemma bestM_mem (Mk : Market D H) (d : D) (B : Finset H) (h : H) (hb : bestM Mk d B = some h) :
    h ∈ B := by
  unfold bestM at hb
  have := Finset.choose_mem _ _ (by
      obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (insert none (B.image some)) (Mk.docRank d)
        ⟨none, Finset.mem_insert_self _ _⟩
      refine ⟨o, ⟨ho, hmin⟩, ?_⟩
      rintro o' ⟨ho', hmin'⟩
      exact Mk.docRank_injective d (le_antisymm (hmin' o ho) (hmin o' ho')))
  rw [hb] at this
  simpa using this

lemma bestW_mem (Mk : Market D H) (h : H) (B : Finset D) (d : D) (hb : bestW Mk h B = some d) :
    d ∈ B := by
  unfold bestW at hb
  have := Finset.choose_mem _ _ (by
      obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (insert none (B.image some)) (Mk.hospRank h)
        ⟨none, Finset.mem_insert_self _ _⟩
      refine ⟨o, ⟨ho, hmin⟩, ?_⟩
      rintro o' ⟨ho', hmin'⟩
      exact Mk.hospRank_injective h (le_antisymm (hmin' o ho) (hmin o' ho')))
  rw [hb] at this
  simpa using this

lemma inv_init : Inv (State.init D H) := by
  intro d h; simp [State.init]

/-- Unmatch `d`–`h`, erasing `d` from `B_h`. -/
lemma inv_unmatchW (t : State D H) (d : D) (h : H) (hI : Inv t) (hm : t.mateM d = some h) :
    Inv { t with budW := Function.update t.budW h ((t.budW h).erase d)
                 mateM := Function.update t.mateM d none
                 mateW := Function.update t.mateW h none } := by
  intro x y
  have hh := (hI d h).2.1 hm
  have hw : t.mateW h = some d := ((hI d h).2.2).1 hm
  obtain ⟨h1, h2, h3⟩ := hI x y
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

/-- Unmatch `d`–`h`, erasing `h` from `B_d`. -/
lemma inv_unmatchM (t : State D H) (d : D) (h : H) (hI : Inv t) (hm : t.mateW h = some d) :
    Inv { t with budM := Function.update t.budM d ((t.budM d).erase h)
                 mateM := Function.update t.mateM d none
                 mateW := Function.update t.mateW h none } := by
  intro x y
  have hm' : t.mateM d = some h := ((hI d h).2.2).2 hm
  have hh := (hI d h).2.1 hm'
  obtain ⟨h1, h2, h3⟩ := hI x y
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

def bA (d : D) (t : State D H) : State D H × List (D ⊕ H) :=
  match t.mateM d with
  | none => (t, [])
  | some h' =>
    ({ t with
        budW := Function.update t.budW h' ((t.budW h').erase d)
        mateM := Function.update t.mateM d none
        mateW := Function.update t.mateW h' none },
      if d ∈ t.appW h' then [Sum.inr h'] else [])

def bB (h : H) (t : State D H) : State D H × List (D ⊕ H) :=
  match t.mateW h with
  | none => (t, [])
  | some d' =>
    ({ t with
        budM := Function.update t.budM d' ((t.budM d').erase h)
        mateM := Function.update t.mateM d' none
        mateW := Function.update t.mateW h none },
      if h ∈ t.appM d' then [Sum.inl d'] else [])

def Pre (d : D) (h : H) (t : State D H) : Prop :=
  Inv t ∧ h ∈ t.budM d ∧ d ∈ t.budW h ∧ t.mateM d ≠ some h

lemma bA_pre (d : D) (h : H) (t : State D H) (hp : Pre d h t) :
    Pre d h (bA d t).1 ∧ (bA d t).1.mateM d = none ∧ (bA d t).1.mateW h = t.mateW h := by
  obtain ⟨hI, h1, h2, h3⟩ := hp
  unfold bA
  split
  · exact ⟨⟨hI, h1, h2, h3⟩, by assumption, rfl⟩
  rename_i h' hm
  have hne : h' ≠ h := by rintro rfl; exact h3 hm
  refine ⟨⟨inv_unmatchW t d h' hI hm, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Function.update_apply, hne.symm, h1, h2]

lemma bB_pre (d : D) (h : H) (t : State D H) (hp : Pre d h t) :
    Pre d h (bB h t).1 ∧ (bB h t).1.mateW h = none ∧ (bB h t).1.mateM d = t.mateM d := by
  obtain ⟨hI, h1, h2, h3⟩ := hp
  unfold bB
  split
  · exact ⟨⟨hI, h1, h2, h3⟩, by assumption, rfl⟩
  rename_i d' hm
  have hne : d' ≠ d := by
    rintro rfl; exact h3 (((hI d' h).2.2).2 hm)
  refine ⟨⟨inv_unmatchM t d' h hI hm, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Function.update_apply, hne.symm, h1, h2, h3]

lemma inv_match (d : D) (h : H) (t : State D H) (hp : Pre d h t) (hd : t.mateM d = none)
    (hh : t.mateW h = none) :
    Inv { t with mateM := Function.update t.mateM d (some h)
                 mateW := Function.update t.mateW h (some d) } := by
  obtain ⟨hI, h1, h2, -⟩ := hp
  intro x y
  obtain ⟨g1, g2, g3⟩ := hI x y
  have k1 := (hI d y).2.2
  have k2 := (hI x h).2.2
  simp only [Function.update_apply]
  by_cases hx : x = d <;> by_cases hy : y = h <;> subst_vars <;> simp_all
  all_goals grind

lemma inv_blocks (d : D) (h : H) (t : State D H) (hp : Pre d h t) (ab : Bool) :
    Inv (let r₁ := if ab then bA d t else bB h t
         let r₂ := if ab then bB h r₁.1 else bA d r₁.1
         ({ r₂.1 with
            mateM := Function.update r₂.1.mateM d (some h)
            mateW := Function.update r₂.1.mateW h (some d) }, r₂.2 ++ r₁.2)).1 := by
  cases ab
  · obtain ⟨p1, e1, -⟩ := bB_pre d h t hp
    obtain ⟨p2, e2, e3⟩ := bA_pre d h _ p1
    exact inv_match d h _ p2 e2 (e3.trans e1)
  · obtain ⟨p1, e1, -⟩ := bA_pre d h t hp
    obtain ⟨p2, e2, e3⟩ := bB_pre d h _ p1
    exact inv_match d h _ p2 (e3.trans e1) e2

lemma inv_applies_inl (Mk : Market D H) (ab : Bool) (d : D) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab (Sum.inl d) s).1 := by
  rcases hb : bestM Mk d (s.budM d) with _ | h0
  · simp only [applies, hb]; exact hI
  have hmem := bestM_mem Mk d _ h0 hb
  by_cases hne : s.mateM d = some h0
  · simp only [applies, hb, hne, if_true]; exact hI
  by_cases hacc : Mk.hospRank h0 (some d) < Mk.hospRank h0 (s.mateW h0)
  · have key := inv_blocks d h0
      { s with
          appW := Function.update s.appW h0 (insert d (s.appW h0))
          budW := Function.update s.budW h0 (insert d (s.budW h0)) }
      ⟨fun x y => ?_, hmem, by simp, hne⟩ ab
    · simp only [applies, hb, hne, if_false]
      rw [if_pos hacc]
      exact key
    · obtain ⟨g1, g2, g3⟩ := hI x y
      refine ⟨?_, ?_, g3⟩
      · rcases g1 with g | g
        · exact Or.inl g
        · right; simp only [Function.update_apply]; split_ifs <;> simp_all
      · intro hm; obtain ⟨a, b⟩ := g2 hm
        refine ⟨a, ?_⟩; simp only [Function.update_apply]; split_ifs <;> simp_all
  · simp only [applies, hb, hne, if_false]
    rw [if_neg hacc]
    intro x y
    obtain ⟨g1, g2, g3⟩ := hI x y
    dsimp only
    refine ⟨?_, ?_, g3⟩ <;> simp only [Function.update_apply] <;> grind

lemma inv_applies_inr (Mk : Market D H) (ab : Bool) (h : H) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab (Sum.inr h) s).1 := by
  rcases hb : bestW Mk h (s.budW h) with _ | d0
  · simp only [applies, hb]; exact hI
  have hmem := bestW_mem Mk h _ d0 hb
  by_cases hne : s.mateW h = some d0
  · simp only [applies, hb, hne, if_true]; exact hI
  have hne' : s.mateM d0 ≠ some h := fun e => hne (((hI d0 h).2.2).1 e)
  by_cases hacc : Mk.docRank d0 (some h) < Mk.docRank d0 (s.mateM d0)
  · have hp : Pre d0 h
        { s with
            appM := Function.update s.appM d0 (insert h (s.appM d0))
            budM := Function.update s.budM d0 (insert h (s.budM d0)) } := by
      refine ⟨fun x y => ?_, by simp, hmem, hne'⟩
      obtain ⟨g1, g2, g3⟩ := hI x y
      refine ⟨?_, ?_, g3⟩
      · rcases g1 with g | g
        · left; simp only [Function.update_apply]; split_ifs <;> simp_all
        · exact Or.inr g
      · intro hm; obtain ⟨a, b⟩ := g2 hm
        refine ⟨?_, b⟩; simp only [Function.update_apply]; split_ifs <;> simp_all
    simp only [applies, hb, hne, if_false]
    rw [if_pos hacc]
    cases ab
    · exact inv_blocks d0 h _ hp true
    · exact inv_blocks d0 h _ hp false
  · simp only [applies, hb, hne, if_false]
    rw [if_neg hacc]
    intro x y
    obtain ⟨g1, g2, g3⟩ := hI x y
    dsimp only
    refine ⟨?_, ?_, g3⟩ <;> simp only [Function.update_apply] <;> grind

lemma inv_applies (Mk : Market D H) (ab : Bool) (i : D ⊕ H) (s : State D H) (hI : Inv s) :
    Inv (applies Mk ab i s).1 := by
  rcases i with d | h
  · exact inv_applies_inl Mk ab d s hI
  · exact inv_applies_inr Mk ab h s hI

lemma inv_step (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ab : Bool) (s : State D H) (hI : Inv s) :
    Inv (step Mk Φ ab s) := by
  unfold step
  split_ifs
  · exact hI
  split
  · exact inv_applies Mk ab _ s hI
  · exact inv_applies Mk ab _ s hI

lemma inv_run (Mk : Market D H) (Φ : ℕ → D ⊕ H) (ord : ℕ → Bool) (t : ℕ) :
    Inv (run Mk Φ ord t) := by
  induction t with
  | zero => exact inv_init
  | succ n ih => exact inv_step Mk Φ (ord n) _ ih

end DworczakDACC.BudgetInv

namespace DworczakDACC.Claim1

open RuralHospitals DworczakDACC

variable {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]

lemma bestM_le (Mk : Market D H) (d : D) (B : Finset H) :
    ∀ o' ∈ insert none (B.image some), Mk.docRank d (bestM Mk d B) ≤ Mk.docRank d o' := by
  unfold bestM
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.docRank d o ≤ Mk.docRank d o') _ _

lemma bestW_le (Mk : Market D H) (h : H) (B : Finset D) :
    ∀ o' ∈ insert none (B.image some), Mk.hospRank h (bestW Mk h B) ≤ Mk.hospRank h o' := by
  unfold bestW
  exact Finset.choose_property
    (fun o => ∀ o' ∈ insert none (B.image some), Mk.hospRank h o ≤ Mk.hospRank h o') _ _

lemma stable_of_stopped (Mk : Market D H) (hcap : ∀ h, Mk.capacity h = 1) (s : State D H)
    (hI : BudgetInv.Inv s) (hstop : Stopped Mk s) : Mk.IsStable s.mateM := by
  obtain ⟨hsM, hsW⟩ := hstop
  have hass : ∀ h d, d ∈ assigned s.mateM h ↔ s.mateW h = some d := fun h d => by
    simp [assigned, (hI d h).2.2]
  refine ⟨fun h => ?_, ⟨fun d => ?_, fun d h hm => ?_⟩, fun d h hb => ?_⟩
  · rw [hcap]
    rcases hw : s.mateW h with _ | d0
    · have : assigned s.mateM h = ∅ := by
        ext d; simp [hass, hw]
      simp [this]
    · have : assigned s.mateM h = {d0} := by
        ext d; simp [hass, hw, eq_comm]
      simp [this]
  · exact (hsM d).trans (bestM_le Mk d _ none (Finset.mem_insert_self _ _))
  · have hw : s.mateW h = some d := ((hI d h).2.2).1 hm
    have hb := ((hI d h).2.1 hm).2
    have h1 := hsW h
    rw [hw] at h1
    have h2 := bestW_le Mk h (s.budW h) none (Finset.mem_insert_self _ _)
    have hne : Mk.hospRank h (some d) ≠ Mk.hospRank h none :=
      fun e => by simpa using Mk.hospRank_injective h e
    omega
  · obtain ⟨hd, hacc, hcase⟩ := hb
    have hdW : d ∈ s.budW h := by
      rcases (hI d h).1 with hm | hm
      · exfalso
        have := bestM_le Mk d (s.budM d) (some h) (by simp [hm])
        have := hsM d
        omega
      · exact hm
    have hle : Mk.hospRank h (s.mateW h) ≤ Mk.hospRank h (some d) :=
      (hsW h).trans (bestW_le Mk h _ (some d) (by simp [hdW]))
    rw [hcap] at hcase
    rcases hcase with hc | ⟨d', hd', hlt⟩
    · have hnone : s.mateW h = none := by
        rcases hw : s.mateW h with _ | d0
        · rfl
        · exfalso
          have hmem : d0 ∈ assigned s.mateM h := (hass h d0).2 hw
          have h0 : (assigned s.mateM h).card = 0 := by omega
          rw [Finset.card_eq_zero] at h0
          rw [h0] at hmem
          simp at hmem
      rw [hnone] at hle
      omega
    · rw [(hass h d').1 hd'] at hle
      omega

end DworczakDACC.Claim1

open RuralHospitals DworczakDACC in
theorem solution {D H : Type*} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (Mk : Market D H) (hcap : ∀ h, Mk.capacity h = 1) (Φ : ℕ → D ⊕ H)
    (ord : ℕ → Bool) (t : ℕ) (hstop : Stopped Mk (run Mk Φ ord t)) :
    Mk.IsStable (run Mk Φ ord t).mateM :=
  DworczakDACC.Claim1.stable_of_stopped Mk hcap _ (DworczakDACC.BudgetInv.inv_run Mk Φ ord t)
    hstop
