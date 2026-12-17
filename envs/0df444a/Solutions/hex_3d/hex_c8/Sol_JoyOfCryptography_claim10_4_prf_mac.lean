-- Prove2me | solution 1 for JoyOfCryptography.claim10_4_prf_mac
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T17:28:57.348484+00:00
-- url     : https://prove2.me/submissions/d32d488a-8c31-41c1-9f35-f0b62e53aa6f

import Mathlib
import Definitions.hex_c2.hex_d7.Def_JoyOfCryptography

namespace JoyOfCryptography

open CityEtM CitySE

/-! ## Finite-probability helpers (same convention as `CityEtM.prob`) -/

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 3
  ext
  simp

lemma prob_congr_event {Ω : Type*} [Fintype Ω] (E F : Ω → Prop)
    (h : ∀ w, E w ↔ F w) : prob E = prob F := by
  classical
  unfold prob
  have hf : Finset.univ.filter E = Finset.univ.filter F := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h w
  rw [hf]

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w => by simpa using h w)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h : ∀ w, E w → F w ∨ B w) : prob E - prob F ≤ prob B := by
  have := (prob_mono _ _ h).trans (prob_or_le F B)
  linarith

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h1 : ∀ w, E w → F w ∨ B w) (h2 : ∀ w, F w → E w ∨ B w) :
    |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E B h2; linarith
  · exact prob_sub_le E F B h1

lemma prob_prod_le {X Y : Type*} [Fintype X] [Fintype Y] (E : X → Y → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ x, prob (E x) ≤ c) : prob (fun w : X × Y => E w.1 w.2) ≤ c := by
  classical
  rcases isEmpty_or_nonempty (X × Y) with hXY | hXY
  · have h0 : prob (fun w : X × Y => E w.1 w.2) = 0 := by
      rw [prob_eq_card]; simp
    rw [h0]; exact hc
  · obtain ⟨⟨x0, y0⟩⟩ := hXY
    rw [prob_eq_card]
    have hY : (0 : ℝ) < Fintype.card Y := by
      have : Nonempty Y := ⟨y0⟩; exact_mod_cast Fintype.card_pos
    have hX : (0 : ℝ) < Fintype.card X := by
      have : Nonempty X := ⟨x0⟩; exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
    have hx : ∀ x, ((Finset.univ.filter (E x)).card : ℝ) ≤ c * Fintype.card Y := by
      intro x
      have hx' := h x
      rw [prob_eq_card, div_le_iff₀ hY] at hx'
      linarith
    have hcard : (Finset.univ.filter (fun w : X × Y => E w.1 w.2)).card =
        ∑ x : X, (Finset.univ.filter (E x)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hcard]; push_cast
    calc (∑ x : X, ((Finset.univ.filter (E x)).card : ℝ)) ≤
          ∑ _x : X, c * Fintype.card Y :=
          Finset.sum_le_sum (fun x _ => hx x)
      _ = c * (Fintype.card X * Fintype.card Y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


/-! ## Hybrid executions and the critical fresh guess -/

/-- Output of a fixed computation tree against the hybrid oracle `hyb h` from state `(s,T)`,
as a function of the uniform function `U : D → R`. -/
def hybDetOut {D R : Type} [DecidableEq D] [DecidableEq R] (h : ℕ) (U : D → R)
    (s : ℕ) (T : Finset D) (c : OComp (Query D R) (Reply R) Bool) : Bool :=
  (c.run (hybOracle h U) (s, T)).1

/-- First fresh guess made when the guess counter reaches `h+1` along a hybrid-`h`
execution. Stops (returns `none`) once this critical guess is on an already revealed message
or the counter has already passed `h+1`. -/
def critQuery {D R α : Type} [DecidableEq D] [DecidableEq R] (h : ℕ) (U : D → R) :
    OComp (Query D R) (Reply R) α → ℕ → Finset D → Option (D × R)
  | .ret _, _, _ => none
  | .query q k, s, T =>
    match q with
    | .inl m => critQuery h U (k (.inl (U m))) s (insert m T)
    | .inr (m, t) =>
      let c := s + 1
      if m ∈ T then
        if c > h then none
        else critQuery h U (k (.inr (decide (t = U m)))) c T
      else
        if c = h + 1 then some (m, t)
        else if c ≤ h then critQuery h U (k (.inr false)) c T
        else none

/-- The critical fresh-guess event from state `(s,T)`: the `(h+1)`-st guess is on a message
not yet revealed and guesses `U(m)`. -/
def CritHitFrom {D R α : Type} [DecidableEq D] [DecidableEq R] (h : ℕ) (U : D → R)
    (c : OComp (Query D R) (Reply R) α) (s : ℕ) (T : Finset D) : Prop :=
  ∃ mt : D × R, critQuery h U c s T = some mt ∧ mt.2 = U mt.1

/-- Critical event from the initial state `(0, ∅)`. -/
def CritHit {D R α : Type} [DecidableEq D] [DecidableEq R] (h : ℕ) (U : D → R)
    (c : OComp (Query D R) (Reply R) α) : Prop :=
  CritHitFrom h U c 0 ∅


/-! ## Agreement of adjacent hybrids -/

lemma hyb_agree_eq {D R α : Type} [DecidableEq D] [DecidableEq R]
    (h : ℕ) (U : D → R) (c : OComp (Query D R) (Reply R) α)
    (T : Finset D) (s : ℕ) (hs : h < s) :
    (c.run (hybOracle h U) (s, T)).1 = (c.run (hybOracle (h + 1) U) (s, T)).1 := by
  induction c generalizing T s with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [OComp.run, hybOracle]
      exact ih (.inl (U m)) (insert m T) s hs
    | inr mt =>
      rcases mt with ⟨m, t⟩
      have hs1 : h + 1 < s + 1 := Nat.succ_lt_succ hs
      by_cases hm : m ∈ T
      · have hgt1 : s + 1 > h := by omega
        have hgt2 : s + 1 > h + 1 := hs1
        simp only [OComp.run, hybOracle, hm, if_true]
        exact ih (.inr (decide (t = U m))) T (s + 1) (by omega)
      · have hgt1 : s + 1 > h := by omega
        have hgt2 : s + 1 > h + 1 := hs1
        simp only [OComp.run, hybOracle, hm, if_false, hgt1, hgt2, if_true]
        exact ih (.inr (decide (t = U m))) (insert m T) (s + 1) (by omega)

lemma hyb_agree_insert {D R α : Type} [DecidableEq D] [DecidableEq R]
    (h : ℕ) (U : D → R) (c : OComp (Query D R) (Reply R) α)
    (T : Finset D) (m0 : D) (s : ℕ) (hs : h + 1 ≤ s) :
    (c.run (hybOracle h U) (s, insert m0 T)).1 =
      (c.run (hybOracle (h + 1) U) (s, T)).1 := by
  induction c generalizing T s with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [OComp.run, hybOracle]
      have hT : insert m (insert m0 T) = insert m0 (insert m T) := by
        ext x; simp only [Finset.mem_insert]; tauto
      rw [hT]
      exact ih (.inl (U m)) (insert m T) s hs
    | inr mt =>
      rcases mt with ⟨m, t⟩
      have hs1 : h + 1 < s + 1 := Nat.lt_succ_of_le hs
      have hgt1 : s + 1 > h := by omega
      have hgt2 : s + 1 > h + 1 := by omega
      by_cases hm : m ∈ insert m0 T
      · by_cases hmT : m ∈ T
        · simp only [OComp.run, hybOracle, hm, hmT, if_true]
          exact ih (.inr (decide (t = U m))) T (s + 1) (by omega)
        · have hmeq : m = m0 := by
            simp only [Finset.mem_insert] at hm
            exact hm.resolve_right hmT
          subst hmeq
          simp only [OComp.run, hybOracle, hm, hmT, if_true, if_false, hgt1, hgt2]
          -- both states become (s+1, insert m T), then equal states with s+1 > h
          exact hyb_agree_eq h U (k' (.inr (decide (t = U m)))) (insert m T) (s + 1) (by omega)
      · have hmT : m ∉ T := fun hT => hm (Finset.mem_insert_of_mem hT)
        simp only [OComp.run, hybOracle, hm, hmT, if_false, hgt1, hgt2, if_true]
        have hT' : insert m (insert m0 T) = insert m0 (insert m T) := by
          ext x; simp only [Finset.mem_insert]; tauto
        rw [hT']
        exact ih (.inr (decide (t = U m))) (insert m T) (s + 1) (by omega)


lemma critQuery_notin {D R α : Type} [DecidableEq D] [DecidableEq R]
    (h : ℕ) (U : D → R) (c : OComp (Query D R) (Reply R) α)
    (s : ℕ) (T : Finset D) (m : D) (t : R)
    (hc : critQuery h U c s T = some (m, t)) : m ∉ T := by
  induction c generalizing s T with
  | ret a => simp [critQuery] at hc
  | query q k' ih =>
    cases q with
    | inl m' =>
      simp only [critQuery] at hc
      have hnot := ih (.inl (U m')) s (insert m' T) hc
      exact fun hmem => hnot (Finset.mem_insert_of_mem hmem)
    | inr mt =>
      rcases mt with ⟨m', t'⟩
      by_cases hm' : m' ∈ T
      · by_cases hgt : s + 1 > h
        · simp only [critQuery, hm', if_true, hgt] at hc
          simp at hc
        · simp only [critQuery, hm', if_true, hgt, if_false] at hc
          exact ih (.inr (decide (t' = U m'))) (s + 1) T hc
      · by_cases heq : s + 1 = h + 1
        · simp only [critQuery, hm', if_false, heq, if_true] at hc
          have hm'm : m' = m := congrArg Prod.fst (Option.some_inj.mp hc)
          rw [hm'm] at hm'
          exact hm'
        · by_cases hle : s + 1 ≤ h
          · simp only [critQuery, hm', if_false, heq, hle, if_false, if_true] at hc
            exact ih (.inr false) (s + 1) T hc
          · simp only [critQuery, hm', if_false, heq, hle, if_false, if_false] at hc
            simp at hc


lemma critQuery_update {D R α : Type} [DecidableEq D] [DecidableEq R]
    (h : ℕ) (v : R) (U : D → R) (c : OComp (Query D R) (Reply R) α)
    (s : ℕ) (T : Finset D) (m : D) (t : R)
    (hc : critQuery h U c s T = some (m, t)) :
    critQuery h (Function.update U m v) c s T = some (m, t) := by
  induction c generalizing s T with
  | ret a => simp [critQuery] at hc
  | query q k' ih =>
    cases q with
    | inl m' =>
      have hrec : critQuery h U (k' (.inl (U m'))) s (insert m' T) = some (m, t) := by
        simpa [critQuery] using hc
      have hnotrec := critQuery_notin h U (k' (.inl (U m'))) s (insert m' T) m t hrec
      have hne : m' ≠ m := by
        intro hEq
        apply hnotrec
        simp [hEq]
      simp only [critQuery]
      rw [Function.update_of_ne hne]
      exact ih (.inl (U m')) s (insert m' T) hrec
    | inr mt =>
      rcases mt with ⟨m', t'⟩
      have hnot : m ∉ T := critQuery_notin h U (.query (.inr (m', t')) k') s T m t hc
      by_cases hm' : m' ∈ T
      · have hne : m' ≠ m := by
          intro hEq; subst hEq; exact hnot hm'
        by_cases hgt : s + 1 > h
        · simp only [critQuery, hm', if_true, hgt] at hc
          simp at hc
        · simp only [critQuery, hm', if_true, hgt, if_false] at hc
          have hrec : critQuery h U (k' (.inr (decide (t' = U m')))) (s + 1) T = some (m, t) := hc
          simp only [critQuery, hm', if_true, if_false, hgt, Function.update_of_ne hne]
          exact ih (.inr (decide (t' = U m'))) (s + 1) T hrec
      · by_cases heq : s + 1 = h + 1
        · simp only [critQuery, hm', if_false, heq, if_true] at hc
          have hm'm : m' = m := congrArg Prod.fst (Option.some_inj.mp hc)
          have ht't : t' = t := congrArg Prod.snd (Option.some_inj.mp hc)
          subst hm'm
          subst ht't
          simp only [critQuery, hm', if_false, heq, if_true]
        · by_cases hle : s + 1 ≤ h
          · simp only [critQuery, hm', if_false, heq, if_false, hle, if_true] at hc
            have hrec : critQuery h U (k' (.inr false)) (s + 1) T = some (m, t) := hc
            simp only [critQuery, hm', if_false, heq, if_false, hle, if_true]
            exact ih (.inr false) (s + 1) T hrec
          · simp only [critQuery, hm', if_false, heq, hle, if_false, if_false] at hc
            simp at hc


lemma hyb_agree_no_hit {D R α : Type} [DecidableEq D] [DecidableEq R]
    (h : ℕ) (U : D → R) (c : OComp (Query D R) (Reply R) α)
    (s : ℕ) (T : Finset D) (hno : ¬ CritHitFrom h U c s T) :
    (c.run (hybOracle h U) (s, T)).1 = (c.run (hybOracle (h + 1) U) (s, T)).1 := by
  induction c generalizing s T with
  | ret a => rfl
  | query q k' ih =>
    by_cases hs : h < s
    · exact hyb_agree_eq h U (.query q k') T s hs
    · have hle : s ≤ h := Nat.le_of_not_lt hs
      rcases lt_or_eq_of_le hle with hlt | heq
      · -- s < h
        cases q with
        | inl m =>
          simp only [OComp.run, hybOracle]
          apply ih (.inl (U m)) s (insert m T)
          intro hhit
          apply hno
          simp only [CritHitFrom, critQuery] at hhit ⊢
          exact hhit
        | inr mt =>
          rcases mt with ⟨m, t⟩
          by_cases hm : m ∈ T
          · have hcgt : ¬ s + 1 > h := by omega
            have hdef : decide (t = U m) = decide (t = U m) := rfl
            simp only [OComp.run, hybOracle, hm, if_true]
            apply ih (.inr (decide (t = U m))) (s + 1) T
            intro hhit
            apply hno
            simp only [CritHitFrom, critQuery, hm, if_true, hcgt, if_false] at hhit ⊢
            exact hhit
          · have hcgt : ¬ s + 1 > h := by omega
            have hcgt2 : ¬ s + 1 > h + 1 := by omega
            have hceq : s + 1 ≠ h + 1 := by omega
            have hcle : s + 1 ≤ h := by omega
            simp only [OComp.run, hybOracle, hm, if_false, hcgt, hcgt2, if_false]
            apply ih (.inr false) (s + 1) T
            intro hhit
            apply hno
            simp only [CritHitFrom, critQuery, hm, if_false, hceq, hcle, if_false, if_true] at hhit ⊢
            exact hhit
      · -- s = h
        have hseq : s = h := heq
        cases q with
        | inl m =>
          simp only [OComp.run, hybOracle]
          apply ih (.inl (U m)) s (insert m T)
          intro hhit
          apply hno
          simp only [CritHitFrom, critQuery] at hhit ⊢
          exact hhit
        | inr mt =>
          rcases mt with ⟨m, t⟩
          by_cases hm : m ∈ T
          · have hgt : s + 1 > h := by omega
            simp only [OComp.run, hybOracle, hm, if_true]
            exact hyb_agree_eq h U (k' (.inr (decide (t = U m)))) T (s + 1) (by omega)
          · have hceq : s + 1 = h + 1 := by omega
            have hne : t ≠ U m := by
              intro ht
              apply hno
              refine ⟨(m, t), ?_, ht⟩
              simp only [critQuery, hm, if_false, hceq, if_true]
            have hdec : decide (t = U m) = false := decide_eq_false hne
            have hgt1 : s + 1 > h := by omega
            have hgt2 : ¬ s + 1 > h + 1 := by omega
            simp only [OComp.run, hybOracle, hm, if_false, hgt1, if_true, hgt2, hdec]
            exact hyb_agree_insert h U (k' (.inr false)) T m (s + 1) (by omega)


section CritCard
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

noncomputable def critPair (h : ℕ) (c : OComp (Query D R) (Reply R) Bool)
    (U : {U : D → R // CritHit h U c}) : D × R :=
  Classical.choose U.2

omit [Fintype D] [Fintype R] in
lemma critPair_spec (h : ℕ) (c : OComp (Query D R) (Reply R) Bool)
    (U : {U : D → R // CritHit h U c}) :
    critQuery h U.1 c 0 ∅ = some (critPair h c U) ∧
      (critPair h c U).2 = U.1 (critPair h c U).1 :=
  Classical.choose_spec U.2

noncomputable instance critHitFintype (h : ℕ) (c : OComp (Query D R) (Reply R) Bool) :
    Fintype {U : D → R // CritHit h U c} := by
  classical
  unfold CritHit CritHitFrom
  infer_instance

lemma critHit_card (h : ℕ) (c : OComp (Query D R) (Reply R) Bool) :
    Fintype.card {U : D → R // CritHit h U c} * Fintype.card R ≤
      Fintype.card (D → R) := by
  classical
  let Φ : {U : D → R // CritHit h U c} × R → (D → R) := fun p =>
    Function.update p.1.1 (critPair h c p.1).1 p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨U, v⟩ ⟨U', v'⟩ hEq
    let m := (critPair h c U).1
    let t := (critPair h c U).2
    let m' := (critPair h c U').1
    let t' := (critPair h c U').2
    have hspecU := critPair_spec h c U
    have hspecU' := critPair_spec h c U'
    have hW : critQuery h (Φ (U, v)) c 0 ∅ = some (m, t) := by
      change critQuery h (Function.update U.1 m v) c 0 ∅ = some (m, t)
      exact critQuery_update h v U.1 c 0 ∅ m t hspecU.1
    have hW' : critQuery h (Φ (U', v')) c 0 ∅ = some (m', t') := by
      change critQuery h (Function.update U'.1 m' v') c 0 ∅ = some (m', t')
      exact critQuery_update h v' U'.1 c 0 ∅ m' t' hspecU'.1
    rw [hEq] at hW
    have hpairs : (m, t) = (m', t') := Option.some_inj.mp (hW.symm.trans hW')
    have hmm : m = m' := congrArg Prod.fst hpairs
    have htt : t = t' := congrArg Prod.snd hpairs
    have htU : U.1 m = t := by
      change U.1 (critPair h c U).1 = (critPair h c U).2
      exact hspecU.2.symm
    have htU' : U'.1 m' = t' := by
      change U'.1 (critPair h c U').1 = (critPair h c U').2
      exact hspecU'.2.symm
    have hWfun : ∀ x, U.1 x = U'.1 x := by
      intro x
      by_cases hx : x = m
      · subst hx
        calc U.1 m = t := htU
          _ = t' := htt
          _ = U'.1 m' := htU'.symm
          _ = U'.1 m := by rw [hmm]
      · have hUx : U.1 x = (Φ (U, v)) x := by
          change U.1 x = Function.update U.1 (critPair h c U).1 v x
          rw [Function.update_of_ne]
          intro hxm
          exact hx (by simpa [m] using hxm)
        have hU'x : U'.1 x = (Φ (U', v')) x := by
          change U'.1 x = Function.update U'.1 (critPair h c U').1 v' x
          rw [Function.update_of_ne]
          intro hxm'
          have hxm : x = m := hxm'.trans hmm.symm
          exact hx hxm
        rw [hUx, hU'x, hEq]
    have hvv : v = v' := by
      have hvm : (Φ (U, v)) m = v := by
        change Function.update U.1 (critPair h c U).1 v m = v
        exact by simp only [m, Function.update_self]
      have hu' : (Φ (U', v')) m' = v' := by
        change Function.update U'.1 (critPair h c U').1 v' m' = v'
        exact by simp only [m', Function.update_self]
      rw [← hEq, ← hmm] at hu'
      exact hvm.symm.trans hu'
    have hsub : U = U' := Subtype.ext (funext hWfun)
    subst hsub
    subst hvv
    rfl
  have := Fintype.card_le_of_injective Φ hinj
  rwa [Fintype.card_prod] at this

lemma critHit_prob_le (hR : 0 < Fintype.card R) (h : ℕ)
    (c : OComp (Query D R) (Reply R) Bool) :
    prob (fun U : D → R => CritHit h U c) ≤ 1 / (Fintype.card R : ℝ) := by
  classical
  have hcard := critHit_card (D := D) (R := R) h c
  rw [prob_eq_card]
  have hnum : ((Finset.univ.filter (fun U : D → R => CritHit h U c)).card : ℝ) =
      (Fintype.card {U : D → R // CritHit h U c} : ℝ) := by
    exact_mod_cast (Fintype.card_subtype (fun U : D → R => CritHit h U c)).symm
  rw [hnum]
  have hRnon : Nonempty R := Fintype.card_pos_iff.mp hR
  have hDRnon : Nonempty (D → R) := ⟨fun _ => hRnon.some⟩
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  have hDR : (0 : ℝ) < Fintype.card (D → R) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hDRnon)
  rw [div_le_div_iff₀ hDR hRpos]
  have hcardR : (Fintype.card {U : D → R // CritHit h U c} * Fintype.card R : ℕ) ≤
      Fintype.card (D → R) := hcard
  have hcardR' : ((Fintype.card {U : D → R // CritHit h U c} : ℝ) *
      (Fintype.card R : ℝ)) ≤ (Fintype.card (D → R) : ℝ) := by exact_mod_cast hcardR
  rwa [one_mul]

end CritCard


lemma hyb_adj_prob_bound {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (h : ℕ) (c : OComp (Query D R) (Reply R) Bool) :
    |prob (fun U : D → R => hybDetOut h U 0 ∅ c = true) -
      prob (fun U : D → R => hybDetOut (h + 1) U 0 ∅ c = true)| ≤
      1 / (Fintype.card R : ℝ) := by
  have h1 : ∀ U : D → R, hybDetOut h U 0 ∅ c = true →
      hybDetOut (h + 1) U 0 ∅ c = true ∨ CritHit h U c := by
    intro U hE
    by_cases hB : CritHit h U c
    · exact Or.inr hB
    · left
      have heq := hyb_agree_no_hit h U c 0 ∅ hB
      unfold hybDetOut at hE ⊢
      rw [← heq]
      exact hE
  have h2 : ∀ U : D → R, hybDetOut (h + 1) U 0 ∅ c = true →
      hybDetOut h U 0 ∅ c = true ∨ CritHit h U c := by
    intro U hE
    by_cases hB : CritHit h U c
    · exact Or.inr hB
    · left
      have heq := hyb_agree_no_hit h U c 0 ∅ hB
      unfold hybDetOut at hE ⊢
      rw [heq]
      exact hE
  have habs := abs_prob_sub_le
    (fun U : D → R => hybDetOut h U 0 ∅ c = true)
    (fun U : D → R => hybDetOut (h + 1) U 0 ∅ c = true)
    (fun U : D → R => CritHit h U c) h1 h2
  exact habs.trans (critHit_prob_le hR h c)


lemma hyb_zero_eq_guessL {D R α : Type} [DecidableEq D] [DecidableEq R]
    (U : D → R) (c : OComp (Query D R) (Reply R) α) (s : ℕ) (T : Finset D) :
    (c.run (hybOracle 0 U) (s, T)).1 = (c.run (guessLOracle U) T).1 := by
  induction c generalizing T s with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [OComp.run, hybOracle, guessLOracle]
      exact ih (.inl (U m)) s (insert m T)
    | inr mt =>
      rcases mt with ⟨m, t⟩
      by_cases hm : m ∈ T
      · have hins : insert m T = T := Finset.insert_eq_self.mpr hm
        simp only [OComp.run, hybOracle, guessLOracle, hm, if_true]
        rw [hins]
        exact ih (.inr (decide (t = U m))) (s + 1) T
      · have hgt : s + 1 > 0 := Nat.succ_pos s
        simp only [OComp.run, hybOracle, guessLOracle, hm, if_false, hgt, if_true]
        exact ih (.inr (decide (t = U m))) (s + 1) (insert m T)

lemma maxGuessCount_step_le {D R α : Type} [Fintype R]
    (q : Query D R) (k : Reply R → OComp (Query D R) (Reply R) α) (a : Reply R) :
    maxGuessCount (k a) ≤ maxGuessCount (.query q k) := by
  have hsup : maxGuessCount (k a) ≤
      (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r)) :=
    Finset.le_sup (f := fun r => maxGuessCount (k r)) (Finset.mem_univ a)
  cases q with
  | inl m =>
    simpa [maxGuessCount] using hsup
  | inr mt =>
    have : maxGuessCount (k a) ≤
        1 + (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r)) := by omega
    simpa [maxGuessCount] using this

lemma maxGuessCount_step_inr_le {D R α : Type} [Fintype R]
    (mt : D × R) (k : Reply R → OComp (Query D R) (Reply R) α) (a : Reply R) :
    1 + maxGuessCount (k a) ≤ maxGuessCount (.query (.inr mt) k) := by
  have hsup : maxGuessCount (k a) ≤
      (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r)) :=
    Finset.le_sup (f := fun r => maxGuessCount (k r)) (Finset.mem_univ a)
  have : 1 + maxGuessCount (k a) ≤
      1 + (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r)) := by omega
  simpa [maxGuessCount] using this

lemma hyb_q_eq_guessR {D R α : Type} [DecidableEq D] [DecidableEq R] [Fintype R]
    (q : ℕ) (U : D → R) (c : OComp (Query D R) (Reply R) α) (s : ℕ) (T : Finset D)
    (hb : s + maxGuessCount c ≤ q) :
    (c.run (hybOracle q U) (s, T)).1 = (c.run (guessROracle U) T).1 := by
  induction c generalizing T s with
  | ret a => rfl
  | query qq k' ih =>
    cases qq with
    | inl m =>
      simp only [OComp.run, hybOracle, guessROracle]
      apply ih (.inl (U m)) s (insert m T)
      have hle := maxGuessCount_step_le (.inl m) k' (.inl (U m))
      omega
    | inr mt =>
      rcases mt with ⟨m, t⟩
      have hle := maxGuessCount_step_inr_le (D := D) (R := R) (α := α) (m, t) k'
        (.inr (decide (t = U m)))
      -- also bound for reply false
      have hgt : ¬ s + 1 > q := by
        have : 1 ≤ maxGuessCount (.query (.inr (m, t)) k') := by
          have := maxGuessCount_step_inr_le (D := D) (R := R) (α := α) (m, t) k'
            (.inr (decide (t = U m)))
          omega
        omega
      have hb' : s + 1 + maxGuessCount (k' (.inr (decide (t = U m)))) ≤ q := by omega
      by_cases hm : m ∈ T
      · simp only [OComp.run, hybOracle, guessROracle, hm, if_true]
        apply ih (.inr (decide (t = U m))) (s + 1) T hb'
      · simp only [OComp.run, hybOracle, guessROracle, hm, if_false, hgt, if_false]
        apply ih (.inr false) (s + 1) T
        -- bound for k' (.inr false): need step_inr bound for false
        have hleFalse := maxGuessCount_step_inr_le (D := D) (R := R) (α := α) (m, t) k'
          (.inr false)
        omega
lemma abs_telescope_le {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ h, |f h - f (h + 1)| ≤ δ) :
    ∀ q : ℕ, |f 0 - f q| ≤ (q : ℝ) * δ
  | 0 => by simp
  | q + 1 => by
      have ih := abs_telescope_le hδ hstep q
      have hsplit : f 0 - f (q + 1) = (f 0 - f q) + (f q - f (q + 1)) := by ring
      calc
        |f 0 - f (q + 1)| = |(f 0 - f q) + (f q - f (q + 1))| := by rw [hsplit]
        _ ≤ |f 0 - f q| + |f q - f (q + 1)| := abs_add_le _ _
        _ ≤ (q : ℝ) * δ + δ := add_le_add ih (hstep q)
        _ = ((q + 1 : ℕ) : ℝ) * δ := by push_cast; ring

lemma prob_prod_le_add {X Y : Type*} [Fintype X] [Fintype Y]
    (E F : X → Y → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x, prob (E x) ≤ prob (F x) + δ) :
    prob (fun w : X × Y => E w.1 w.2) ≤
      prob (fun w : X × Y => F w.1 w.2) + δ := by
  classical
  rcases isEmpty_or_nonempty (X × Y) with hXY | hXY
  · have h0 : prob (fun w : X × Y => E w.1 w.2) = 0 := by
      rw [prob_eq_card]; simp
    have h1 : prob (fun w : X × Y => F w.1 w.2) = 0 := by
      rw [prob_eq_card]; simp
    rw [h0, h1]; linarith
  · obtain ⟨⟨x0, y0⟩⟩ := hXY
    have hY : (0 : ℝ) < Fintype.card Y := by
      have : Nonempty Y := ⟨y0⟩; exact_mod_cast Fintype.card_pos
    have hX : (0 : ℝ) < Fintype.card X := by
      have : Nonempty X := ⟨x0⟩; exact_mod_cast Fintype.card_pos
    rw [prob_eq_card, prob_eq_card]
    have hcardE : (Finset.univ.filter (fun w : X × Y => E w.1 w.2)).card =
        ∑ x : X, (Finset.univ.filter (E x)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    have hcardF : (Finset.univ.filter (fun w : X × Y => F w.1 w.2)).card =
        ∑ x : X, (Finset.univ.filter (F x)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hcardE, hcardF, Fintype.card_prod]
    have hrow : ∀ x : X,
        ((Finset.univ.filter (E x)).card : ℝ) ≤
          ((Finset.univ.filter (F x)).card : ℝ) + δ * (Fintype.card Y : ℝ) := by
      intro x
      have hx' := h x
      rw [prob_eq_card, prob_eq_card] at hx'
      calc
        ((Finset.univ.filter (E x)).card : ℝ)
            ≤ (((Finset.univ.filter (F x)).card : ℝ) / (Fintype.card Y : ℝ) + δ) *
                (Fintype.card Y : ℝ) := (div_le_iff₀ hY).mp hx'
        _ = ((Finset.univ.filter (F x)).card : ℝ) + δ * (Fintype.card Y : ℝ) := by
          field_simp [ne_of_gt hY]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hrow x)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hgoal : (∑ x : X, ((Finset.univ.filter (F x)).card : ℝ)) +
        (Fintype.card X : ℝ) * (δ * (Fintype.card Y : ℝ)) =
        (∑ x : X, ((Finset.univ.filter (F x)).card : ℝ)) +
          δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
    rw [hgoal] at hsum
    have hN : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
    push_cast
    calc
      (∑ x : X, ((Finset.univ.filter (E x)).card : ℝ)) /
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
          ≤ ((∑ x : X, ((Finset.univ.filter (F x)).card : ℝ)) +
              δ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) /
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
            exact div_le_div_of_nonneg_right hsum (le_of_lt hN)
      _ = (∑ x : X, ((Finset.univ.filter (F x)).card : ℝ)) /
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) + δ := by
            field_simp [ne_of_gt hN]

lemma det_guess_bound {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (c : OComp (Query D R) (Reply R) Bool) (q : ℕ)
    (hb : maxGuessCount c ≤ q) :
    |prob (fun U : D → R => (c.run (guessLOracle U) ∅).1 = true) -
      prob (fun U : D → R => (c.run (guessROracle U) ∅).1 = true)| ≤
      (q : ℝ) / (Fintype.card R : ℝ) := by
  let f : ℕ → ℝ := fun h => prob (fun U : D → R => hybDetOut h U 0 ∅ c = true)
  have hstep : ∀ h, |f h - f (h + 1)| ≤ 1 / (Fintype.card R : ℝ) := by
    intro h
    exact hyb_adj_prob_bound hR h c
  have hδ : (0 : ℝ) ≤ 1 / (Fintype.card R : ℝ) := by
    have : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
    positivity
  have htel := abs_telescope_le hδ hstep q
  have hf0 : f 0 = prob (fun U : D → R => (c.run (guessLOracle U) ∅).1 = true) := by
    unfold f
    apply prob_congr_event
    intro U
    unfold hybDetOut
    rw [hyb_zero_eq_guessL U c 0 ∅]
  have hfq : f q = prob (fun U : D → R => (c.run (guessROracle U) ∅).1 = true) := by
    unfold f
    apply prob_congr_event
    intro U
    unfold hybDetOut
    rw [hyb_q_eq_guessR q U c 0 ∅ (by simpa using hb)]
  rw [← hf0, ← hfq]
  calc
    |f 0 - f q| ≤ (q : ℝ) * (1 / (Fintype.card R : ℝ)) := htel
    _ = (q : ℝ) / (Fintype.card R : ℝ) := by ring


theorem claim10_3_aux {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [DecidableEq R] (hR : 0 < Fintype.card R)
    (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ) (hA : GuessBounded A q) :
    advGuess A ≤ (q : ℝ) / (Fintype.card R : ℝ) := by
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  have hδ : (0 : ℝ) ≤ (q : ℝ) / (Fintype.card R : ℝ) := by positivity
  let E_L : A.Ω → (D → R) → Prop := fun ω U =>
    ((A.comp ω).run (guessLOracle U) ∅).1 = true
  let E_R : A.Ω → (D → R) → Prop := fun ω U =>
    ((A.comp ω).run (guessROracle U) ∅).1 = true
  have hrowL : ∀ ω, prob (E_L ω) ≤ prob (E_R ω) + (q : ℝ) / (Fintype.card R : ℝ) := by
    intro ω
    have h := det_guess_bound hR (A.comp ω) q (hA ω)
    have habs := abs_le.mp h
    simp only [E_L, E_R]
    linarith [habs.2]
  have hrowR : ∀ ω, prob (E_R ω) ≤ prob (E_L ω) + (q : ℝ) / (Fintype.card R : ℝ) := by
    intro ω
    have h := det_guess_bound hR (A.comp ω) q (hA ω)
    have habs := abs_le.mp h
    simp only [E_L, E_R]
    linarith [habs.1]
  have hprodL := prob_prod_le_add E_L E_R ((q : ℝ) / (Fintype.card R : ℝ)) hδ hrowL
  have hprodR := prob_prod_le_add E_R E_L ((q : ℝ) / (Fintype.card R : ℝ)) hδ hrowR
  have hprodL' : prob (fun w : A.Ω × (D → R) => guessLOut A w = true) ≤
      prob (fun w : A.Ω × (D → R) => guessROut A w = true) +
        (q : ℝ) / (Fintype.card R : ℝ) := by
    simpa [E_L, E_R, guessLOut, guessROut] using hprodL
  have hprodR' : prob (fun w : A.Ω × (D → R) => guessROut A w = true) ≤
      prob (fun w : A.Ω × (D → R) => guessLOut A w = true) +
        (q : ℝ) / (Fintype.card R : ℝ) := by
    simpa [E_L, E_R, guessLOut, guessROut] using hprodR
  unfold advGuess
  exact abs_le.mpr ⟨by linarith [hprodR'], by linarith [hprodL']⟩

lemma simReal_run_prf {D R α : Type} [DecidableEq R] (F : PRF D R) (k : F.K)
    (c : OComp (Query D R) (Reply R) α) :
    ((simReal c).run (fun (_ : Unit) (x : D) => (F.eval k x, ())) ()).1 =
      (c.run (macRealOracle (prfMac F) k) ()).1 := by
  induction c with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [simReal, OComp.run, macRealOracle, prfMac]
      exact ih (.inl (F.eval k m))
    | inr mt =>
      rcases mt with ⟨m, t⟩
      simp only [simReal, OComp.run, macRealOracle, prfMac]
      exact ih (.inr (decide (t = F.eval k m)))



-- Second reduction equality: simFake against a PRF oracle matches macFake on prfMac.
lemma simFake_run_prf {D R α : Type} [DecidableEq D] [DecidableEq R]
    (F : PRF D R) (k : F.K) (T : Finset (D × R))
    (c : OComp (Query D R) (Reply R) α) :
    ((simFake T c).run (fun (_ : Unit) (x : D) => (F.eval k x, ())) ()).1 =
      (c.run (macFakeOracle (prfMac F) k) T).1 := by
  induction c generalizing T with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [simFake, OComp.run, macFakeOracle, prfMac]
      exact ih (.inl (F.eval k m)) (insert (m, F.eval k m) T)
    | inr mt =>
      rcases mt with ⟨m, t⟩
      simp only [simFake, OComp.run, macFakeOracle, prfMac]
      exact ih (.inr (decide ((m, t) ∈ T))) T


-- Random-function evaluations of the PRF reductions match the Claim 10.3 libraries.
lemma simReal_run_rand {D R α : Type} [DecidableEq D] [DecidableEq R] (U : D → R)
    (c : OComp (Query D R) (Reply R) α) (T : Finset D) :
    ((simReal c).run (fun (_ : Unit) (x : D) => (U x, ())) ()).1 =
      (c.run (guessLOracle U) T).1 := by
  induction c generalizing T with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [simReal, OComp.run, guessLOracle]
      exact ih (.inl (U m)) (insert m T)
    | inr mt =>
      rcases mt with ⟨m, t⟩
      simp only [simReal, OComp.run, guessLOracle]
      exact ih (.inr (decide (t = U m))) (insert m T)

lemma mem_image_pair {D R : Type} (U : D → R) (T : Finset D) (m : D) (t : R) [DecidableEq D]
    [DecidableEq R] :
    decide ((m, t) ∈ T.image (fun x => (x, U x))) =
      if m ∈ T then decide (t = U m) else false := by
  by_cases hm : m ∈ T
  · simp [Finset.mem_image, hm, eq_comm]
  · simp [Finset.mem_image, hm]

lemma simFake_run_rand {D R α : Type} [DecidableEq D] [DecidableEq R] (U : D → R)
    (c : OComp (Query D R) (Reply R) α) (T : Finset D) :
    ((simFake (T.image (fun x => (x, U x))) c).run
        (fun (_ : Unit) (x : D) => (U x, ())) ()).1 =
      (c.run (guessROracle U) T).1 := by
  induction c generalizing T with
  | ret a => rfl
  | query q k' ih =>
    cases q with
    | inl m =>
      simp only [simFake, OComp.run, guessROracle]
      have hImg : insert (m, U m) (T.image (fun x => (x, U x))) =
          (insert m T).image (fun x => (x, U x)) :=
        (Finset.image_insert (fun x => (x, U x)) m T).symm
      rw [hImg]
      exact ih (.inl (U m)) (insert m T)
    | inr mt =>
      rcases mt with ⟨m, t⟩
      simp only [simFake, OComp.run, guessROracle]
      rw [mem_image_pair U T m t]
      split_ifs with hm
      · exact ih (.inr (decide (t = U m))) T
      · exact ih (.inr false) T


lemma macReal_prob_eq_prfOut {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (F : PRF D R) (A : OAdv (Query D R) (Reply R) Bool) :
    prob (fun w : A.Ω × F.K => macRealOut (prfMac F) A w = true) =
      prob (fun w : A.Ω × F.K => prfOut F (macPRFRedReal A) w = true) := by
  apply prob_congr_event
  intro w
  unfold macRealOut prfOut macPRFRedReal
  simp only [simReal_run_prf]

lemma macFake_prob_eq_prfOut {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (F : PRF D R) (A : OAdv (Query D R) (Reply R) Bool) :
    prob (fun w : A.Ω × F.K => macFakeOut (prfMac F) A w = true) =
      prob (fun w : A.Ω × F.K => prfOut F (macPRFRedFake A) w = true) := by
  apply prob_congr_event
  intro w
  unfold macFakeOut prfOut macPRFRedFake
  simp only [simFake_run_prf]

lemma randReal_prob_eq_guessL {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) :
    prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedReal A) w = true) =
      prob (fun w : A.Ω × (D → R) => guessLOut A w = true) := by
  apply prob_congr_event
  intro w
  unfold prfOut macPRFRedReal randFn guessLOut
  simp only [simReal_run_rand w.2 (A.comp w.1) ∅]

lemma randFake_prob_eq_guessR {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) :
    prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedFake A) w = true) =
      prob (fun w : A.Ω × (D → R) => guessROut A w = true) := by
  apply prob_congr_event
  intro w
  unfold prfOut macPRFRedFake randFn guessROut
  have h := simFake_run_rand w.2 (A.comp w.1) ∅
  simp only [Finset.image_empty] at h
  rw [h]

lemma abs_sub_le_three (a b c d : ℝ) :
    |a - b| ≤ |a - c| + |c - d| + |d - b| := by
  have h1 : a - b = (a - c) + (c - d) + (d - b) := by ring
  rw [h1]
  calc
    |(a - c) + (c - d) + (d - b)|
        ≤ |(a - c) + (c - d)| + |d - b| := abs_add_le _ _
    _ ≤ (|a - c| + |c - d|) + |d - b| := by
          gcongr
          exact abs_add_le _ _
    _ = |a - c| + |c - d| + |d - b| := by ring

theorem claim10_4_aux {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (F : PRF D R)
    (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ) (hA : GuessBounded A q) :
    advMAC (prfMac F) A ≤
      advPRF F (macPRFRedReal A) + advPRF F (macPRFRedFake A) +
        (q : ℝ) / (Fintype.card R : ℝ) := by
  have hreal := macReal_prob_eq_prfOut (A := A) F
  have hfake := macFake_prob_eq_prfOut (A := A) F
  have hrand0 := randReal_prob_eq_guessL (D := D) (R := R) A
  have hrand1 := randFake_prob_eq_guessR (D := D) (R := R) A
  have hguess := claim10_3_aux hR A q hA
  unfold advMAC
  rw [hreal, hfake]
  have htri := abs_sub_le_three
    (prob (fun w : A.Ω × F.K => prfOut F (macPRFRedReal A) w = true))
    (prob (fun w : A.Ω × F.K => prfOut F (macPRFRedFake A) w = true))
    (prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedReal A) w = true))
    (prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedFake A) w = true))
  -- the middle difference is advGuess; orient the two outer differences as in advPRF
  have h0 : |prob (fun w : A.Ω × F.K => prfOut F (macPRFRedReal A) w = true) -
      prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedReal A) w = true)| =
      advPRF F (macPRFRedReal A) := rfl
  have h1 : |prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedFake A) w = true) -
      prob (fun w : A.Ω × F.K => prfOut F (macPRFRedFake A) w = true)| =
      advPRF F (macPRFRedFake A) := abs_sub_comm _ _
  have hmid : |prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedReal A) w = true) -
      prob (fun w : A.Ω × (D → R) => prfOut (randFn D R) (macPRFRedFake A) w = true)| =
      advGuess A := by
    unfold advGuess
    rw [hrand0, hrand1]
  rw [hmid] at htri
  linarith [hguess, htri, h0, h1]

end JoyOfCryptography

open CityEtM CitySE JoyOfCryptography

/-- Claim 10.4 solution: a PRF is a MAC under adaptive verification. -/
theorem solution {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (hR : 0 < Fintype.card R) (F : PRF D R)
    (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ) (hA : GuessBounded A q) :
    advMAC (prfMac F) A ≤
      advPRF F (macPRFRedReal A) + advPRF F (macPRFRedFake A) +
        (q : ℝ) / (Fintype.card R : ℝ) :=
  claim10_4_aux hR F A q hA
