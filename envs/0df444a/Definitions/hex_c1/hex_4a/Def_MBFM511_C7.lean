-- Prove2me | Definitions.hex_c1.hex_4a.Def_MBFM511_C7
-- name    : MBFM511_C7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:03.816042+00:00
-- url     : https://prove2.me/theorems/c14a836a-a75a-54be-a6b9-5a0df0f15011
-- title:
--   Theorem 5.11 program library (C7)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_c4.hex_50.Def_MBFM511_C6

set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47 T511Aux

section LawBasic
variable {n k : ℕ}

theorem LAW_encSet_getD (D : Finset (Fin n)) (e : Fin n) :
    (encSet D).getD (e : ℕ) 0 = if e ∈ D then 1 else 0 := by
  simp [encSet]

theorem LAW_ansCD_of (O : Oracle) (κ V : ℚ) (A D : Finset (Fin n))
    (h : O (3 :: κ :: V :: encSet A) = encSet D) : ansCD O κ V A = D := by
  ext e
  simp only [ansCD, h, LAW_encSet_getD, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with he <;> simp [he]

variable {owner : Fin n → Fin k} {v : Finset (Fin n) → ℝ} {c : Profile n k} {O : Oracle}

theorem LAW_valQ (hO : IsCDemandOracle owner v c O) (S : Finset (Fin n)) :
    ((valQ O S : ℚ) : ℝ) = v S := by
  obtain ⟨r, hr, hrv⟩ := hO.1.2.1 S
  simp [valQ, hr, hrv]

theorem LAW_costQ (hO : IsCDemandOracle owner v c O) (i : Fin k) (S : Finset (Fin n)) :
    ((costQ O (i : ℕ) S : ℚ) : ℝ) = c i S := by
  obtain ⟨r, hr, hrv⟩ := hO.1.2.2 i S
  simp [costQ, hr, hrv]

theorem LAW_costTot (hO : IsCDemandOracle owner v c O) (hc : ∀ i, IsCostFn owner i (c i))
    (S : Finset (Fin n)) : ((costTot O owner S : ℚ) : ℝ) = totalCost owner c S := by
  unfold costTot totalCost
  push_cast
  simp only [LAW_costQ hO]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have : S ∩ G owner i = ∅ := by
    ext e
    simp only [Finset.mem_inter, G, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro he hei
    exact hi (Finset.mem_image.mpr ⟨e, he, hei⟩)
  rw [this, (hc i).2.1]

theorem LAW_ansCD_max (hv : IsValuation v) (hO : IsCDemandOracle owner v c O) (κ V : ℚ)
    (A : Finset (Fin n)) (hκ : 0 ≤ κ) (hV : 0 ≤ V) :
    IsCDemandMax owner v c A (κ : ℝ) (V : ℝ) (ansCD O κ V A) := by
  obtain ⟨D, hD, hmax⟩ := hO.2 κ V A hκ ⟨∅, Finset.empty_subset _, by
    rw [hv.1]; exact_mod_cast hV⟩
  rw [LAW_ansCD_of O κ V A D hD]
  exact hmax

theorem LAW_fmax_cdmax {A : Finset (Fin n)} {κ V : ℝ} {D : Finset (Fin n)}
    (hD : IsCDemandMax owner v c A κ V D) :
    fmax (A.powerset.filter (fun T => v T ≤ V)) (fun T => v T - κ * totalCost owner c T) =
      v D - κ * totalCost owner c D := by
  have hmem : D ∈ A.powerset.filter (fun T => v T ≤ V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.1, hD.2.1⟩
  apply le_antisymm
  · apply fmax_le ⟨D, hmem⟩
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact hD.2.2 T hT.1 hT.2
  · exact le_fmax (f := fun T => v T - κ * totalCost owner c T) hmem

theorem LAW_fmax_nonneg {α : Type*} {F : Finset α} {f : α → ℝ} (h : ∀ a ∈ F, 0 ≤ f a) :
    0 ≤ fmax F f := by
  unfold fmax
  split_ifs with hF
  · obtain ⟨a, ha⟩ := hF
    exact (h a ha).trans (Finset.le_sup' f ha)
  · exact le_rfl

end LawBasic

section Congr
variable {n k : ℕ}

theorem LAW_stepQ_congr (O O' : Oracle) (owner : Fin n → Fin k) (B q : ℚ) (S : Finset (Fin n))
    (hval : valQ O S = valQ O' S) (hcost : costTot O owner S = costTot O' owner S) :
    stepQ O owner B q S = stepQ O' owner B q S := by
  simp only [stepQ, hval, hcost]

theorem LAW_knapR_congr (O O' : Oracle) (owner : Fin n → Fin k) (B : ℚ) (hB : 0 < B)
    (R Dd : ℕ) (A : Finset (Fin n))
    (hval : ∀ S : Finset (Fin n), valQ O S = valQ O' S)
    (hcost : ∀ S, S ⊆ A → costTot O owner S = costTot O' owner S)
    (hcd : ∀ κ V, 0 ≤ κ → 0 ≤ V → ansCD O κ V A = ansCD O' κ V A ∧ ansCD O κ V A ⊆ A) :
    knapR O owner B R Dd A = knapR O' owner B R Dd A := by
  have hLR : LR O owner B A = LR O' owner B A := by
    unfold LR
    congr 1
    funext l e
    by_cases he : e ∈ A
    · have h1 : ({e} : Finset (Fin n)) ⊆ A := Finset.singleton_subset_iff.mpr he
      simp only [hval, hcost _ h1]
    · simp only [he, false_and, if_false]
  have henum : enumR O owner B R A = enumR O' owner B R A := by
    unfold enumR
    congr 1
    funext q C
    exact LAW_stepQ_congr O O' owner B q _ (hval _) (hcost _ Finset.inter_subset_right)
  unfold knapR
  rw [hLR, henum]
  split_ifs with hL
  · congr 1
    funext q i
    have hw : 0 ≤ wR (LR O' owner B A) Dd i := by
      unfold wR
      have : (0 : ℚ) ≤ 1 + 1 / (Dd : ℚ) := by positivity
      exact mul_nonneg (div_nonneg hL.le (by norm_num)) (pow_nonneg this _)
    have hκ : 0 ≤ 2 / (Dd : ℚ) * wR (LR O' owner B A) Dd i / B :=
      div_nonneg (mul_nonneg (by positivity) hw) hB.le
    obtain ⟨h1, h2⟩ := hcd _ _ hκ hw
    rw [← h1]
    exact LAW_stepQ_congr O O' owner B q _ (hval _) (hcost _ h2)
  · rfl

variable {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)} {v : Finset (Fin n) → ℝ}

theorem LAW_agree (hC : IsCostClass owner C) (hv : IsValuation v) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (c1 c2 : Profile n k)
    (h1 : GoodC C v c1) (h2 : GoodC C v c2) (A : Finset (Fin n))
    (hag : ∀ e ∈ A, c1 (owner e) = c2 (owner e)) :
    (∀ S : Finset (Fin n), valQ (orc c1) S = valQ (orc c2) S) ∧
    (∀ S, S ⊆ A → costTot (orc c1) owner S = costTot (orc c2) owner S) ∧
    (∀ κ V, 0 ≤ κ → 0 ≤ V → ansCD (orc c1) κ V A = ansCD (orc c2) κ V A ∧
      ansCD (orc c1) κ V A ⊆ A) := by
  have hO1 := horc.2 c1 h1.1 h1.2
  have hO2 := horc.2 c2 h2.1 h2.2
  have hc1 : ∀ i, IsCostFn owner i (c1 i) := fun i => hC i _ (h1.1 i)
  have hc2 : ∀ i, IsCostFn owner i (c2 i) := fun i => hC i _ (h2.1 i)
  have hsame : SameOn owner c1 c2 A := by
    intro S hS
    unfold totalCost
    apply Finset.sum_congr rfl
    intro i _
    by_cases hne : (S ∩ G owner i).Nonempty
    · obtain ⟨e, he⟩ := hne
      rw [Finset.mem_inter] at he
      have hei : owner e = i := by
        have := he.2; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      rw [← hei, hag e (hS he.1)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, (hc1 i).2.1, (hc2 i).2.1]
  refine ⟨fun S => ?_, fun S hS => ?_, fun κ V hκ hV => ⟨?_, ?_⟩⟩
  · have := (LAW_valQ hO1 S).trans (LAW_valQ hO2 S).symm
    exact_mod_cast this
  · have := ((LAW_costTot hO1 hc1 S).trans (hsame S hS)).trans (LAW_costTot hO2 hc2 S).symm
    exact_mod_cast this
  · unfold ansCD
    rw [horc.1.2 c1 c2 κ V A hsame]
  · exact (LAW_ansCD_max hv hO1 κ V A hκ hV).1

end Congr

section BranchA
variable {n k : ℕ} {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)}
  {v : Finset (Fin n) → ℝ} {B : ℚ} {D : ℕ} {orc : Profile n k → Oracle} {c : Profile n k}

theorem LAW_knapF (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hg : GoodC C v c) (ω : Split k) :
    knapF owner C v B D orc ω c = ((KA (orc c) owner B D D ω : ℚ) : ℝ) := by
  have hex : ∃ c', GoodC C v c' ∧ ∀ i, ω i = false → c' i = c i := ⟨c, hg, fun _ _ => rfl⟩
  unfold knapF
  rw [dif_pos hex]
  obtain ⟨hg', hag⟩ := hex.choose_spec
  unfold KA
  obtain ⟨a1, a2, a3⟩ := LAW_agree hC hv orc horc hex.choose c hg' hg (U1 owner ω) (by
    intro e he
    simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact hag _ he)
  rw [LAW_knapR_congr _ _ owner B hB D D _ a1 a2 a3]

theorem LAW_selF (hg : GoodC C v c) (ω : Split k) :
    selF owner C v B D orc ω c = selA (orc c) owner B D D ω := by
  unfold selF
  rw [if_pos hg]

theorem LAW_kap_cast (K B : ℚ) (hB : 0 < B) :
    ((K / (B + B) : ℚ) : ℝ) = 1 / 2 * (K : ℝ) / (B : ℝ) := by
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  push_cast
  field_simp
  ring

theorem LAW_pay3K (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hg : GoodC C v c) (ω : Split k) (i : Fin k) :
    pay3K owner v (B : ℝ) (knapF owner C v B D orc) (selF owner C v B D orc) ω c i =
      ((paysA (orc c) owner B D D ω i : ℚ) : ℝ) := by
  have hO := horc.2 c hg.1 hg.2
  have hc : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hg.1 i)
  unfold pay3K paysA
  rw [LAW_knapF hC hv hB horc hg, LAW_selF hg]
  set K := KA (orc c) owner B D D ω with hKdef
  by_cases hK : 0 < K
  · have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [if_pos hKr]
    have hκ : (0 : ℚ) ≤ K / (B + B) := div_nonneg hK.le (by linarith)
    have hV : (0 : ℚ) ≤ K / 2 := div_nonneg hK.le (by norm_num)
    have eκ := LAW_kap_cast K B hB
    have eV : ((K / 2 : ℚ) : ℝ) = 1 / 2 * (K : ℝ) := by push_cast; ring
    have hS := LAW_ansCD_max hv hO (K / (B + B)) (K / 2) (U2 owner ω) hκ hV
    have hW := LAW_ansCD_max hv hO (K / (B + B)) (K / 2) (U2 owner ω \ G owner i) hκ hV
    rw [eκ, eV] at hS hW
    have hWm : WmK owner v (B : ℝ) (knapF owner C v B D orc) ω c i =
        v (ansCD (orc c) (K / (B + B)) (K / 2) (U2 owner ω \ G owner i)) -
          1 / 2 * (K : ℝ) / B * totalCost owner c
            (ansCD (orc c) (K / (B + B)) (K / 2) (U2 owner ω \ G owner i)) := by
      unfold WmK
      rw [LAW_knapF hC hv hB horc hg]
      exact LAW_fmax_cdmax hW
    rw [hWm]
    have hsel : selA (orc c) owner B D D ω = ansCD (orc c) (K / (B + B)) (K / 2) (U2 owner ω) := rfl
    by_cases hi : ∃ e, owner e = i
    · rw [if_pos ⟨hK, hi⟩]
      unfold payA objQ
      rw [← hKdef, hsel]
      push_cast
      rw [LAW_costTot hO hc, LAW_costTot hO hc, LAW_costTot hO hc, LAW_valQ hO, LAW_valQ hO,
        show (K : ℝ) / ((B : ℝ) + B) = 1 / 2 * (K : ℝ) / B by push_cast at eκ; exact eκ,
        totalCost_of_subset_G owner hc Finset.inter_subset_right]
    · rw [if_neg (fun h => hi h.2)]
      have hG : G owner i = ∅ := by
        ext e
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun h => hi ⟨e, h⟩
      rw [hG, Finset.sdiff_empty, Finset.inter_empty, (hc i).2.1, hsel]
      push_cast
      simp
  · have hKr : ¬ (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [if_neg hKr, if_neg (fun h => hK h.1)]
    simp

end BranchA

section Folds

theorem LAW_foldl_max {α : Type*} (L : List α) (P : α → Prop) (f : α → ℚ)
    (step : ℚ → α → ℚ)
    (hstep : ∀ q e, (P e ∧ q < f e → step q e = f e) ∧ (¬ (P e ∧ q < f e) → step q e = q))
    (q0 : ℚ) :
    q0 ≤ L.foldl step q0 ∧ (∀ e ∈ L, P e → f e ≤ L.foldl step q0) ∧
      (L.foldl step q0 = q0 ∨ ∃ e ∈ L, P e ∧ L.foldl step q0 = f e) := by
  induction L generalizing q0 with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨i1, i2, i3⟩ := ih (step q0 a)
    by_cases h : P a ∧ q0 < f a
    · rw [(hstep q0 a).1 h] at i1 i2 i3 ⊢
      refine ⟨h.2.le.trans i1, ?_, ?_⟩
      · rintro e (rfl | he) hPe
        · exact i1
        · exact i2 e he hPe
      · rcases i3 with h3 | ⟨e, he, hPe, h3⟩
        · exact Or.inr ⟨a, Or.inl rfl, h.1, h3⟩
        · exact Or.inr ⟨e, Or.inr he, hPe, h3⟩
    · rw [(hstep q0 a).2 h] at i1 i2 i3 ⊢
      refine ⟨i1, ?_, ?_⟩
      · rintro e (rfl | he) hPe
        · by_contra hlt
          push Not at hlt
          exact h ⟨hPe, lt_of_le_of_lt i1 hlt⟩
        · exact i2 e he hPe
      · rcases i3 with h3 | ⟨e, he, hPe, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨e, Or.inr he, hPe, h3⟩

open Classical in
theorem LAW_foldl_min {α X : Type*} {k : ℕ} (L : List α) (P : α → Prop) (own : α → Fin k)
    (g : Fin k → X) (step : Option (Fin k × X) → α → Option (Fin k × X))
    (hstep : ∀ (o : Option (Fin k)) e,
      step (o.map (fun i => (i, g i))) e =
        (if P e ∧ (o = none ∨ ∃ m, o = some m ∧ own e < m) then some (own e) else o).map
          (fun i => (i, g i)))
    (o0 : Option (Fin k)) :
    ∃ o : Option (Fin k), L.foldl step (o0.map (fun i => (i, g i))) = o.map (fun i => (i, g i)) ∧
      (o = none ↔ (o0 = none ∧ ∀ e ∈ L, ¬ P e)) ∧
      ∀ m, o = some m → ((o0 = some m ∨ ∃ e ∈ L, P e ∧ own e = m) ∧
        (∀ x, o0 = some x → m ≤ x) ∧ ∀ e ∈ L, P e → m ≤ own e) := by
  induction L generalizing o0 with
  | nil =>
    refine ⟨o0, rfl, by simp, ?_⟩
    rintro m rfl
    simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [hstep]
    obtain ⟨o, h1, h2, h3⟩ := ih (if P a ∧ (o0 = none ∨ ∃ m, o0 = some m ∧ own a < m)
      then some (own a) else o0)
    refine ⟨o, h1, ?_, ?_⟩
    · rw [h2]
      by_cases hc : P a ∧ (o0 = none ∨ ∃ m, o0 = some m ∧ own a < m)
      · rw [if_pos hc]
        simp only [reduceCtorEq, false_and, false_iff, not_and, not_forall, not_not]
        intro _
        exact ⟨a, Or.inl rfl, hc.1⟩
      · rw [if_neg hc]
        constructor
        · rintro ⟨hn, hL⟩
          refine ⟨hn, ?_⟩
          rintro e (rfl | he)
          · intro hP; exact hc ⟨hP, Or.inl hn⟩
          · exact hL e he
        · rintro ⟨hn, hL⟩
          exact ⟨hn, fun e he => hL e (Or.inr he)⟩
    · intro m hm
      obtain ⟨h31, h32, h33⟩ := h3 m hm
      by_cases hc : P a ∧ (o0 = none ∨ ∃ m, o0 = some m ∧ own a < m)
      · rw [if_pos hc] at h31 h32
        have hma : m ≤ own a := h32 _ rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases h31 with h | ⟨e, he, hPe, hem⟩
          · exact Or.inr ⟨a, Or.inl rfl, hc.1, Option.some_inj.mp h⟩
          · exact Or.inr ⟨e, Or.inr he, hPe, hem⟩
        · intro x hx
          rcases hc.2 with h | ⟨m', hm', hlt⟩
          · rw [h] at hx; exact absurd hx (by simp)
          · rw [hx] at hm'; cases hm'; exact hma.trans hlt.le
        · rintro e (rfl | he) hPe
          · exact hma
          · exact h33 e he hPe
      · rw [if_neg hc] at h31 h32
        refine ⟨?_, h32, ?_⟩
        · rcases h31 with h | ⟨e, he, hPe, hem⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, Or.inr he, hPe, hem⟩
        · rintro e (rfl | he) hPe
          · by_contra hlt
            push Not at hlt
            apply hc
            refine ⟨hPe, ?_⟩
            cases ho : o0 with
            | none => exact Or.inl rfl
            | some x => exact Or.inr ⟨x, rfl, lt_of_lt_of_le hlt (h32 x ho)⟩
          · exact h33 e he hPe

end Folds

section Leaders
variable {n k : ℕ}

theorem LAW_leader_owner (owner : Fin n → Fin k) (e : Fin n) :
    owner (leader owner e) = owner e := by
  have := Finset.min'_mem (univ.filter (fun f => owner f = owner e)) ⟨e, by simp⟩
  exact (Finset.mem_filter.mp this).2

theorem LAW_leader_congr (owner : Fin n → Fin k) {e e' : Fin n} (h : owner e = owner e') :
    leader owner e = leader owner e' := by
  unfold leader
  congr 1
  ext f
  simp [h]

theorem LAW_leader_idem (owner : Fin n → Fin k) (e : Fin n) :
    leader owner (leader owner e) = leader owner e :=
  LAW_leader_congr owner (LAW_leader_owner owner e)

theorem LAW_G_empty (owner : Fin n → Fin k) {i : Fin k} (hi : ¬ ∃ e, owner e = i) :
    G owner i = ∅ := by
  ext e
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact fun h => hi ⟨e, h⟩

theorem LAW_mem_G {owner : Fin n → Fin k} {i : Fin k} {e : Fin n} :
    e ∈ G owner i ↔ owner e = i := by
  simp [G]

end Leaders

section BranchB1
variable {n k : ℕ} {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)}
  {v : Finset (Fin n) → ℝ} {B : ℚ} {D : ℕ} {orc : Profile n k → Oracle} {c : Profile n k}

theorem LAW_apxF (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hg : GoodC C v c) (i : Fin k) :
    apxF owner C v B D orc i (c i) = ((apxR (orc c) owner B D D i : ℚ) : ℝ) := by
  have hex : ∃ c', GoodC C v c' ∧ c' i = c i := ⟨c, hg, rfl⟩
  unfold apxF
  rw [dif_pos hex]
  obtain ⟨hg', hag⟩ := hex.choose_spec
  unfold apxR
  obtain ⟨a1, a2, a3⟩ := LAW_agree hC hv orc horc hex.choose c hg' hg (G owner i) (by
    intro e he
    rw [LAW_mem_G.mp he]
    exact hag)
  rw [LAW_knapR_congr _ _ owner B hB D D _ a1 a2 a3]

theorem LAW_apxR_bounds (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (hc : ∀ i, IsCostFn owner i (c i))
    (hsup : ∀ i, IsSuperadditive (c i)) {O : Oracle} (hO : IsCDemandOracle owner v c O)
    (hB : 0 < B) (hD : 6 ≤ D) (i : Fin k) :
    0 ≤ apxR O owner B D D i ∧ ((¬ ∃ e, owner e = i) → apxR O owner B D D i = 0) := by
  have h := knapR_correct owner v hv hxos hmono c hc hsup O hO B hB (G owner i) D hD
  refine ⟨h.1, fun hi => ?_⟩
  have h2 := h.2.1
  rw [LAW_G_empty owner hi] at h2
  have h3 : vStar owner v (B : ℝ) c ∅ ≤ 0 := by
    unfold vStar
    apply fmax_le' le_rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty] at ha
    rw [ha.1, hv.1]
  unfold apxR
  rw [LAW_G_empty owner hi]
  have : ((knapR O owner B D D ∅ : ℚ) : ℝ) ≤ 0 := h2.trans h3
  have h0 := h.1
  rw [LAW_G_empty owner hi] at h0
  exact le_antisymm (by exact_mod_cast this) h0

theorem LAW_ValB (O : Oracle) (R Dd : ℕ) (ω : Split k)
    (ha0 : ∀ i, 0 ≤ apxR O owner B R Dd i)
    (haz : ∀ i, (¬ ∃ e, owner e = i) → apxR O owner B R Dd i = 0) :
    fmax (univ.filter (fun i => ω i = false)) (fun i => ((apxR O owner B R Dd i : ℚ) : ℝ)) =
      ((ValB O owner B R Dd ω : ℚ) : ℝ) := by
  obtain ⟨i1, i2, i3⟩ : 0 ≤ ValB O owner B R Dd ω ∧
      (∀ e ∈ List.finRange n, (leader owner e = e ∧ ω (owner e) = false) →
        apxR O owner B R Dd (owner e) ≤ ValB O owner B R Dd ω) ∧
      (ValB O owner B R Dd ω = 0 ∨ ∃ e ∈ List.finRange n,
        (leader owner e = e ∧ ω (owner e) = false) ∧
          ValB O owner B R Dd ω = apxR O owner B R Dd (owner e)) :=
    LAW_foldl_max (List.finRange n) (fun e => leader owner e = e ∧ ω (owner e) = false)
      (fun e => apxR O owner B R Dd (owner e)) _ (by
        intro q e
        constructor
        · intro h; exact if_pos ⟨h.1.1, h.1.2, h.2⟩
        · intro h; exact if_neg (fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩)) 0
  apply le_antisymm
  · apply fmax_le' (by exact_mod_cast i1)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases he : ∃ e, owner e = i
    · obtain ⟨e, rfl⟩ := he
      have := i2 (leader owner e) (List.mem_finRange _)
        ⟨LAW_leader_idem owner e, by rw [LAW_leader_owner owner]; exact hi⟩
      rw [LAW_leader_owner owner] at this
      exact_mod_cast this
    · show ((apxR O owner B R Dd i : ℚ) : ℝ) ≤ _
      rw [haz i he]
      exact_mod_cast i1
  · rcases i3 with h | ⟨e, _, hPe, h⟩
    · rw [h]
      push_cast
      exact LAW_fmax_nonneg (fun i _ => by exact_mod_cast ha0 i)
    · rw [h]
      exact le_fmax (f := fun i => ((apxR O owner B R Dd i : ℚ) : ℝ)) (by simp [hPe.2])

end BranchB1

section BranchB2
variable {n k : ℕ} {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)}
  {v : Finset (Fin n) → ℝ} {B : ℚ} {D : ℕ} {orc : Profile n k → Oracle} {c : Profile n k}

theorem LAW_m1F (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hg : GoodC C v c) (i : Fin k) (V : ℚ)
    (hV : 0 ≤ V) :
    m1F owner C v B orc i (V : ℝ) (c i) = m1R (orc c) owner B i V := by
  have hex : ∃ x : ℚ × Profile n k, ((x.1 : ℚ) : ℝ) = (V : ℝ) ∧ GoodC C v x.2 ∧ x.2 i = c i :=
    ⟨(V, c), rfl, hg, rfl⟩
  unfold m1F
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  have hq : hex.choose.1 = V := by exact_mod_cast h1
  unfold m1R
  rw [hq]
  obtain ⟨-, -, a3⟩ := LAW_agree hC hv orc horc hex.choose.2 c h2 hg (G owner i) (by
    intro e he
    rw [LAW_mem_G.mp he]
    exact h3)
  exact (a3 _ _ (div_nonneg hV (by linarith)) (div_nonneg hV (by norm_num))).1

theorem LAW_m2Fo_spec (i : Fin k) (Val : ℝ) (ci : CostFn n) :
    (m2Fo owner v i Val ci = none ↔ ∀ e, ¬ (owner e = i ∧ ¬ v {e} < Val / 8)) ∧
      ∀ g, m2Fo owner v i Val ci = some g → owner g = i ∧ ¬ v {g} < Val / 8 := by
  unfold m2Fo
  suffices H : ∀ (L : List (Fin n)) (st : Option (Fin n)),
      ((L.foldl (fun st f =>
        if owner f = i ∧ ¬ v {f} < Val / 8 then
          (match st with
           | none => some f
           | some g => if ci {f} < ci {g} then some f else some g)
        else st) st = none) ↔ (st = none ∧ ∀ e ∈ L, ¬ (owner e = i ∧ ¬ v {e} < Val / 8))) ∧
      ∀ g, (L.foldl (fun st f =>
        if owner f = i ∧ ¬ v {f} < Val / 8 then
          (match st with
           | none => some f
           | some g => if ci {f} < ci {g} then some f else some g)
        else st) st = some g) → (st = some g ∨ (owner g = i ∧ ¬ v {g} < Val / 8)) by
    obtain ⟨h1, h2⟩ := H (List.finRange n) none
    refine ⟨⟨fun h e => (h1.mp h).2 e (List.mem_finRange e),
      fun h => h1.mpr ⟨rfl, fun e _ => h e⟩⟩, fun g hg => ?_⟩
    rcases h2 g hg with h | h
    · exact absurd h (by simp)
    · exact h
  intro L
  induction L with
  | nil => intro st; exact ⟨by simp, fun g hg => Or.inl hg⟩
  | cons f L ih =>
    intro st
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hf : owner f = i ∧ ¬ v {f} < Val / 8
    · rw [if_pos hf]
      cases st with
      | none =>
        obtain ⟨h1, h2⟩ := ih (some f)
        refine ⟨⟨fun h => absurd (h1.mp h).1 (by simp), fun h => absurd (h.2 f (Or.inl rfl)) (not_not.mpr hf)⟩, fun g hg => ?_⟩
        rcases h2 g hg with h | h
        · cases h; exact Or.inr hf
        · exact Or.inr h
      | some g0 =>
        simp only
        split_ifs with hlt
        · obtain ⟨h1, h2⟩ := ih (some f)
          refine ⟨⟨fun h => absurd (h1.mp h).1 (by simp), fun h => absurd h.1 (by simp)⟩,
            fun g hg => ?_⟩
          rcases h2 g hg with h | h
          · cases h; exact Or.inr hf
          · exact Or.inr h
        · obtain ⟨h1, h2⟩ := ih (some g0)
          refine ⟨⟨fun h => absurd (h1.mp h).1 (by simp), fun h => absurd h.1 (by simp)⟩,
            fun g hg => ?_⟩
          rcases h2 g hg with h | h
          · exact Or.inl h
          · exact Or.inr h
    · rw [if_neg hf]
      obtain ⟨h1, h2⟩ := ih st
      refine ⟨?_, h2⟩
      rw [h1]
      constructor
      · rintro ⟨hn, hL⟩
        refine ⟨hn, ?_⟩
        rintro e (rfl | he)
        · exact hf
        · exact hL e he
      · rintro ⟨hn, hL⟩
        exact ⟨hn, fun e he => hL e (Or.inr he)⟩

theorem LAW_costTot_single {O : Oracle} (hO : IsCDemandOracle owner v c O)
    (hc : ∀ i, IsCostFn owner i (c i)) (f : Fin n) :
    ((costTot O owner {f} : ℚ) : ℝ) = c (owner f) {f} := by
  rw [LAW_costTot hO hc]
  exact totalCost_of_subset_G owner hc (Finset.singleton_subset_iff.mpr (LAW_mem_G.mpr rfl))

theorem LAW_m2R {O : Oracle} (hO : IsCDemandOracle owner v c O)
    (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k) (V : ℚ) :
    m2R O owner i V = (m2Fo owner v i (V : ℝ) (c i)).map (fun g => (g, costTot O owner {g})) := by
  unfold m2R m2Fo
  suffices H : ∀ (L : List (Fin n)) (st : Option (Fin n)), (∀ g, st = some g → owner g = i) →
      L.foldl (fun st f =>
        if owner f = i ∧ ¬ valQ O {f} < V / 8 then
          (match st with
           | none => some (f, costTot O owner {f})
           | some (g, x) => if costTot O owner {f} < x then some (f, costTot O owner {f})
              else some (g, x))
        else st) (st.map (fun g => (g, costTot O owner {g}))) =
      (L.foldl (fun st f =>
        if owner f = i ∧ ¬ v {f} < (V : ℝ) / 8 then
          (match st with
           | none => some f
           | some g => if c i {f} < c i {g} then some f else some g)
        else st) st).map (fun g => (g, costTot O owner {g})) from
    H (List.finRange n) none (by simp)
  intro L
  induction L with
  | nil => intro st _; rfl
  | cons f L ih =>
    intro st hst
    simp only [List.foldl_cons]
    have hcond : (owner f = i ∧ ¬ valQ O {f} < V / 8) ↔ (owner f = i ∧ ¬ v {f} < (V : ℝ) / 8) := by
      rw [← LAW_valQ hO {f}]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (by exact_mod_cast h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (by exact_mod_cast h)⟩
    by_cases hf : owner f = i ∧ ¬ v {f} < (V : ℝ) / 8
    · rw [if_pos (hcond.mpr hf), if_pos hf]
      cases st with
      | none =>
        exact ih (some f) (by intro g hg; cases hg; exact hf.1)
      | some g0 =>
        have hg0 := hst g0 rfl
        simp only [Option.map_some]
        have hlt : (costTot O owner {f} < costTot O owner {g0}) ↔ c i {f} < c i {g0} := by
          have e1 := LAW_costTot_single hO hc f
          have e2 := LAW_costTot_single hO hc g0
          rw [hf.1] at e1; rw [hg0] at e2
          rw [← e1, ← e2]
          exact_mod_cast Iff.rfl
        by_cases h : c i {f} < c i {g0}
        · rw [if_pos (hlt.mpr h), if_pos h]
          exact ih (some f) (by intro g hg; cases hg; exact hf.1)
        · rw [if_neg (mt hlt.mp h), if_neg h]
          exact ih (some g0) (by intro g hg; cases hg; exact hg0)
    · rw [if_neg (mt hcond.mp hf), if_neg hf]
      exact ih st hst

end BranchB2

section BranchB3
variable {n k : ℕ} {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)}
  {v : Finset (Fin n) → ℝ} {B : ℚ} {D : ℕ} {orc : Profile n k → Oracle} {c : Profile n k}

theorem LAW_objQ {O : Oracle} (hO : IsCDemandOracle owner v c O)
    (hc : ∀ i, IsCostFn owner i (c i)) (κ : ℚ) (S : Finset (Fin n)) :
    ((objQ O owner κ S : ℚ) : ℝ) = v S - (κ : ℝ) * totalCost owner c S := by
  unfold objQ
  push_cast
  rw [LAW_valQ hO, LAW_costTot hO hc]

theorem LAW_mj (hn : 0 < n) (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hg : GoodC C v c) (j : Bool) (i : Fin k)
    (V : ℚ) (hV : 0 < V) :
    (mechMj owner v (B : ℝ) (m1F owner C v B orc) (m2F hn owner v) j i (V : ℝ)).flag (c i) =
        (mjR (orc c) owner B j i V).1 ∧
      (mechMj owner v (B : ℝ) (m1F owner C v B orc) (m2F hn owner v) j i (V : ℝ)).alloc (c i) =
        (mjR (orc c) owner B j i V).2.1 ∧
      (mechMj owner v (B : ℝ) (m1F owner C v B orc) (m2F hn owner v) j i (V : ℝ)).pay (c i) =
        (((mjR (orc c) owner B j i V).2.2 : ℚ) : ℝ) := by
  have hO := horc.2 c hg.1 hg.2
  have hc : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hg.1 i)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  cases j with
  | false =>
    simp only [mechMj, Bool.false_eq_true, if_false]
    unfold mechM1 mjR
    simp only [Bool.false_eq_true, if_false]
    rw [LAW_m1F hC hv hB horc hg i V hV.le]
    set S := m1R (orc c) owner B i V with hSdef
    have hS := LAW_ansCD_max hv hO (V / (B + B)) (V / 2) (G owner i)
      (div_nonneg hV.le (by linarith)) (div_nonneg hV.le (by norm_num))
    have hSG : S ⊆ G owner i := hS.1
    have hobj : ((objQ (orc c) owner (V / (B + B)) S : ℚ) : ℝ) =
        v S - (V : ℝ) / (2 * B) * c i S := by
      rw [LAW_objQ hO hc, totalCost_of_subset_G owner hc hSG]
      push_cast
      ring
    have hiff : ((V : ℝ) / 8 ≤ v S - (V : ℝ) / (2 * B) * c i S) ↔
        ¬ objQ (orc c) owner (V / (B + B)) S < V / 8 := by
      rw [not_lt, ← hobj]
      constructor
      · intro h
        have : ((V / 8 : ℚ) : ℝ) ≤ ((objQ (orc c) owner (V / (B + B)) S : ℚ) : ℝ) := by
          push_cast; exact h
        exact_mod_cast this
      · intro h; have : ((V / 8 : ℚ) : ℝ) ≤ ((objQ (orc c) owner (V / (B + B)) S : ℚ) : ℝ) :=
          by exact_mod_cast h
        push_cast at this; exact this
    by_cases h : objQ (orc c) owner (V / (B + B)) S < V / 8
    · have h' : ¬ ((V : ℝ) / 8 ≤ v S - (V : ℝ) / (2 * B) * c i S) := fun h' => hiff.mp h' h
      simp only [h, h', if_true, if_false, decide_false]
      simp
    · have h' : ((V : ℝ) / 8 ≤ v S - (V : ℝ) / (2 * B) * c i S) := hiff.mpr h
      simp only [h, h', if_true, if_false, decide_true]
      refine ⟨trivial, trivial, ?_⟩
      push_cast
      rw [LAW_valQ hO]
      ring
  | true =>
    simp only [mechMj, if_true]
    unfold mechM2 mjR
    simp only [if_true]
    rw [LAW_m2R hO hc i V]
    obtain ⟨hs1, hs2⟩ := LAW_m2Fo_spec (owner := owner) (v := v) i (V : ℝ) (c i)
    have hm2 : m2F hn owner v i (V : ℝ) (c i) =
        (m2Fo owner v i (V : ℝ) (c i)).getD ⟨0, hn⟩ := rfl
    rw [hm2]
    cases hm : m2Fo owner v i (V : ℝ) (c i) with
    | none =>
      have hno : ¬ ∃ e ∈ G owner i, (V : ℝ) / 8 ≤ v {e} := by
        rintro ⟨e, he, hle⟩
        exact (hs1.mp hm) e ⟨LAW_mem_G.mp he, not_lt.mpr hle⟩
      simp [hno]
    | some g =>
      obtain ⟨hg1, hg2⟩ := hs2 g hm
      have hex : ∃ e ∈ G owner i, (V : ℝ) / 8 ≤ v {e} := ⟨g, LAW_mem_G.mpr hg1, not_lt.mp hg2⟩
      have hcg := LAW_costTot_single hO hc g
      rw [hg1] at hcg
      have hiff : c i {g} ≤ (B : ℝ) ↔ ¬ B < costTot (orc c) owner {g} := by
        rw [not_lt, ← hcg]
        exact_mod_cast Iff.rfl
      simp only [Option.map_some, Option.getD_some]
      by_cases h : B < costTot (orc c) owner {g}
      · have h' : ¬ c i {g} ≤ (B : ℝ) := fun h' => hiff.mp h' h
        simp [h, h']
      · have h' : c i {g} ≤ (B : ℝ) := hiff.mpr h
        simp [h, h', hex]

end BranchB3

section BranchB4
variable {n k : ℕ}

theorem LAW_winR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (j : Bool) (ω : Split k)
    (V : ℚ) :
    ∃ o : Option (Fin k),
      winR O owner B j ω V =
        o.map (fun i => (i, (mjR O owner B j i V).2.1, (mjR O owner B j i V).2.2)) ∧
      (o = none ↔ ∀ e, ¬ (leader owner e = e ∧ ω (owner e) = true ∧
        (mjR O owner B j (owner e) V).1 = true)) ∧
      ∀ m, o = some m →
        (∃ e, (leader owner e = e ∧ ω (owner e) = true ∧
          (mjR O owner B j (owner e) V).1 = true) ∧ owner e = m) ∧
        ∀ e, (leader owner e = e ∧ ω (owner e) = true ∧
          (mjR O owner B j (owner e) V).1 = true) → m ≤ owner e := by
  obtain ⟨o, h1, h2, h3⟩ := LAW_foldl_min (List.finRange n)
    (fun e => leader owner e = e ∧ ω (owner e) = true ∧ (mjR O owner B j (owner e) V).1 = true)
    owner (fun i => ((mjR O owner B j i V).2.1, (mjR O owner B j i V).2.2))
    (fun st e =>
      if leader owner e = e ∧ ω (owner e) = true ∧
          st.elim true (fun x => decide (owner e < x.1)) = true then
        (if (mjR O owner B j (owner e) V).1 then
          some (owner e, (mjR O owner B j (owner e) V).2.1, (mjR O owner B j (owner e) V).2.2)
         else st)
      else st)
    (by
      intro o e
      rcases o with _ | m
      · by_cases h1 : leader owner e = e <;> by_cases h2 : ω (owner e) = true <;>
          by_cases h3 : (mjR O owner B j (owner e) V).1 = true <;> simp [h1, h2, h3]
      · by_cases h1 : leader owner e = e <;> by_cases h2 : ω (owner e) = true <;>
          by_cases h3 : (mjR O owner B j (owner e) V).1 = true <;>
          by_cases h4 : owner e < m <;> simp [h1, h2, h3, h4]) none
  refine ⟨o, h1, ?_, ?_⟩
  · rw [h2]
    simp
  · intro m hm
    obtain ⟨h31, -, h33⟩ := h3 m hm
    refine ⟨?_, fun e he => h33 e (List.mem_finRange e) he⟩
    rcases h31 with h | ⟨e, -, hPe, hem⟩
    · exact absurd h (by simp)
    · exact ⟨e, hPe, hem⟩

end BranchB4

section BranchB5
variable {n k : ℕ} {owner : Fin n → Fin k} {C : Fin k → Set (CostFn n)}
  {v : Finset (Fin n) → ℝ} {B : ℚ} {D : ℕ} {orc : Profile n k → Oracle} {c : Profile n k}

theorem LAW_mjR_item {O : Oracle} (hv : IsValuation v) (hO : IsCDemandOracle owner v c O)
    (hc : ∀ i, IsCostFn owner i (c i)) (hB : 0 < B) (j : Bool) (i : Fin k) (V : ℚ)
    (hV : 0 < V) (h : (mjR O owner B j i V).1 = true) : ∃ e, owner e = i := by
  by_contra hi
  have hG := LAW_G_empty owner hi
  cases j with
  | false =>
    unfold mjR at h
    simp only [Bool.false_eq_true, if_false] at h
    by_cases hlt : objQ O owner (V / (B + B)) (m1R O owner B i V) < V / 8
    · rw [if_pos hlt] at h; simp at h
    · have hS := LAW_ansCD_max hv hO (V / (B + B)) (V / 2) (G owner i)
        (div_nonneg hV.le (by linarith)) (div_nonneg hV.le (by norm_num))
      have hS0 : m1R O owner B i V = ∅ := by
        have := hS.1; unfold m1R; rw [hG] at this ⊢; exact Finset.subset_empty.mp this
      rw [hS0] at hlt
      apply hlt
      have h0 : ((objQ O owner (V / (B + B)) ∅ : ℚ) : ℝ) = 0 := by
        rw [LAW_objQ hO hc, hv.1]
        simp [totalCost, (hc _).2.1]
      have h0' : objQ O owner (V / (B + B)) ∅ = 0 := by exact_mod_cast h0
      rw [h0']
      positivity
  | true =>
    unfold mjR at h
    simp only [if_true] at h
    rw [LAW_m2R hO hc i V] at h
    obtain ⟨-, hs2⟩ := LAW_m2Fo_spec (owner := owner) (v := v) i (V : ℝ) (c i)
    cases hm : m2Fo owner v i (V : ℝ) (c i) with
    | none => rw [hm] at h; simp at h
    | some g => exact hi ⟨g, (hs2 g hm).1⟩

theorem LAW_branchB (hn : 0 < n) (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v) (hB : 0 < B)
    (horc : IsCDemandOracleFamily owner C v orc) (hD : 6 ≤ D) (hg : GoodC C v c)
    (ω' : Split k) (j : Bool) :
    (cdemdMech owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc) (m2F hn owner v)
        (ω', j)).alloc c = allocB (orc c) owner B D D ω' j ∧
      ∀ i, (cdemdMech owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc)
        (m2F hn owner v) (ω', j)).pay c i = ((paysB (orc c) owner B D D ω' j i : ℚ) : ℝ) := by
  have hO := horc.2 c hg.1 hg.2
  have hc : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hg.1 i)
  have hsup : ∀ i, IsSuperadditive (c i) := fun i => hsupC i _ (hg.1 i)
  set V := ValB (orc c) owner B D D ω' with hVdef
  have hT : targetVal (apxF owner C v B D orc) ω' c = (V : ℝ) := by
    unfold targetVal
    rw [fmax_congr (g := fun i => ((apxR (orc c) owner B D D i : ℚ) : ℝ))
      (fun i _ => LAW_apxF hC hv hB horc hg i)]
    exact LAW_ValB (orc c) D D ω'
      (fun i => (LAW_apxR_bounds hv hxos hmono hc hsup hO hB hD i).1)
      (fun i => (LAW_apxR_bounds hv hxos hmono hc hsup hO hB hD i).2)
  by_cases hV : 0 < V
  · have hmj := fun i => LAW_mj hn hC hv hB horc hg j i V hV
    obtain ⟨o, ho, hnone, hsome⟩ := LAW_winR (orc c) owner B j ω' V
    have hout : outBR (orc c) owner B D D ω' j =
        o.map (fun i => (i, (mjR (orc c) owner B j i V).2.1, (mjR (orc c) owner B j i V).2.2)) := by
      unfold outBR
      rw [← hVdef, if_pos hV]
      exact ho
    have hflag : ∀ i, (mechMj owner v (B : ℝ) (m1F owner C v B orc) (m2F hn owner v) (ω', j).2 i
        (targetVal (apxF owner C v B D orc) (ω', j).1 c)).flag (c i) =
          (mjR (orc c) owner B j i V).1 := by
      intro i
      simp only
      rw [hT]
      exact (hmj i).1
    have hlead : ∀ i, ω' i = true → (mjR (orc c) owner B j i V).1 = true →
        ∃ e, (leader owner e = e ∧ ω' (owner e) = true ∧
          (mjR (orc c) owner B j (owner e) V).1 = true) ∧ owner e = i := by
      intro i h1 h2
      obtain ⟨e, rfl⟩ := LAW_mjR_item hv hO hc hB j i V hV h2
      refine ⟨leader owner e, ⟨LAW_leader_idem owner e, ?_, ?_⟩, LAW_leader_owner owner e⟩
      · rw [LAW_leader_owner owner]; exact h1
      · rw [LAW_leader_owner owner]; exact h2
    have hwin : cdemdWinner owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc)
        (m2F hn owner v) (ω', j) c = o := by
      cases o with
      | none =>
        cases hw : cdemdWinner owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc)
            (m2F hn owner v) (ω', j) c with
        | none => rfl
        | some w =>
          obtain ⟨-, hw1, hw2, -⟩ := (winner_eq_some owner v (B : ℝ) (apxF owner C v B D orc)
            (m1F owner C v B orc) (m2F hn owner v) (ω', j) c w).mp hw
          rw [hflag] at hw2
          obtain ⟨e, he, -⟩ := hlead w hw1 hw2
          exact absurd he (hnone.mp rfl e)
      | some m =>
        obtain ⟨⟨e, hPe, hem⟩, hmin⟩ := hsome m rfl
        apply (winner_eq_some owner v (B : ℝ) (apxF owner C v B D orc)
            (m1F owner C v B orc) (m2F hn owner v) (ω', j) c m).mpr
        refine ⟨by simp only; rw [hT]; exact_mod_cast hV, ?_, ?_, ?_⟩
        · rw [← hem]; exact hPe.2.1
        · rw [hflag, ← hem]; exact hPe.2.2
        · intro j' hj' hj'ω
          rw [hflag]
          by_contra hf
          simp only [Bool.not_eq_false] at hf
          obtain ⟨e', he', he'j⟩ := hlead j' hj'ω hf
          have := hmin e' he'
          rw [he'j] at this
          exact absurd hj' (not_lt.mpr this)
    cases o with
    | none =>
      refine ⟨?_, fun i => ?_⟩
      · rw [cdemd_alloc_none owner v (B : ℝ) _ _ _ hwin]
        unfold allocB; rw [hout]; rfl
      · rw [cdemd_pay_none owner v (B : ℝ) _ _ _ hwin]
        unfold paysB; rw [hout]; simp
    | some m =>
      have hm := hmj m
      refine ⟨?_, fun i => ?_⟩
      · rw [cdemd_alloc_some owner v (B : ℝ) _ _ _ hwin]
        unfold allocB; rw [hout]
        simp only [Option.map_some]
        rw [hT]
        exact hm.2.1
      · rw [cdemd_pay_some owner v (B : ℝ) _ _ _ hwin]
        unfold paysB; rw [hout]
        simp only [Option.map_some]
        split_ifs with hmi
        · rw [hT]; exact hm.2.2
        · simp
  · have hwin : cdemdWinner owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc)
        (m2F hn owner v) (ω', j) c = none := by
      cases hw : cdemdWinner owner v (B : ℝ) (apxF owner C v B D orc) (m1F owner C v B orc)
          (m2F hn owner v) (ω', j) c with
      | none => rfl
      | some w =>
        obtain ⟨hpos, -⟩ := (winner_eq_some owner v (B : ℝ) (apxF owner C v B D orc)
          (m1F owner C v B orc) (m2F hn owner v) (ω', j) c w).mp hw
        simp only at hpos
        rw [hT] at hpos
        exact absurd (by exact_mod_cast hpos) hV
    have hout : outBR (orc c) owner B D D ω' j = none := by
      unfold outBR
      rw [← hVdef, if_neg hV]
    refine ⟨?_, fun i => ?_⟩
    · rw [cdemd_alloc_none owner v (B : ℝ) _ _ _ hwin]
      unfold allocB; rw [hout]
    · rw [cdemd_pay_none owner v (B : ℝ) _ _ _ hwin]
      unfold paysB; rw [hout]; simp

end BranchB5

section Avg
variable {n k : ℕ}

theorem LAW_splitOf_owner (owner : Fin n → Fin k) (r : Fin n → Bool) (e : Fin n) :
    splitOf owner r (owner e) = r (leader owner e) := by
  unfold splitOf
  rw [dif_pos ⟨e, rfl⟩]
  exact congrArg r (LAW_leader_congr owner
    (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', owner e' = owner e)))

open Classical in
noncomputable def LAW_psi (owner : Fin n → Fin k) (x : (Fin n → Bool) × Split k) :
    (Fin n → Bool) × Split k :=
  (fun e => if leader owner e = e then x.2 (owner e) else x.1 e,
   fun i => if h : ∃ e, owner e = i then x.1 (leader owner h.choose) else x.2 i)

theorem LAW_psi_invol (owner : Fin n → Fin k) : Function.Involutive (LAW_psi owner) := by
  rintro ⟨r, ω⟩
  refine Prod.ext ?_ ?_
  · funext e
    show (if leader owner e = e then (LAW_psi owner (r, ω)).2 (owner e)
      else (LAW_psi owner (r, ω)).1 e) = r e
    by_cases he : leader owner e = e
    · rw [if_pos he]
      show (if h : ∃ e', owner e' = owner e then r (leader owner h.choose) else ω (owner e)) = r e
      rw [dif_pos ⟨e, rfl⟩]
      rw [LAW_leader_congr owner (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', owner e' = owner e)), he]
    · rw [if_neg he]
      show (if leader owner e = e then ω (owner e) else r e) = r e
      rw [if_neg he]
  · funext i
    show (if h : ∃ e, owner e = i then (LAW_psi owner (r, ω)).1 (leader owner h.choose)
      else (LAW_psi owner (r, ω)).2 i) = ω i
    by_cases hi : ∃ e, owner e = i
    · rw [dif_pos hi]
      show (if leader owner (leader owner hi.choose) = leader owner hi.choose then
        ω (owner (leader owner hi.choose)) else r (leader owner hi.choose)) = ω i
      rw [if_pos (LAW_leader_idem owner _), LAW_leader_owner owner, Classical.choose_spec hi]
    · rw [dif_neg hi]
      show (if h : ∃ e, owner e = i then r (leader owner h.choose) else ω i) = ω i
      rw [dif_neg hi]

theorem LAW_psi_split (owner : Fin n → Fin k) (x : (Fin n → Bool) × Split k) (e : Fin n) :
    splitOf owner (LAW_psi owner x).1 (owner e) = x.2 (owner e) := by
  rw [LAW_splitOf_owner]
  show (if leader owner (leader owner e) = leader owner e then x.2 (owner (leader owner e))
    else x.1 (leader owner e)) = x.2 (owner e)
  rw [if_pos (LAW_leader_idem owner e), LAW_leader_owner owner]

theorem LAW_avg (owner : Fin n → Fin k) (F : Split k → ℝ)
    (hF : ∀ ω ω' : Split k, (∀ e, ω (owner e) = ω' (owner e)) → F ω = F ω') :
    ∑ r : Fin n → Bool, (1 / 2 ^ n : ℝ) * F (splitOf owner r) =
      (1 / 2 ^ k : ℝ) * ∑ ω : Split k, F ω := by
  have key : ∑ x : (Fin n → Bool) × Split k, F (splitOf owner x.1) =
      ∑ x : (Fin n → Bool) × Split k, F x.2 := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (LAW_psi_invol owner))]
    apply Finset.sum_congr rfl
    intro x _
    exact hF _ _ (LAW_psi_split owner x)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hcn : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have hck : (Fintype.card (Split k) : ℝ) = 2 ^ k := by
    rw [card_split]; push_cast; ring
  rw [hcn, hck] at key
  rw [← Finset.mul_sum] at key
  rw [← Finset.mul_sum]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  linarith

theorem LAW_A_inv (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) {ω ω' : Split k}
    (hω : ∀ e, ω (owner e) = ω' (owner e)) :
    allocA O owner B R Dd ω = allocA O owner B R Dd ω' ∧
      paysA O owner B R Dd ω = paysA O owner B R Dd ω' := by
  have hU1 : U1 owner ω = U1 owner ω' := by ext e; simp [U1, hω e]
  have hU2 : U2 owner ω = U2 owner ω' := by ext e; simp [U2, hω e]
  refine ⟨?_, ?_⟩
  · unfold allocA selA KA; rw [hU1, hU2]
  · funext i
    unfold paysA payA selA KA; rw [hU1, hU2]

theorem LAW_B_inv (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) {ω ω' : Split k}
    (hω : ∀ e, ω (owner e) = ω' (owner e)) (j : Bool) :
    allocB O owner B R Dd ω j = allocB O owner B R Dd ω' j ∧
      paysB O owner B R Dd ω j = paysB O owner B R Dd ω' j := by
  have h : outBR O owner B R Dd ω j = outBR O owner B R Dd ω' j := by
    simp only [outBR, ValB, winR, hω]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [allocB, h]
  · funext i
    simp only [paysB, h]

end Avg

section Law
variable {n k : ℕ}

theorem LAW_IOL (T : Finset (Fin n)) (p : Fin k → ℝ) (q : Fin k → ℚ) (l : List ℚ)
    (hq : ∀ i, ((q i : ℚ) : ℝ) = p i) :
    IsOutcomeList T p l ↔ encSet T ++ List.ofFn q = l := by
  constructor
  · rintro ⟨q', hl, hq'⟩
    have : q' = q := funext fun i => by exact_mod_cast (hq' i).trans (hq i).symm
    rw [hl, this]
  · intro h; exact ⟨q, h.symm, hq⟩

theorem LAW_outcome (hn : 0 < n) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (D : ℕ) (hD : 6 ≤ D)
    (c : Profile n k) (hg : GoodC C v c) (p : ℚ) (l : List ℚ)
    (x : Split k × Bool × (Split k × Bool)) :
    IsOutcomeList (((mix511 hn owner C v B D orc p).mech x).alloc c)
        (((mix511 hn owner C v B D orc p).mech x).pay c) l ↔
      outR (orc c) owner B D D x.1 x.2.2.1 x.2.2.2 (if x.2.1 then 0 else 1) = l := by
  obtain ⟨ω, b, ω', j⟩ := x
  cases b with
  | true =>
    have ha : ((mix511 hn owner C v B D orc p).mech (ω, true, ω', j)).alloc c =
        allocA (orc c) owner B D D ω := by
      show (if 0 < knapF owner C v B D orc ω c then selF owner C v B D orc ω c else ∅) = _
      rw [LAW_knapF hC hv hB horc hg, LAW_selF hg]
      unfold allocA
      by_cases hK : 0 < KA (orc c) owner B D D ω
      · rw [if_pos hK, if_pos (by exact_mod_cast hK)]
      · rw [if_neg hK, if_neg (by exact_mod_cast hK)]
    rw [ha, LAW_IOL _ _ (paysA (orc c) owner B D D ω) l (fun i => by
      show _ = pay3K owner v (B : ℝ) (knapF owner C v B D orc) (selF owner C v B D orc) ω c i
      rw [LAW_pay3K hC hv hB horc hg])]
    simp [outR]
  | false =>
    obtain ⟨h1, h2⟩ := LAW_branchB hn hC hsupC hv hxos hmono hB horc hD hg ω' j
    have ha : ((mix511 hn owner C v B D orc p).mech (ω, false, ω', j)).alloc c =
        allocB (orc c) owner B D D ω' j := h1
    rw [ha, LAW_IOL _ _ (paysB (orc c) owner B D D ω' j) l (fun i => ?_)]
    · simp [outR]
    · rw [← h2 i]; rfl

theorem LAW_coinB_snoc (r : Fin n → Bool) (b : Bool) :
    coinB (Fin.snoc r b : Fin (n + 1) → Bool) = r := by
  funext e
  simp [coinB]

theorem LAW_snoc_sum (G : (Fin n → Bool) → Bool → ℝ) :
    ∑ r2 : Fin (n + 1) → Bool, G (coinB r2) (coinJ r2) = ∑ r : Fin n → Bool, ∑ b : Bool, G r b := by
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun x => Fin.snoc x.1 x.2
      invFun := fun r2 => (coinB r2, coinJ r2)
      left_inv := by
        rintro ⟨r, b⟩
        simp only [LAW_coinB_snoc, coinJ, Fin.snoc_last]
      right_inv := by
        intro r2
        simp only
        exact Fin.snoc_init_self r2 }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨r, b⟩ _
  simp only [e, Equiv.coe_fn_mk, LAW_coinB_snoc, coinJ, Fin.snoc_last]

theorem law511 (hn : 0 < n) (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (D : ℕ) (hD : 6 ≤ D)
    (c : Profile n k) (hcC : InClass C c) (σ : ℕ) (hrat : IsRatInstance σ v c)
    (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : List ℚ) :
    lawL (orc c) owner B D p l =
      outcomeLaw (mix511 hn owner C v B D orc p).prob
        (fun x => ((mix511 hn owner C v B D orc p).mech x).alloc c)
        (fun x => ((mix511 hn owner C v B D orc p).mech x).pay c) l := by
  have hg : GoodC C v c := ⟨hcC, σ, hrat⟩
  set O := orc c with hOdef
  set A0 : Split k → ℝ := fun ω =>
    if encSet (allocA O owner B D D ω) ++ List.ofFn (paysA O owner B D D ω) = l then 1 else 0
    with hA0
  set B1 : Split k → Bool → ℝ := fun ω' j =>
    if encSet (allocB O owner B D D ω' j) ++ List.ofFn (paysB O owner B D D ω' j) = l then 1 else 0
    with hB1
  have hout0 : ∀ ω ω' j, (if outR O owner B D D ω ω' j 0 = l then (1 : ℝ) else 0) = A0 ω := by
    intros; simp [outR, A0]
  have hout1 : ∀ ω ω' j, (if outR O owner B D D ω ω' j 1 = l then (1 : ℝ) else 0) = B1 ω' j := by
    intros; simp [outR, B1]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hck : (Fintype.card (Split k) : ℝ) = 2 ^ k := by
    rw [card_split]; push_cast; ring

  have hX : ∑ r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) * A0 (splitOf owner r1) =
      (1 / 2 ^ k) * ∑ ω, A0 ω :=
    LAW_avg owner A0 (fun ω ω' h => by
      simp only [A0]; rw [(LAW_A_inv O owner B D D h).1, (LAW_A_inv O owner B D D h).2])
  have hY : ∑ r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) *
      B1 (splitOf owner (coinB r2)) (coinJ r2) =
      (1 / 2 ^ k) * (1 / 2) * ∑ ω', (B1 ω' true + B1 ω' false) := by
    rw [LAW_snoc_sum (fun r b => (1 / 2 ^ (n + 1) : ℝ) * B1 (splitOf owner r) b)]
    have hb : ∀ b : Bool, ∑ r : Fin n → Bool, (1 / 2 ^ (n + 1) : ℝ) * B1 (splitOf owner r) b =
        (1 / 2) * ((1 / 2 ^ k) * ∑ ω', B1 ω' b) := by
      intro b
      rw [← LAW_avg owner (fun ω => B1 ω b) (fun ω ω' h => by
        simp only [B1]; rw [(LAW_B_inv O owner B D D h b).1, (LAW_B_inv O owner B D D h b).2]),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_succ]
      ring
    simp only [Fintype.sum_bool]
    rw [Finset.sum_add_distrib, hb true, hb false, Finset.sum_add_distrib]
    ring
  have hL : lawL O owner B D p l = (p : ℝ) * ((1 / 2 ^ k) * ∑ ω, A0 ω) +
      (1 - (p : ℝ)) * ((1 / 2 ^ k) * (1 / 2) * ∑ ω', (B1 ω' true + B1 ω' false)) := by
    unfold lawL
    simp only [hout0, hout1]
    have hs2 : ∑ _r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp
    have hs1 : ∑ _r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp
    have inner : ∀ a : ℝ, ∑ r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) *
        ((p : ℝ) * a + (1 - (p : ℝ)) * B1 (splitOf owner (coinB r2)) (coinJ r2)) =
        (p : ℝ) * a + (1 - (p : ℝ)) * ((1 / 2 ^ k) * (1 / 2) * ∑ ω', (B1 ω' true + B1 ω' false)) := by
      intro a
      calc ∑ r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) *
            ((p : ℝ) * a + (1 - (p : ℝ)) * B1 (splitOf owner (coinB r2)) (coinJ r2))
          = ∑ r2 : Fin (n + 1) → Bool, ((p : ℝ) * a * (1 / 2 ^ (n + 1) : ℝ) +
            (1 - (p : ℝ)) * ((1 / 2 ^ (n + 1) : ℝ) * B1 (splitOf owner (coinB r2)) (coinJ r2))) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
        _ = (p : ℝ) * a * ∑ _r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) +
            (1 - (p : ℝ)) * ∑ r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) *
              B1 (splitOf owner (coinB r2)) (coinJ r2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by rw [hs2, hY, mul_one]
    simp only [inner]
    set Y' := (1 / 2 ^ k : ℝ) * (1 / 2) * ∑ ω', (B1 ω' true + B1 ω' false)
    calc ∑ r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) * ((p : ℝ) * A0 (splitOf owner r1) + (1 - (p : ℝ)) * Y')
        = ∑ r1 : Fin n → Bool, ((p : ℝ) * ((1 / 2 ^ n : ℝ) * A0 (splitOf owner r1)) +
            (1 - (p : ℝ)) * Y' * (1 / 2 ^ n : ℝ)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (p : ℝ) * ∑ r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) * A0 (splitOf owner r1) +
            (1 - (p : ℝ)) * Y' * ∑ _r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by rw [hX, hs1, mul_one]

  have hR : outcomeLaw (mix511 hn owner C v B D orc p).prob
        (fun x => ((mix511 hn owner C v B D orc p).mech x).alloc c)
        (fun x => ((mix511 hn owner C v B D orc p).mech x).pay c) l =
      (p : ℝ) * ((1 / 2 ^ k) * ∑ ω, A0 ω) +
      (1 - (p : ℝ)) * ((1 / 2 ^ k) * (1 / 2) * ∑ ω', (B1 ω' true + B1 ω' false)) := by
    classical
    unfold outcomeLaw
    rw [Finset.sum_congr rfl (fun x _ => congrArg _ (if_congr
      (LAW_outcome hn owner C hC hsupC v hv hxos hmono B hB orc horc D hD c hg p l x) rfl rfl))]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [mix511, FinMixMech.ofRules, xosGenCDemdProb, coinProb, halfSplitProb, if_true,
      Bool.false_eq_true, if_false]
    simp only [← hOdef, hout0, hout1]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hck,
      ← Finset.mul_sum]
    field_simp
    ring
  rw [hL, hR]

end Law

section BitLib

theorem LAW_bQ_nat (m : ℕ) : bitSizeQ (m : ℚ) = Nat.size m + 1 := by
  simp [bitSizeQ]

theorem LAW_size_le (m : ℕ) : Nat.size m ≤ m := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem LAW_bQ_nat_le (m : ℕ) : bitSizeQ (m : ℚ) ≤ m + 1 := by
  rw [LAW_bQ_nat]; have := LAW_size_le m; omega

theorem LAW_bQ0 : bitSizeQ 0 = 1 := by simp [bitSizeQ]
theorem LAW_bQ1 : bitSizeQ 1 = 2 := by simp [bitSizeQ]
theorem LAW_bQ2 : bitSizeQ 2 = 3 := by
  have := LAW_bQ_nat 2; simp only [Nat.cast_ofNat] at this; rw [this]; norm_num [Nat.size]
  decide

theorem LAW_bQ_ind (P : Prop) [Decidable P] : bitSizeQ (if P then (1 : ℚ) else 0) ≤ 2 := by
  split_ifs <;> simp [LAW_bQ0, LAW_bQ1]

theorem LAW_bQ_frac (a b : ℤ) (hb : b ≠ 0) (A B : ℕ) (ha : a.natAbs < 2 ^ A)
    (hbB : b.natAbs < 2 ^ B) : bitSizeQ ((a : ℚ) / b) ≤ A + B := by
  have hq : ((a : ℚ) / b) = Rat.divInt a b := by rw [Rat.intCast_div_eq_divInt]
  unfold bitSizeQ
  rw [hq]
  have h1 : Nat.size (Rat.divInt a b).num.natAbs ≤ A := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · apply Nat.size_le.2
      exact lt_of_le_of_lt (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha0) ha
  have h2 : Nat.size (Rat.divInt a b).den ≤ B := by
    apply Nat.size_le.2
    have hd := Rat.den_dvd a b
    have : ((Rat.divInt a b).den : ℤ).natAbs ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero hd hb
    simp at this
    omega
  omega

theorem LAW_bQ_pos (x : ℚ) : 1 ≤ bitSizeQ x := by
  unfold bitSizeQ
  have : 1 ≤ Nat.size x.den := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; exact x.den_nz
  omega

theorem LAW_num_lt (x : ℚ) : x.num.natAbs < 2 ^ Nat.size x.num.natAbs := Nat.lt_size_self _
theorem LAW_den_lt (x : ℚ) : x.den < 2 ^ Nat.size x.den := Nat.lt_size_self _

theorem LAW_bQ_mul (x y : ℚ) : bitSizeQ (x * y) ≤ bitSizeQ x + bitSizeQ y := by
  have e : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  have := LAW_bQ_frac (x.num * y.num) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.num.natAbs) (Nat.size x.den + Nat.size y.den)
    (by rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul'' (LAW_num_lt x) (LAW_num_lt y))
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (LAW_den_lt x) (LAW_den_lt y))
  unfold bitSizeQ at this ⊢; omega

theorem LAW_bQ_neg (x : ℚ) : bitSizeQ (-x) = bitSizeQ x := by
  simp [bitSizeQ]

theorem LAW_bQ_add (x y : ℚ) : bitSizeQ (x + y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  have e : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    rw [eq_div_iff (by positivity)]; push_cast; rw [hx, hy]; ring
  rw [e]
  set S := bitSizeQ x + bitSizeQ y
  have hS : Nat.size x.num.natAbs + Nat.size y.den ≤ S ∧ Nat.size y.num.natAbs + Nat.size x.den ≤ S := by
    unfold S bitSizeQ; omega
  have := LAW_bQ_frac (x.num * y.den + y.num * x.den) ((x.den * y.den : ℕ) : ℤ) (by positivity)
    (S + 1) (Nat.size x.den + Nat.size y.den)
    (by
      have h1 : (x.num * y.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc x.num.natAbs * y.den < 2 ^ Nat.size x.num.natAbs * 2 ^ Nat.size y.den :=
              Nat.mul_lt_mul'' (LAW_num_lt x) (LAW_den_lt y)
          _ = 2 ^ (Nat.size x.num.natAbs + Nat.size y.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.1
      have h2 : (y.num * x.den).natAbs < 2 ^ S := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc y.num.natAbs * x.den < 2 ^ Nat.size y.num.natAbs * 2 ^ Nat.size x.den :=
              Nat.mul_lt_mul'' (LAW_num_lt y) (LAW_den_lt x)
          _ = 2 ^ (Nat.size y.num.natAbs + Nat.size x.den) := by rw [pow_add]
          _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS.2
      have := Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
      rw [pow_succ]; omega)
    (by rw [Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' (LAW_den_lt x) (LAW_den_lt y))
  have hb : Nat.size x.den + Nat.size y.den ≤ S := by unfold S bitSizeQ; omega
  omega

theorem LAW_bQ_sub (x y : ℚ) : bitSizeQ (x - y) ≤ 2 * (bitSizeQ x + bitSizeQ y) + 1 := by
  rw [sub_eq_add_neg]; have := LAW_bQ_add x (-y); rwa [LAW_bQ_neg] at this

theorem LAW_bQ_div (x y : ℚ) : bitSizeQ (x / y) ≤ bitSizeQ x + bitSizeQ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [div_zero]; have := LAW_bQ_pos x; have : bitSizeQ 0 = 1 := by simp [bitSizeQ]
    omega
  have hyn : y.num ≠ 0 := Rat.num_ne_zero.2 hy
  have e : x / y = ((x.num * y.den : ℤ) : ℚ) / ((x.den : ℤ) * y.num : ℤ) := by
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have : (y.num : ℚ) ≠ 0 := by exact_mod_cast hyn
    have hd : ((x.den : ℤ) * y.num : ℤ) ≠ (0 : ℚ) := by push_cast; positivity
    rw [eq_div_iff hd]; push_cast; rw [hy] at this ⊢; rw [hx]
    have hyd : (y.den : ℚ) ≠ 0 := by positivity
    field_simp
  rw [e]
  have := LAW_bQ_frac (x.num * y.den) ((x.den : ℤ) * y.num) (by positivity)
    (Nat.size x.num.natAbs + Nat.size y.den) (Nat.size x.den + Nat.size y.num.natAbs)
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (LAW_num_lt x) (LAW_den_lt y))
    (by rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
        exact Nat.mul_lt_mul'' (LAW_den_lt x) (LAW_num_lt y))
  unfold bitSizeQ at this ⊢; omega

def LAW_RB (q : ℚ) (A B : ℕ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ q = (a : ℚ) / b ∧ a.natAbs < 2 ^ A ∧ b.natAbs < 2 ^ B

theorem LAW_RB_zero (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) : LAW_RB 0 A B :=
  ⟨0, 1, one_ne_zero, by simp, by simp,
    by simp only [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)⟩

theorem LAW_RB_mono {q : ℚ} {A B A' B' : ℕ} (h : LAW_RB q A B) (hA : A ≤ A') (hB : B ≤ B') :
    LAW_RB q A' B' := by
  obtain ⟨a, b, hb, hq, ha, hbb⟩ := h
  exact ⟨a, b, hb, hq, lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hA),
    lt_of_lt_of_le hbb (Nat.pow_le_pow_right (by norm_num) hB)⟩

theorem LAW_RB_bQ {q : ℚ} {A B : ℕ} (h : LAW_RB q A B) : bitSizeQ q ≤ A + B := by
  obtain ⟨a, b, hb, rfl, ha, hbb⟩ := h
  exact LAW_bQ_frac a b hb A B ha hbb

theorem LAW_RB_add {q r : ℚ} {A M : ℕ} (h : LAW_RB q A A) (hr : bitSizeQ r ≤ M) :
    LAW_RB (q + r) (A + M + 1) (A + M + 1) := by
  obtain ⟨a, b, hb, rfl, ha, hbb⟩ := h
  have hn : r.num.natAbs < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by unfold bitSizeQ at hr; omega))
  have hd : r.den < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by unfold bitSizeQ at hr; omega))
  refine ⟨a * r.den + r.num * b, b * r.den, by positivity, ?_, ?_, ?_⟩
  · have hx : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [eq_div_iff (by push_cast; positivity)]
    push_cast; rw [hx]; field_simp
  · have h1 : (a * r.den).natAbs < 2 ^ (A + M) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul'' ha hd
    have h2 : (r.num * b).natAbs < 2 ^ (A + M) := by
      rw [Int.natAbs_mul, pow_add, mul_comm]; exact Nat.mul_lt_mul'' hbb hn
    have := Int.natAbs_add_le (a * r.den) (r.num * b)
    rw [pow_succ]; omega
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc b.natAbs * r.den < 2 ^ A * 2 ^ M := Nat.mul_lt_mul'' hbb hd
      _ = 2 ^ (A + M) := by rw [pow_add]
      _ ≤ 2 ^ (A + M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem LAW_getD_bits (l : List ℚ) (N : ℕ) (hN : 1 ≤ N) (h : ∀ x ∈ l, bitSizeQ x ≤ N) (i : ℕ) :
    bitSizeQ (l.getD i 0) ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp only [Option.getD_none]; rw [LAW_bQ0]; exact hN
  | some x => simp only [Option.getD_some]; exact h x (List.mem_of_getElem? hx)

theorem LAW_foldl_inv {α β : Type*} (P : β → Prop) (f : β → α → β)
    (hf : ∀ b a, P b → P (f b a)) (L : List α) (b0 : β) (h0 : P b0) : P (L.foldl f b0) := by
  induction L generalizing b0 with
  | nil => exact h0
  | cons a L ih => exact ih _ (hf _ _ h0)

end BitLib

section Bits
variable {n k : ℕ} {owner : Fin n → Fin k} {O : Oracle} {σ : ℕ}

theorem LAW_bits_valQ (hOK : OK O owner σ) (S : Finset (Fin n)) : bitSizeQ (valQ O S) ≤ σ := by
  obtain ⟨r, hr, hb⟩ := hOK.val S
  simp [valQ, hr, hb]

theorem LAW_bits_costTot (hOK : OK O owner σ) (S : Finset (Fin n)) :
    bitSizeQ (costTot O owner S) ≤ 2 * (n * (σ + 1) + 1) := by
  have hc : ∀ i : Fin k, bitSizeQ (costQ O (i : ℕ) (S ∩ G owner i)) ≤ σ := by
    intro i
    obtain ⟨r, hr, hb⟩ := hOK.cost i (S ∩ G owner i)
    simp [costQ, hr, hb]
  have hRB : ∀ s : Finset (Fin k),
      LAW_RB (∑ i ∈ s, costQ O (i : ℕ) (S ∩ G owner i)) (s.card * (σ + 1) + 1)
        (s.card * (σ + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using LAW_RB_zero 1 1 le_rfl le_rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm, Finset.card_insert_of_notMem ha]
      have := LAW_RB_add ih (hc a)
      exact LAW_RB_mono this (by ring_nf; omega) (by ring_nf; omega)
  have h1 := LAW_RB_bQ (hRB (S.image owner))
  have h2 : (S.image owner).card ≤ n :=
    Finset.card_image_le.trans ((Finset.card_le_univ S).trans (by simp))
  have h3 : (S.image owner).card * (σ + 1) ≤ n * (σ + 1) := Nat.mul_le_mul_right _ h2
  unfold costTot
  omega

theorem LAW_bits_stepQ (hOK : OK O owner σ) (B q : ℚ) (S : Finset (Fin n))
    (hq : bitSizeQ q ≤ σ + 1) : bitSizeQ (stepQ O owner B q S) ≤ σ + 1 := by
  have := LAW_bits_valQ hOK S
  unfold stepQ
  split_ifs <;> omega

theorem LAW_bits_knapR (hOK : OK O owner σ) (B : ℚ) (R Dd : ℕ) (A : Finset (Fin n)) :
    bitSizeQ (knapR O owner B R Dd A) ≤ σ + 1 := by
  have henum : bitSizeQ (enumR O owner B R A) ≤ σ + 1 := by
    unfold enumR
    exact LAW_foldl_inv (fun q => bitSizeQ q ≤ σ + 1) _ (fun q C hq => LAW_bits_stepQ hOK B q _ hq)
      _ 0 (by rw [LAW_bQ0]; omega)
  unfold knapR
  split_ifs
  · exact LAW_foldl_inv (fun q => bitSizeQ q ≤ σ + 1) _
      (fun q i hq => LAW_bits_stepQ hOK B q _ hq) _ _ henum
  · exact henum

theorem LAW_bits_ValB (hOK : OK O owner σ) (B : ℚ) (R Dd : ℕ) (ω : Split k) :
    bitSizeQ (ValB O owner B R Dd ω) ≤ σ + 1 := by
  unfold ValB
  refine LAW_foldl_inv (fun q => bitSizeQ q ≤ σ + 1) _ (fun q e hq => ?_) _ 0
    (by rw [LAW_bQ0]; omega)
  split_ifs
  · exact LAW_bits_knapR hOK B R Dd _
  · exact hq

theorem LAW_bQ_four : bitSizeQ (4 : ℚ) ≤ 5 := by
  have := LAW_bQ_nat_le 4
  exact_mod_cast this

theorem LAW_bits_mjR (hOK : OK O owner σ) (B : ℚ) (M : ℕ) (hσ : σ ≤ M) (hBb : bitSizeQ B ≤ M)
    (j : Bool) (i : Fin k) (V : ℚ) (hV : bitSizeQ V ≤ σ + 1) :
    bitSizeQ (mjR O owner B j i V).2.2 ≤ 14 * M + 16 := by
  have h0 : bitSizeQ (0 : ℚ) = 1 := LAW_bQ0
  unfold mjR
  cases j with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    split_ifs
    · simp only; omega
    · simp only
      have a1 := LAW_bQ_add B B
      have a2 := LAW_bQ_div (B + B) V
      have a3 := LAW_bQ_mul ((B + B) / V) (valQ O (m1R O owner B i V))
      have a4 := LAW_bits_valQ hOK (m1R O owner B i V)
      have a5 := LAW_bQ_div B 4
      have a6 := LAW_bQ_four
      have a7 := LAW_bQ_sub ((B + B) / V * valQ O (m1R O owner B i V)) (B / 4)
      omega
  | true =>
    simp only [if_true]
    rcases m2R O owner i V with _ | ⟨g, x⟩
    · simp only; omega
    · simp only
      split_ifs
      · simp only; omega
      · simp only; omega

theorem LAW_bits_paysB (hOK : OK O owner σ) (B : ℚ) (M : ℕ) (hσ : σ ≤ M) (hBb : bitSizeQ B ≤ M)
    (R Dd : ℕ) (ω : Split k) (j : Bool) (i : Fin k) :
    bitSizeQ (paysB O owner B R Dd ω j i) ≤ 14 * M + 16 := by
  have h0 : bitSizeQ (0 : ℚ) = 1 := LAW_bQ0
  have hV := LAW_bits_ValB hOK B R Dd ω
  unfold paysB outBR
  split_ifs with hpos
  · obtain ⟨o, ho, -, -⟩ := LAW_winR O owner B j ω (ValB O owner B R Dd ω)
    rw [ho]
    cases o with
    | none => simp only [Option.map_none]; omega
    | some m =>
      simp only [Option.map_some]
      split_ifs
      · exact LAW_bits_mjR hOK B M hσ hBb j m _ hV
      · omega
  · simp only; omega

theorem LAW_bits_payA (hOK : OK O owner σ) (B : ℚ) (M : ℕ) (hσ : σ ≤ M) (hBb : bitSizeQ B ≤ M)
    (R Dd : ℕ) (ω : Split k) (i : Fin k) :
    bitSizeQ (payA O owner B R Dd ω i) ≤ 36 * (n * (σ + 1)) + 106 * M + 83 := by
  unfold payA objQ
  set K := KA O owner B R Dd ω
  set S := selA O owner B R Dd ω
  set W := ansCD O (K / (B + B)) (K / 2) (U2 owner ω \ G owner i)
  have hK : bitSizeQ K ≤ σ + 1 := LAW_bits_knapR hOK B R Dd _
  have b1 := LAW_bQ_add B B
  have b2 := LAW_bQ_div K (B + B)
  have c1 := LAW_bits_costTot hOK (S ∩ G owner i)
  have c2 := LAW_bits_costTot hOK S
  have c3 := LAW_bits_costTot hOK W
  have v2 := LAW_bits_valQ hOK S
  have v3 := LAW_bits_valQ hOK W
  have m2 := LAW_bQ_mul (K / (B + B)) (costTot O owner S)
  have m3 := LAW_bQ_mul (K / (B + B)) (costTot O owner W)
  have s2 := LAW_bQ_sub (valQ O S) (K / (B + B) * costTot O owner S)
  have s3 := LAW_bQ_sub (valQ O W) (K / (B + B) * costTot O owner W)
  have d := LAW_bQ_sub (valQ O S - K / (B + B) * costTot O owner S)
    (valQ O W - K / (B + B) * costTot O owner W)
  have q := LAW_bQ_div (valQ O S - K / (B + B) * costTot O owner S -
    (valQ O W - K / (B + B) * costTot O owner W)) (K / (B + B))
  have t := LAW_bQ_add (costTot O owner (S ∩ G owner i))
    ((valQ O S - K / (B + B) * costTot O owner S -
      (valQ O W - K / (B + B) * costTot O owner W)) / (K / (B + B)))
  omega

theorem LAW_bits_paysA (hOK : OK O owner σ) (B : ℚ) (M : ℕ) (hσ : σ ≤ M) (hBb : bitSizeQ B ≤ M)
    (R Dd : ℕ) (ω : Split k) (i : Fin k) :
    bitSizeQ (paysA O owner B R Dd ω i) ≤ 36 * (n * (σ + 1)) + 106 * M + 83 := by
  have h0 : bitSizeQ (0 : ℚ) = 1 := LAW_bQ0
  unfold paysA
  split_ifs
  · exact LAW_bits_payA hOK B M hσ hBb R Dd ω i
  · omega

theorem LAW_bits_encSet (S : Finset (Fin n)) : ∀ x ∈ encSet S, bitSizeQ x ≤ 2 := by
  intro x hx
  unfold encSet at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨e, rfl⟩ := hx
  exact LAW_bQ_ind _

end Bits

theorem bits511 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle)
    (hO : IsCDemandOracle owner v c O) (σ : ℕ) (hrat : IsRatInstance σ v c) (B : ℚ) (hB : 0 < B)
    (D : ℕ) (M : ℕ) (hσ : σ ≤ M) (hBb : bitSizeQ B ≤ M) (hnM : n ≤ M)
    (ω ω' : Split k) (j : Bool) (t : ℤ) (i : ℕ) :
    bitSizeQ ((outR O owner B D D ω ω' j t).getD i 0) ≤ (M + 1000) ^ 4 := by
  obtain ⟨hOK, -⟩ := ok511 owner v hv c O hO σ hrat
  have hX : n * (σ + 1) ≤ M * (M + 1) := Nat.mul_le_mul hnM (by omega)
  have e1 : (M + 1) * (M + 1) ≤ (M + 1000) * (M + 1000) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : 200 ≤ (M + 1000) * (M + 1000) :=
    le_trans (by norm_num) (Nat.mul_le_mul (show 1000 ≤ M + 1000 by omega)
      (show 1000 ≤ M + 1000 by omega))
  have e3 : 200 * ((M + 1) * (M + 1)) ≤ ((M + 1000) * (M + 1000)) * ((M + 1000) * (M + 1000)) :=
    Nat.mul_le_mul e2 e1
  have e4 : (M + 1000) ^ 4 = ((M + 1000) * (M + 1000)) * ((M + 1000) * (M + 1000)) := by ring
  have e5 : 36 * (M * (M + 1)) + 106 * M + 83 ≤ 200 * ((M + 1) * (M + 1)) := by
    have : M * (M + 1) ≤ (M + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    have h6 : (M + 1) * (M + 1) = M * (M + 1) + M + 1 := by ring
    omega
  have hN : 36 * (n * (σ + 1)) + 106 * M + 83 ≤ (M + 1000) ^ 4 := by
    rw [e4]; omega
  have hN2 : 14 * M + 16 ≤ (M + 1000) ^ 4 := by
    rw [e4]; have : M * (M + 1) ≥ 0 := Nat.zero_le _
    have h6 : (M + 1) * (M + 1) = M * (M + 1) + M + 1 := by ring
    omega
  unfold outR
  split_ifs
  · apply LAW_getD_bits _ _ (by omega)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := LAW_bits_encSet _ x hx; omega
    · rw [List.mem_ofFn] at hx
      obtain ⟨i', rfl⟩ := hx
      have := LAW_bits_paysA hOK B M hσ hBb D D ω i'
      omega
  · apply LAW_getD_bits _ _ (by omega)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := LAW_bits_encSet _ x hx; omega
    · rw [List.mem_ofFn] at hx
      obtain ⟨i', rfl⟩ := hx
      have := LAW_bits_paysB hOK B M hσ hBb D D ω' j i'
      omega

end P511


def MBFM511_C7_marker : ℕ := 0


