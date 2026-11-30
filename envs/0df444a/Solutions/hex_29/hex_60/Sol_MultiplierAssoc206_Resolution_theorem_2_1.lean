-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:16:08.118141+00:00
-- url     : https://prove2.me/submissions/0acdc25a-c5af-442b-9b88-93bc380d16f3

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
namespace MultiplierAssoc206.Resolution.BSWAux
open MultiplierAssoc206.Resolution
open Classical
variable {α : Type}
inductive WD (Φ : CNF α) (w : ℕ) : Clause α → Prop
  | ax {C : Clause α} : C ∈ Φ → C.card ≤ w → WD Φ w C
  | res {A B R : Clause α} : WD Φ w A → WD Φ w B → IsResolvent A B R → R.card ≤ w → WD Φ w R
theorem WD.mono {Φ : CNF α} {w w' : ℕ} {C : Clause α} (h : WD Φ w C) (hw : w ≤ w') :
    WD Φ w' C := by
  induction h with
  | ax hC hc => exact WD.ax hC (hc.trans hw)
  | res _ _ hR hc ihA ihB => exact WD.res ihA ihB hR (hc.trans hw)
theorem card_le_cnfWidth {Φ : CNF α} {C : Clause α} (h : C ∈ Φ) : C.card ≤ cnfWidth Φ :=
  Finset.le_sup (f := Finset.card) h
noncomputable def restr (Φ : CNF α) (x : α) (b : Bool) : CNF α :=
  (Φ.filter fun C => (x, b) ∉ C).image fun C => C.erase (x, !b)
theorem cnfWidth_restr_le (Φ : CNF α) (x : α) (b : Bool) : cnfWidth (restr Φ x b) ≤ cnfWidth Φ := by
  unfold cnfWidth restr
  refine Finset.sup_le ?_
  intro D hD
  simp only [Finset.mem_image, Finset.mem_filter] at hD
  obtain ⟨C, ⟨hC, _⟩, rfl⟩ := hD
  exact (Finset.card_erase_le).trans (Finset.le_sup (f := Finset.card) hC)
theorem not_mem_var_of_erase {C : Clause α} {x : α} {b : Bool} (hC : (x, b) ∉ C) {l : Literal α}
    (hl : l ∈ C.erase (x, !b)) : l.1 ≠ x := by
  intro h
  obtain ⟨l1, l2⟩ := l
  simp only at h; subst h
  rw [Finset.mem_erase] at hl
  cases b <;> cases l2 <;> simp_all
theorem restr_vars (Φ : CNF α) (x : α) (b : Bool) {C : Clause α} (hC : C ∈ restr Φ x b)
    {l : Literal α} (hl : l ∈ C) : l.1 ≠ x ∧ ∃ C₀ ∈ Φ, l ∈ C₀ := by
  simp only [restr, Finset.mem_image, Finset.mem_filter] at hC
  obtain ⟨C₀, ⟨hC₀, hx⟩, rfl⟩ := hC
  exact ⟨not_mem_var_of_erase hx hl, C₀, hC₀, Finset.mem_of_mem_erase hl⟩
theorem WD_restr_novar {Φ : CNF α} {x : α} {b : Bool} {w : ℕ} {D : Clause α}
    (h : WD (restr Φ x b) w D) : ∀ l ∈ D, l.1 ≠ x := by
  induction h with
  | ax hC _ => exact fun l hl => (restr_vars Φ x b hC hl).1
  | res _ _ hR _ ihA ihB =>
    intro l hl
    obtain ⟨y, _, _, rfl⟩ := hR
    rcases Finset.mem_union.1 hl with h | h
    · exact ihA l (Finset.mem_of_mem_erase h)
    · exact ihB l (Finset.mem_of_mem_erase h)
theorem lift1 {Φ : CNF α} {x : α} {b : Bool} {w : ℕ} {D : Clause α}
    (h : WD (restr Φ x b) w D) :
    ∃ D', WD Φ (w + 1) D' ∧ (D' = D ∨ D' = insert (x, !b) D) := by
  induction h with
  | @ax D hD hc =>
    have hD' := hD
    simp only [restr, Finset.mem_image, Finset.mem_filter] at hD'
    obtain ⟨C, ⟨hC, hx⟩, rfl⟩ := hD'
    refine ⟨C, WD.ax hC ?_, ?_⟩
    · have := Finset.pred_card_le_card_erase (s := C) (a := (x, !b))
      omega
    · by_cases hm : (x, !b) ∈ C
      · right; exact (Finset.insert_erase hm).symm
      · left; exact (Finset.erase_eq_of_notMem hm).symm
  | @res A B R hA hB hR hc ihA ihB =>
    obtain ⟨A', hA', hAe⟩ := ihA
    obtain ⟨B', hB', hBe⟩ := ihB
    have nA := WD_restr_novar hA
    have nB := WD_restr_novar hB
    obtain ⟨y, hyA, hyB, hReq⟩ := hR
    have hyx : y ≠ x := nA _ hyA
    have hne1 : (x, !b) ≠ (y, true) := by intro h; exact hyx (congrArg Prod.fst h).symm
    have hne2 : (x, !b) ≠ (y, false) := by intro h; exact hyx (congrArg Prod.fst h).symm
    have hyA' : (y, true) ∈ A' := by
      rcases hAe with rfl | rfl
      · exact hyA
      · exact Finset.mem_insert_of_mem hyA
    have hyB' : (y, false) ∈ B' := by
      rcases hBe with rfl | rfl
      · exact hyB
      · exact Finset.mem_insert_of_mem hyB
    set R' := A'.erase (y, true) ∪ B'.erase (y, false) with hR'
    have hR'e : R' = R ∨ R' = insert (x, !b) R := by
      rw [hReq]
      rcases hAe with rfl | rfl <;> rcases hBe with rfl | rfl
      · left; rfl
      · right; rw [hR', Finset.erase_insert_of_ne hne2, Finset.union_insert]
      · right; rw [hR', Finset.erase_insert_of_ne hne1, Finset.insert_union]
      · right; rw [hR', Finset.erase_insert_of_ne hne1, Finset.erase_insert_of_ne hne2,
          Finset.insert_union, Finset.union_insert, Finset.insert_idem]
    refine ⟨R', WD.res hA' hB' ⟨y, hyA', hyB', rfl⟩ ?_, hR'e⟩
    rcases hR'e with h | h
    · rw [h]; omega
    · rw [h]; exact (Finset.card_insert_le _ _).trans (by omega)
theorem lift2 {Φ : CNF α} {x : α} {b : Bool} {w W : ℕ} (hW : w ≤ W) (hΦ : cnfWidth Φ ≤ W)
    (hunit : WD Φ W {(x, !b)}) {D : Clause α} (h : WD (restr Φ x (!b)) w D) : WD Φ W D := by
  induction h with
  | @ax D hD hc =>
    simp only [restr, Finset.mem_image, Finset.mem_filter, Bool.not_not] at hD
    obtain ⟨C, ⟨hC, hx⟩, rfl⟩ := hD
    have hCw : C.card ≤ W := (card_le_cnfWidth hC).trans hΦ
    by_cases hm : (x, b) ∈ C
    · have hCe : (C.erase (x, b)).card ≤ W := (Finset.card_erase_le).trans hCw
      cases b
      · refine WD.res hunit (WD.ax hC hCw) ⟨x, by simp, hm, ?_⟩ hCe
        simp
      · refine WD.res (WD.ax hC hCw) hunit ⟨x, hm, by simp, ?_⟩ hCe
        simp
    · rw [Finset.erase_eq_of_notMem hm]; exact WD.ax hC hCw
  | res _ _ hR hc ihA ihB => exact WD.res ihA ihB hR (hc.trans hW)
theorem lift (Φ : CNF α) (x : α) (b : Bool) (w₁ w₂ : ℕ)
    (h1 : WD (restr Φ x b) w₁ ∅) (h2 : WD (restr Φ x (!b)) w₂ ∅) :
    WD Φ (max (w₁ + 1) (max w₂ (cnfWidth Φ))) ∅ := by
  obtain ⟨D', hD', hDe⟩ := lift1 h1
  have hle : w₁ + 1 ≤ max (w₁ + 1) (max w₂ (cnfWidth Φ)) := le_max_left _ _
  rcases hDe with rfl | rfl
  · exact hD'.mono hle
  · simp only [insert_empty_eq] at hD'
    exact lift2 (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) (hD'.mono hle) h2
theorem restr_unsat {Φ : CNF α} (hΦ : Unsatisfiable Φ) (x : α) (b : Bool) :
    Unsatisfiable (restr Φ x b) := by
  intro a ha
  apply hΦ (Function.update a x b)
  intro C hC
  by_cases hm : (x, b) ∈ C
  · exact ⟨(x, b), hm, by simp [LitSat]⟩
  · have hD : C.erase (x, !b) ∈ restr Φ x b := by
      simp only [restr, Finset.mem_image, Finset.mem_filter]; exact ⟨C, ⟨hC, hm⟩, rfl⟩
    obtain ⟨l, hl, hsat⟩ := ha _ hD
    have hlx := not_mem_var_of_erase hm hl
    refine ⟨l, Finset.mem_of_mem_erase hl, ?_⟩
    unfold LitSat at *
    rw [Function.update_of_ne hlx]; exact hsat
theorem dpll (V : Finset α) : ∀ (Φ : CNF α), Unsatisfiable Φ →
    (∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ V) → WD Φ (V.card + cnfWidth Φ) ∅ := by
  induction V using Finset.induction_on with
  | empty =>
    intro Φ hΦ hV
    have hall : ∀ C ∈ Φ, C = ∅ := by
      intro C hC; ext l; simp only [Finset.notMem_empty, iff_false]
      intro hl; exact absurd (hV C hC l hl) (Finset.notMem_empty _)
    have hne : Φ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hΦ (fun _ => false) (by intro C hC; simp [h] at hC)
    obtain ⟨C, hC⟩ := hne
    have := hall C hC; subst this
    exact WD.ax hC (by simp)
  | @insert x V hx ih =>
    intro Φ hΦ hV
    have hsub : ∀ b, ∀ C ∈ restr Φ x b, ∀ l ∈ C, l.1 ∈ V := by
      intro b C hC l hl
      obtain ⟨hne, C₀, hC₀, hl₀⟩ := restr_vars Φ x b hC hl
      have := hV C₀ hC₀ l hl₀
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h hne
      · exact h
    have h1 := (ih _ (restr_unsat hΦ x true) (hsub true)).mono
      (Nat.add_le_add_left (cnfWidth_restr_le Φ x true) _)
    have h2 := (ih _ (restr_unsat hΦ x (!true)) (hsub (!true))).mono
      (Nat.add_le_add_left (cnfWidth_restr_le Φ x (!true)) _)
    have := lift Φ x true _ _ h1 h2
    refine this.mono ?_
    rw [Finset.card_insert_of_notMem hx]
    omega
theorem derivWidth_le_iff (l : List (Clause α)) (w : ℕ) :
    derivWidth l ≤ w ↔ ∀ D ∈ l, D.card ≤ w := by
  unfold derivWidth
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
theorem card_le_derivWidth {l : List (Clause α)} {D : Clause α} (h : D ∈ l) :
    D.card ≤ derivWidth l :=
  (derivWidth_le_iff l _).1 le_rfl D h
theorem isDerivation_append {Φ : CNF α} {l₁ l₂ : List (Clause α)}
    (h1 : IsDerivation Φ l₁) (h2 : IsDerivation Φ l₂) : IsDerivation Φ (l₁ ++ l₂) := by
  intro k hk
  by_cases hkl : k < l₁.length
  · rw [List.getElem_append_left hkl]
    rcases h1 k hkl with h | ⟨i, j, hi, hj, hR⟩
    · exact Or.inl h
    · right; refine ⟨i, j, hi, hj, ?_⟩
      rwa [List.getElem_append_left (lt_trans hi hkl), List.getElem_append_left (lt_trans hj hkl)]
  · have hk2 : k - l₁.length < l₂.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    rcases h2 _ hk2 with h | ⟨i, j, hi, hj, hR⟩
    · exact Or.inl h
    · right; refine ⟨i + l₁.length, j + l₁.length, by omega, by omega, ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa using hR
theorem isDerivation_snoc {Φ : CNF α} {l : List (Clause α)} {R : Clause α}
    (h : IsDerivation Φ l) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hR : IsResolvent l[i] l[j] R) : IsDerivation Φ (l ++ [R]) := by
  have e : ∀ m (hm : m < l.length), (l ++ [R])[m]'(by simp; omega) = l[m] :=
    fun m hm => List.getElem_append_left hm
  intro k hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  by_cases hkl : k < l.length
  · rw [e k hkl]
    rcases h k hkl with h' | ⟨i', j', hi', hj', hR'⟩
    · exact Or.inl h'
    · right; refine ⟨i', j', hi', hj', ?_⟩
      rw [e i' (by omega), e j' (by omega)]; exact hR'
  · have hk' : k = l.length := by omega
    subst hk'
    right; refine ⟨i, j, hi, hj, ?_⟩
    rw [e i hi, e j hj]; simpa using hR
theorem WD.toList {Φ : CNF α} {w : ℕ} {C : Clause α} (h : WD Φ w C) :
    ∃ l : List (Clause α), IsDerivation Φ l ∧ l.getLast? = some C ∧ ∀ D ∈ l, D.card ≤ w := by
  induction h with
  | @ax C hC hc =>
    refine ⟨[C], ?_, rfl, by simpa using hc⟩
    intro k hk; simp at hk; subst hk; simp [hC]
  | @res A B R _ _ hR hc ihA ihB =>
    obtain ⟨l₁, d₁, e₁, w₁⟩ := ihA
    obtain ⟨l₂, d₂, e₂, w₂⟩ := ihB
    have hl₁ : l₁ ≠ [] := by rintro rfl; simp at e₁
    have hl₂ : l₂ ≠ [] := by rintro rfl; simp at e₂
    have p₁ : 0 < l₁.length := List.length_pos_iff.2 hl₁
    have p₂ : 0 < l₂.length := List.length_pos_iff.2 hl₂
    have eA : l₁[l₁.length - 1] = A := by
      rw [List.getLast?_eq_getElem?] at e₁
      simpa [List.getElem?_eq_getElem (by omega : l₁.length - 1 < l₁.length)] using e₁
    have eB : l₂[l₂.length - 1] = B := by
      rw [List.getLast?_eq_getElem?] at e₂
      simpa [List.getElem?_eq_getElem (by omega : l₂.length - 1 < l₂.length)] using e₂
    have d12 := isDerivation_append d₁ d₂
    have eA' : (l₁ ++ l₂)[l₁.length - 1]'(by simp; omega) = A := by
      rw [List.getElem_append_left (by omega)]; exact eA
    have eB' : (l₁ ++ l₂)[l₁.length + (l₂.length - 1)]'(by simp; omega) = B := by
      rw [List.getElem_append_right (by omega)]
      have : l₁.length + (l₂.length - 1) - l₁.length = l₂.length - 1 := by omega
      simp only [this]; exact eB
    refine ⟨l₁ ++ l₂ ++ [R], isDerivation_snoc d12 (l₁.length - 1) (l₁.length + (l₂.length - 1)) (by simp; omega) (by simp; omega)
      (by rw [eA', eB']; exact hR), by simp, ?_⟩
    intro D hD
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with (h | h) | rfl
    · exact w₁ D h
    · exact w₂ D h
    · exact hc
theorem refWidth_le_of_WD {Φ : CNF α} {w : ℕ} (h : WD Φ w ∅) : refWidth Φ ≤ w := by
  obtain ⟨l, hd, hl, hw⟩ := h.toList
  have h1 : refWidth Φ ≤ derivWidth l := by
    unfold refWidth; exact Nat.sInf_le ⟨l, ⟨hd, hl⟩, rfl⟩
  exact h1.trans ((derivWidth_le_iff l w).2 hw)
def SetDerW (Φ : CNF α) (T : Finset (Clause α)) : Prop :=
  ∃ rk : Clause α → ℕ, ∀ C ∈ T, (∃ A ∈ Φ, A ⊆ C) ∨ (∃ A ∈ T, rk A < rk C ∧ A ⊆ C) ∨
    ∃ A ∈ T, ∃ B ∈ T, rk A < rk C ∧ rk B < rk C ∧ ∃ R, IsResolvent A B R ∧ R ⊆ C
theorem resolvent_sound {a : α → Bool} {A B R : Clause α} (hA : ClauseSat a A)
    (hB : ClauseSat a B) (hR : IsResolvent A B R) : ClauseSat a R := by
  obtain ⟨y, hy1, hy2, rfl⟩ := hR
  obtain ⟨l, hl, hs⟩ := hA
  obtain ⟨l', hl', hs'⟩ := hB
  by_cases h1 : l = (y, true)
  · subst h1
    by_cases h2 : l' = (y, false)
    · subst h2; simp [LitSat] at hs hs'; rw [hs] at hs'; exact absurd hs' (by simp)
    · exact ⟨l', Finset.mem_union_right _ (Finset.mem_erase.2 ⟨h2, hl'⟩), hs'⟩
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h1, hl⟩), hs⟩
theorem clauseSat_mono {a : α → Bool} {A C : Clause α} (h : ClauseSat a A) (hAC : A ⊆ C) :
    ClauseSat a C := by
  obtain ⟨l, hl, hs⟩ := h; exact ⟨l, hAC hl, hs⟩
theorem SetDerW.sound {Φ : CNF α} {T : Finset (Clause α)} (hT : SetDerW Φ T) {a : α → Bool}
    (ha : CNFSat a Φ) : ∀ C ∈ T, ClauseSat a C := by
  obtain ⟨rk, hrk⟩ := hT
  have key : ∀ r, ∀ C ∈ T, rk C = r → ClauseSat a C := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro C hC hr
      rcases hrk C hC with ⟨A, hA, hAC⟩ | ⟨A, hA, hlt, hAC⟩ | ⟨A, hA, B, hB, hltA, hltB, R, hR, hRC⟩
      · exact clauseSat_mono (ha A hA) hAC
      · exact clauseSat_mono (ih _ (hr ▸ hlt) A hA rfl) hAC
      · exact clauseSat_mono (resolvent_sound (ih _ (hr ▸ hltA) A hA rfl)
          (ih _ (hr ▸ hltB) B hB rfl) hR) hRC
  exact fun C hC => key _ C hC rfl
theorem SetDerW.unsat {Φ : CNF α} {T : Finset (Clause α)} (hT : SetDerW Φ T) (h0 : ∅ ∈ T) :
    Unsatisfiable Φ := by
  intro a ha
  obtain ⟨l, hl, _⟩ := hT.sound ha ∅ h0
  simp at hl
theorem SetDerW.toWD {Φ : CNF α} {T : Finset (Clause α)} (hT : SetDerW Φ T) (w : ℕ)
    (hw : ∀ C ∈ T, C.card ≤ w) : ∀ C ∈ T, ∃ C' ⊆ C, WD Φ w C' := by
  obtain ⟨rk, hrk⟩ := hT
  have key : ∀ r, ∀ C ∈ T, rk C = r → ∃ C' ⊆ C, WD Φ w C' := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro C hC hr
      rcases hrk C hC with ⟨A, hA, hAC⟩ | ⟨A, hA, hlt, hAC⟩ | ⟨A, hA, B, hB, hltA, hltB, R, hR, hRC⟩
      · exact ⟨A, hAC, WD.ax hA ((Finset.card_le_card hAC).trans (hw C hC))⟩
      · obtain ⟨A', hA'A, hA'⟩ := ih _ (hr ▸ hlt) A hA rfl
        exact ⟨A', hA'A.trans hAC, hA'⟩
      · obtain ⟨A', hA'A, hA'⟩ := ih _ (hr ▸ hltA) A hA rfl
        obtain ⟨B', hB'B, hB'⟩ := ih _ (hr ▸ hltB) B hB rfl
        obtain ⟨y, hy1, hy2, rfl⟩ := hR
        by_cases h1 : (y, true) ∈ A'
        · by_cases h2 : (y, false) ∈ B'
          · have hsub : A'.erase (y, true) ∪ B'.erase (y, false) ⊆ C :=
              (Finset.union_subset_union (Finset.erase_subset_erase _ hA'A)
                (Finset.erase_subset_erase _ hB'B)).trans hRC
            exact ⟨_, hsub, WD.res hA' hB' ⟨y, h1, h2, rfl⟩
              ((Finset.card_le_card hsub).trans (hw C hC))⟩
          · refine ⟨B', ?_, hB'⟩
            intro l hl
            apply hRC
            apply Finset.mem_union_right
            exact Finset.mem_erase.2 ⟨fun h => h2 (h ▸ hl), hB'B hl⟩
        · refine ⟨A', ?_, hA'⟩
          intro l hl
          apply hRC
          apply Finset.mem_union_left
          exact Finset.mem_erase.2 ⟨fun h => h1 (h ▸ hl), hA'A hl⟩
  exact fun C hC => key _ C hC rfl
theorem SetDerW.ofList {Φ : CNF α} {π : List (Clause α)} (h : IsDerivation Φ π) :
    SetDerW Φ π.toFinset := by
  let rk : Clause α → ℕ := fun C =>
    if hC : ∃ k, ∃ hk : k < π.length, π[k] = C then Nat.find hC else 0
  have rk_spec : ∀ C, (hC : ∃ k, ∃ hk : k < π.length, π[k] = C) → rk C = Nat.find hC :=
    fun C hC => dif_pos hC
  refine ⟨rk, ?_⟩
  intro C hC
  rw [List.mem_toFinset, List.mem_iff_getElem] at hC
  have hC' : ∃ k, ∃ hk : k < π.length, π[k] = C := hC
  obtain ⟨hk0, hk0e⟩ := Nat.find_spec hC'
  set k0 := Nat.find hC' with hk0def
  rcases h k0 hk0 with hax | ⟨i, j, hi, hj, hR⟩
  · left; exact ⟨C, hk0e ▸ hax, le_rfl⟩
  · right; right
    have hmem : ∀ m (hm : m < π.length), π[m] ∈ π.toFinset := fun m hm =>
      List.mem_toFinset.2 (List.getElem_mem hm)
    have hrk_le : ∀ m (hm : m < π.length), rk π[m] ≤ m := by
      intro m hm
      rw [rk_spec _ ⟨m, hm, rfl⟩]
      exact Nat.find_min' _ ⟨hm, rfl⟩
    refine ⟨_, hmem i (lt_trans hi hk0), _, hmem j (lt_trans hj hk0), ?_, ?_, _, hR, ?_⟩
    · rw [rk_spec C hC']; exact lt_of_le_of_lt (hrk_le i _) hi
    · rw [rk_spec C hC']; exact lt_of_le_of_lt (hrk_le j _) hj
    · rw [hk0e]
theorem isDerivation_vars {Φ : CNF α} {π : List (Clause α)} (h : IsDerivation Φ π) :
    ∀ C ∈ π, ∀ l ∈ C, l.1 ∈ cnfVars Φ := by
  have key : ∀ k (hk : k < π.length), ∀ l ∈ π[k], l.1 ∈ cnfVars Φ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk l hl
      rcases h k hk with hax | ⟨i, j, hi, hj, hR⟩
      · simp only [cnfVars, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨_, hax, l, hl, rfl⟩
      · obtain ⟨y, _, _, hReq⟩ := hR
        rw [hReq] at hl
        rcases Finset.mem_union.1 hl with h' | h'
        · exact ih i hi _ l (Finset.mem_of_mem_erase h')
        · exact ih j hj _ l (Finset.mem_of_mem_erase h')
  intro C hC l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hC
  exact key k hk l hl
noncomputable def restrT (T : Finset (Clause α)) (x : α) (b : Bool) : Finset (Clause α) :=
  (T.filter fun C => (x, b) ∉ C).image fun C => C.erase (x, !b)
theorem SetDerW.restr {Φ : CNF α} {T : Finset (Clause α)} (hT : SetDerW Φ T) (x : α)
    (b : Bool) : SetDerW (restr Φ x b) (restrT T x b) := by
  obtain ⟨rk, hrk⟩ := hT
  let S : Clause α → Set ℕ := fun D =>
    {r | ∃ C ∈ T, (x, b) ∉ C ∧ C.erase (x, !b) = D ∧ rk C = r}
  let rk' : Clause α → ℕ := fun D => sInf (S D)
  have rk'_le : ∀ C ∈ T, (x, b) ∉ C → rk' (C.erase (x, !b)) ≤ rk C :=
    fun C hC hx => Nat.sInf_le ⟨C, hC, hx, rfl, rfl⟩
  have memT' : ∀ C ∈ T, (x, b) ∉ C → C.erase (x, !b) ∈ restrT T x b := by
    intro C hC hx
    simp only [restrT, Finset.mem_image, Finset.mem_filter]; exact ⟨C, ⟨hC, hx⟩, rfl⟩
  refine ⟨rk', ?_⟩
  intro D hD
  have hne : (S D).Nonempty := by
    simp only [restrT, Finset.mem_image, Finset.mem_filter] at hD
    obtain ⟨C, ⟨hC, hx⟩, rfl⟩ := hD
    exact ⟨_, C, hC, hx, rfl, rfl⟩
  obtain ⟨C, hC, hx, rfl, hrkC⟩ := Nat.sInf_mem hne
  have hrk' : rk' (C.erase (x, !b)) = rk C := hrkC.symm
  have hbb : (x, b) ≠ (x, !b) := by cases b <;> simp
  rcases hrk C hC with ⟨A, hA, hAC⟩ | ⟨A, hA, hlt, hAC⟩ | ⟨A, hA, B, hB, hltA, hltB, R, hR, hRC⟩
  · left
    refine ⟨A.erase (x, !b), ?_, Finset.erase_subset_erase _ hAC⟩
    simp only [MultiplierAssoc206.Resolution.BSWAux.restr, Finset.mem_image, Finset.mem_filter]
    exact ⟨A, ⟨hA, fun h => hx (hAC h)⟩, rfl⟩
  · right; left
    have hxA : (x, b) ∉ A := fun h => hx (hAC h)
    exact ⟨_, memT' A hA hxA, by rw [hrk']; exact lt_of_le_of_lt (rk'_le A hA hxA) hlt,
      Finset.erase_subset_erase _ hAC⟩
  · obtain ⟨y, hy1, hy2, hReq⟩ := hR
    subst hReq
    by_cases hyx : y = x
    · subst hyx
      right; left
      have key : ∀ P ∈ T, rk P < rk C → (y, !b) ∈ P → P.erase (y, !b) ⊆ C →
          ∃ A ∈ restrT T y b, rk' A < rk' (C.erase (y, !b)) ∧ A ⊆ C.erase (y, !b) := by
        intro P hP hlt hPm hsub
        have hxP : (y, b) ∉ P := fun h => hx (hsub (Finset.mem_erase.2 ⟨hbb, h⟩))
        refine ⟨_, memT' P hP hxP, by rw [hrk']; exact lt_of_le_of_lt (rk'_le P hP hxP) hlt, ?_⟩
        intro l hl
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hl).1, hsub hl⟩
      cases b
      · exact key A hA hltA hy1 (fun l hl => hRC (Finset.mem_union_left _ hl))
      · exact key B hB hltB hy2 (fun l hl => hRC (Finset.mem_union_right _ hl))
    · right; right
      have hxA : (x, b) ∉ A := fun h => hx (hRC (Finset.mem_union_left _
        (Finset.mem_erase.2 ⟨fun e => hyx (congrArg Prod.fst e).symm, h⟩)))
      have hxB : (x, b) ∉ B := fun h => hx (hRC (Finset.mem_union_right _
        (Finset.mem_erase.2 ⟨fun e => hyx (congrArg Prod.fst e).symm, h⟩)))
      have hn1 : (y, true) ≠ (x, !b) := fun e => hyx (congrArg Prod.fst e)
      have hn2 : (y, false) ≠ (x, !b) := fun e => hyx (congrArg Prod.fst e)
      refine ⟨_, memT' A hA hxA, _, memT' B hB hxB,
        by rw [hrk']; exact lt_of_le_of_lt (rk'_le A hA hxA) hltA,
        by rw [hrk']; exact lt_of_le_of_lt (rk'_le B hB hxB) hltB, _,
        ⟨y, Finset.mem_erase.2 ⟨hn1, hy1⟩, Finset.mem_erase.2 ⟨hn2, hy2⟩, rfl⟩, ?_⟩
      rw [Finset.erase_right_comm, Finset.erase_right_comm (s := B), ← Finset.erase_union_distrib]
      exact Finset.erase_subset_erase _ hRC
theorem restrT_vars {T : Finset (Clause α)} {V : Finset α} (hV : ∀ C ∈ T, ∀ l ∈ C, l.1 ∈ V)
    (x : α) (b : Bool) : ∀ C ∈ restrT T x b, ∀ l ∈ C, l.1 ∈ V.erase x := by
  intro C hC l hl
  simp only [restrT, Finset.mem_image, Finset.mem_filter] at hC
  obtain ⟨C₀, ⟨hC₀, hx⟩, rfl⟩ := hC
  exact Finset.mem_erase.2 ⟨not_mem_var_of_erase hx hl, hV C₀ hC₀ l (Finset.mem_of_mem_erase hl)⟩
theorem restr_vars' {Φ : CNF α} {V : Finset α} (hV : ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ V)
    (x : α) (b : Bool) : ∀ C ∈ restr Φ x b, ∀ l ∈ C, l.1 ∈ V.erase x := by
  intro C hC l hl
  obtain ⟨hne, C₀, hC₀, hl₀⟩ := restr_vars Φ x b hC hl
  exact Finset.mem_erase.2 ⟨hne, hV C₀ hC₀ l hl₀⟩
theorem empty_mem_restrT {T : Finset (Clause α)} (h0 : ∅ ∈ T) (x : α) (b : Bool) :
    ∅ ∈ restrT T x b := by
  simp only [restrT, Finset.mem_image, Finset.mem_filter]
  exact ⟨∅, ⟨h0, by simp⟩, by simp⟩
noncomputable def fat (d : ℕ) (T : Finset (Clause α)) : ℕ := (T.filter fun C => d < C.card).card
theorem fat_restrT_le (d : ℕ) (T : Finset (Clause α)) (x : α) (b : Bool) :
    fat d (restrT T x b) + ((T.filter fun C => d < C.card).filter fun C => (x, b) ∈ C).card ≤
      fat d T := by
  have h1 : fat d (restrT T x b) ≤
      ((T.filter fun C => d < C.card).filter fun C => (x, b) ∉ C).card := by
    unfold fat
    refine le_trans (Finset.card_le_card (t := ((T.filter fun C => d < C.card).filter
      fun C => (x, b) ∉ C).image fun C => C.erase (x, !b)) ?_) Finset.card_image_le
    intro D hD
    simp only [restrT, Finset.mem_filter, Finset.mem_image] at hD
    obtain ⟨⟨C, ⟨hC, hx⟩, rfl⟩, hd⟩ := hD
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨C, ⟨⟨hC, lt_of_lt_of_le hd Finset.card_erase_le⟩, hx⟩, rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not
    (s := T.filter fun C => d < C.card) (p := fun C => (x, b) ∈ C)
  unfold fat at *
  omega
theorem base_dpll {d k n : ℕ} {V : Finset α} {Φ : CNF α} {T : Finset (Clause α)}
    (hVn : V.card ≤ n) (hΦV : ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ V) (hT : SetDerW Φ T) (h0 : ∅ ∈ T)
    (hnd : n ≤ d) : WD Φ (cnfWidth Φ + d + k) ∅ :=
  (dpll V Φ (hT.unsat h0) hΦV).mono (by omega)
theorem base_nofat {d k : ℕ} {Φ : CNF α} {T : Finset (Clause α)}
    (hT : SetDerW Φ T) (h0 : ∅ ∈ T) (hF : fat d T = 0) : WD Φ (cnfWidth Φ + d + k) ∅ := by
  have hw : ∀ C ∈ T, C.card ≤ d := by
    intro C hC
    unfold fat at hF
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hF
    exact Nat.le_of_not_lt (hF hC)
  obtain ⟨C', hC', hW⟩ := hT.toWD d hw ∅ h0
  rw [Finset.subset_empty] at hC'
  subst hC'
  exact hW.mono (by omega)
theorem claim (d : ℕ) : ∀ k n : ℕ, ∀ (V : Finset α) (Φ : CNF α) (T : Finset (Clause α)),
    V.card ≤ n → (∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ V) → (∀ C ∈ T, ∀ l ∈ C, l.1 ∈ V) →
    SetDerW Φ T → ∅ ∈ T →
    (n ≤ d ∨ (fat d T : ℝ) * (1 - (d : ℝ) / (2 * n)) ^ k < 1) →
    WD Φ (cnfWidth Φ + d + k) ∅ := by
  intro k
  induction k with
  | zero =>
    intro n V Φ T hVn hΦV hTV hT h0 hcond
    rcases hcond with hnd | hf
    · exact base_dpll hVn hΦV hT h0 hnd
    · simp only [pow_zero, mul_one] at hf
      have h1 : fat d T < 1 := by exact_mod_cast hf
      have : fat d T = 0 := by omega
      exact base_nofat hT h0 this
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      intro V Φ T hVn hΦV hTV hT h0 _
      exact base_dpll hVn hΦV hT h0 (Nat.zero_le d)
    | succ n ihn =>
      intro V Φ T hVn hΦV hTV hT h0 hcond
      by_cases hnd : n + 1 ≤ d
      · exact base_dpll hVn hΦV hT h0 hnd
      have hf : (fat d T : ℝ) * (1 - (d : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ (k + 1) < 1 :=
        hcond.resolve_left hnd
      by_cases hF : fat d T = 0
      · exact base_nofat hT h0 hF
      set F := fat d T with hFdef
      set Tf := T.filter fun C => d < C.card with hTf
      set L : Finset (Literal α) := V ×ˢ (Finset.univ : Finset Bool) with hL
      let cnt : Literal α → ℕ := fun ℓ => (Tf.filter fun C => ℓ ∈ C).card
      have hCL : ∀ C ∈ Tf, L.filter (fun ℓ => ℓ ∈ C) = C := by
        intro C hC
        ext ℓ
        simp only [Finset.mem_filter, hL, Finset.mem_product, Finset.mem_univ, and_true,
          and_iff_right_iff_imp]
        intro hℓ
        exact hTV C (Finset.mem_filter.1 hC).1 ℓ hℓ
      have hsum : ∑ ℓ ∈ L, cnt ℓ = ∑ C ∈ Tf, C.card := by
        simp only [cnt, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [← Finset.card_filter, hCL C hC]
      have hsum2 : F * (d + 1) ≤ ∑ C ∈ Tf, C.card := by
        have : ∑ C ∈ Tf, (d + 1) ≤ ∑ C ∈ Tf, C.card :=
          Finset.sum_le_sum fun C hC => (Finset.mem_filter.1 hC).2
        simpa [hFdef, fat, mul_comm] using this
      have hLne : L.Nonempty := by
        have hTfne : Tf.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hF)
        obtain ⟨C, hC⟩ := hTfne
        have hCne : C.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le d)
          (Finset.mem_filter.1 hC).2)
        obtain ⟨ℓ, hℓ⟩ := hCne
        refine ⟨ℓ, ?_⟩
        simp only [hL, Finset.mem_product, Finset.mem_univ, and_true]
        exact hTV C (Finset.mem_filter.1 hC).1 ℓ hℓ
      have hLcard : (L.card : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        have : L.card = V.card * 2 := by simp [hL, Finset.card_product]
        rw [this]; push_cast
        have : (V.card : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hVn
        push_cast at this; linarith
      have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨ℓ, hℓL, hℓ⟩ : ∃ ℓ ∈ L, (F : ℝ) * d / (2 * ((n + 1 : ℕ) : ℝ)) ≤ (cnt ℓ : ℝ) := by
        refine Finset.exists_le_of_sum_le hLne ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((∑ ℓ ∈ L, cnt ℓ : ℕ) : ℝ) = ∑ ℓ ∈ L, (cnt ℓ : ℝ) := by push_cast; rfl
        rw [← h1, hsum]
        have h2 : ((F * (d + 1) : ℕ) : ℝ) ≤ ((∑ C ∈ Tf, C.card : ℕ) : ℝ) := by exact_mod_cast hsum2
        push_cast at h2
        have hFd : (0 : ℝ) ≤ F * d := by positivity
        calc (L.card : ℝ) * (F * d / (2 * ((n + 1 : ℕ) : ℝ)))
            = (L.card : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) * (F * d) := by ring
          _ ≤ 1 * (F * d) := by
              apply mul_le_mul_of_nonneg_right _ hFd
              rw [div_le_one (by positivity)]; exact hLcard
          _ ≤ _ := by push_cast; nlinarith
      obtain ⟨x, b⟩ := ℓ
      have hxV : x ∈ V := by simpa [hL] using hℓL
      have hfat1 := fat_restrT_le d T x b
      have hfat2 := fat_restrT_le d T x (!b)
      set a : ℝ := 1 - (d : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) with ha
      have hdn : (d : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show d < n + 1 by omega)
      have ha0 : 0 ≤ a := by
        rw [ha, sub_nonneg, div_le_one (by positivity)]; linarith
      have hVe : (V.erase x).card ≤ n := by
        rw [Finset.card_erase_of_mem hxV]; omega
      have hW1 : WD (restr Φ x b) (cnfWidth (restr Φ x b) + d + k) ∅ := by
        refine ihk (n + 1) (V.erase x) _ _ (by omega) (restr_vars' hΦV x b)
          (restrT_vars hTV x b) (hT.restr x b) (empty_mem_restrT h0 x b) (Or.inr ?_)
        have hc : (cnt (x, b) : ℝ) = (((T.filter fun C => d < C.card).filter
            fun C => (x, b) ∈ C).card : ℝ) := rfl
        have h1 : (fat d (restrT T x b) : ℝ) ≤ F - cnt (x, b) := by
          rw [hc]; have : fat d (restrT T x b) + _ ≤ F := hfat1
          have := (show ((fat d (restrT T x b) + ((T.filter fun C => d < C.card).filter
            fun C => (x, b) ∈ C).card : ℕ) : ℝ) ≤ F by exact_mod_cast this)
          push_cast at this; linarith
        have h2 : (F : ℝ) - cnt (x, b) ≤ F * a := by
          rw [ha]; have := hℓ; rw [mul_div_assoc] at this; nlinarith
        calc (fat d (restrT T x b) : ℝ) * a ^ k ≤ (F * a) * a ^ k :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg ha0 _)
          _ = F * a ^ (k + 1) := by ring
          _ < 1 := hf
      have hW2 : WD (restr Φ x (!b)) (cnfWidth (restr Φ x (!b)) + d + (k + 1)) ∅ := by
        refine ihn (V.erase x) _ _ hVe (restr_vars' hΦV x (!b))
          (restrT_vars hTV x (!b)) (hT.restr x (!b)) (empty_mem_restrT h0 x (!b)) ?_
        by_cases hnd' : n ≤ d
        · exact Or.inl hnd'
        right
        have hF2 : (fat d (restrT T x (!b)) : ℝ) ≤ F := by
          have : fat d (restrT T x (!b)) ≤ F := by omega
          exact_mod_cast this
        have hnpos' : (0 : ℝ) < (n : ℝ) := by
          have : 0 < n := by omega
          exact_mod_cast this
        have hdn' : (d : ℝ) < (n : ℝ) := by exact_mod_cast (show d < n by omega)
        have ha'0 : 0 ≤ 1 - (d : ℝ) / (2 * n) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        have ha'a : 1 - (d : ℝ) / (2 * n) ≤ a := by
          rw [ha]; push_cast
          have : (d : ℝ) / (2 * ((n : ℝ) + 1)) ≤ (d : ℝ) / (2 * n) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
          linarith
        calc (fat d (restrT T x (!b)) : ℝ) * (1 - (d : ℝ) / (2 * n)) ^ (k + 1)
            ≤ F * a ^ (k + 1) := mul_le_mul hF2 (pow_le_pow_left₀ ha'0 ha'a _)
              (pow_nonneg ha'0 _) (by positivity)
          _ < 1 := hf
      have h1 := hW1.mono (show cnfWidth (restr Φ x b) + d + k ≤ cnfWidth Φ + d + k by
        have := cnfWidth_restr_le Φ x b; omega)
      have h2 := hW2.mono (show cnfWidth (restr Φ x (!b)) + d + (k + 1) ≤ cnfWidth Φ + d + (k + 1) by
        have := cnfWidth_restr_le Φ x (!b); omega)
      exact (lift Φ x b _ _ h1 h2).mono (by omega)
theorem vars_cnfVars (Φ : CNF α) : ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ cnfVars Φ := by
  intro C hC l hl
  simp only [cnfVars, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨C, hC, l, hl, rfl⟩
theorem exists_refutation {Φ : CNF α} (hΦ : Unsatisfiable Φ) :
    ∃ π, IsRefutation Φ π := by
  obtain ⟨l, hd, hl, _⟩ := (dpll (cnfVars Φ) Φ hΦ (vars_cnfVars Φ)).toList
  exact ⟨l, hd, hl⟩
theorem refWidth_eq_zero_of_empty {Φ : CNF α} (h : ∅ ∈ Φ) : refWidth Φ = 0 :=
  Nat.le_zero.1 (refWidth_le_of_WD (WD.ax h (by simp)))
theorem empty_mem_of_numVars_zero {Φ : CNF α} (hΦ : Unsatisfiable Φ) (h : numVars Φ = 0) :
    ∅ ∈ Φ := by
  have hV : cnfVars Φ = ∅ := Finset.card_eq_zero.1 h
  have hall : ∀ C ∈ Φ, C = ∅ := by
    intro C hC; ext l; simp only [Finset.notMem_empty, iff_false]
    intro hl; have := vars_cnfVars Φ C hC l hl; rw [hV] at this; simp at this
  have hne : Φ.Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty] at h'
    exact hΦ (fun _ => false) (by intro C hC; simp [h'] at hC)
  obtain ⟨C, hC⟩ := hne
  rwa [hall C hC] at hC
theorem part1 (Φ : CNF α) (hΦ : Unsatisfiable Φ) :
    Real.exp ((1 / 128 : ℝ) * (((refWidth Φ - cnfWidth Φ : ℕ) : ℝ) ^ 2 / (numVars Φ : ℝ))) ≤
      (sizeRes Φ : ℝ) := by
  have hne : {s : ℕ | ∃ π, IsRefutation Φ π ∧ π.length = s}.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_refutation hΦ; exact ⟨_, π, hπ, rfl⟩
  obtain ⟨π, hπ, hπlen⟩ := Nat.sInf_mem hne
  have hS : sizeRes Φ = π.length := hπlen.symm
  have hπne : π ≠ [] := by rintro rfl; simp [IsRefutation] at hπ
  have hS1 : 1 ≤ sizeRes Φ := by rw [hS]; exact List.length_pos_iff.2 hπne
  set D := refWidth Φ - cnfWidth Φ with hD
  set N := numVars Φ with hN
  set S := sizeRes Φ with hSdef
  by_cases hD0 : D = 0
  · rw [hD0]; simp; exact_mod_cast hS1
  have hN1 : 1 ≤ N := by
    by_contra h
    have := refWidth_eq_zero_of_empty (empty_mem_of_numVars_zero hΦ (by omega))
    omega
  have hS2 : 2 ≤ S := by
    by_contra h
    have hlen : π.length = 1 := by omega
    obtain ⟨C, rfl⟩ : ∃ C, π = [C] := List.length_eq_one_iff.1 hlen
    have hC : C = ∅ := by simpa [IsRefutation] using hπ.2
    subst hC
    have h0 : (∅ : Clause α) ∈ Φ := by
      rcases hπ.1 0 (by simp) with h | ⟨i, j, hi, _, _⟩
      · simpa using h
      · omega
    have := refWidth_eq_zero_of_empty h0
    omega
  have hSpos : (0 : ℝ) < S := by positivity
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS1)
  set X : ℝ := 2 * N * Real.log S with hX
  have hX0 : 0 ≤ X := by positivity
  set s := Real.sqrt X with hs
  set dd := ⌈s⌉₊ + 1 with hdd
  have hdd_gt : s < dd := by
    have := Nat.le_ceil s
    rw [hdd]; push_cast; linarith
  have hdd_le : (dd : ℝ) ≤ s + 2 := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg X)
    rw [hdd]; push_cast; linarith
  have hT := SetDerW.ofList hπ.1
  have h0 : ∅ ∈ π.toFinset := by
    rw [List.mem_toFinset]; exact List.mem_of_getLast? hπ.2
  have hTV : ∀ C ∈ π.toFinset, ∀ l ∈ C, l.1 ∈ cnfVars Φ := fun C hC =>
    isDerivation_vars hπ.1 C (List.mem_toFinset.1 hC)
  have hW := claim dd dd N (cnfVars Φ) Φ π.toFinset le_rfl (vars_cnfVars Φ) hTV hT h0 (by
    by_cases hNd : N ≤ dd
    · exact Or.inl hNd
    right
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hddN : (dd : ℝ) < N := by exact_mod_cast (show dd < N by omega)
    set a : ℝ := 1 - (dd : ℝ) / (2 * N) with ha
    have ha0 : 0 ≤ a := by rw [ha, sub_nonneg, div_le_one (by positivity)]; linarith
    have hfat : (fat dd π.toFinset : ℝ) ≤ S := by
      have h1 : fat dd π.toFinset ≤ π.toFinset.card := Finset.card_filter_le _ _
      have h2 : π.toFinset.card ≤ π.length := List.toFinset_card_le π
      have : fat dd π.toFinset ≤ S := by rw [hS]; omega
      exact_mod_cast this
    have hapow : a ^ dd ≤ Real.exp (-((dd : ℝ) / (2 * N)) * dd) := by
      have : a ≤ Real.exp (-((dd : ℝ) / (2 * N))) := by
        have := Real.add_one_le_exp (-((dd : ℝ) / (2 * N))); rw [ha]; linarith
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ ha0 this dd
    have hexp : Real.exp (-((dd : ℝ) / (2 * N)) * dd) < 1 / S := by
      rw [one_div, ← Real.exp_log hSpos, ← Real.exp_neg]
      apply Real.exp_lt_exp.2
      have hsq : s ^ 2 = X := Real.sq_sqrt hX0
      have hs0 : 0 ≤ s := Real.sqrt_nonneg X
      have : X < (dd : ℝ) * dd := by nlinarith
      have : Real.log S < (dd : ℝ) * dd / (2 * N) := by
        rw [lt_div_iff₀ (by positivity)]; rw [hX] at this; linarith
      have e : -((dd : ℝ) / (2 * N)) * dd = -((dd : ℝ) * dd / (2 * N)) := by ring
      rw [e]; linarith
    calc (fat dd π.toFinset : ℝ) * a ^ dd ≤ S * Real.exp (-((dd : ℝ) / (2 * N)) * dd) :=
          mul_le_mul hfat hapow (pow_nonneg ha0 _) (by positivity)
      _ < S * (1 / S) := mul_lt_mul_of_pos_left hexp hSpos
      _ = 1 := by field_simp)
  have hRW := refWidth_le_of_WD hW
  have hDle : (D : ℝ) ≤ 2 * s + 4 := by
    have : D ≤ dd + dd := by omega
    have : (D : ℝ) ≤ dd + dd := by exact_mod_cast this
    linarith
  rw [← Real.exp_log hSpos]
  apply Real.exp_le_exp.2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  by_cases hD8 : (8 : ℝ) ≤ D
  · have hsq : s ^ 2 = X := Real.sq_sqrt hX0
    have hs0 : 0 ≤ s := Real.sqrt_nonneg X
    have h1 : (D : ℝ) / 2 ≤ 2 * s := by linarith
    have h2 : (D : ℝ) ^ 2 ≤ 16 * X := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ hNpos]
    rw [hX] at h2
    nlinarith
  · push Not at hD8
    have hlog2 : (1 / 2 : ℝ) < Real.log S := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) (by exact_mod_cast hS2)
      linarith
    have : (1 / 128 : ℝ) * ((D : ℝ) ^ 2 / N) ≤ 1 / 2 := by
      have hD2 : (D : ℝ) ^ 2 ≤ 64 := by nlinarith
      have hdivle : (D : ℝ) ^ 2 / N ≤ 64 := by
        rw [div_le_iff₀ hNpos]
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        nlinarith
      linarith
    linarith
theorem part2 (w₀ : ℕ) (C₁ c₂ : ℝ) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (α : Type) (Φ : CNF α),
      Unsatisfiable Φ → cnfWidth Φ ≤ w₀ → (numVars Φ : ℝ) ≤ C₁ * m →
      (∀ π, IsRefutation Φ π → c₂ * m ≤ (derivWidth π : ℝ)) →
      (2 : ℝ) ^ (c * m) ≤ (sizeRes Φ : ℝ) := by
  set M := max C₁ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 / 128) * c₂ ^ 2 / (4 * M * Real.log 2), by positivity, ⌈2 * w₀ / c₂⌉₊ + 1, ?_⟩
  intro m hm β Φ hΦ hw hN hall
  have hne : {w : ℕ | ∃ π, IsRefutation Φ π ∧ derivWidth π = w}.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_refutation hΦ; exact ⟨_, π, hπ, rfl⟩
  obtain ⟨π, hπ, hπw⟩ := Nat.sInf_mem hne
  have hRW : c₂ * m ≤ (refWidth Φ : ℝ) := by
    have := hall π hπ; unfold refWidth; rw [← hπw]; exact this
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmw : 2 * (w₀ : ℝ) ≤ c₂ * m := by
    have h1 := Nat.le_ceil (2 * (w₀ : ℝ) / c₂)
    have h2 : ((⌈2 * w₀ / c₂⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at h2
    have : 2 * (w₀ : ℝ) / c₂ ≤ m := by linarith
    rw [div_le_iff₀ hc₂] at this; linarith
  have hN1 : 1 ≤ numVars Φ := by
    by_contra h
    have := refWidth_eq_zero_of_empty (empty_mem_of_numVars_zero hΦ (by omega))
    rw [this] at hRW; push_cast at hRW; nlinarith
  have hNpos : (0 : ℝ) < numVars Φ := by exact_mod_cast hN1
  have hwR : cnfWidth Φ ≤ refWidth Φ := by
    have h1 : (cnfWidth Φ : ℝ) ≤ w₀ := by exact_mod_cast hw
    have : (cnfWidth Φ : ℝ) ≤ refWidth Φ := by nlinarith
    exact_mod_cast this
  have hDge : c₂ * m / 2 ≤ ((refWidth Φ - cnfWidth Φ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hwR]
    have h1 : (cnfWidth Φ : ℝ) ≤ w₀ := by exact_mod_cast hw
    linarith
  have hNM : (numVars Φ : ℝ) ≤ M * m := hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))
  have key := part1 Φ hΦ
  refine le_trans ?_ key
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.2
  set Dr := ((refWidth Φ - cnfWidth Φ : ℕ) : ℝ)
  have hD0 : 0 ≤ c₂ * m / 2 := by positivity
  have hsq : (c₂ * m / 2) ^ 2 ≤ Dr ^ 2 := pow_le_pow_left₀ hD0 hDge 2
  have h1 : (c₂ * m / 2) ^ 2 / (M * m) ≤ Dr ^ 2 / numVars Φ := by
    calc (c₂ * m / 2) ^ 2 / (M * m) ≤ Dr ^ 2 / (M * m) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ Dr ^ 2 / numVars Φ := div_le_div_of_nonneg_left (by positivity) hNpos hNM
  have h2 : Real.log 2 * ((1 / 128) * c₂ ^ 2 / (4 * M * Real.log 2) * m) =
      (1 / 128) * ((c₂ * m / 2) ^ 2 / (M * m)) := by
    field_simp; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)
end MultiplierAssoc206.Resolution.BSWAux
open MultiplierAssoc206.Resolution in
theorem solution :
    (∃ c : ℝ, 0 < c ∧ ∀ (α : Type) (Φ : CNF α), Unsatisfiable Φ →
      Real.exp (c * (((refWidth Φ - cnfWidth Φ : ℕ) : ℝ) ^ 2 / (numVars Φ : ℝ))) ≤
        (sizeRes Φ : ℝ)) ∧
    (∀ (w₀ : ℕ) (C₁ c₂ : ℝ), 0 < c₂ →
      ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (α : Type) (Φ : CNF α),
        Unsatisfiable Φ → cnfWidth Φ ≤ w₀ → (numVars Φ : ℝ) ≤ C₁ * m →
        (∀ π, IsRefutation Φ π → c₂ * m ≤ (derivWidth π : ℝ)) →
        (2 : ℝ) ^ (c * m) ≤ (sizeRes Φ : ℝ)) :=
  ⟨⟨1 / 128, by norm_num, fun α Φ hΦ => MultiplierAssoc206.Resolution.BSWAux.part1 Φ hΦ⟩,
    fun w₀ C₁ c₂ hc₂ => MultiplierAssoc206.Resolution.BSWAux.part2 w₀ C₁ c₂ hc₂⟩
