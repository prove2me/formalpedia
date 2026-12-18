-- Prove2me | solution 1 for ExpAssortNest.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:09:23.480198+00:00
-- url     : https://prove2.me/submissions/72e54ad3-0f1e-4faa-adcf-62dbd1d2ef48

import Theorems.hex_ca.hex_2c.Thm_ExpAssortNest_proposition_6
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_fe.hex_15.Def_ExpAssortNest_Algorithm1

open ExpAssortNest Finset
noncomputable section
variable {n L b : ℕ}
private lemma fold_entry (step : AdjMatrix n → Finset (Fin n) → AdjMatrix n)
    (ord : List (Finset (Fin n))) (i j : Fin n) (c : Option Bool)
    (ok : ∀ S ∈ ord, ∀ E, step E S i j = E i j ∨ step E S i j = c)
    (A : AdjMatrix n) :
    (ord.foldl step A i j = A i j ∨ ord.foldl step A i j = c) ∧
    ((∃ S ∈ ord, ∀ E, step E S i j = c) → ord.foldl step A i j = c) := by
  induction ord generalizing A with
  | nil => simp
  | cons S rest ih =>
    have h := ih (fun s hs => ok s (List.mem_cons_of_mem _ hs)) (step A S)
    have hs := ok S List.mem_cons_self A
    simp only [List.foldl_cons,List.mem_cons] at *
    grind
theorem solution {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (M : NestedLogit n) (h1 : M.Identifiable) (h4 : M.GeneralPosition (design σ))
    (order : List (Finset (Fin n))) (horder : ∀ S, S ∈ order ↔ S ∈ design σ) :
    ∀ i j : Fin n, i ≠ j →
      algorithm1 M.bf order i j = some (decide (M.nest i = M.nest j)) := by
  classical
  let step := fun (E : AdjMatrix n) S => noBoostStep M.bf S (pairStep1 M.bf S E)
  let A := order.foldl step (nullMatrix n)
  let B := oneHop A
  have memN (i j : Fin n) : i ∈ M.nest j ↔ M.nest i = M.nest j :=
    M.P.mem_part_iff_part_eq_part (mem_univ i) (mem_univ j)
  have ded S (hs : S ∈ order) := proposition_6 M (design σ) h1 h4 S ((horder _).mp hs)
  have cert (i j : Fin n) := fold_entry step order i j (some (decide (M.nest i = M.nest j)))
    (by
      intro S hs E
      dsimp only [step,noBoostStep,pairStep1]
      split_ifs with hn hp hd hb
      · right
        rcases hn with ⟨hi,he,hj⟩ | ⟨hj,he,hi⟩
        · simp [(ded S hs i hi).2.2.1 he j hj]
        · simp [Ne.symm ((ded S hs j hj).2.2.1 he i hi)]
      · right
        simp [(ded S hs i hp.1).2.2.2.2 j hp.2.1 hd]
      · right
        simp [(ded S hs i hp.1).2.2.2.1 j hp.2.1 (not_not.mp hd) hb]
      all_goals exact Or.inl rfl) (nullMatrix n)
  have valid (i j : Fin n) : A i j = none ∨ A i j = some (decide (M.nest i = M.nest j)) := (cert i j).1
  have pos (i j k : Fin n) (hij : i ≠ j) (eq : M.nest i = M.nest j)
      (hk : k ∈ M.nest i) (l : Fin L) (d : Fin b)
      (hi : σ i l ≠ d) (hj : σ j l ≠ d) (hkd : σ k l = d) : A i j = some true := by
    let S := assort σ l d
    have hs : S ∈ order := (horder _).mpr (mem_image_of_mem _ (mem_univ (l,d)))
    have si : i ∈ S := by simpa [S,assort] using hi
    have sj : j ∈ S := by simpa [S,assort] using hj
    have sk : k ∉ S := by simp [S,assort,hkd]
    have p := (ded S hs i si).2.1 (fun h => sk (h hk))
    have e := (p.2 j sj hij.symm).mp eq
    have hh := (cert i j).2 ⟨S,hs,fun E => by simp [step,noBoostStep,pairStep1,si,sj,hij,← e,p.1,eq]⟩
    simpa [eq] using hh
  have digit (j k : Fin n) (hne : j ≠ k) : ∃ l, σ j l ≠ σ k l := by
    by_contra! h
    exact hne (hσ.2.2 (funext h))
  let edge := fun i j => A i j = some true ∧ A j i = some true
  have incident (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ej : M.nest i = M.nest j) (ek : M.nest i = M.nest k) : edge i j ∨ edge i k := by
    obtain ⟨l,hl⟩ := digit j k hjk
    by_cases h : σ i l = σ k l
    · have h' : σ i l ≠ σ j l := by grind
      exact Or.inr ⟨pos i k j hik ek ((memN ..).mpr ej.symm) l _ h' hl.symm rfl,
        pos k i j hik.symm ek.symm ((memN ..).mpr (ej.symm.trans ek)) l _ hl.symm h' rfl⟩
    · exact Or.inl ⟨pos i j k hij ej ((memN ..).mpr ek.symm) l _ h hl rfl,
        pos j i k hij.symm ej.symm ((memN ..).mpr (ek.symm.trans ej)) l _ hl h rfl⟩
  have Bvalid (i j : Fin n) : B i j = none ∨ B i j = some (decide (M.nest i = M.nest j)) := by
    dsimp only [B,oneHop]
    split_ifs with h
    · obtain ⟨_,k,_,_,a,b⟩ := h
      have x := valid i k
      have y := valid j k
      grind
    · exact valid i j
  have triangle (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ej : M.nest i = M.nest j) (ek : M.nest i = M.nest k) : B i j = some true := by
    have a := incident i j k hij hik hjk ej ek
    have b := incident j i k hij.symm hjk hik ej.symm (ej.symm.trans ek)
    have v := valid i j
    dsimp [edge] at a b
    dsimp only [B,oneHop]
    split_ifs with h
    · rfl
    · grind
  intro i j hij
  change some ((identifyMissing B i j).getD false) = _
  by_cases eq : M.nest i = M.nest j
  · have v := Bvalid i j
    simp only [eq,decide_true] at v ⊢
    by_cases ex : ∃ k, k ≠ i ∧ k ≠ j ∧ M.nest i = M.nest k
    · obtain ⟨k,ki,kj,ek⟩ := ex
      simp [identifyMissing,triangle i j k hij ki.symm kj.symm eq ek]
    · have nov (k) (ki : k ≠ i) (kj : k ≠ j) : B i k ≠ some true ∧ B j k ≠ some true := by
        have a := Bvalid i k
        have b := Bvalid j k
        grind
      rcases v with h|h
      · rw [identifyMissing, if_pos ⟨h,nov⟩]
        rfl
      · simp [identifyMissing,h]
  · have different (k : Fin n) (hk : k ∈ M.nest i) (small : ∀ x ∈ M.nest i, x = i ∨ x = k) :
        A i j = some false := by
      have kj : k ≠ j := by intro h; subst k; exact eq ((memN ..).mp hk).symm
      obtain ⟨l,hl⟩ := digit j k kj.symm
      by_cases h : σ i l = σ k l
      · let S := assort σ l (σ j l)
        have hs : S ∈ order := (horder _).mpr (mem_image_of_mem _ (mem_univ (l,σ j l)))
        have si : i ∈ S := by simp [S,assort,h,hl.symm]
        have sk : k ∈ S := by simp [S,assort,hl.symm]
        have sj : j ∉ S := by simp [S,assort]
        have full := (ded S hs i si).1 (by intro x hx; rcases small x hx with rfl|rfl <;> assumption)
        simpa [eq] using (cert i j).2 ⟨S,hs,fun E => by simp [step,noBoostStep,si,full,sj,eq]⟩
      · let S := assort σ l (σ k l)
        have hs : S ∈ order := (horder _).mpr (mem_image_of_mem _ (mem_univ (l,σ k l)))
        have si : i ∈ S := by simp [S,assort,h]
        have sj : j ∈ S := by simp [S,assort,hl]
        have sk : k ∉ S := by simp [S,assort]
        have ne := ((ded S hs i si).2.1 (fun sub => sk (sub hk))).2 j sj hij.symm
        simpa [eq] using (cert i j).2 ⟨S,hs,fun E => by simp [step,noBoostStep,pairStep1,si,sj,hij,ne.not.mp eq,eq]⟩
    by_cases ex : ∃ k ∈ M.nest i, k ≠ i
    · obtain ⟨k,hk,ki⟩ := ex
      by_cases sm : ∀ x ∈ M.nest i, x = i ∨ x = k
      · simp [B,oneHop,identifyMissing,different k hk sm,eq]
      · push Not at sm
        obtain ⟨x,hx,xi,xk⟩ := sm
        have a := triangle i k x ki.symm xi.symm xk.symm ((memN ..).mp hk).symm ((memN ..).mp hx).symm
        have kj : k ≠ j := by intro h; subst k; exact eq ((memN ..).mp hk).symm
        have v := Bvalid i j
        simp only [eq,decide_false] at v ⊢
        have fail : ¬ ∀ t, t ≠ i → t ≠ j → B i t ≠ some true ∧ B j t ≠ some true := fun h => (h k ki kj).1 a
        rcases v with h|h <;> simp [identifyMissing,h,fail]
    · have s := different i ((memN ..).mpr rfl) (by grind)
      simp [B,oneHop,identifyMissing,s,eq]
