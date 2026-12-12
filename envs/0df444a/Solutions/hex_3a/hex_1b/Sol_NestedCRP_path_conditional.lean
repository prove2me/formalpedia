-- Prove2me | solution 1 for NestedCRP.path_conditional
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:02:43.287313+00:00
-- url     : https://prove2.me/submissions/56fec291-13a3-4c07-bf8c-3a7223ae1053

import Mathlib
import Definitions.hex_fd.hex_6a.Def_NestedCRP_pathWeight
import Definitions.hex_4f.hex_ae.Def_NestedCRP_posterior
import Theorems.hex_c9.hex_f5.Thm_NestedCRP_ncrp_hasSum_one
import Theorems.hex_ed.hex_44.Thm_NestedCRP_last_customer_rule
import Theorems.hex_bf.hex_b8.Thm_NestedCRP_word_likelihood

open MeasureTheory ProbabilityTheory NestedCRP

namespace NestedCRPSolM10

open Classical

lemma seat_pos {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ)
    (A : Finset (Fin D)) : 0 < seat γ T d ℓ A := by
  unfold seat
  apply div_pos
  · split_ifs with h
    · exact Nat.cast_pos.mpr h
    · exact hγ
  · positivity

lemma lastMass_pos {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) :
    0 < lastMass γ T d :=
  Finset.prod_pos fun ℓ _ => seat_pos hγ T d ℓ _

noncomputable def dirNorm {V : ℕ} (η : ℝ) (c : Fin V → ℕ) : ℝ :=
  (∏ v, Real.Gamma ((c v : ℝ) + η)) / Real.Gamma ((∑ v, (c v : ℝ)) + (V : ℝ) * η)

lemma dirNorm_pos {V : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) (c : Fin V → ℕ) :
    0 < dirNorm η c := by
  unfold dirNorm
  have hV : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (NeZero.pos V)
  apply div_pos
  · exact Finset.prod_pos fun v _ => Real.Gamma_pos_of_pos (by positivity)
  · apply Real.Gamma_pos_of_pos
    have hsum : 0 ≤ ∑ v : Fin V, (c v : ℝ) := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
    linarith [mul_pos hV hη]

lemma dirNorm_update_le {V : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) (c : Fin V → ℕ) (v₀ : Fin V) :
    dirNorm η (Function.update c v₀ (c v₀ + 1)) ≤ dirNorm η c := by
  unfold dirNorm
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr (NeZero.pos V)
  have hnum_pos : 0 < (c v₀ : ℝ) + η := by positivity
  have hsum_nn : 0 ≤ ∑ v : Fin V, (c v : ℝ) := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hden_pos : 0 < (∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η := by
    have : 0 < (V : ℝ) * η := mul_pos (by linarith) hη
    linarith
  have hprod : ∏ v : Fin V, Real.Gamma ((Function.update c v₀ (c v₀ + 1) v : ℝ) + η) =
      ((c v₀ : ℝ) + η) * ∏ v : Fin V, Real.Gamma ((c v : ℝ) + η) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    have h1 : (Function.update c v₀ (c v₀ + 1) v₀ : ℝ) + η = ((c v₀ : ℝ) + η) + 1 := by
      simp; ring
    rw [h1, Real.Gamma_add_one hnum_pos.ne', mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
  have hsum : (∑ v : Fin V, (Function.update c v₀ (c v₀ + 1) v : ℝ)) + (V : ℝ) * η =
      ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hrest : ∑ v ∈ Finset.univ.erase v₀, (Function.update c v₀ (c v₀ + 1) v : ℝ) =
        ∑ v ∈ Finset.univ.erase v₀, (c v : ℝ) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    rw [hrest]
    simp; ring
  rw [hprod, hsum, Real.Gamma_add_one hden_pos.ne']
  have hGden : 0 < Real.Gamma ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η) :=
    Real.Gamma_pos_of_pos hden_pos
  have hGnum : 0 < ∏ v : Fin V, Real.Gamma ((c v : ℝ) + η) :=
    Finset.prod_pos fun v _ => Real.Gamma_pos_of_pos (by positivity)
  have hratio : ((c v₀ : ℝ) + η) / ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hcv : (c v₀ : ℝ) ≤ ∑ v : Fin V, (c v : ℝ) :=
      Finset.single_le_sum (fun v _ => Nat.cast_nonneg (c v)) (Finset.mem_univ v₀)
    nlinarith
  have heq : (((c v₀ : ℝ) + η) * ∏ v : Fin V, Real.Gamma ((c v : ℝ) + η)) /
      (((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η) * Real.Gamma ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η)) =
      (((c v₀ : ℝ) + η) / ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η)) *
        ((∏ v : Fin V, Real.Gamma ((c v : ℝ) + η)) / Real.Gamma ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η)) :=
    mul_div_mul_comm _ _ _ _
  rw [heq]
  have hpos_frac : 0 ≤ (∏ v : Fin V, Real.Gamma ((c v : ℝ) + η)) /
      Real.Gamma ((∑ v : Fin V, (c v : ℝ)) + (V : ℝ) * η) := div_nonneg hGnum.le hGden.le
  nlinarith

lemma dirNorm_antitone_aux {V : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) :
    ∀ k (c₁ c₂ : Fin V → ℕ), (∀ v, c₁ v ≤ c₂ v) → ∑ v, (c₂ v - c₁ v) = k →
      dirNorm η c₂ ≤ dirNorm η c₁ := by
  intro k
  induction k with
  | zero =>
    intro c₁ c₂ hle hsum
    have heq : c₁ = c₂ := by
      funext v
      have h0 : c₂ v - c₁ v = 0 :=
        Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
      have := hle v
      omega
    rw [heq]
  | succ k ih =>
    intro c₁ c₂ hle hsum
    have hex : ∃ v₀ : Fin V, c₁ v₀ < c₂ v₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ v : Fin V, (c₂ v - c₁ v) = 0 :=
        Finset.sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hall v)
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    let c₁' := Function.update c₁ v₀ (c₁ v₀ + 1)
    have hle' : ∀ v, c₁' v ≤ c₂ v := by
      intro v
      by_cases hv : v = v₀
      · subst hv; simp [c₁']; omega
      · simp [c₁', hv, hle v]
    have hsum' : ∑ v : Fin V, (c₂ v - c₁' v) = k := by
      have hsplit1 := (Finset.add_sum_erase Finset.univ (fun v => c₂ v - c₁ v) (Finset.mem_univ v₀)).symm
      have hsplit2 := (Finset.add_sum_erase Finset.univ (fun v => c₂ v - c₁' v) (Finset.mem_univ v₀)).symm
      have hrest : ∑ v ∈ Finset.univ.erase v₀, (c₂ v - c₁' v) =
          ∑ v ∈ Finset.univ.erase v₀, (c₂ v - c₁ v) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [c₁', Function.update_of_ne (Finset.mem_erase.mp hv).1]
      rw [hsplit2, hrest]
      simp only [c₁', Function.update_self]
      rw [hsplit1] at hsum
      omega
    exact (ih c₁' c₂ hle' hsum').trans (dirNorm_update_le hη c₁ v₀)

lemma levelRatio_eq_div {V D : ℕ} (η : ℝ) (C : Corpus V D) (z : C.Levels)
    (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ) :
    levelRatio η C z T d ℓ =
      dirNorm η (nodeCount C z T d ℓ) / dirNorm η (nodeCountOff C z T d ℓ) := by
  unfold levelRatio dirNorm
  rw [div_div_div_eq, div_mul_div_comm]
  ring

lemma levelRatio_pos {V D : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) (C : Corpus V D) (z : C.Levels)
    (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ) :
    0 < levelRatio η C z T d ℓ := by
  rw [levelRatio_eq_div]
  exact div_pos (dirNorm_pos hη _) (dirNorm_pos hη _)

lemma levelRatio_le_one {V D : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) (C : Corpus V D) (z : C.Levels)
    (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ) :
    levelRatio η C z T d ℓ ≤ 1 := by
  rw [levelRatio_eq_div, div_le_one (dirNorm_pos hη _)]
  refine dirNorm_antitone_aux hη _ _ _ (fun v => ?_) rfl
  unfold nodeCountOff nodeCount
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs.2

lemma isProbabilityMeasure_dirichlet_gen {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) : IsProbabilityMeasure (dirichletMeasure α) := by
  unfold dirichletMeasure
  have : ∀ i : ι, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) zero_lt_one
  have : IsProbabilityMeasure (Measure.pi fun i => gammaMeasure (α i) 1) := inferInstance
  have hm : Measurable (fun x : ι → ℝ => fun i : ι => x i / ∑ j, x j) :=
    measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

lemma isProbabilityMeasure_dirichlet {V : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (dirichletMeasure (fun _ : Fin V => η)) :=
  isProbabilityMeasure_dirichlet_gen (fun _ : Fin V => η) (fun _ => hη)

lemma block_eq_iff_rel {D : ℕ} (T : NestedCRP.Tree D) (ℓ : ℕ) (a b : Fin D) :
    T.block ℓ a = T.block ℓ b ↔ T.Rel ℓ a b := by
  constructor
  · intro h
    have ha : a ∈ T.block ℓ a := Finset.mem_filter.mpr ⟨Finset.mem_univ a, (T.part ℓ).refl a⟩
    rw [h] at ha
    exact (Finset.mem_filter.mp ha).2
  · intro h
    ext e
    simp only [Tree.block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hea => (T.part ℓ).trans hea h, fun heb => (T.part ℓ).trans heb ((T.part ℓ).symm h)⟩

/-- Extend a bijection between two finite subsets of `α` to a permutation of `α`. -/
noncomputable def extendFinsetEquiv {α : Type*} (S₁ S₂ : Finset α)
    (φ : {x // x ∈ S₁} ≃ {y // y ∈ S₂}) : Equiv.Perm α :=
  let U := S₁ ∪ S₂
  have hcard : (U \ S₁).card = (U \ S₂).card := by
    have h1 : (U \ S₁).card + S₁.card = U.card :=
      Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
    have h2 : (U \ S₂).card + S₂.card = U.card :=
      Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
    have heq : S₁.card = S₂.card := by
      simpa using Fintype.card_congr φ
    omega
  let ψ : {x // x ∈ U \ S₁} ≃ {y // y ∈ U \ S₂} :=
    Fintype.equivOfCardEq (by simpa using hcard)
  { toFun := fun x =>
      if h1 : x ∈ S₁ then (φ ⟨x, h1⟩).1
      else if h2 : x ∈ U \ S₁ then (ψ ⟨x, h2⟩).1
      else x
    invFun := fun y =>
      if h1 : y ∈ S₂ then (φ.symm ⟨y, h1⟩).1
      else if h2 : y ∈ U \ S₂ then (ψ.symm ⟨y, h2⟩).1
      else y
    left_inv := fun x => by
      by_cases h1 : x ∈ S₁
      · simp only [h1, ↓reduceDIte, (φ ⟨x, h1⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · by_cases h2 : x ∈ U \ S₁
        · have hy2 : (ψ ⟨x, h2⟩).1 ∈ U \ S₂ := (ψ ⟨x, h2⟩).2
          have hy_not : (ψ ⟨x, h2⟩).1 ∉ S₂ := (Finset.mem_sdiff.mp hy2).2
          simp only [h1, h2, hy_not, hy2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hxU : x ∉ U := fun hxU => h2 (Finset.mem_sdiff.mpr ⟨hxU, h1⟩)
          have hxS2 : x ∉ S₂ := fun hx => hxU (Finset.mem_union_right _ hx)
          have hxUS2 : x ∉ U \ S₂ := fun hx => hxU (Finset.mem_sdiff.mp hx).1
          simp only [h1, h2, hxS2, hxUS2, ↓reduceDIte]
    right_inv := fun y => by
      by_cases h1 : y ∈ S₂
      · simp only [h1, ↓reduceDIte, (φ.symm ⟨y, h1⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      · by_cases h2 : y ∈ U \ S₂
        · have hx2 : (ψ.symm ⟨y, h2⟩).1 ∈ U \ S₁ := (ψ.symm ⟨y, h2⟩).2
          have hx_not : (ψ.symm ⟨y, h2⟩).1 ∉ S₁ := (Finset.mem_sdiff.mp hx2).2
          simp only [h1, h2, hx_not, hx2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hyU : y ∉ U := fun hyU => h2 (Finset.mem_sdiff.mpr ⟨hyU, h1⟩)
          have hyS1 : y ∉ S₁ := fun hy => hyU (Finset.mem_union_left _ hy)
          have hyUS1 : y ∉ U \ S₁ := fun hy => hyU (Finset.mem_sdiff.mp hy).1
          simp only [h1, h2, hyS1, hyUS1, ↓reduceDIte] }

lemma extendFinsetEquiv_apply_mem {α : Type*} (S₁ S₂ : Finset α)
    (φ : {x // x ∈ S₁} ≃ {y // y ∈ S₂}) {x : α} (hx : x ∈ S₁) :
    extendFinsetEquiv S₁ S₂ φ x = (φ ⟨x, hx⟩).1 := by
  simp [extendFinsetEquiv, hx]

lemma topicMassOn_eq_of_agreesOff {V D : ℕ} [NeZero V] {η : ℝ} (hη : 0 < η) (C : Corpus V D)
    (z : C.Levels) (d : Fin D) {T T' : NestedCRP.Tree D} (hAg : T.AgreesOff d T') :
    topicMassOn η C T z (Finset.univ.filter fun s => s.1 ≠ d) =
      topicMassOn η C T' z (Finset.univ.filter fun s => s.1 ≠ d) := by
  let A : Finset C.Site := Finset.univ.filter fun s => s.1 ≠ d
  have hiff : ∀ s₁ ∈ A, ∀ s₂ ∈ A,
      nodeOf C T z s₁ = nodeOf C T z s₂ ↔ nodeOf C T' z s₁ = nodeOf C T' z s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have h1 : s₁.1 ≠ d := (Finset.mem_filter.mp hs₁).2
    have h2 : s₂.1 ≠ d := (Finset.mem_filter.mp hs₂).2
    simp only [nodeOf, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, hrel⟩
      rw [hz] at hrel ⊢
      exact ⟨rfl, (block_eq_iff_rel T' _ _ _).mpr
        ((hAg (z s₂.1 s₂.2) s₁.1 s₂.1 h1 h2).mp ((block_eq_iff_rel T _ _ _).mp hrel))⟩
    · rintro ⟨hz, hrel⟩
      rw [hz] at hrel ⊢
      exact ⟨rfl, (block_eq_iff_rel T _ _ _).mpr
        ((hAg (z s₂.1 s₂.2) s₁.1 s₂.1 h1 h2).mpr ((block_eq_iff_rel T' _ _ _).mp hrel))⟩
  let S₁ : Finset (Node D) := A.image (nodeOf C T z)
  let S₂ : Finset (Node D) := A.image (nodeOf C T' z)
  let φ : {x // x ∈ S₁} ≃ {y // y ∈ S₂} :=
    { toFun := fun x =>
        let s := (Finset.mem_image.mp x.2).choose
        have hs := (Finset.mem_image.mp x.2).choose_spec
        ⟨nodeOf C T' z s, Finset.mem_image_of_mem _ hs.1⟩
      invFun := fun y =>
        let s := (Finset.mem_image.mp y.2).choose
        have hs := (Finset.mem_image.mp y.2).choose_spec
        ⟨nodeOf C T z s, Finset.mem_image_of_mem _ hs.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only
        apply Subtype.ext
        set s₁ := (Finset.mem_image.mp hx).choose
        have hs₁ := (Finset.mem_image.mp hx).choose_spec
        set y := Finset.mem_image_of_mem (nodeOf C T' z) hs₁.1
        set s₂ := (Finset.mem_image.mp y).choose
        have hs₂ := (Finset.mem_image.mp y).choose_spec
        have hEq : nodeOf C T z s₂ = nodeOf C T z s₁ := (hiff s₂ hs₂.1 s₁ hs₁.1).mpr hs₂.2
        exact hEq.trans hs₁.2
      right_inv := fun ⟨y, hy⟩ => by
        dsimp only
        apply Subtype.ext
        set s₂ := (Finset.mem_image.mp hy).choose
        have hs₂ := (Finset.mem_image.mp hy).choose_spec
        set x := Finset.mem_image_of_mem (nodeOf C T z) hs₂.1
        set s₁ := (Finset.mem_image.mp x).choose
        have hs₁ := (Finset.mem_image.mp x).choose_spec
        have hEq : nodeOf C T' z s₁ = nodeOf C T' z s₂ := (hiff s₁ hs₁.1 s₂ hs₂.1).mp hs₁.2
        exact hEq.trans hs₂.2 }
  let e : Equiv.Perm (Node D) := extendFinsetEquiv S₁ S₂ φ
  have he_node : ∀ s ∈ A, e (nodeOf C T z s) = nodeOf C T' z s := by
    intro s hs
    have hx : nodeOf C T z s ∈ S₁ := Finset.mem_image_of_mem _ hs
    rw [extendFinsetEquiv_apply_mem S₁ S₂ φ hx]
    dsimp only [φ]
    set s₁ := (Finset.mem_image.mp hx).choose
    have hs₁ := (Finset.mem_image.mp hx).choose_spec
    exact (hiff s₁ hs₁.1 s hs).mp hs₁.2
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin V => η)) :=
    isProbabilityMeasure_dirichlet hη
  let E := MeasurableEquiv.piCongrLeft (fun _ : Node D => Fin V → ℝ) e.symm
  have hmap : Measure.map E (topicLaw η V D) = topicLaw η V D :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Node D => dirichletMeasure (fun _ : Fin V => η)) e.symm
  unfold topicMassOn
  change ∫ β, ∏ s ∈ A, β (nodeOf C T z s) (C.word s) ∂topicLaw η V D =
    ∫ β, ∏ s ∈ A, β (nodeOf C T' z s) (C.word s) ∂topicLaw η V D
  conv_lhs => rw [← hmap]
  have hmeas : Measurable (fun β : Node D → Fin V → ℝ => ∏ s ∈ A, β (nodeOf C T z s) (C.word s)) :=
    Finset.measurable_prod A fun s _ =>
      (measurable_pi_apply (C.word s)).comp (measurable_pi_apply (nodeOf C T z s))
  rw [integral_map E.measurable.aemeasurable hmeas.aestronglyMeasurable]
  congr 1
  funext β
  apply Finset.prod_congr rfl
  intro s hs
  have hE : E β (nodeOf C T z s) = β (e (nodeOf C T z s)) := by
    change Equiv.piCongrLeft (fun _ : Node D => Fin V → ℝ) e.symm β (nodeOf C T z s) = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [hE, he_node s hs]

end NestedCRPSolM10

theorem solution {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) (z : C.Levels)
    (d : Fin D) (T₀ : NestedCRP.Tree D) :
    (∀ T', 0 < pathWeight H C z d T') ∧
      Summable (fun T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'} => pathWeight H C z d T'.1) ∧
      0 < ∑' T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'}, pathWeight H C z d T'.1 ∧
      ∀ T T' : NestedCRP.Tree D, T.AgreesOff d T' →
        joint H C (T, z) * pathWeight H C z d T' = joint H C (T', z) * pathWeight H C z d T := by
  have hpos : ∀ T' : NestedCRP.Tree D, 0 < pathWeight H C z d T' := fun T' => by
    unfold pathWeight
    exact mul_pos (NestedCRPSolM10.lastMass_pos H.gamma_pos T' d)
      (Finset.prod_pos fun ℓ _ => NestedCRPSolM10.levelRatio_pos H.eta_pos C z T' d ℓ)
  have hncrp := ncrp_hasSum_one (D := D) H.gamma_pos
  have hsumm : Summable (fun T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'} =>
      pathWeight H C z d T'.1) := by
    have hncrp_sub : Summable (fun T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'} =>
        ncrpMass H.gamma T'.1) :=
      hncrp.2.1.summable.subtype _
    have hlast_summ : Summable (fun T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'} =>
        lastMass H.gamma T'.1 d) := by
      have hmul := hncrp_sub.mul_left (lastMass H.gamma T₀ d / ncrpMass H.gamma T₀)
      refine hmul.congr fun T' => ?_
      have hrule := last_customer_rule H.gamma_pos d T₀ T'.1 T'.2
      have hT₀pos : ncrpMass H.gamma T₀ ≠ 0 := (hncrp.1 T₀).ne'
      field_simp
      linarith
    refine Summable.of_nonneg_of_le (fun T' => (hpos T'.1).le) (fun T' => ?_) hlast_summ
    unfold pathWeight
    have hprod_le : ∏ ℓ ∈ Finset.range (Finset.univ.sup (z d) + 1),
        levelRatio H.eta C z T'.1 d ℓ ≤ 1 :=
      Finset.prod_le_one (fun ℓ _ => (NestedCRPSolM10.levelRatio_pos H.eta_pos C z T'.1 d ℓ).le)
        (fun ℓ _ => NestedCRPSolM10.levelRatio_le_one H.eta_pos C z T'.1 d ℓ)
    nlinarith [NestedCRPSolM10.lastMass_pos H.gamma_pos T'.1 d]
  have htsum_pos : 0 < ∑' T' : {T' : NestedCRP.Tree D // T₀.AgreesOff d T'},
      pathWeight H C z d T'.1 := by
    have hself : T₀.AgreesOff d T₀ := fun _ _ _ _ _ => Iff.rfl
    exact lt_of_lt_of_le (hpos T₀)
      (hsumm.le_tsum ⟨T₀, hself⟩ fun T' _ => (hpos T'.1).le)
  refine ⟨hpos, hsumm, htsum_pos, ?_⟩
  intro T T' hAg
  unfold joint pathWeight
  rw [word_likelihood H C T z d, word_likelihood H C T' z d]
  have htopic := NestedCRPSolM10.topicMassOn_eq_of_agreesOff H.eta_pos C z d hAg
  have hlast := last_customer_rule H.gamma_pos d T T' hAg
  rw [htopic]
  have h1 : ncrpMass H.gamma T * (∏ d_1 : Fin D, stickMass H.m H.pi (z d_1)) *
      ((∏ ℓ ∈ Finset.range (Finset.univ.sup (z d) + 1), levelRatio H.eta C z T d ℓ) *
        topicMassOn H.eta C T' z (Finset.univ.filter fun s => s.1 ≠ d)) *
      (lastMass H.gamma T' d *
        ∏ ℓ ∈ Finset.range (Finset.univ.sup (z d) + 1), levelRatio H.eta C z T' d ℓ) =
      (ncrpMass H.gamma T * lastMass H.gamma T' d) *
        ((∏ d_1 : Fin D, stickMass H.m H.pi (z d_1)) *
          (∏ ℓ ∈ Finset.range (Finset.univ.sup (z d) + 1), levelRatio H.eta C z T d ℓ) *
          (∏ ℓ ∈ Finset.range (Finset.univ.sup (z d) + 1), levelRatio H.eta C z T' d ℓ) *
          topicMassOn H.eta C T' z (Finset.univ.filter fun s => s.1 ≠ d)) := by ring
  rw [h1, hlast]
  ring
