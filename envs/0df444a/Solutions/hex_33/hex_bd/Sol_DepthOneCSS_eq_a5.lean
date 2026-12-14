-- Prove2me | solution 1 for DepthOneCSS.eq_a5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:07.647543+00:00
-- url     : https://prove2.me/submissions/2b65a0c9-70cd-4c8b-badf-2a8ff2262650

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_33bdb644

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (x : BVec ι) :
    x ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ x = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · refine ⟨?_, ?_⟩
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct_single] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [single_dotProduct] using this
  · intro x y h
    simpa [dotProduct_comm] using h

lemma perp_anti {Y₁ Y₂ : Submodule (ZMod 2) (BVec ι)} (h : Y₁ ≤ Y₂) : perp Y₂ ≤ perp Y₁ :=
  LinearMap.BilinForm.orthogonal_le h

lemma neg_bvec (g : BVec ι) : -g = g := by
  funext i
  simp [ZMod.neg_eq_self_mod_two]

lemma pauliX_mulVec (g : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX g *ᵥ ψ) x = ψ (x + g) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  have hgg : g + g = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (g i)
  have : ∀ y : BVec ι, (x = y + g) ↔ (y = x + g) := by
    intro y
    constructor
    · intro h; rw [h, add_assoc, hgg, add_zero]
    · intro h; rw [h, add_assoc, hgg, add_zero]
  simp_rw [this]
  simp

lemma pauliZ_mulVec (h : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ h *ᵥ ψ) x = (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma codeSpace_inv (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {g : BVec ι}
    (hg : g ∈ C.SX) (x : BVec ι) : ψ (x + g) = ψ x := by
  rw [← pauliX_mulVec g ψ x, ((mem_codeSpace C ψ).1 hψ).1 g hg]

lemma codeSpace_supp (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push_neg at hx
  obtain ⟨h, hh, hne⟩ := hx
  have h1 : h ⬝ᵥ x = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hne
  have := congrFun (((mem_codeSpace C ψ).1 hψ).2 h hh) x
  rw [pauliZ_mulVec, h1] at this
  have h2 : ((1 : ZMod 2)).val = 1 := rfl
  rw [h2, pow_one] at this
  linear_combination -this / 2

/-- `O` acts only on the qubits of `A` (in a form closed under products and adjoints). -/
def IsLocal (A : Finset ι) (O : Op ι) : Prop :=
  (∀ x y : BVec ι, O x y ≠ 0 → ∀ i, i ∉ A → x i = y i) ∧
    (∀ x y w : BVec ι, (∀ i ∈ A, w i = 0) → O (x + w) (y + w) = O x y)

lemma isLocal_of_supportedOn {A : Finset ι} {O : Op ι} (h : SupportedOn A O) : IsLocal A O := by
  obtain ⟨OA, hOA⟩ := h
  constructor
  · intro x y hxy i hi
    rw [hOA] at hxy
    by_contra hne
    apply hxy
    rw [if_neg]
    intro hall
    exact hne (hall i hi)
  · intro x y w hw
    rw [hOA, hOA]
    have e1 : (∀ i, i ∉ A → (x + w) i = (y + w) i) ↔ (∀ i, i ∉ A → x i = y i) := by
      simp [Pi.add_apply]
    have e2 : (fun i : {i // i ∈ A} => (x + w) i.1) = fun i => x i.1 := by
      funext i; simp [hw i.1 i.2]
    have e3 : (fun i : {i // i ∈ A} => (y + w) i.1) = fun i => y i.1 := by
      funext i; simp [hw i.1 i.2]
    simp only [e1, e2, e3]

lemma IsLocal.mono {A A' : Finset ι} {O : Op ι} (h : IsLocal A O) (hA : A ⊆ A') :
    IsLocal A' O :=
  ⟨fun x y hxy i hi => h.1 x y hxy i (fun h' => hi (hA h')),
    fun x y w hw => h.2 x y w (fun i hi => hw i (hA hi))⟩

lemma IsLocal.conjTranspose {A : Finset ι} {O : Op ι} (h : IsLocal A O) : IsLocal A Oᴴ := by
  constructor
  · intro x y hxy i hi
    rw [Matrix.conjTranspose_apply] at hxy
    have : O y x ≠ 0 := by
      intro h0; apply hxy; rw [h0, star_zero]
    exact (h.1 y x this i hi).symm
  · intro x y w hw
    simp only [Matrix.conjTranspose_apply]
    rw [h.2 y x w hw]

lemma IsLocal.mul {A : Finset ι} {O₁ O₂ : Op ι} (h₁ : IsLocal A O₁) (h₂ : IsLocal A O₂) :
    IsLocal A (O₁ * O₂) := by
  constructor
  · intro x y hxy i hi
    rw [Matrix.mul_apply] at hxy
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have hz1 : O₁ x z ≠ 0 := left_ne_zero_of_mul hz
    have hz2 : O₂ z y ≠ 0 := right_ne_zero_of_mul hz
    rw [h₁.1 x z hz1 i hi, h₂.1 z y hz2 i hi]
  · intro x y w hw
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.addRight w)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Equiv.coe_addRight]
    rw [h₁.2 x z w hw, h₂.2 z y w hw]

/-- The subspace of vectors vanishing on `A`. -/
def offA (A : Finset ι) : Submodule (ZMod 2) (BVec ι) where
  carrier := {w | ∀ i ∈ A, w i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

lemma decomp (C : CSSCode ι) (A : Finset ι)
    (hZ : ∀ b : BVec ι, (∀ i, i ∉ A → b i = 0) → b ∈ perp C.SX → b ∈ C.SZ)
    {x : BVec ι} (hx : x ∈ perp C.SZ) :
    ∃ s ∈ C.SX, ∃ w : BVec ι, (∀ i ∈ A, w i = 0) ∧ x = s + w := by
  have key : perp (C.SX ⊔ offA A) ≤ C.SZ := by
    intro b hb
    apply hZ
    · intro i hi
      have h1 : (Pi.single i 1 : BVec ι) ∈ C.SX ⊔ offA A := by
        apply Submodule.mem_sup_right
        intro j hj
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [Pi.single_apply, this]
      have := (mem_perp _ b).1 hb _ h1
      simpa [single_dotProduct] using this
    · exact perp_anti le_sup_left hb
  have h2 : perp C.SZ ≤ C.SX ⊔ offA A := by
    have := perp_anti key
    rwa [perp_perp] at this
  obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.1 (h2 hx)
  exact ⟨s, hs, w, hw, hsw.symm⟩


lemma kl_local (C : CSSCode ι) (A : Finset ι)
    (hX : ∀ d : BVec ι, (∀ i, i ∉ A → d i = 0) → d ∈ perp C.SZ → d ∈ C.SX)
    (hZ : ∀ b : BVec ι, (∀ i, i ∉ A → b i = 0) → b ∈ perp C.SX → b ∈ C.SZ)
    (O : Op ι) (hO : IsLocal A O) :
    ∃ c : ℂ, ∀ ψ ∈ codeSpace C, ∀ φ ∈ codeSpace C,
      star ψ ⬝ᵥ (O *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  classical
  set D : Finset (BVec ι) := univ.filter (fun d => d ∈ C.SX) with hD
  set h : BVec ι → ℂ := fun x => ∑ d ∈ D, O x (x + d) with hh
  set H0 : ℂ := ∑ s ∈ D, h s with hH0
  refine ⟨H0 / (D.card : ℂ), ?_⟩
  intro ψ hψ φ hφ
  -- Step 1: reduce to a diagonal sum
  have step1 : star ψ ⬝ᵥ (O *ᵥ φ) = ∑ x, (star (ψ x) * φ x) * h x := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ perp C.SZ
    · rw [mul_assoc]
      congr 1
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      simp only [Equiv.coe_addLeft]
      rw [hh]
      dsimp only
      rw [Finset.mul_sum, hD, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hd
      · rw [codeSpace_inv C hφ hd x, mul_comm]
      · by_cases h1 : O x (x + d) = 0
        · rw [h1, zero_mul]
        · have hdA : ∀ i, i ∉ A → d i = 0 := by
            intro i hi
            have := hO.1 x (x + d) h1 i hi
            simpa using this
          have h2 : φ (x + d) = 0 := by
            apply codeSpace_supp C hφ
            intro hxd
            apply hd
            apply hX d hdA
            have : d = (x + d) - x := by abel
            rw [this]
            exact Submodule.sub_mem _ hxd hx
          rw [h2, mul_zero]
    · rw [codeSpace_supp C hψ hx, star_zero, zero_mul, zero_mul, zero_mul]
  -- Step 2: `h` only depends on the bits in `A`
  have step2 : ∀ x w : BVec ι, (∀ i ∈ A, w i = 0) → h (x + w) = h x := by
    intro x w hw
    simp only [hh]
    apply Finset.sum_congr rfl
    intro d _
    rw [add_right_comm, hO.2 x (x + d) w hw]
  -- Step 3: the diagonal weight
  set g : BVec ι → ℂ := fun x => star (ψ x) * φ x with hg
  have hg_inv : ∀ s ∈ C.SX, ∀ x, g (x + s) = g x := by
    intro s hs x
    simp only [hg, codeSpace_inv C hψ hs x, codeSpace_inv C hφ hs x]
  have hg_supp : ∀ x, x ∉ perp C.SZ → g x = 0 := by
    intro x hx
    simp only [hg, codeSpace_supp C hψ hx, star_zero, zero_mul]
  have step4 : ∀ s ∈ D, ∑ x, g x * h x = ∑ x, g x * h (x + s) := by
    intro s hs
    have hs' : s ∈ C.SX := (Finset.mem_filter.1 hs).2
    rw [← Equiv.sum_comp (Equiv.addRight s)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight]
    rw [hg_inv s hs' x]
  have step5 : ∀ x, g x * (∑ s ∈ D, h (x + s)) = g x * H0 := by
    intro x
    by_cases hx : x ∈ perp C.SZ
    · obtain ⟨s0, hs0, w, hw, rfl⟩ := decomp C A hZ hx
      congr 1
      have e1 : ∀ s, h (s0 + w + s) = h (s0 + s) := by
        intro s
        rw [add_right_comm, step2 _ w hw]
      simp only [e1]
      rw [hH0, hD, Finset.sum_filter, Finset.sum_filter]
      apply Fintype.sum_equiv (Equiv.addLeft s0)
      intro s
      simp only [Equiv.coe_addLeft]
      have : s0 + s ∈ C.SX ↔ s ∈ C.SX := by
        constructor
        · intro h'
          have : s = (s0 + s) - s0 := by abel
          rw [this]
          exact Submodule.sub_mem _ h' hs0
        · intro h'
          exact Submodule.add_mem _ hs0 h'
      by_cases hs : s ∈ C.SX
      · simp only [hs, this, if_true]
      · simp only [hs, this, if_false]
    · rw [hg_supp x hx, zero_mul, zero_mul]
  have hDpos : (D.card : ℂ) ≠ 0 := by
    have : (0 : BVec ι) ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, Submodule.zero_mem _⟩
    exact_mod_cast (Finset.card_pos.2 ⟨0, this⟩).ne'
  have key : (D.card : ℂ) * ∑ x, g x * h x = H0 * ∑ x, g x := by
    calc (D.card : ℂ) * ∑ x, g x * h x = ∑ s ∈ D, ∑ x, g x * h x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s ∈ D, ∑ x, g x * h (x + s) := Finset.sum_congr rfl step4
      _ = ∑ x, g x * ∑ s ∈ D, h (x + s) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = ∑ x, g x * H0 := Finset.sum_congr rfl (fun x _ => step5 x)
      _ = H0 * ∑ x, g x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
  have hsum : star ψ ⬝ᵥ φ = ∑ x, g x := by
    simp [dotProduct, hg]
  rw [step1, hsum]
  show ∑ x, g x * h x = H0 / (D.card : ℂ) * ∑ x, g x
  rw [div_mul_eq_mul_div, eq_div_iff hDpos, mul_comm, key]


lemma partsMet_le_card {β : Type*} [DecidableEq β] (B : ι → β) (s : Finset ι) :
    CSSCode.partsMet B s ≤ s.card := Finset.card_image_le

lemma pauliSupp_zero_right (a : BVec ι) : pauliSupp a 0 = supp a := by
  ext i; simp [pauliSupp, supp]

lemma pauliSupp_zero_left (b : BVec ι) : pauliSupp 0 b = supp b := by
  ext i; simp [pauliSupp, supp]

lemma partDist_le_dist (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) :
    C.partDist B ≤ C.dist := by
  unfold CSSCode.dist
  refine le_min ?_ ?_
  · unfold CSSCode.dX
    refine le_iInf₂ fun v hv => ?_
    have hp : (v, (0 : BVec ι)) ∈ {p : BVec ι × BVec ι | C.IsNontrivialLogical p.1 p.2} :=
      ⟨hv.1, Submodule.zero_mem _, fun h => hv.2 h.1⟩
    calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp v 0) : ℕ∞) := by
          unfold CSSCode.partDist
          exact iInf₂_le (v, (0 : BVec ι)) hp
      _ ≤ (wt v : ℕ∞) := by
        rw [pauliSupp_zero_right]
        exact_mod_cast partsMet_le_card B (supp v)
  · unfold CSSCode.dZ
    refine le_iInf₂ fun v hv => ?_
    have hp : ((0 : BVec ι), v) ∈ {p : BVec ι × BVec ι | C.IsNontrivialLogical p.1 p.2} :=
      ⟨Submodule.zero_mem _, hv.1, fun h => hv.2 h.2⟩
    calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp 0 v) : ℕ∞) := by
          unfold CSSCode.partDist
          exact iInf₂_le ((0 : BVec ι), v) hp
      _ ≤ (wt v : ℕ∞) := by
        rw [pauliSupp_zero_left]
        exact_mod_cast partsMet_le_card B (supp v)

lemma dist_le_card (C : CSSCode ι) (a b : BVec ι) (h : C.IsNontrivialLogical a b) :
    C.dist ≤ ((pauliSupp a b).card : ℕ∞) := by
  obtain ⟨ha, hb, hn⟩ := h
  by_cases haX : a ∈ C.SX
  · have hbZ : b ∉ C.SZ := fun h => hn ⟨haX, h⟩
    have h1 : C.dZ ≤ (wt b : ℕ∞) := by
      unfold CSSCode.dZ
      exact iInf₂_le b ⟨hb, hbZ⟩
    calc C.dist ≤ C.dZ := min_le_right _ _
      _ ≤ wt b := h1
      _ ≤ _ := by
        unfold wt
        exact_mod_cast Finset.card_le_card (by
          intro i
          simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto)
  · have h1 : C.dX ≤ (wt a : ℕ∞) := by
      unfold CSSCode.dX
      exact iInf₂_le a ⟨ha, haX⟩
    calc C.dist ≤ C.dX := min_le_left _ _
      _ ≤ wt a := h1
      _ ≤ _ := by
        unfold wt
        exact_mod_cast Finset.card_le_card (by
          intro i
          simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto)

lemma dist_le_mul (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) (ℓ : ℕ)
    (hℓ : 0 < ℓ) (hB : ∀ b, (univ.filter fun i => B i = b).card ≤ ℓ) :
    C.dist ≤ (ℓ : ℕ∞) * C.partDist B := by
  have hℓ' : (ℓ : ℕ∞) ≠ 0 := by exact_mod_cast hℓ.ne'
  unfold CSSCode.partDist
  rw [ENat.mul_iInf_of_ne hℓ']
  refine le_iInf fun p => ?_
  rw [ENat.mul_iInf_of_ne hℓ']
  refine le_iInf fun hp => ?_
  have hc : (pauliSupp p.1 p.2).card ≤ ℓ * CSSCode.partsMet B (pauliSupp p.1 p.2) := by
    unfold CSSCode.partsMet
    apply Finset.card_le_mul_card_image
    intro b _
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hB b)
  calc C.dist ≤ ((pauliSupp p.1 p.2).card : ℕ∞) := dist_le_card C p.1 p.2 hp
    _ ≤ ((ℓ * CSSCode.partsMet B (pauliSupp p.1 p.2) : ℕ) : ℕ∞) := by exact_mod_cast hc
    _ = (ℓ : ℕ∞) * (CSSCode.partsMet B (pauliSupp p.1 p.2) : ℕ∞) := by push_cast; rfl

lemma kl_parts (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) (s : ℕ)
    (h : ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B) : KLCorrectable C (errorsOnParts B s) := by
  intro E hE F hF
  obtain ⟨T1, hT1, hE'⟩ := hE
  obtain ⟨T2, hT2, hF'⟩ := hF
  set A : Finset ι := univ.filter fun i => B i ∈ T1 ∪ T2 with hA
  have hEl : IsLocal A E := (isLocal_of_supportedOn hE').mono (by
    intro i hi
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    exact Or.inl hi)
  have hFl : IsLocal A F := (isLocal_of_supportedOn hF').mono (by
    intro i hi
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    exact Or.inr hi)
  have hO : IsLocal A (Eᴴ * F) := hEl.conjTranspose.mul hFl
  have hcard : (T1 ∪ T2).card ≤ 2 * s := (Finset.card_union_le _ _).trans (by omega)
  have hpm : ∀ a b : BVec ι, (∀ i, i ∉ A → a i = 0) → (∀ i, i ∉ A → b i = 0) →
      ¬ C.IsNontrivialLogical a b := by
    intro a b ha hb hl
    have h1 : C.partDist B ≤ (CSSCode.partsMet B (pauliSupp a b) : ℕ∞) := by
      unfold CSSCode.partDist
      exact iInf₂_le (a, b) hl
    have h2 : CSSCode.partsMet B (pauliSupp a b) ≤ 2 * s := by
      unfold CSSCode.partsMet
      refine (Finset.card_le_card ?_).trans hcard
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      by_contra hn
      have hiA : i ∉ A := by
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hn
      simp [pauliSupp, ha i hiA, hb i hiA] at hi
    have h3 : ((2 * s + 1 : ℕ) : ℕ∞) ≤ ((2 * s : ℕ) : ℕ∞) :=
      h.trans (h1.trans (by exact_mod_cast h2))
    have h4 : 2 * s + 1 ≤ 2 * s := by exact_mod_cast h3
    omega
  apply kl_local C A _ _ (Eᴴ * F) hO
  · intro d hd hdp
    by_contra hdX
    exact hpm d 0 hd (fun _ _ => rfl) ⟨hdp, Submodule.zero_mem _, fun h => hdX h.1⟩
  · intro b hb hbp
    by_contra hbZ
    exact hpm 0 b (fun _ _ => rfl) hb ⟨Submodule.zero_mem _, hbp, fun h => hbZ h.2⟩

end P2M_33bdb644

open P2M_33bdb644 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) (hC : C.IsValid)
    {β : Type*} [DecidableEq β] (B : ι → β) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hB : ∀ b, (univ.filter fun i => B i = b).card ≤ ℓ) :
    C.dist ≤ (ℓ : ℕ∞) * C.partDist B ∧ C.partDist B ≤ C.dist ∧
    (((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ C.dist → 3 ≤ C.partDist B ∧ KLCorrectable C (errorsOnParts B 1)) ∧
    (((4 * ℓ + 1 : ℕ) : ℕ∞) ≤ C.dist →
      5 ≤ C.partDist B ∧ KLCorrectable C (errorsOnParts B 2)) := by
  have h1 := dist_le_mul C B ℓ hℓ hB
  have h2 := partDist_le_dist C B
  have arith : ∀ k : ℕ, ((k * ℓ + 1 : ℕ) : ℕ∞) ≤ C.dist →
      ((k + 1 : ℕ) : ℕ∞) ≤ C.partDist B := by
    intro k hk
    by_contra hlt
    rw [not_le] at hlt
    have hne : C.partDist B ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hn] at hlt h1
    have hnk : n < k + 1 := by exact_mod_cast hlt
    have h5 : ((k * ℓ + 1 : ℕ) : ℕ∞) ≤ ((ℓ * n : ℕ) : ℕ∞) := by
      calc _ ≤ C.dist := hk
        _ ≤ (ℓ : ℕ∞) * (n : ℕ∞) := h1
        _ = _ := by push_cast; rfl
    have h6 : k * ℓ + 1 ≤ ℓ * n := by exact_mod_cast h5
    have h7 : ℓ * n ≤ ℓ * k := Nat.mul_le_mul_left ℓ (Nat.lt_succ_iff.1 hnk)
    rw [mul_comm k ℓ] at h6
    omega
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hd
    have h3 : ((2 * 1 + 1 : ℕ) : ℕ∞) ≤ C.partDist B := arith 2 hd
    refine ⟨?_, kl_parts C B 1 h3⟩
    simpa using h3
  · intro hd
    have h3 : ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ C.partDist B := arith 4 hd
    refine ⟨?_, kl_parts C B 2 h3⟩
    simpa using h3
