-- Prove2me | solution 1 for MaoLowDegree.Counterexample.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:10:27.194785+00:00
-- url     : https://prove2.me/submissions/e9ca8bfe-1095-4750-bd03-4dfd102c45cc

import Mathlib
import Definitions.hex_ae.hex_16.Def_MaoLowDegree_Counterexample_computationalClaims

open Classical
noncomputable section
set_option autoImplicit false

namespace CONLib

abbrev F2 := ZMod 2

def chi (x : F2) : ℝ := if x = 0 then 1 else -1

lemma chi_add (a b : F2) : chi (a + b) = chi a * chi b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · simp [chi]
  · simp [chi]
  · simp [chi]
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl]; simp [chi]

lemma chi_one : chi 1 = -1 := by unfold chi; simp

lemma abs_chi (a : F2) : |chi a| = 1 := by unfold chi; split_ifs <;> simp

lemma sum_chi_dot_eq_zero {ι : Type*} [Fintype ι] (u : ι → F2) (hu : u ≠ 0) :
    ∑ l : ι → F2, chi (∑ i, l i * u i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hu1 : u i0 = 1 := by
    have : ∀ x : F2, x ≠ 0 → x = 1 := by decide
    exact this _ hi0
  have h2 : ∑ i, (Pi.single i0 (1 : F2) : ι → F2) i * u i = 1 := by
    rw [Finset.sum_eq_single i0]
    · simp [hu1]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have key : ∀ l : ι → F2, chi (∑ i, (l + (Pi.single i0 (1 : F2) : ι → F2)) i * u i) =
      - chi (∑ i, l i * u i) := by
    intro l
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, chi_add, h2, chi_one]
    ring
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i0 (1 : F2) : ι → F2))
      (fun l : ι → F2 => chi (∑ i, l i * u i))
  simp only [Equiv.coe_addRight, key, Finset.sum_neg_distrib] at hS
  linarith

lemma sum_chi_dot {ι : Type*} [Fintype ι] (u : ι → F2) :
    ∑ l : ι → F2, chi (∑ i, l i * u i) = if u = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h; simp [chi, Fintype.card_fun]
  · exact sum_chi_dot_eq_zero u h

lemma exists_indep_of_card {m k : ℕ} (G : Finset (Fin m → F2)) (hG : 2 ^ (k - 1) < G.card)
    (hk : 1 ≤ k) :
    ∃ Y : Fin k → (Fin m → F2), LinearIndependent F2 Y ∧ ∀ i, Y i ∈ G := by
  obtain ⟨b, hbG, hspan, hli⟩ := exists_linearIndependent F2 (G : Set (Fin m → F2))
  have hbfin : b.Finite := (G.finite_toSet).subset hbG
  letI : Fintype b := hbfin.fintype
  have hrank : Module.finrank F2 (Submodule.span F2 b) = Fintype.card b := by
    have := finrank_span_eq_card (R := F2) hli
    rwa [Subtype.range_coe_subtype, Set.setOf_mem_eq] at this
  have hcard : G.card ≤ 2 ^ Fintype.card b := by
    have h1 : G.card ≤ Fintype.card (Submodule.span F2 (G : Set (Fin m → F2))) := by
      rw [Fintype.card_subtype]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
      exact Submodule.subset_span (by simpa using hx)
    have h2 : Fintype.card (Submodule.span F2 (G : Set (Fin m → F2))) = 2 ^ Fintype.card b := by
      rw [Module.card_eq_pow_finrank (K := F2), ← hspan, hrank]; simp
    omega
  have hkb : k ≤ Fintype.card b := by
    by_contra h
    push Not at h
    have : 2 ^ Fintype.card b ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e⟩ : Nonempty (Fin k ↪ b) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hkb
  refine ⟨fun i => (e i).1, ?_, fun i => hbG (e i).2⟩
  exact hli.comp e e.injective

lemma mulVec_surjective_of_indep {k m : ℕ} (Y : Fin k → (Fin m → F2))
    (hY : LinearIndependent F2 Y) :
    Function.Surjective (fun z : Fin m → F2 => Matrix.mulVec (Matrix.of Y) z) := by
  have hr : (Matrix.of Y).rank = k := by
    have := LinearIndependent.rank_matrix (R := F2) (M := Matrix.of Y) (by exact hY)
    simpa using this
  have htop : LinearMap.range (Matrix.of Y).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    simpa [Matrix.rank] using hr
  intro w
  have : w ∈ LinearMap.range (Matrix.of Y).mulVecLin := by rw [htop]; trivial
  obtain ⟨z, hz⟩ := this
  exact ⟨z, by simpa using hz⟩

lemma card_preimage_mul {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    (f : V →+ W) (hf : Function.Surjective f) (S : Finset W) :
    (Finset.univ.filter (fun a => f a ∈ S)).card * Fintype.card W = S.card * Fintype.card V := by
  have hfib : ∀ w : W, (Finset.univ.filter (fun a => f a = w)).card =
      (Finset.univ.filter (fun a => f a = 0)).card := fun w =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf w) (hf 0)
  set c := (Finset.univ.filter (fun a => f a = 0)).card
  have hV : Fintype.card V = Fintype.card W * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hS : (Finset.univ.filter (fun a => f a ∈ S)).card = S.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun a ha => by simpa using ha)]
    have hc : ∀ w ∈ S, (Finset.filter (fun a => f a = w)
        (Finset.univ.filter (fun a => f a ∈ S))).card = c := by
      intro w hw; rw [← hfib w]; congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact hw
    rw [Finset.sum_congr rfl hc]; simp
  rw [hS, hV]; ring

end CONLib

open Classical
noncomputable section
set_option autoImplicit false

namespace CONLib

abbrev Idx (m₁ m₀ r : ℕ) := Fin m₁ × (Fin r → Fin m₀)

abbrev Lat (m₁ m₀ r : ℕ) := (Fin m₁ → F2) × (Fin r → Fin m₀ → F2)

variable {m₁ m₀ : ℕ}

def mono {r : ℕ} (x : Lat m₁ m₀ r) (I : Idx m₁ m₀ r) : F2 := x.1 I.1 * ∏ b, x.2 b (I.2 b)

def ev {r : ℕ} (a : Idx m₁ m₀ r → F2) (x : Lat m₁ m₀ r) : F2 := ∑ I, a I * mono x I

def bsum {r : ℕ} (a : Idx m₁ m₀ r → F2) : ℝ := ∑ x, chi (ev a x)

def bad (m₁ m₀ r : ℕ) (θ : ℝ) : Finset (Idx m₁ m₀ r → F2) :=
  Finset.univ.filter (fun a => θ * (Fintype.card (Lat m₁ m₀ r) : ℝ) < |bsum a|)

def sl {r : ℕ} (a : Idx m₁ m₀ (r + 1) → F2) (y : Fin m₀ → F2) : Idx m₁ m₀ r → F2 :=
  fun I => ∑ j, y j * a (I.1, Fin.cons j I.2)

lemma card_Lat (r : ℕ) : Fintype.card (Lat m₁ m₀ r) = 2 ^ m₁ * 2 ^ (m₀ * r) := by
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm]

lemma card_Idx (r : ℕ) : Fintype.card (Idx m₁ m₀ r) = m₁ * m₀ ^ r := by
  simp [Fintype.card_prod, Fintype.card_fun]

lemma abs_bsum_le {r : ℕ} (a : Idx m₁ m₀ r → F2) :
    |bsum a| ≤ (Fintype.card (Lat m₁ m₀ r) : ℝ) := by
  unfold bsum
  calc |∑ x, chi (ev a x)| ≤ ∑ x, |chi (ev a x)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_chi]

lemma sum_cons {r : ℕ} {β : Type*} [Fintype β] (f : (Fin (r + 1) → β) → ℝ) :
    ∑ x, f x = ∑ y : β, ∑ x' : Fin r → β, f (Fin.cons y x') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => β)) _ _ (fun _ => rfl)).symm

lemma sum_cons_F2 {r : ℕ} {β : Type*} [Fintype β] (f : (Fin (r + 1) → β) → F2) :
    ∑ x, f x = ∑ y : β, ∑ x' : Fin r → β, f (Fin.cons y x') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => β)) _ _ (fun _ => rfl)).symm

lemma ev_cons {r : ℕ} (a : Idx m₁ m₀ (r + 1) → F2) (x₀ : Fin m₁ → F2) (y : Fin m₀ → F2)
    (x : Fin r → Fin m₀ → F2) :
    ev a (x₀, Fin.cons y x) = ev (sl a y) (x₀, x) := by
  unfold ev sl mono
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [sum_cons_F2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro J _
  apply Finset.sum_congr rfl; intro j _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma bsum_succ {r : ℕ} (a : Idx m₁ m₀ (r + 1) → F2) :
    bsum a = ∑ y : Fin m₀ → F2, bsum (sl a y) := by
  unfold bsum
  calc ∑ x : Lat m₁ m₀ (r + 1), chi (ev a x)
      = ∑ x₀ : Fin m₁ → F2, ∑ x : Fin (r + 1) → Fin m₀ → F2, chi (ev a (x₀, x)) :=
        Fintype.sum_prod_type _
    _ = ∑ x₀ : Fin m₁ → F2, ∑ y : Fin m₀ → F2, ∑ x' : Fin r → Fin m₀ → F2,
          chi (ev a (x₀, Fin.cons y x')) := by
        apply Finset.sum_congr rfl; intro x₀ _; exact sum_cons _
    _ = ∑ y : Fin m₀ → F2, ∑ x₀ : Fin m₁ → F2, ∑ x' : Fin r → Fin m₀ → F2,
          chi (ev a (x₀, Fin.cons y x')) := Finset.sum_comm
    _ = ∑ y : Fin m₀ → F2, ∑ x : Lat m₁ m₀ r, chi (ev (sl a y) x) := by
        apply Finset.sum_congr rfl; intro y _
        rw [Fintype.sum_prod_type]
        simp only [ev_cons]

lemma bsum_zero_level (a : Idx m₁ m₀ 0 → F2) (ha : a ≠ 0) : bsum a = 0 := by
  unfold bsum
  rw [Fintype.sum_prod_type]
  have hu : (fun i : Fin m₁ => a (i, Fin.elim0)) ≠ 0 := by
    intro h; apply ha; funext I
    obtain ⟨i, J⟩ := I
    have : J = Fin.elim0 := funext (fun b => b.elim0)
    subst this
    exact congrFun h i
  have key : ∀ x₀ : Fin m₁ → F2, ∀ x : Fin 0 → Fin m₀ → F2,
      ev a (x₀, x) = ∑ i, x₀ i * a (i, Fin.elim0) := by
    intro x₀ x
    unfold ev mono
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have : (default : Fin 0 → Fin m₀) = Fin.elim0 := funext (fun b => b.elim0)
    rw [this]; ring
  have := sum_chi_dot_eq_zero (fun i : Fin m₁ => a (i, Fin.elim0)) hu
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  convert this using 2
  ext; simp

lemma card_bad_zero : (bad m₁ m₀ 0 0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have h0 : ∀ c ∈ bad m₁ m₀ 0 0, c = 0 := by
    intro c hc
    by_contra hne
    simp [bad, bsum_zero_level c hne] at hc
  rw [h0 a ha, h0 b hb]

def sliceHom {r k : ℕ} (Y : Fin k → (Fin m₀ → F2)) :
    (Idx m₁ m₀ (r + 1) → F2) →+ (Fin k → Idx m₁ m₀ r → F2) where
  toFun a := fun i => sl a (Y i)
  map_zero' := by funext i I; simp [sl]
  map_add' a b := by funext i I; simp [sl, mul_add, Finset.sum_add_distrib]

lemma sliceHom_surj {r k : ℕ} (Y : Fin k → (Fin m₀ → F2)) (hY : LinearIndependent F2 Y) :
    Function.Surjective (sliceHom (m₁ := m₁) (r := r) Y) := by
  intro s
  have hs := mulVec_surjective_of_indep Y hY
  choose z hz using fun I : Idx m₁ m₀ r => hs (fun i => s i I)
  refine ⟨fun I => z (I.1, Fin.tail I.2) (I.2 0), ?_⟩
  funext i I
  have := congrFun (hz I) i
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct] at this
  simp only [sliceHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sl, Fin.tail_cons, Fin.cons_zero]
  rw [← this]

lemma card_slice_bad {r k : ℕ} (Y : Fin k → (Fin m₀ → F2)) (hY : LinearIndependent F2 Y)
    (θ : ℝ) :
    (Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 => ∀ i, sl a (Y i) ∈ bad m₁ m₀ r θ)).card
      * 2 ^ (k * (m₁ * m₀ ^ r)) = (bad m₁ m₀ r θ).card ^ k * 2 ^ (m₁ * m₀ ^ (r + 1)) := by
  have h := card_preimage_mul (sliceHom (m₁ := m₁) (r := r) Y) (sliceHom_surj Y hY)
    (Fintype.piFinset (fun _ : Fin k => bad m₁ m₀ r θ))
  have e1 : (Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 =>
      sliceHom (m₁ := m₁) (r := r) Y a ∈ Fintype.piFinset (fun _ : Fin k => bad m₁ m₀ r θ))).card =
      (Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 =>
        ∀ i, sl a (Y i) ∈ bad m₁ m₀ r θ)).card := by
    apply congrArg Finset.card; ext a; simp [sliceHom]
  rw [Fintype.card_piFinset_const] at h
  simp only [Fintype.card_fun, ZMod.card, card_Idx, Fintype.card_fin] at h
  rw [← pow_mul, mul_comm (m₁ * m₀ ^ r) k] at h
  rw [← e1]
  convert h using 3
  ext; simp

lemma bad_succ_subset {r : ℕ} (e : ℕ) (he : e ≤ m₀) (θ : ℝ) (hθ : 0 ≤ θ) :
    bad m₁ m₀ (r + 1) ((2 : ℝ)⁻¹ ^ e + θ) ⊆
      (Finset.univ.filter (fun Y : Fin (m₀ - e + 1) → (Fin m₀ → F2) => LinearIndependent F2 Y)).biUnion
        (fun Y => Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 =>
          ∀ i, sl a (Y i) ∈ bad m₁ m₀ r θ)) := by
  intro a ha
  set G := Finset.univ.filter (fun y : Fin m₀ → F2 => sl a y ∈ bad m₁ m₀ r θ)
  set cL := (Fintype.card (Lat m₁ m₀ r) : ℝ)
  have hcL : 0 < cL := by unfold cL; exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Lat m₁ m₀ (r + 1)) : ℝ) = 2 ^ m₀ * cL := by
    unfold cL; rw [card_Lat, card_Lat]; push_cast; rw [show m₀ * (r + 1) = m₀ * r + m₀ by ring]
    rw [pow_add]; ring
  have hlt : ((2 : ℝ)⁻¹ ^ e + θ) * (2 ^ m₀ * cL) < |bsum a| := by
    have := (Finset.mem_filter.mp ha).2; rwa [hcard] at this
  have hle : |bsum a| ≤ (G.card : ℝ) * cL + 2 ^ m₀ * (θ * cL) := by
    rw [bsum_succ]
    calc |∑ y, bsum (sl a y)| ≤ ∑ y, |bsum (sl a y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ G, |bsum (sl a y)| + ∑ y ∈ Finset.univ.filter (fun y => ¬ (sl a y ∈ bad m₁ m₀ r θ)),
            |bsum (sl a y)| := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ ∑ y ∈ G, cL + ∑ y ∈ Finset.univ.filter (fun y => ¬ (sl a y ∈ bad m₁ m₀ r θ)), θ * cL := by
          gcongr with y hy y hy
          · exact abs_bsum_le _
          · have := (Finset.mem_filter.mp hy).2
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
            exact this
      _ ≤ (G.card : ℝ) * cL + 2 ^ m₀ * (θ * cL) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          gcongr
          have := Finset.card_le_univ (Finset.univ.filter (fun y : Fin m₀ → F2 =>
            ¬ (sl a y ∈ bad m₁ m₀ r θ)))
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
          exact_mod_cast this
  have hG : (2 : ℝ) ^ (m₀ - e) < G.card := by
    have h1 : (2 : ℝ)⁻¹ ^ e * 2 ^ m₀ * cL < G.card * cL := by nlinarith
    have h2 : (2 : ℝ)⁻¹ ^ e * 2 ^ m₀ = 2 ^ (m₀ - e) := by
      rw [inv_pow, mul_comm, ← pow_sub₀ _ (by norm_num) he]
    rw [h2] at h1
    exact lt_of_mul_lt_mul_right h1 hcL.le
  have hG' : 2 ^ (m₀ - e + 1 - 1) < G.card := by
    simp only [Nat.add_sub_cancel]; exact_mod_cast hG
  obtain ⟨Y, hY, hYG⟩ := exists_indep_of_card G hG' (by omega)
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Y, hY, fun i => (Finset.mem_filter.mp (hYG i)).2⟩

lemma card_bad_succ {r : ℕ} (e : ℕ) (he : e ≤ m₀) (θ : ℝ) (hθ : 0 ≤ θ) :
    (bad m₁ m₀ (r + 1) ((2 : ℝ)⁻¹ ^ e + θ)).card * 2 ^ ((m₀ - e + 1) * (m₁ * m₀ ^ r)) ≤
      2 ^ (m₀ * (m₀ - e + 1)) * ((bad m₁ m₀ r θ).card ^ (m₀ - e + 1) * 2 ^ (m₁ * m₀ ^ (r + 1))) := by
  set k := m₀ - e + 1
  have hsub := Finset.card_le_card (bad_succ_subset (m₁ := m₁) (r := r) e he θ hθ)
  have hbu := Finset.card_biUnion_le (s := Finset.univ.filter
      (fun Y : Fin k → (Fin m₀ → F2) => LinearIndependent F2 Y))
    (t := fun Y => Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 =>
          ∀ i, sl a (Y i) ∈ bad m₁ m₀ r θ))
  have hnum : (Finset.univ.filter
      (fun Y : Fin k → (Fin m₀ → F2) => LinearIndependent F2 Y)).card ≤ 2 ^ (m₀ * k) := by
    refine (Finset.card_le_univ _).trans ?_
    simp [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm]
  calc (bad m₁ m₀ (r + 1) ((2 : ℝ)⁻¹ ^ e + θ)).card * 2 ^ (k * (m₁ * m₀ ^ r))
      ≤ (∑ Y ∈ Finset.univ.filter (fun Y : Fin k → (Fin m₀ → F2) => LinearIndependent F2 Y),
          (Finset.univ.filter (fun a : Idx m₁ m₀ (r + 1) → F2 =>
            ∀ i, sl a (Y i) ∈ bad m₁ m₀ r θ)).card) * 2 ^ (k * (m₁ * m₀ ^ r)) :=
        Nat.mul_le_mul_right _ (hsub.trans hbu)
    _ = ∑ Y ∈ Finset.univ.filter (fun Y : Fin k → (Fin m₀ → F2) => LinearIndependent F2 Y),
          (bad m₁ m₀ r θ).card ^ k * 2 ^ (m₁ * m₀ ^ (r + 1)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro Y hY
        exact card_slice_bad Y (Finset.mem_filter.mp hY).2 θ
    _ ≤ 2 ^ (m₀ * k) * ((bad m₁ m₀ r θ).card ^ k * 2 ^ (m₁ * m₀ ^ (r + 1))) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hnum

def gexp (m₁ m₀ k : ℕ) : ℕ → ℕ
  | 0 => m₁
  | r + 1 => k * (gexp m₁ m₀ k r - m₀)

theorem card_bad_bound (e : ℕ) (he : e ≤ m₀) (r : ℕ) :
    (bad m₁ m₀ r ((r : ℝ) * (2 : ℝ)⁻¹ ^ e)).card * 2 ^ gexp m₁ m₀ (m₀ - e + 1) r ≤
      2 ^ (m₁ * m₀ ^ r) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, gexp, pow_zero, mul_one]
    calc (bad m₁ m₀ 0 0).card * 2 ^ m₁ ≤ 1 * 2 ^ m₁ := Nat.mul_le_mul_right _ card_bad_zero
      _ = 2 ^ m₁ := one_mul _
  | succ r ih =>
    set k := m₀ - e + 1
    set N := m₁ * m₀ ^ r
    set B := (bad m₁ m₀ r ((r : ℝ) * (2 : ℝ)⁻¹ ^ e)).card
    set g := gexp m₁ m₀ k r
    have hθ : ((r + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ e = (2 : ℝ)⁻¹ ^ e + (r : ℝ) * (2 : ℝ)⁻¹ ^ e := by
      push_cast; ring
    rw [hθ]
    set X := (bad m₁ m₀ (r + 1) ((2 : ℝ)⁻¹ ^ e + (r : ℝ) * (2 : ℝ)⁻¹ ^ e)).card
    have hstep : X * 2 ^ (k * N) ≤ 2 ^ (m₀ * k) * (B ^ k * 2 ^ (m₁ * m₀ ^ (r + 1))) :=
      card_bad_succ e he _ (by positivity)
    have hN : m₁ * m₀ ^ (r + 1) = N * m₀ := by unfold N; ring
    rw [hN] at hstep ⊢
    show X * 2 ^ (k * (g - m₀)) ≤ 2 ^ (N * m₀)
    by_cases hg : m₀ ≤ g
    ·
      have hBk : B ^ k * 2 ^ (g * k) ≤ 2 ^ (N * k) := by
        rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left ih k
      have hexp : k * (g - m₀) + m₀ * k = g * k := by
        have := Nat.mul_le_mul_left k hg
        rw [Nat.mul_sub, mul_comm m₀ k, Nat.sub_add_cancel this, mul_comm]
      refine Nat.le_of_mul_le_mul_right (c := 2 ^ (m₀ * k + k * N)) ?_ (by positivity)
      calc X * 2 ^ (k * (g - m₀)) * 2 ^ (m₀ * k + k * N)
          = (X * 2 ^ (k * N)) * 2 ^ (k * (g - m₀) + m₀ * k) := by rw [pow_add, pow_add]; ring
        _ ≤ (2 ^ (m₀ * k) * (B ^ k * 2 ^ (N * m₀))) * 2 ^ (g * k) := by
            rw [hexp]; exact Nat.mul_le_mul_right _ hstep
        _ = 2 ^ (m₀ * k) * 2 ^ (N * m₀) * (B ^ k * 2 ^ (g * k)) := by ring
        _ ≤ 2 ^ (m₀ * k) * 2 ^ (N * m₀) * 2 ^ (N * k) := Nat.mul_le_mul_left _ hBk
        _ = 2 ^ (N * m₀) * 2 ^ (m₀ * k + k * N) := by rw [pow_add]; ring
    · have hz : g - m₀ = 0 := by omega
      rw [hz, mul_zero, pow_zero, mul_one]
      have := Finset.card_le_univ (bad m₁ m₀ (r + 1) ((2 : ℝ)⁻¹ ^ e + (r : ℝ) * (2 : ℝ)⁻¹ ^ e))
      simp only [Fintype.card_fun, ZMod.card, card_Idx] at this
      rwa [hN] at this

lemma gexp_ge (u k : ℕ) (hu : 6 ≤ u) (hk : 3 * u ≤ 2 * k) :
    ∀ r, 1 ≤ r → u ^ (r + 1) ≤ gexp (4 * u) (2 * u) k r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp only [gexp]
      have : 4 * u - 2 * u = 2 * u := by omega
      rw [this, show u ^ (0 + 1 + 1) = u * u by ring]; nlinarith
    · have ih' := ih hpos
      simp only [gexp] at ih' ⊢
      set g := k * (gexp (4 * u) (2 * u) k (r - 1 + 1 - 1 + 0) - 2 * u) with hgdef
      have hur : 6 ≤ u ^ r := by
        calc 6 ≤ u := hu
          _ = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ r := Nat.pow_le_pow_right (by omega) hpos
      have hbig : u ^ (r + 2) = u ^ r * (u * u) := by ring
      have hbig2 : u ^ (r + 1) = u ^ r * u := by ring
      generalize hG : gexp (4 * u) (2 * u) k r = G at ih' ⊢
      have hG2 : 2 * u ≤ G := by nlinarith
      have h1 : 3 * u * (G - 2 * u) ≤ 2 * (k * (G - 2 * u)) := by nlinarith
      obtain ⟨d, hd⟩ : ∃ d, G = 2 * u + d := ⟨G - 2 * u, by omega⟩
      rw [hd, Nat.add_sub_cancel_left] at h1
      rw [hd, Nat.add_sub_cancel_left]
      rw [hd] at ih'
      rw [hbig2] at ih'
      rw [show r + 1 + 1 = r + 2 by ring, hbig]
      nlinarith

end CONLib

open Classical
noncomputable section
set_option autoImplicit false

namespace CONLib

variable {X ι : Type*} [Fintype X] [Fintype ι]

def gev (μ : X → ι → F2) (l : ι → F2) (x : X) : F2 := ∑ J, l J * μ x J

def gbs (μ : X → ι → F2) (l : ι → F2) : ℝ := ∑ x, chi (gev μ l x)

lemma chi_zero : chi 0 = 1 := by unfold chi; simp

lemma chi_sum {α : Type*} (s : Finset α) (f : α → F2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma abs_gbs_le (μ : X → ι → F2) (l : ι → F2) : |gbs μ l| ≤ (Fintype.card X : ℝ) := by
  unfold gbs
  calc |∑ x, chi (gev μ l x)| ≤ ∑ x, |chi (gev μ l x)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_chi]

lemma prod_ite_const {n : ℕ} (I : Finset (Fin n)) (a b : ℝ) :
    ∏ i : Fin n, (if i ∈ I then a else b) = a ^ I.card * b ^ (n - I.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext i; simp
  · have h1 : (Finset.univ.filter (fun i : Fin n => i ∉ I)) = Iᶜ := by ext i; simp
    rw [h1, Finset.card_compl, Fintype.card_fin]

lemma count_identity (μ : X → ι → F2) {n : ℕ} (I : Finset (Fin n)) :
    ((Finset.univ.filter (fun P : Fin n → X => ∑ i ∈ I, μ (P i) = 0)).card : ℝ) *
        2 ^ Fintype.card ι =
      ∑ l : ι → F2, gbs μ l ^ I.card * (Fintype.card X : ℝ) ^ (n - I.card) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  have h1 : ∀ P : Fin n → X,
      ((if ∑ i ∈ I, μ (P i) = 0 then 1 else 0 : ℕ) : ℝ) * 2 ^ Fintype.card ι =
        ∑ l : ι → F2, ∏ i : Fin n, (if i ∈ I then chi (gev μ l (P i)) else 1) := by
    intro P
    have := sum_chi_dot (∑ i ∈ I, μ (P i))
    have h2 : ∀ l : ι → F2, (∑ J, l J * (∑ i ∈ I, μ (P i)) J) = ∑ i ∈ I, gev μ l (P i) := by
      intro l
      simp only [Finset.sum_apply, Finset.mul_sum, gev]
      exact Finset.sum_comm
    simp only [h2, chi_sum] at this
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
    rw [this]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun P _ => h1 P), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  calc ∑ P : Fin n → X, ∏ i : Fin n, (if i ∈ I then chi (gev μ l (P i)) else 1)
      = ∏ i : Fin n, ∑ x : X, (if i ∈ I then chi (gev μ l x) else 1) := by
        rw [Finset.prod_univ_sum (fun _ => Finset.univ)
          (fun i x => if i ∈ I then chi (gev μ l x) else 1), Fintype.piFinset_univ]
    _ = ∏ i : Fin n, (if i ∈ I then gbs μ l else (Fintype.card X : ℝ)) := by
        apply Finset.prod_congr rfl; intro i _
        split_ifs <;> simp [gbs]
    _ = _ := prod_ite_const I _ _

lemma count_le (μ : X → ι → F2) (B : Finset (ι → F2)) (θ : ℝ) (hθ : 0 ≤ θ)
    (hB : ∀ l ∉ B, |gbs μ l| ≤ θ * Fintype.card X) {n : ℕ} (I : Finset (Fin n)) :
    ((Finset.univ.filter (fun P : Fin n → X => ∑ i ∈ I, μ (P i) = 0)).card : ℝ) *
        2 ^ Fintype.card ι ≤
      (B.card + 2 ^ Fintype.card ι * θ ^ I.card) * (Fintype.card X : ℝ) ^ n := by
  rw [count_identity]
  set w := I.card
  set cX := (Fintype.card X : ℝ)
  have hw : w ≤ n := by
    have := Finset.card_le_univ I; simpa using this
  have hcX : 0 ≤ cX := Nat.cast_nonneg _
  have hsplit : cX ^ n = cX ^ w * cX ^ (n - w) := by rw [← pow_add, Nat.add_sub_cancel' hw]
  have hle : ∀ l, gbs μ l ^ w * cX ^ (n - w) ≤
      (if l ∈ B then cX ^ n else θ ^ w * cX ^ n) := by
    intro l
    have h0 : gbs μ l ^ w ≤ |gbs μ l| ^ w := by
      rw [← abs_pow]; exact le_abs_self _
    split_ifs with hl
    · rw [hsplit]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hcX _)
      exact h0.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_gbs_le μ l) w)
    · rw [hsplit, ← mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hcX _)
      exact h0.trans (pow_le_pow_left₀ (abs_nonneg _) (hB l hl) w)
  calc ∑ l, gbs μ l ^ w * cX ^ (n - w) ≤ ∑ l, (if l ∈ B then cX ^ n else θ ^ w * cX ^ n) :=
        Finset.sum_le_sum (fun l _ => hle l)
    _ ≤ ∑ l, ((if l ∈ B then cX ^ n else 0) + θ ^ w * cX ^ n) := by
        apply Finset.sum_le_sum; intro l _
        have : 0 ≤ θ ^ w * cX ^ n := by positivity
        split_ifs <;> linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
        simp only [nsmul_eq_mul]; push_cast; ring

lemma card_small_sets (n L : ℕ) :
    (Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ L)).card ≤ (L + 1) * n ^ L ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inr h
  left
  calc (Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ L)).card
      ≤ ((Finset.range (L + 1)).biUnion
          (fun w => Finset.powersetCard w (Finset.univ : Finset (Fin n)))).card := by
        apply Finset.card_le_card; intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨I.card, by omega, Finset.subset_univ _, rfl⟩
    _ ≤ ∑ w ∈ Finset.range (L + 1), (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ w ∈ Finset.range (L + 1), n ^ L := by
        apply Finset.sum_le_sum; intro w hw
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        simp only [Finset.mem_range] at hw
        exact (Nat.choose_le_pow n w).trans (Nat.pow_le_pow_right h (by omega))
    _ = (L + 1) * n ^ L := by simp

lemma sum_theta_nonempty (θ : ℝ) (n : ℕ) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.Nonempty), θ ^ I.card =
      (θ + 1) ^ n - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow θ 1 (Finset.univ : Finset (Fin n))
  simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Finset (Fin n) => I.Nonempty)]
  have : Finset.univ.filter (fun I : Finset (Fin n) => ¬ I.Nonempty) = {∅} := by
    ext I; simp [Finset.not_nonempty_iff_eq_empty]
  rw [this]; simp

theorem exists_good (μ : X → ι → F2) (B : Finset (ι → F2)) (θ : ℝ) (hθ : 0 ≤ θ)
    (hB : ∀ l ∉ B, |gbs μ l| ≤ θ * Fintype.card X) [Nonempty X] (n L : ℕ) (hn : 1 ≤ n)
    (h : (((L + 1) * n ^ L * B.card : ℕ) : ℝ) / 2 ^ Fintype.card ι + ((θ + 1) ^ n - 1) < 1) :
    ∃ P : Fin n → X, ∀ I : Finset (Fin n), I.Nonempty → I.card ≤ L → ∑ i ∈ I, μ (P i) ≠ 0 := by
  set T := Finset.univ.filter (fun I : Finset (Fin n) => I.Nonempty ∧ I.card ≤ L)
  set cnt := fun I : Finset (Fin n) =>
    Finset.univ.filter (fun P : Fin n → X => ∑ i ∈ I, μ (P i) = 0)
  set N := Fintype.card ι
  set cX := (Fintype.card X : ℝ)
  have hcX : 0 < cX := by simp only [cX]; exact_mod_cast Fintype.card_pos (α := X)
  have hT : T.card ≤ (L + 1) * n ^ L := by
    rcases card_small_sets n L with h1 | h1
    · exact (Finset.card_le_card (fun I hI => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; exact hI.2)).trans h1
    · omega
  have hTθ : ∑ I ∈ T, θ ^ I.card ≤ (θ + 1) ^ n - 1 := by
    rw [← sum_theta_nonempty]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro I hI; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢; exact hI.1
    · intros; positivity
  have hbig : ((T.biUnion cnt).card : ℝ) * 2 ^ N < 2 ^ N * cX ^ n := by
    calc ((T.biUnion cnt).card : ℝ) * 2 ^ N ≤ (∑ I ∈ T, ((cnt I).card : ℝ)) * 2 ^ N := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ I ∈ T, ((cnt I).card : ℝ) * 2 ^ N := Finset.sum_mul _ _ _
      _ ≤ ∑ I ∈ T, (B.card + 2 ^ N * θ ^ I.card) * cX ^ n :=
          Finset.sum_le_sum (fun I _ => count_le μ B θ hθ hB I)
      _ = (T.card * B.card + 2 ^ N * ∑ I ∈ T, θ ^ I.card) * cX ^ n := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ ((((L + 1) * n ^ L * B.card : ℕ) : ℝ) + 2 ^ N * ((θ + 1) ^ n - 1)) * cX ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : (T.card : ℝ) * B.card ≤ (((L + 1) * n ^ L * B.card : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hT
          have h2 : (2 : ℝ) ^ N * ∑ I ∈ T, θ ^ I.card ≤ 2 ^ N * ((θ + 1) ^ n - 1) :=
            mul_le_mul_of_nonneg_left hTθ (by positivity)
          linarith
      _ < 2 ^ N * cX ^ n := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          have h2N : (0 : ℝ) < 2 ^ N := by positivity
          rw [div_add' _ _ _ h2N.ne', div_lt_one h2N] at h
          linarith
  have hlt : (T.biUnion cnt).card < (Finset.univ : Finset (Fin n → X)).card := by
    have h3 : ((T.biUnion cnt).card : ℝ) < cX ^ n := by
      have h2N : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have h4 : ((Finset.univ : Finset (Fin n → X)).card : ℝ) = cX ^ n := by
      simp [cX, Fintype.card_fun]
    exact_mod_cast (h4 ▸ h3)
  obtain ⟨P, -, hP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨P, fun I hI hIL hsum => hP ?_⟩
  simp only [Finset.mem_biUnion, T, cnt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨I, ⟨hI, hIL⟩, hsum⟩

end CONLib

open Classical
noncomputable section
set_option autoImplicit false

namespace CONLib

lemma pow_one_add_le (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) (h : 2 * n * θ ≤ 1) :
    (θ + 1) ^ n ≤ 1 + 2 * n * θ := by
  have key : ∀ k, k ≤ n → (θ + 1) ^ k ≤ 1 + 2 * k * θ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hk' : (2 * k * θ : ℝ) ≤ 1 := by
        have : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
        nlinarith
      rw [pow_succ]
      push_cast
      have h2 : (θ + 1) ^ k * (θ + 1) ≤ (1 + 2 * k * θ) * (θ + 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      nlinarith
  exact key n le_rfl

lemma nat_core (R ℓ e L : ℕ) (hR : 2 ≤ R) (he : ℓ + 2 ≤ e) (hL : L ≤ 2 * (ℓ + 1) ^ R) :
    L + (ℓ + 1) * L + 2 ≤ (2 * e) ^ (R + 1) := by
  have hA : 1 ≤ (ℓ + 1) ^ R := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ 2 ^ (R + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have heR : (ℓ + 1) ^ R ≤ e ^ R := Nat.pow_le_pow_left (by omega) R
  have h1 : L + (ℓ + 1) * L + 2 ≤ 2 * (ℓ + 2) * (ℓ + 1) ^ R + 2 := by
    have : (ℓ + 2) * L ≤ (ℓ + 2) * (2 * (ℓ + 1) ^ R) := Nat.mul_le_mul_left _ hL
    nlinarith
  have h2 : 2 * (ℓ + 2) * (ℓ + 1) ^ R + 2 ≤ 8 * ((ℓ + 2) * (ℓ + 1) ^ R) := by nlinarith
  have h3 : (ℓ + 2) * (ℓ + 1) ^ R ≤ e * e ^ R := Nat.mul_le_mul he heR
  calc L + (ℓ + 1) * L + 2 ≤ 8 * ((ℓ + 2) * (ℓ + 1) ^ R) := h1.trans h2
    _ ≤ 2 ^ (R + 1) * (e * e ^ R) := Nat.mul_le_mul h8 h3
    _ = (2 * e) ^ (R + 1) := by rw [mul_pow, pow_succ e R]; ring

theorem good_points (R n e L : ℕ) (hR : 2 ≤ R) (hn : 1 ≤ n) (he : e = Nat.log2 n + R + 4)
    (hL : L ≤ 2 * (Nat.log2 n + 1) ^ R) :
    ∃ P : Fin n → Lat (4 * (2 * e)) (2 * (2 * e)) R, ∀ I : Finset (Fin n), I.Nonempty →
      I.card ≤ L → ∑ i ∈ I, mono (P i) ≠ 0 := by
  set ℓ := Nat.log2 n
  set u := 2 * e
  set θ : ℝ := (R : ℝ) * (2 : ℝ)⁻¹ ^ e
  set B := bad (4 * u) (2 * u) R θ
  have hθ : 0 ≤ θ := by positivity
  have hB : ∀ l ∉ B, |gbs (mono (m₁ := 4 * u) (m₀ := 2 * u) (r := R)) l| ≤
      θ * Fintype.card (Lat (4 * u) (2 * u) R) := by
    intro l hl
    simp only [B, bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
    exact hl
  set g := gexp (4 * u) (2 * u) (2 * u - e + 1) R
  have hbad : B.card * 2 ^ g ≤ 2 ^ (4 * u * (2 * u) ^ R) :=
    card_bad_bound (m₁ := 4 * u) (m₀ := 2 * u) e (by omega) R
  have hg : u ^ (R + 1) ≤ g := gexp_ge u (2 * u - e + 1) (by omega) (by omega) R (by omega)
  have hlog : n < 2 ^ (ℓ + 1) := Nat.lt_log2_self
  have hpow : (L + 1) * n ^ L * 4 ≤ 2 ^ g := by
    have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2 : n ^ L ≤ 2 ^ ((ℓ + 1) * L) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hlog.le L
    have h3 : L + (ℓ + 1) * L + 2 ≤ g := (nat_core R ℓ e L hR (by omega) hL).trans hg
    calc (L + 1) * n ^ L * 4 ≤ 2 ^ L * 2 ^ ((ℓ + 1) * L) * 2 ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by norm_num)
      _ = 2 ^ (L + (ℓ + 1) * L + 2) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) h3
  have hfirst : ((L + 1) * n ^ L * B.card : ℕ) * 4 ≤ 2 ^ (4 * u * (2 * u) ^ R) := by
    calc ((L + 1) * n ^ L * B.card : ℕ) * 4 = ((L + 1) * n ^ L * 4) * B.card := by ring
      _ ≤ 2 ^ g * B.card := Nat.mul_le_mul_right _ hpow
      _ = B.card * 2 ^ g := by ring
      _ ≤ _ := hbad
  have hθn : 4 * R * n ≤ 2 ^ e := by
    have h1 : R < 2 ^ R := Nat.lt_two_pow_self
    calc 4 * R * n ≤ 4 * 2 ^ R * 2 ^ (ℓ + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1.le) hlog.le
      _ = 2 ^ (R + ℓ + 3) := by rw [show R + ℓ + 3 = 2 + R + (ℓ + 1) by omega, pow_add 2 (2 + R), pow_add 2 2 R]; ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2nθ : 2 * n * θ ≤ 1 / 2 := by
    have : (4 * R * n : ℝ) ≤ 2 ^ e := by exact_mod_cast hθn
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    simp only [θ, inv_pow]
    rw [show (2 : ℝ) * n * (R * (2 ^ e)⁻¹) = (2 * n * R) / 2 ^ e by field_simp]
    rw [div_le_iff₀ h2e]; nlinarith
  apply exists_good mono B θ hθ hB n L hn
  rw [card_Idx]
  have hA : (((L + 1) * n ^ L * B.card : ℕ) : ℝ) / 2 ^ (4 * u * (2 * u) ^ R) ≤ 1 / 4 := by
    have h2N : (0 : ℝ) < 2 ^ (4 * u * (2 * u) ^ R) := by positivity
    rw [div_le_iff₀ h2N]
    have : ((((L + 1) * n ^ L * B.card : ℕ) * 4 : ℕ) : ℝ) ≤ ((2 ^ (4 * u * (2 * u) ^ R) : ℕ) : ℝ) :=
      by exact_mod_cast hfirst
    push_cast at this ⊢; linarith
  have hC := pow_one_add_le θ hθ n (by linarith)
  linarith

end CONLib

open Classical Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace CONLib
open MaoLowDegree.Counterexample

lemma wise_of_nozero' {K n : ℕ} (v : Fin n → Vec K) (L : ℕ)
    (h : ∀ I : Finset (Fin n), I.Nonempty → I.card ≤ L → ∑ i ∈ I, v i ≠ 0) :
    WiseIndependent v L := by
  intro I hI
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  set S := (I.attach.filter (fun j => g j = 1)).map (Function.Embedding.subtype _)
  have hsum : ∑ j ∈ S, v j = 0 := by
    rw [← hg, Finset.sum_map, Finset.sum_filter, Finset.univ_eq_attach]
    apply Finset.sum_congr rfl; intro j _
    rcases h01 (g j) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  by_contra hne
  have hgi : g i = 1 := (h01 (g i)).resolve_left hne
  apply h S ⟨i.val, ?_⟩ ?_ hsum
  · simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨i, hgi, rfl⟩
  · calc S.card ≤ I.attach.card := by
          rw [Finset.card_map]; exact Finset.card_filter_le _ _
      _ = I.card := Finset.card_attach
      _ ≤ L := hI

lemma n_le_two_pow_ell (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ ell n := by
  have h1 : log₂ (n : ℝ) ≤ (ell n : ℝ) := Nat.le_ceil _
  unfold log₂ at h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hl2, ← Real.log_pow] at h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := (Real.log_le_log_iff hnpos (by positivity)).1 h1
  exact_mod_cast this

lemma ell_ge (n T : ℕ) (hn : 2 ^ T ≤ n) : T ≤ ell n := by
  unfold ell
  have hpos : (0 : ℝ) < 2 ^ T := by positivity
  have hn' : ((2 : ℝ) ^ T) ≤ n := by exact_mod_cast hn
  have : (T : ℝ) ≤ log₂ (n : ℝ) := by
    unfold log₂
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl2, ← Real.log_pow]
    exact Real.log_le_log hpos hn'
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))

lemma binomLE_ge (m r : ℕ) (hr : 1 ≤ r) : m ≤ binomLE m r := by
  unfold binomLE
  have : Nat.choose m 1 ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose m j :=
    Finset.single_le_sum (f := fun j => Nat.choose m j) (fun _ _ => Nat.zero_le _)
      (by simp; omega)
  simpa using this

end CONLib

open Classical Filter
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

namespace CONLib
open MaoLowDegree.Counterexample

lemma probE_eq_outer {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) :
    probE p E = p.toOuterMeasure {x | E x} := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  unfold probE
  apply Finset.sum_congr rfl; intro x _
  simp [Set.indicator_apply]

lemma prob_map_uniform {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (g : α → β)
    (E : β → Prop) :
    prob ((PMF.uniformOfFintype α).map g) E =
      ((Finset.univ.filter (fun a => E (g a))).card : ℝ) / Fintype.card α := by
  unfold prob
  rw [probE_eq_outer, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl

def evalLin (m d : ℕ) : (Monomials m d → F₂) →ₗ[F₂] (Vec m → F₂) where
  toFun c := evaluateCoefficients c
  map_add' c c' := by
    funext x; simp [evaluateCoefficients, add_mul, Finset.sum_add_distrib]
  map_smul' t c := by
    funext x; simp [evaluateCoefficients, Finset.mul_sum, mul_assoc]

lemma evalLin_mem_RM (m d : ℕ) (c : Monomials m d → F₂) : evalLin m d c ∈ RM m d := by
  have : evalLin m d c = ∑ S : Monomials m d, c S • monomial S.val := by
    funext x; simp [evalLin, evaluateCoefficients, Finset.sum_apply]
  rw [this]
  apply Submodule.sum_mem; intro S _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨S.val, S.prop, rfl⟩

lemma greedy {C : Type} [AddCommGroup C] [Module F₂ C] [Fintype C] (Bad : Finset C)
    (h0 : (0 : C) ∈ Bad) : ∀ j : ℕ, 2 ^ j * Bad.card < Fintype.card C →
    ∃ Y : Fin j → C, ∀ l : Fin j → F₂, l ≠ 0 → ∑ i, l i • Y i ∉ Bad := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun l hl => ?_⟩
    exact absurd (funext (fun i => i.elim0)) hl
  | succ j ih =>
    intro hj
    have hj' : 2 ^ j * Bad.card < Fintype.card C := by
      have : 2 ^ j * Bad.card ≤ 2 ^ (j + 1) * Bad.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    obtain ⟨Y, hY⟩ := ih hj'
    set combos := Finset.univ.image (fun l : Fin j → F₂ => ∑ i, l i • Y i)
    set A := (Bad ×ˢ combos).image (fun p : C × C => p.1 - p.2)
    have hA : A.card < Fintype.card C := by
      calc A.card ≤ (Bad ×ˢ combos).card := Finset.card_image_le
        _ = Bad.card * combos.card := Finset.card_product _ _
        _ ≤ Bad.card * 2 ^ j := by
            apply Nat.mul_le_mul_left
            calc combos.card ≤ (Finset.univ : Finset (Fin j → F₂)).card := Finset.card_image_le
              _ = 2 ^ j := by simp [Fintype.card_fun]
        _ < Fintype.card C := by
            have : Bad.card * 2 ^ j ≤ 2 ^ (j + 1) * Bad.card := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := A) (t := Finset.univ) (by simpa using hA)
    refine ⟨Fin.snoc (α := fun _ => C) Y g, fun l hl => ?_⟩
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set l' : Fin j → F₂ := fun i => l (Fin.castSucc i)
    rcases h01 (l (Fin.last j)) with hl0 | hl1
    · rw [hl0, zero_smul, add_zero]
      apply hY l'
      intro h; apply hl
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · exact hl0
      · exact congrFun h i'
    · rw [hl1, one_smul]
      intro hmem
      apply hg
      simp only [A, combos, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨(∑ i, l' i • Y i + g, ∑ i, l' i • Y i), ⟨hmem, l', rfl⟩, by
        show (∑ i, l' i • Y i + g) - ∑ i, l' i • Y i = g
        exact add_sub_cancel_left _ _⟩

lemma bias_zero (m : ℕ) : bias (0 : Vec m → F₂) = 1 := by
  unfold bias
  simp [Fintype.card_fun]

end CONLib

open MaoLowDegree.Counterexample CONLib

theorem solution (r : ℕ) (β₁ β₂ b κ : ℝ)
    (hparams : Admissible r β₁ β₂ b κ) (htail : BiasTail β₁ β₂) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Submodule F₂ (Vec (ambientDimension b n) → F₂),
      W ≤ RM (ambientDimension b n) r ∧
      Module.finrank F₂ W = codeDimension r b κ n ∧
      LowBias W (eta r β₁ b n) := by
  obtain ⟨hr, hβ₁, hβ₂, hb, hκ, hκ'⟩ := hparams
  obtain ⟨m₀, hm₀⟩ := htail
  have hb1 : 1 < b := (le_max_left _ _).trans_lt hb
  set T := m₀ + 2 * r + 1
  refine Filter.eventually_atTop.2 ⟨2 ^ T, fun n hn => ?_⟩
  set ℓ := ell n
  set m := ambientDimension b n
  set K := codeDimension r b κ n
  set η := eta r β₁ b n
  set R := binomLE m r
  have hℓT : T ≤ ℓ := ell_ge n T hn
  have hmT : T ≤ m := by
    have h1 : (T : ℝ) ≤ ℓ := by exact_mod_cast hℓT
    have h2 : b * ℓ ≤ m := Nat.le_ceil _
    have h3 : (ℓ : ℝ) ≤ b * ℓ := by
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h1.trans (h3.trans h2)
  have htail' := hm₀ m (by omega) r (by omega) (by omega)
  set C := Monomials m r → F₂
  set Bad : Finset C := Finset.univ.filter
    (fun c => |bias (evaluateCoefficients c)| > (2 : ℝ) ^ (-β₁ * m / r))
  have hηdef : η = (2 : ℝ) ^ (-β₁ * m / r) := rfl
  have hη1 : η < 1 := by
    rw [hηdef]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have : 0 < β₁ * m / r := by positivity
    linarith [show -β₁ * m / r = -(β₁ * m / r) by ring]
  have h0 : (0 : C) ∈ Bad := by
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    have : evaluateCoefficients (0 : C) = (0 : Vec m → F₂) := by
      funext x
      show ∑ S, (0 : Monomials m r → F₂) S * _ = 0
      simp
    rw [this, bias_zero, abs_one, ← hηdef]; exact hη1
  have hcardC : Fintype.card C = 2 ^ Fintype.card (Monomials m r) := by
    simp [C, Fintype.card_fun]
  have hBadle : (Bad.card : ℝ) ≤ (2 : ℝ) ^ (-β₂ * R) * 2 ^ Fintype.card (Monomials m r) := by
    have hp : prob (randomPolynomial m r) (fun f => |bias f| > (2 : ℝ) ^ (-β₁ * m / r)) =
        (Bad.card : ℝ) / Fintype.card C :=
      prob_map_uniform (α := C) evaluateCoefficients _
    rw [hp, hcardC] at htail'
    have hpos : (0 : ℝ) < 2 ^ Fintype.card (Monomials m r) := by positivity
    push_cast at htail'
    rw [div_le_iff₀ hpos] at htail'
    exact htail'
  have hR1 : (1 : ℝ) ≤ R := by
    have : 1 ≤ R := by
      unfold R binomLE
      have := Finset.single_le_sum (f := fun j => Nat.choose m j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega : 0 < r + 1))
      simpa using this
    exact_mod_cast this
  have hKR : (K : ℝ) ≤ κ * R := Nat.floor_le (by positivity)
  have hκβ : κ < β₂ := by
    have := lt_of_lt_of_le hκ' (min_le_left _ _); linarith
  have hgreedy : 2 ^ K * Bad.card < Fintype.card C := by
    have h1 : (2 : ℝ) ^ (K : ℝ) * 2 ^ (-β₂ * R) < 1 := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      nlinarith
    have h2 : ((2 ^ K * Bad.card : ℕ) : ℝ) < ((Fintype.card C : ℕ) : ℝ) := by
      rw [hcardC]; push_cast
      have hpos : (0 : ℝ) < 2 ^ Fintype.card (Monomials m r) := by positivity
      calc (2 : ℝ) ^ K * Bad.card ≤ 2 ^ K * ((2 : ℝ) ^ (-β₂ * R) * 2 ^ Fintype.card (Monomials m r)) :=
            mul_le_mul_of_nonneg_left hBadle (by positivity)
        _ = ((2 : ℝ) ^ (K : ℝ) * 2 ^ (-β₂ * R)) * 2 ^ Fintype.card (Monomials m r) := by
            rw [Real.rpow_natCast]; ring
        _ < 1 * 2 ^ Fintype.card (Monomials m r) := mul_lt_mul_of_pos_right h1 hpos
        _ = _ := one_mul _
    exact_mod_cast h2
  obtain ⟨Y, hY⟩ := greedy Bad h0 K hgreedy
  set v : Fin K → (Vec m → F₂) := fun i => evalLin m r (Y i)
  have hv : ∀ l : Fin K → F₂, ∑ i, l i • v i = evalLin m r (∑ i, l i • Y i) := by
    intro l; simp [v, map_sum, map_smul]
  have hli : LinearIndependent F₂ v := by
    rw [Fintype.linearIndependent_iff]
    intro l hl
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hl0 : l ≠ 0 := fun h => hi (by rw [h]; rfl)
    apply hY l hl0
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    have : evaluateCoefficients (∑ i, l i • Y i) = (0 : Vec m → F₂) := by
      have := (hv l).symm.trans hl
      exact this
    rw [this, bias_zero, abs_one, ← hηdef]; exact hη1
  refine ⟨Submodule.span F₂ (Set.range v), ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact evalLin_mem_RM m r (Y i)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro g hg hg0
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).1 hg
    have hl0 : l ≠ 0 := by
      intro h; apply hg0; rw [← hl, h]; simp
    have hnot := hY l hl0
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    rw [← hl, hv]
    exact hnot
