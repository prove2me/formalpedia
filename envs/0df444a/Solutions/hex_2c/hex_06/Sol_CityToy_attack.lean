-- Prove2me | solution 1 for CityToy.attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:04:17.27145+00:00
-- url     : https://prove2.me/submissions/9d5e5bca-cad3-476e-b38a-eb4f5c5c2adb

import Mathlib
import Definitions.hex_d5.hex_ca.Def_CityToy


namespace CityToy

open Module

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Unpermuted graph incidence matrix. -/
def graphMat {m : ℕ} (f : Fin m → F → F) : Matrix (Fin m) (F × F) F :=
  fun i c => if f i c.1 = c.2 then 1 else 0

lemma mem_permGraph (π : Equiv.Perm (F × F)) (g : F → F) (c : F × F) :
    c ∈ permGraph F π g ↔ g (π.symm c).1 = (π.symm c).2 := by
  simp only [permGraph, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; simp
  · intro h
    refine ⟨(π.symm c).1, ?_⟩
    have : ((π.symm c).1, g (π.symm c).1) = π.symm c := Prod.ext rfl h
    rw [this]; simp

lemma incidence_perm {m : ℕ} (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    incidence F (fun i => permGraph F π (f i)) = (graphMat f).submatrix id π.symm := by
  ext i c
  simp [incidence, graphMat, mem_permGraph]

lemma rank_incidence_perm {m : ℕ} (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    (incidence F (fun i => permGraph F π (f i))).rank = (graphMat f).rank := by
  rw [incidence_perm]
  exact Matrix.rank_submatrix (graphMat f) (Equiv.refl _) π.symm

lemma graphMat_mulVec {m : ℕ} (f : Fin m → F → F) (v : F × F → F) (i : Fin m) :
    (graphMat f).mulVec v i = ∑ a : F, v (a, f i a) := by
  simp only [Matrix.mulVec, dotProduct, graphMat, Fintype.sum_prod_type, ite_mul, one_mul,
    zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]; simp

/-- Rank bound from an injective linear map whose composite has range of dimension `≤ 1`. -/
lemma rank_add_le {m : ℕ} {κ : Type} [Fintype κ] (A : Matrix (Fin m) κ F)
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : V →ₗ[F] (κ → F)) (hL : Function.Injective L)
    (hr : finrank F (LinearMap.range (A.mulVecLin ∘ₗ L)) ≤ 1) :
    A.rank + finrank F V ≤ Fintype.card κ + 1 := by
  set G := A.mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker G
  have h2 := LinearMap.finrank_range_add_finrank_ker (G ∘ₗ L)
  have hk : finrank F (LinearMap.ker (G ∘ₗ L)) ≤ finrank F (LinearMap.ker G) := by
    let R : LinearMap.ker (G ∘ₗ L) →ₗ[F] LinearMap.ker G :=
      L.restrict (p := LinearMap.ker (G ∘ₗ L)) (q := LinearMap.ker G) (fun x hx => by
        simpa using hx)
    apply LinearMap.finrank_le_finrank_of_injective (f := R)
    intro x y hxy
    apply Subtype.ext
    apply hL
    have := congrArg Subtype.val hxy
    simpa [R] using this
  have hrank : A.rank = finrank F (LinearMap.range G) := rfl
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- The map `w ↦ ((α, β) ↦ w α)`. -/
def liftL : (F → F) →ₗ[F] (F × F → F) where
  toFun w c := w c.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The summation functional. -/
def sumL : (F → F) →ₗ[F] F where
  toFun w := ∑ a, w a
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma sumL_surj : Function.Surjective (sumL (F := F)) := by
  intro t
  refine ⟨fun a => if a = 0 then t else 0, ?_⟩
  simp [sumL]

lemma finrank_ker_sumL : finrank F (LinearMap.ker (sumL (F := F))) + 1 = Fintype.card F := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumL (F := F))
  rw [LinearMap.range_eq_top.mpr sumL_surj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

lemma liftL_inj : Function.Injective (liftL (F := F)) := by
  intro w w' h
  funext a
  have := congrFun h (a, 0)
  simpa [liftL] using this

/-- The subspace `K` of kernel vectors common to all graph incidence matrices. -/
def Kspace : Submodule F (F × F → F) := (LinearMap.ker (sumL (F := F))).map liftL

lemma finrank_Kspace : finrank F (Kspace (F := F)) + 1 = Fintype.card F := by
  rw [Kspace, ← (Submodule.equivMapOfInjective _ liftL_inj _).finrank_eq]
  exact finrank_ker_sumL

end CityToy

namespace CityToy

open Module

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma sum_evalCoeffs {d : ℕ} (hd : d + 2 ≤ Fintype.card F) (c : Fin (d + 1) → F) :
    ∑ x : F, evalCoeffs F c x = 0 := by
  simp only [evalCoeffs]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F _ (by omega), mul_zero]

/-- The map `(w, t) ↦ ((α, β) ↦ w α + t β)`. -/
def polyL : ((F → F) × F) →ₗ[F] (F × F → F) where
  toFun p c := p.1 c.1 + p.2 * c.2
  map_add' p q := by funext c; simp; ring
  map_smul' a p := by funext c; simp; ring

lemma polyL_inj : Function.Injective (polyL (F := F)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨w, t⟩ h
  have h0 : ∀ a, w a = 0 := fun a => by simpa [polyL] using congrFun h (a, 0)
  have h1 : t = 0 := by
    have := congrFun h (0, 1)
    simpa [polyL, h0] using this
  ext a <;> simp [h0, h1]

lemma graphMat_rank_poly {m : ℕ} (f : Fin m → F → F) (hf : ∀ i, ∑ x, f i x = 0) :
    (graphMat f).rank + (Fintype.card F + 1) ≤ Fintype.card F * Fintype.card F + 1 := by
  have hV : finrank F ((F → F) × F) = Fintype.card F + 1 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have h := rank_add_le (graphMat f) polyL polyL_inj ?_
  · rw [hV, Fintype.card_prod] at h; exact h
  · have hsub : LinearMap.range ((graphMat f).mulVecLin ∘ₗ polyL) ≤
        Submodule.span F ({fun _ => (1 : F)} : Set (Fin m → F)) := by
      rintro _ ⟨⟨w, t⟩, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ a, w a, ?_⟩
      funext i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, graphMat_mulVec]
      simp [polyL, Finset.sum_add_distrib, ← Finset.mul_sum, hf i]
    calc finrank F (LinearMap.range ((graphMat f).mulVecLin ∘ₗ polyL))
        ≤ finrank F (Submodule.span F ({fun _ => (1 : F)} : Set (Fin m → F))) :=
          Submodule.finrank_mono hsub
      _ ≤ ({fun _ => (1 : F)} : Set (Fin m → F)).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp

theorem poly_rank' {d m : ℕ}
    (hd : d + 2 ≤ Fintype.card F) (w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) :
    (incidence F (polySamples F d m w)).rank < Fintype.card F ^ 2 - Fintype.card F + 1 := by
  have e : polySamples F d m w = fun i => permGraph F w.1 (evalCoeffs F (w.2 i)) := rfl
  rw [e, rank_incidence_perm]
  have h := graphMat_rank_poly (fun i => evalCoeffs F (w.2 i)) (fun i => sum_evalCoeffs hd _)
  have hq : Fintype.card F ^ 2 = Fintype.card F * Fintype.card F := sq _
  rw [hq]
  have : Fintype.card F ≤ Fintype.card F * Fintype.card F := Nat.le_mul_self _
  omega

end CityToy

namespace CityToy

open Module

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma liftL_mem_K_iff (w : F → F) : liftL w ∈ Kspace (F := F) ↔ ∑ a, w a = 0 := by
  constructor
  · rintro ⟨w', hw', he⟩
    have : w' = w := liftL_inj he
    subst this
    simpa [sumL] using hw'
  · intro h
    exact ⟨w, by simpa [sumL] using h, rfl⟩

lemma K_le_ker {m : ℕ} (f : Fin m → F → F) :
    Kspace (F := F) ≤ LinearMap.ker (graphMat f).mulVecLin := by
  rintro _ ⟨w, hw, rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  simp only [Matrix.mulVecLin_apply, graphMat_mulVec]
  simpa [liftL, sumL] using hw

/-- If the rank is below `q² - q + 1`, some kernel vector lies outside `K`. -/
lemma exists_bad {m : ℕ} (f : Fin m → F → F)
    (h : (graphMat f).rank < Fintype.card F ^ 2 - Fintype.card F + 1) :
    ∃ v : F × F → F, v ∉ Kspace (F := F) ∧ ∀ i, ∑ a, v (a, f i a) = 0 := by
  by_contra hc
  push_neg at hc
  have hle : LinearMap.ker (graphMat f).mulVecLin ≤ Kspace (F := F) := by
    intro v hv
    by_contra hvK
    obtain ⟨i, hi⟩ := hc v hvK
    apply hi
    have := congrFun (LinearMap.mem_ker.mp hv) i
    simpa [Matrix.mulVecLin_apply, graphMat_mulVec] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker (graphMat f).mulVecLin
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_Kspace (F := F)
  have hrank : (graphMat f).rank = finrank F (LinearMap.range (graphMat f).mulVecLin) := rfl
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h1
  rw [sq] at h
  have := Nat.le_mul_self (Fintype.card F)
  omega

/-- Splitting a function at `a`. -/
abbrev splitE (a : F) : (F → F) ≃ F × ({j // j ≠ a} → F) := Equiv.piSplitAt a (fun _ : F => F)

lemma splitE_symm_self (a y : F) (h : {j // j ≠ a} → F) : (splitE a).symm (y, h) a = y := by
  simp [splitE]

lemma splitE_symm_ne (a x : F) (hx : x ≠ a) (y y' : F) (h : {j // j ≠ a} → F) :
    (splitE a).symm (y, h) x = (splitE a).symm (y', h) x := by
  simp [splitE, Equiv.piSplitAt_symm_apply, hx]

/-- Per-row bound: `q · #{g | ∑ₐ v(a, g a) = 0} ≤ (q - 1) · q^q` for `v ∉ K`. -/
lemma row_count (v : F × F → F) (hv : v ∉ Kspace (F := F)) :
    Fintype.card F * (Finset.univ.filter fun g : F → F => ∑ a, v (a, g a) = 0).card ≤
      (Fintype.card F - 1) * Fintype.card F ^ Fintype.card F := by
  by_cases hc : ∃ a b b', v (a, b) ≠ v (a, b')
  · obtain ⟨a, b, b', hbb⟩ := hc
    -- rest sum
    let T : ({j // j ≠ a} → F) → F := fun h => ∑ x ∈ Finset.univ.erase a, v (x, (splitE a).symm (b, h) x)
    have hsplit : ∀ y h, ∑ x, v (x, (splitE a).symm (y, h) x) = v (a, y) + T h := by
      intro y h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · rw [splitE_symm_self]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : x ≠ a := Finset.ne_of_mem_erase hx
        rw [splitE_symm_ne a x hxa y b h]
    have hcard : (Finset.univ.filter fun g : F → F => ∑ a, v (a, g a) = 0).card =
        (Finset.univ.filter fun p : F × ({j // j ≠ a} → F) => v (a, p.1) + T p.2 = 0).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr ((splitE a).subtypeEquiv fun g => ?_)
      have := hsplit (splitE a g).1 (splitE a g).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
      rw [this]
    have hfib : ∀ h : ({j // j ≠ a} → F), (Finset.univ.filter fun y : F => v (a, y) + T h = 0).card ≤
        Fintype.card F - 1 := by
      intro h
      have hlt : (Finset.univ.filter fun y : F => v (a, y) + T h = 0).card <
          Fintype.card F := by
        rw [← Finset.card_univ]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => hbb ?_⟩
        have hb : b ∈ Finset.univ.filter fun y : F => v (a, y) + T h = 0 := by
          rw [heq]; exact Finset.mem_univ b
        have hb' : b' ∈ Finset.univ.filter fun y : F => v (a, y) + T h = 0 := by
          rw [heq]; exact Finset.mem_univ b'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
        exact add_right_cancel (hb.trans hb'.symm)
      omega
    have hprod : (Finset.univ.filter fun p : F × ({j // j ≠ a} → F) => v (a, p.1) + T p.2 = 0).card ≤
        Fintype.card ({j // j ≠ a} → F) * (Fintype.card F - 1) := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ h : ({j // j ≠ a} → F), ∑ y : F, (if v (a, y) + T h = 0 then 1 else 0)
          = ∑ h : ({j // j ≠ a} → F), (Finset.univ.filter fun y : F => v (a, y) + T h = 0).card := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.card_filter]
        _ ≤ ∑ _h : ({j // j ≠ a} → F), (Fintype.card F - 1) := Finset.sum_le_sum fun h _ => hfib h
        _ = Fintype.card ({j // j ≠ a} → F) * (Fintype.card F - 1) := by simp
    have hH : Fintype.card F * Fintype.card ({j // j ≠ a} → F) = Fintype.card F ^ Fintype.card F := by
      rw [← Fintype.card_prod, ← Fintype.card_congr (splitE a), Fintype.card_fun]
    rw [hcard]
    calc Fintype.card F * (Finset.univ.filter fun p : F × ({j // j ≠ a} → F) => v (a, p.1) + T p.2 = 0).card
        ≤ Fintype.card F * (Fintype.card ({j // j ≠ a} → F) * (Fintype.card F - 1)) :=
          Nat.mul_le_mul_left _ hprod
      _ = (Fintype.card F - 1) * (Fintype.card F * Fintype.card ({j // j ≠ a} → F)) := by ring
      _ = _ := by rw [hH]
  · push_neg at hc
    have hv' : v = liftL (fun a => v (a, 0)) := by
      funext c; simp [liftL, hc c.1 c.2 0]
    have hs : ∑ a, v (a, 0) ≠ 0 := by
      intro hs; apply hv; rw [hv']; exact (liftL_mem_K_iff _).mpr hs
    have : (Finset.univ.filter fun g : F → F => ∑ a, v (a, g a) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hg
      apply hs
      calc ∑ a, v (a, 0) = ∑ a, v (a, g a) := Finset.sum_congr rfl fun a _ => hc a 0 (g a)
        _ = 0 := hg
    rw [this]; simp

theorem random_rank' (m : ℕ) (π : Equiv.Perm (F × F)) :
    prob (fun f : Fin m → F → F =>
        (incidence F (fun i => permGraph F π (f i))).rank <
          Fintype.card F ^ 2 - Fintype.card F + 1) ≤
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ 2) * (1 - 1 / (Fintype.card F : ℝ)) ^ m := by
  classical
  set q := Fintype.card F with hqdef
  have hq0 : 0 < q := Fintype.card_pos
  set S : (F × F → F) → Finset (Fin m → F → F) := fun v =>
    Finset.univ.filter fun f => ∀ i, ∑ a, v (a, f i a) = 0
  set E := Finset.univ.filter fun f : Fin m → F → F =>
    (incidence F (fun i => permGraph F π (f i))).rank < q ^ 2 - q + 1
  have hsub : E ⊆ (Finset.univ.filter fun v : F × F → F => v ∉ Kspace (F := F)).biUnion S := by
    intro f hf
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, rank_incidence_perm] at hf
    obtain ⟨v, hvK, hv⟩ := exists_bad f hf
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨v, hvK, hv⟩
  have hS : ∀ v, v ∉ Kspace (F := F) →
      q ^ m * (S v).card ≤ (q - 1) ^ m * (q ^ q) ^ m := by
    intro v hv
    have hc : (S v).card =
        (Finset.univ.filter fun g : F → F => ∑ a, v (a, g a) = 0).card ^ m := by
      simp only [S]
      rw [← Fintype.card_subtype, ← Fintype.card_subtype,
        Fintype.card_congr (Equiv.subtypePiEquivPi (α := Fin m) (β := fun _ => F → F)
          (p := fun _ g => ∑ a, v (a, g a) = 0)), Fintype.card_pi]
      simp
    rw [hc, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (row_count v hv) m
  have hE : q ^ m * E.card ≤ q ^ (q ^ 2) * ((q - 1) ^ m * (q ^ q) ^ m) := by
    calc q ^ m * E.card
        ≤ q ^ m * ∑ v ∈ Finset.univ.filter (fun v : F × F → F => v ∉ Kspace (F := F)),
            (S v).card := Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans
              Finset.card_biUnion_le)
      _ = ∑ v ∈ Finset.univ.filter (fun v : F × F → F => v ∉ Kspace (F := F)),
            q ^ m * (S v).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : F × F → F => v ∉ Kspace (F := F)),
            (q - 1) ^ m * (q ^ q) ^ m := Finset.sum_le_sum fun v hv => hS v
              (Finset.mem_filter.mp hv).2
      _ ≤ ∑ _v : F × F → F, (q - 1) ^ m * (q ^ q) ^ m :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = q ^ (q ^ 2) * ((q - 1) ^ m * (q ^ q) ^ m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, sq,
              smul_eq_mul]
  -- convert to reals
  have hΩ : (Fintype.card (Fin m → F → F) : ℝ) = ((q : ℝ) ^ q) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  unfold prob
  rw [hΩ]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hE' : ((q : ℝ) ^ m) * (E.card : ℝ) ≤
      (q : ℝ) ^ (q ^ 2) * (((q : ℝ) - 1) ^ m * ((q : ℝ) ^ q) ^ m) := by
    have := (Nat.cast_le (α := ℝ)).mpr hE
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq0.ne')] at this
    exact this
  have hpos : (0 : ℝ) < ((q : ℝ) ^ q) ^ m := by positivity
  rw [div_le_iff₀ hpos]
  have h1 : (1 - 1 / (q : ℝ)) = ((q : ℝ) - 1) / q := by field_simp
  rw [h1, div_pow]
  have hqm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  rw [show (q : ℝ) ^ (q ^ 2) * (((q : ℝ) - 1) ^ m / (q : ℝ) ^ m) * ((q : ℝ) ^ q) ^ m =
      ((q : ℝ) ^ (q ^ 2) * (((q : ℝ) - 1) ^ m * ((q : ℝ) ^ q) ^ m)) / (q : ℝ) ^ m by
    field_simp]
  rw [le_div_iff₀ hqm]
  have key : (E.card : ℝ) * (q : ℝ) ^ m ≤
      (q : ℝ) ^ (q ^ 2) * (((q : ℝ) - 1) ^ m * ((q : ℝ) ^ q) ^ m) := by
    rw [mul_comm]; exact hE'
  refine le_trans (le_of_eq ?_) key
  congr 2
  simp only [E]
  congr 1; ext f; simp

end CityToy

namespace CityToy

set_option linter.unusedSectionVars false

lemma prob_prod_le {A B : Type} [Fintype A] [Fintype B] [Nonempty A] (E : A × B → Prop) (b : ℝ)
    (h : ∀ a, prob (fun y : B => E (a, y)) ≤ b) : prob E ≤ b := by
  classical
  have hb : 0 ≤ b := by
    have := h (Classical.arbitrary A)
    refine le_trans ?_ this
    unfold prob; positivity
  unfold prob at h ⊢
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hB | hB
  · rw [Fintype.card_prod, hB]; simp [hb]
  have hBR : (0 : ℝ) < Fintype.card B := by exact_mod_cast hB
  have hc : ((Finset.univ.filter E).card : ℝ) =
      ∑ a : A, ((Finset.univ.filter fun y : B => E (a, y)).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  rw [hc, Fintype.card_prod]; push_cast
  rw [div_le_iff₀ (by positivity)]
  calc ∑ a : A, ((Finset.univ.filter fun y : B => E (a, y)).card : ℝ)
      ≤ ∑ _a : A, b * Fintype.card B := Finset.sum_le_sum fun a _ => by
        have := h a
        rwa [div_le_iff₀ hBR] at this
    _ = b * (Fintype.card A * Fintype.card B) := by simp; ring

theorem attack' {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (m : ℕ)
    (hd : d + 2 ≤ Fintype.card F) :
    prob (fun w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F) =>
        rankTest F (polySamples F d m w) = true) = 1 ∧
      prob (fun w : Equiv.Perm (F × F) × (Fin m → F → F) =>
          rankTest F (funSamples F m w) = true) ≤
        (Fintype.card F : ℝ) ^ (Fintype.card F ^ 2) * (1 - 1 / (Fintype.card F : ℝ)) ^ m := by
  constructor
  · have hall : ∀ w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F),
        rankTest F (polySamples F d m w) = true := by
      intro w
      simp only [rankTest, decide_eq_true_eq]
      exact poly_rank' hd w
    unfold prob
    simp only [hall, Finset.filter_true, Finset.card_univ]
    have : (0 : ℝ) < Fintype.card (Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) := by
      exact_mod_cast Fintype.card_pos
    field_simp
  · refine prob_prod_le _ _ fun π => ?_
    have := random_rank' (F := F) m π
    refine le_trans (le_of_eq ?_) this
    unfold prob
    congr 2
    congr 1; ext f
    simp only [rankTest, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

end CityToy

open CityToy in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (m : ℕ)
    (hd : d + 2 ≤ Fintype.card F) :
    prob (fun w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F) =>
        rankTest F (polySamples F d m w) = true) = 1 ∧
      prob (fun w : Equiv.Perm (F × F) × (Fin m → F → F) =>
          rankTest F (funSamples F m w) = true) ≤
        (Fintype.card F : ℝ) ^ (Fintype.card F ^ 2) * (1 - 1 / (Fintype.card F : ℝ)) ^ m :=
  attack' m hd
