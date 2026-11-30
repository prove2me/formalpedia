-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.homotopy
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:07:29.299165+00:00
-- url     : https://prove2.me/submissions/deccb596-e1e9-47d8-8978-7c414d53c6aa

import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section

namespace SC
open PositivityTheory.KB.SimplicialChains
lemma chchg {X Y Z : Type} (f : X → Y) (g : Y → Z) (n : ℕ) (c : HC X n) : chMap g n (chMap f n c) = chMap (g ∘ f) n c := by
  unfold chMap
  simp only [Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  rfl
variable {G : Type} [Group G]
lemma chs {X Y : Type} (f : X → Y) (n : ℕ) (t : Fin n → X) (r : ℝ) : chMap f n (Finsupp.single t r) = Finsupp.single (f ∘ t) r := by
  simp [chMap, Finsupp.mapDomain_single]
lemma cones {X : Type} (a : X) (n : ℕ) (t : Fin n → X) (r : ℝ) : cone a n (Finsupp.single t r) = Finsupp.single (Fin.cons a t : Fin (n+1) → X) r := by
  simp [cone, Finsupp.mapDomain_single]
lemma hbds {X : Type} (n : ℕ) (t : Fin (n+1) → X) : hbd X n (Finsupp.single t 1) = ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (t ∘ j.succAbove) (1 : ℝ) := by
  simp [hbd, Finsupp.linearCombination_single]
lemma ext1 {X : Type} {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] (f g : HC X n →ₗ[ℝ] M) (h : ∀ t, f (Finsupp.single t 1) = g (Finsupp.single t 1)) : f = g := by
  refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
  exact h t
lemma rr (a : G) (n : ℕ) (g : G) (c : HC G n) : chMap (g * ·) n (rho a n c) = rho a n (chMap (g * ·) n c) := by
  unfold rho
  rw [chchg, chchg]
  congr 2
  funext x
  simp [mul_assoc]
lemma ch_cone {X Y : Type} (f : X → Y) (a : X) (n : ℕ) (c : HC X n) : chMap f (n+1) (cone a n c) = cone (f a) n (chMap f n c) := by
  have : (chMap f (n+1)) ∘ₗ (cone a n) = (cone (f a) n) ∘ₗ (chMap f n) := by
    refine ext1 _ _ fun t => ?_
    simp only [LinearMap.comp_apply, cones, chs]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  exact LinearMap.congr_fun this c
lemma ch_hbd {X Y : Type} (f : X → Y) (n : ℕ) (c : HC X (n+1)) : chMap f n (hbd X n c) = hbd Y n (chMap f (n+1) c) := by
  have : (chMap f n) ∘ₗ (hbd X n) = (hbd Y n) ∘ₗ (chMap f (n+1)) := by
    refine ext1 _ _ fun t => ?_
    simp only [LinearMap.comp_apply, chs, hbds, map_sum, map_smul]
    rfl
  exact LinearMap.congr_fun this c
lemma hDs (a : G) (n : ℕ) (t : Fin (n+1) → G) : hD a (n+1) (Finsupp.single t 1) = cone (t 0) (n + 1) (Finsupp.single t 1 - rho a (n + 1) (Finsupp.single t 1)
        - hD a n (hbd G n (Finsupp.single t 1))) := by
  conv_lhs => rw [hD]
  rw [Finsupp.linearCombination_single, one_smul]
lemma hDl (g a : G) : ∀ (n : ℕ) (c : HC G n), hD a n (chMap (g * ·) n c) = chMap (g * ·) (n + 1) (hD a n c) := by
  intro n
  induction n with
  | zero => intro c; simp [hD]
  | succ n ih =>
    intro c
    have : (hD a (n+1)) ∘ₗ (chMap (g * ·) (n+1)) = (chMap (g * ·) (n+2)) ∘ₗ (hD a (n+1)) := by
      refine ext1 _ _ fun t => ?_
      simp only [LinearMap.comp_apply]
      rw [chs, hDs, hDs, ← chs (g * ·) (n+1) t 1, ch_cone]
      simp only [map_sub]
      rw [rr, ← ch_hbd, ih]
      rfl
    exact LinearMap.congr_fun this c
lemma hbd_cone {X : Type} (a : X) (n : ℕ) (c : HC X (n+1)) : hbd X (n+1) (cone a (n+1) c) = c - cone a n (hbd X n c) := by
  have : (hbd X (n+1)) ∘ₗ (cone a (n+1)) = LinearMap.id - (cone a n) ∘ₗ (hbd X n) := by
    refine ext1 _ _ fun t => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cones, hbds, map_sum, map_smul]
    rw [Fin.sum_univ_succ]
    have h0 : (Fin.cons a t : Fin (n+2) → X) ∘ (0 : Fin (n+2)).succAbove = t := by
      funext i; simp
    have h1 : ∀ j : Fin (n+1), (Fin.cons a t : Fin (n+2) → X) ∘ j.succ.succAbove = Fin.cons a (t ∘ j.succAbove) := by
      intro j; funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp
    simp only [h0, h1, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
  exact LinearMap.congr_fun this c
lemma hbd_cone0 {X : Type} (a : X) (c : HC X 0) : hbd X 0 (cone a 0 c) = c := by
  have : (hbd X 0) ∘ₗ (cone a 0) = LinearMap.id := by
    refine ext1 _ _ fun t => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, cones, hbds]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    try exact Subsingleton.elim _ _
  exact LinearMap.congr_fun this c
lemma single_cone {X : Type} {n : ℕ} (t : Fin (n+1) → X) : Finsupp.single t (1:ℝ) = cone (t 0) n (Finsupp.single (Fin.tail t) 1) := by
  rw [cones, Fin.cons_self_tail]
lemma dd {X : Type} : ∀ (n : ℕ) (c : HC X (n+2)), hbd X n (hbd X (n+1) c) = 0 := by
  intro n
  induction n with
  | zero =>
    intro c
    have : (hbd X 0) ∘ₗ (hbd X 1) = 0 := by
      refine ext1 _ _ fun t => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, single_cone t, hbd_cone, map_sub, hbd_cone0, sub_self]
    exact LinearMap.congr_fun this c
  | succ n ih =>
    intro c
    have : (hbd X (n+1)) ∘ₗ (hbd X (n+2)) = 0 := by
      refine ext1 _ _ fun t => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, single_cone t, hbd_cone, map_sub, hbd_cone, ih, map_zero, sub_zero, sub_self]
    exact LinearMap.congr_fun this c
lemma rho0 (a : G) (c : HC G 0) : rho a 0 c = c := by
  have : rho a 0 = LinearMap.id := by
    refine ext1 _ _ fun t => ?_
    rw [rho, chs, LinearMap.id_apply]
    congr 1
    exact Subsingleton.elim _ _
  rw [this]; rfl
lemma rho_hbd (a : G) (n : ℕ) (c : HC G (n+1)) : rho a n (hbd G n c) = hbd G n (rho a (n+1) c) := ch_hbd _ _ _
lemma main (a : G) : ∀ (n : ℕ) (c : HC G (n+1)), hbd G (n+1) (hD a (n+1) c) = c - rho a (n+1) c - hD a n (hbd G n c) := by
  intro n
  induction n with
  | zero =>
    intro c
    have : (hbd G 1) ∘ₗ (hD a 1) = LinearMap.id - rho a 1 - (hD a 0) ∘ₗ (hbd G 0) := by
      refine ext1 _ _ fun t => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [hDs, hbd_cone]
      have : hbd G 0 (Finsupp.single t 1 - rho a (0+1) (Finsupp.single t 1) - hD a 0 (hbd G 0 (Finsupp.single t 1))) = 0 := by
        have z : hD a 0 = 0 := by simp [hD]
        rw [z, LinearMap.zero_apply, sub_zero, map_sub, ← rho_hbd, rho0, sub_self]
      rw [this, map_zero, sub_zero]
    exact LinearMap.congr_fun this c
  | succ n ih =>
    intro c
    have : (hbd G (n+2)) ∘ₗ (hD a (n+2)) = LinearMap.id - rho a (n+2) - (hD a (n+1)) ∘ₗ (hbd G (n+1)) := by
      refine ext1 _ _ fun t => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [hDs, hbd_cone]
      have : hbd G (n+1) (Finsupp.single t 1 - rho a (n+1+1) (Finsupp.single t 1) - hD a (n+1) (hbd G (n+1) (Finsupp.single t 1))) = 0 := by
        rw [map_sub, map_sub, ← rho_hbd, ih, dd, map_zero, sub_zero, sub_self]
      rw [this, map_zero, sub_zero]
    exact LinearMap.congr_fun this c
lemma phs (n : ℕ) (t : Fin (n+1) → G) (r : ℝ) : ph n (Finsupp.single t r) = Finsupp.single (rat t) r := by
  simp [ph, Finsupp.mapDomain_single]
lemma pss (n : ℕ) (t : Fin n → G) (r : ℝ) : ps n (Finsupp.single t r) = Finsupp.single (Fin.partialProd t) r := by
  simp [ps, Finsupp.mapDomain_single]
lemma icms {H : Type} [Group H] (f : G →* H) (n : ℕ) (t : Fin n → G) (r : ℝ) : icmap f n (Finsupp.single t r) = Finsupp.single (fun i => f (t i)) r := by
  simp [icmap, Finsupp.mapDomain_single]
lemma ratps {n : ℕ} (g : Fin n → G) : rat (Fin.partialProd g) = g := by
  funext i
  exact Fin.partialProd_right_inv g i
lemma phps (n : ℕ) (z : HC G n) : ph n (ps n z) = z := by
  have : (ph n) ∘ₗ (ps n) = (LinearMap.id : HC G n →ₗ[ℝ] HC G n) := by
    refine ext1 _ _ fun t => ?_
    rw [LinearMap.comp_apply, pss, phs, ratps, LinearMap.id_apply]
  exact LinearMap.congr_fun this z
lemma phch (g : G) (n : ℕ) (c : HC G (n+1)) : ph n (chMap (g * ·) (n+1) c) = ph n c := by
  have : (ph n) ∘ₗ (chMap (g * ·) (n+1)) = ph n := by
    refine ext1 _ _ fun t => ?_
    rw [LinearMap.comp_apply, chs, phs, phs]
    congr 1
    funext i
    simp [rat, mul_assoc]
  exact LinearMap.congr_fun this c
lemma pp {n : ℕ} (x : Fin (n+1) → G) : Fin.partialProd (rat x) = (fun y => (x 0)⁻¹ * y) ∘ x := by
  funext i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialProd_succ, ih]
    simp [rat, mul_assoc]
lemma phhD (a : G) (m : ℕ) (c : HC G (m + 1)) : ph (m + 1) (hD a (m + 1) c) = hI a m (ph m c) := by
  have : (ph (m+1)) ∘ₗ (hD a (m+1)) = (hI a m) ∘ₗ (ph m) := by
    refine ext1 _ _ fun t => ?_
    unfold hI
    simp only [LinearMap.comp_apply]
    rw [phs, pss, pp, ← chs ((t 0)⁻¹ * ·), hDl, phch]
  exact LinearMap.congr_fun this c
lemma face {n : ℕ} (t : Fin (n+2) → G) (j : Fin (n+1)) : rat (t ∘ j.succ.succAbove) = Fin.contractNth j (· * ·) (rat t) := by
  funext i
  have lo : ∀ k : Fin (n+1), (k:ℕ) < (j:ℕ)+1 → j.succ.succAbove k = k.castSucc := fun k hk =>
    Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using hk)
  have hi : ∀ k : Fin (n+1), (j:ℕ)+1 ≤ (k:ℕ) → j.succ.succAbove k = k.succ := fun k hk =>
    Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using hk)
  rcases lt_trichotomy (i:ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [rat, Function.comp]
    rw [lo i.castSucc (by simp; omega), lo i.succ (by simp; omega)]
    rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [rat, Function.comp]
    rw [lo i.castSucc (by simp; omega), hi i.succ (by simp; omega)]
    rw [show i.castSucc.succ = i.succ.castSucc from rfl]
    group
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [rat, Function.comp]
    rw [hi i.castSucc (by simp; omega), hi i.succ (by simp; omega)]
    rfl
lemma phhbd (n : ℕ) (c : HC G (n+2)) : ph n (hbd G (n+1) c) = ibd G n (ph (n+1) c) := by
  have : (ph n) ∘ₗ (hbd G (n+1)) = (ibd G n) ∘ₗ (ph (n+1)) := by
    refine ext1 _ _ fun t => ?_
    simp only [LinearMap.comp_apply]
    rw [hbds, phs, ibd, Finsupp.linearCombination_single, one_smul, map_sum]
    simp only [map_smul, phs]
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_smul]
      congr 1
      try (funext i; simp [rat, Fin.succ_castSucc])
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [face, Fin.val_succ]
  exact LinearMap.congr_fun this c
lemma hom (a : G) (m : ℕ) (z : HC G (m + 1)) : ibd G (m + 1) (hI a (m + 1) z) + hI a m (ibd G m z) = z - icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) z := by
  have e1 : ibd G (m+1) (hI a (m+1) z) = ph (m+1) (hbd G (m+2) (hD a (m+2) (ps (m+1) z))) := by
    rw [phhbd]; rfl
  have e2 : hI a m (ibd G m z) = ph (m+1) (hD a (m+1) (hbd G (m+1) (ps (m+1) z))) := by
    have : ibd G m z = ph m (hbd G (m+1) (ps (m+1) z)) := by rw [phhbd, phps]
    rw [this, ← phhD]
  have e3 : ph (m+1) (rho a (m+2) (ps (m+1) z)) = icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) z := by
    have : (ph (m+1)) ∘ₗ (rho a (m+2)) ∘ₗ (ps (m+1)) = icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) := by
      refine ext1 _ _ fun t => ?_
      simp only [LinearMap.comp_apply]
      rw [pss, rho, chs, phs, icms]
      congr 1
      funext i
      have := congrFun (ratps t) i
      simp only [rat, Function.comp, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv, mul_inv_rev] at this ⊢
      conv_rhs => rw [← this]
      group
    exact LinearMap.congr_fun this z
  rw [e1, e2, main, map_sub, map_sub, phps, e3]
  abel
lemma conjbd (g : G) (m : ℕ) (z : HC G (m + 1)) (hz : ibd G m z = 0) : icmap (MulAut.conj g).toMonoidHom (m + 1) z - z ∈ LinearMap.range (ibd G (m + 1)) := by
  have h := hom g⁻¹ m z
  rw [hz, map_zero, add_zero, inv_inv] at h
  refine ⟨-(hI g⁻¹ (m+1) z), ?_⟩
  rw [map_neg, h, neg_sub]
end SC
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
theorem _root_.solution (a : G) (m : ℕ) (z : HC G (m + 1)) :
    ibd G (m + 1) (hI a (m + 1) z) + hI a m (ibd G m z) =
      z - icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) z  := by
  exact SC.hom a m z
