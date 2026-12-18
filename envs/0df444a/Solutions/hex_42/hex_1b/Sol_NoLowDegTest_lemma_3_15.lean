-- Prove2me | solution 1 for NoLowDegTest.lemma_3_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:25:22.751389+00:00
-- url     : https://prove2.me/submissions/6990dbd7-28b4-4f90-90a9-9b94d10bc089
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_4d.hex_8c.Thm_NoLowDegTest_theorem_5_4
import Theorems.hex_e1.hex_b0.Thm_NoLowDegTest_lemma_5_12
import Theorems.hex_d0.hex_62.Thm_NoLowDegTest_theorem_3_5

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace T16

lemma errorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (y : ι → ZMod q) :
    0 ≤ errorProb q t y := by
  unfold errorProb; positivity

lemma map_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (t : ℕ)
    (V : Submodule (ZMod q) (ι → ZMod q)) (S : Finset (Fin t → ι))
    (huniq : ∀ a ∈ S, ∀ a' ∈ S, ((errVec a : ι → ZMod q) - errVec a') ∈ V →
      (errVec a : ι → ZMod q) = errVec a') :
    (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ pDecode t V := by
  classical
  set Y : Finset (ι → ZMod q) := S.image (fun a => (errVec a : ι → ZMod q)) with hY
  have hVpos : (0 : ℝ) < (Nat.card V : ℝ) := by
    have : 0 < Nat.card V := Nat.card_pos
    exact_mod_cast this
  have h1 : ∀ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y ≤
      ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := by
    intro x
    have hbdd : BddAbove (Set.range fun v : V => errorProb q t (x + (v : ι → ZMod q))) :=
      (Set.finite_range _).bddAbove
    have hcard : ∀ y1 ∈ Y.filter (fun y => y - x ∈ V), ∀ y2 ∈ Y.filter (fun y => y - x ∈ V),
        y1 = y2 := by
      intro y1 hy1 y2 hy2
      simp only [Finset.mem_filter, hY, Finset.mem_image] at hy1 hy2
      obtain ⟨⟨a1, ha1, rfl⟩, hv1⟩ := hy1
      obtain ⟨⟨a2, ha2, rfl⟩, hv2⟩ := hy2
      apply huniq a1 ha1 a2 ha2
      have := V.sub_mem hv1 hv2
      simpa using this
    by_cases hne : (Y.filter (fun y => y - x ∈ V)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hs : Y.filter (fun y => y - x ∈ V) = {y} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => hcard z hz y hy⟩
      rw [hs, Finset.sum_singleton]
      have hyx : y - x ∈ V := (Finset.mem_filter.1 hy).2
      calc errorProb q t y = errorProb q t (x + ((⟨y - x, hyx⟩ : V) : ι → ZMod q)) := by simp
        _ ≤ ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := le_ciSup hbdd ⟨y - x, hyx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact le_ciSup_of_le hbdd 0 (errorProb_nonneg q t _)
  have hfib : ∀ y : ι → ZMod q, (Finset.univ.filter fun x : ι → ZMod q => y - x ∈ V).card =
      Nat.card V := by
    intro y
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨y - x.1, x.2⟩
            invFun := fun v => ⟨y - v.1, by simp⟩
            left_inv := fun x => by ext; simp
            right_inv := fun v => by ext; simp }
  have h2 : ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y =
      (Nat.card V : ℝ) * ∑ y ∈ Y, errorProb q t y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib, mul_comm]
  have h3 : (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ ∑ y ∈ Y, errorProb q t y := by
    unfold errorProb
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hfw := Finset.card_eq_sum_card_fiberwise (f := fun a : Fin t → ι => (errVec a : ι → ZMod q))
      (s := Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y) (t := Y)
      (fun a ha => (Finset.mem_filter.1 ha).2)
    have hfw2 : ∀ y ∈ Y, ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).filter
        (fun a => (errVec a : ι → ZMod q) = y)).card =
        (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = y).card := by
      intro y hy
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hy, h⟩
    rw [Finset.sum_congr rfl hfw2] at hfw
    have hS : S.card ≤ (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    rw [hfw] at hS
    exact_mod_cast hS
  unfold pDecode
  rw [← Finset.sum_div]
  rw [le_div_iff₀ hVpos]
  calc (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t * (Nat.card V : ℝ)
      ≤ (∑ y ∈ Y, errorProb q t y) * (Nat.card V : ℝ) := by
        apply mul_le_mul_of_nonneg_right h3 hVpos.le
    _ = ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y := by
        rw [h2, mul_comm]
    _ ≤ ∑ x : ι → ZMod q, ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) :=
        Finset.sum_le_sum (fun x _ => h1 x)

/-- The coordinate map of a functional on `P_{m,d,q}` in the monomial spanning family. -/
noncomputable def coordMap (m q : ℕ) (d : ℤ) :
    Module.Dual (ZMod q) (polySpace m q d) →ₗ[ZMod q] (Monos m q d → ZMod q) where
  toFun φ := fun α => φ ⟨monomial α.1, Submodule.subset_span ⟨α, rfl⟩⟩
  map_add' φ ψ := by funext α; simp
  map_smul' c φ := by funext α; simp

lemma coordMap_evalE (m q : ℕ) (d : ℤ) (u : Fin m → ZMod q) :
    coordMap m q d (evalE m q d u) = column m q d u := by
  funext α; rfl

lemma coordMap_ker (m q : ℕ) (d : ℤ) : LinearMap.ker (coordMap m q d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  ext ⟨f, hf⟩
  simp only [LinearMap.zero_apply]
  have hspan : ∀ g (hg : g ∈ polySpace m q d), φ ⟨g, hg⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact congrFun hφ α
    | zero => exact (map_zero φ : φ 0 = 0) ▸ rfl
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : polySpace m q d) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : polySpace m q d) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, ih, smul_zero]
  exact hspan f hf


lemma errVec_apply {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) (x : Fin m → ZMod q) :
    (errVec a : (Fin m → ZMod q) → ZMod q) x = if x ∈ Finset.univ.image a then 1 else 0 := by
  unfold errVec
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  by_cases hx : x ∈ Finset.univ.image a
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [if_pos hx]
    have : ∀ i, (a j = a i) ↔ (j = i) := fun i => ⟨fun h => ha h, fun h => h ▸ rfl⟩
    simp only [this]
    rw [Finset.sum_ite_eq]; simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h; apply hx; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)

lemma wt_errVec {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) : wt (errVec a : (Fin m → ZMod q) → ZMod q) = t := by
  unfold wt
  have : (Finset.univ.filter fun x => (errVec a : (Fin m → ZMod q) → ZMod q) x ≠ 0) =
      Finset.univ.image a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, errVec_apply a ha]
    by_cases hx : x ∈ Finset.univ.image a
    · simp only [hx, if_true, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [hx, if_false, ne_eq, not_true_eq_false]
  rw [this, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]


lemma polySpace_mono (m q : ℕ) {d1 d2 : ℤ} (h : d1 ≤ d2) : polySpace m q d1 ≤ polySpace m q d2 := by
  apply Submodule.span_mono
  rintro f ⟨α, rfl⟩
  exact ⟨⟨α.1, le_trans α.2 h⟩, rfl⟩

lemma rmCount_sat {q : ℕ} [hq : Fact q.Prime] (r d : ℕ) (h : r * (q - 1) ≤ d) :
    TwoFoldOPI.Supplement.rmCount q r d = q ^ r := by
  unfold TwoFoldOPI.Supplement.rmCount
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  intro α _
  calc ∑ i, (α i : ℕ) ≤ ∑ _i : Fin r, (q - 1) := Finset.sum_le_sum (fun i _ => by
        have := (α i).2; omega)
    _ = r * (q - 1) := by simp
    _ ≤ d := h

lemma wt_errVec_le {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q)) :
    wt (errVec a : (Fin m → ZMod q) → ZMod q) ≤ t := by
  unfold wt
  calc _ ≤ (Finset.univ.image a).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_contra hn
        apply hx
        unfold errVec
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [Pi.single_apply, if_neg]
        intro h; apply hn; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

lemma uniqD {m q : ℕ} [hq : Fact q.Prime] (D d' t : ℕ) (hdd : 2 * d' + 1 ≤ D)
    (a a' : Fin t → (Fin m → ZMod q))
    (ha : LinearIndependent (ZMod q) (fun i => evalE m q d' (a i)))
    (hmem : (errVec a' : (Fin m → ZMod q) → ZMod q) - errVec a ∈ dualCode (RM q m (D : ℤ))) :
    (errVec a' : (Fin m → ZMod q) → ZMod q) = errVec a := by
  have hinj : Function.Injective a := fun i j hij => ha.injective (by simp only [hij])
  have h2 : LinearIndependent (ZMod q) (fun i => column m q d' (a i)) := by
    have := ha.map' (coordMap m q d') (coordMap_ker m q d')
    simpa [Function.comp_def, coordMap_evalE] using this
  have key := lemma_5_12 d' t ⟨a, hinj⟩ (fun _ => 1) h2 (errVec a') (wt_errVec_le a')
  have hE : (∑ i, Pi.single ((⟨a, hinj⟩ : Fin t ↪ (Fin m → ZMod q)) i)
      (((fun _ => (1 : (ZMod q)ˣ)) i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) =
      errVec a := by
    unfold errVec; simp
  rw [hE] at key
  apply key
  intro f hf
  have hf' : f ∈ RM q m (D : ℤ) := polySpace_mono m q (by push_cast; omega) hf
  have h0 := hmem f hf'
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
  rw [show (∑ x, errVec a' x * f x) = ∑ x, f x * errVec a' x from
    Finset.sum_congr rfl (fun x _ => mul_comm _ _), h0]
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

/-- Decoding bound for the dual of `RM_q[m, D]` whenever `2d' + 1 ≤ D`. -/
lemma decode_bound {m q : ℕ} [hq : Fact q.Prime] (hm : 1 ≤ m) (D d' r t : ℕ) (hD : 2 * d' + 1 ≤ D)
    (hd' : d' ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d') :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤ pDecode t (dualCode (RM q m (D : ℤ))) := by
  classical
  have h54 := theorem_5_4 hm d' r t hd' hr ht
  refine le_trans h54 ?_
  have hmap := map_bound (q := q) t (dualCode (RM q m (D : ℤ)))
    (Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
      LinearIndependent (ZMod q) (fun i => evalE m q d' (v i)))
    (fun a ha a' ha' hmem => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      have h1 : (errVec a' : (Fin m → ZMod q) → ZMod q) - errVec a ∈
          dualCode (RM q m (D : ℤ)) := by
        have := Submodule.neg_mem _ hmem
        simpa using this
      exact (uniqD D d' t hD a a' ha h1).symm)
  have hcard : (Fintype.card (Fin m → ZMod q) : ℝ) ^ t = (q : ℝ) ^ (m * t) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [hcard] at hmap
  exact hmap

lemma choose_le_rmCount {q : ℕ} [hq : Fact q.Prime] (r k : ℕ) :
    r.choose k ≤ TwoFoldOPI.Supplement.rmCount q r k := by
  classical
  have h1 : 1 < q := hq.out.one_lt
  have hc : r.choose k = ((Finset.univ : Finset (Fin r)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  unfold TwoFoldOPI.Supplement.rmCount
  let f : Finset (Fin r) → (Fin r → Fin q) := fun S i => if i ∈ S then ⟨1, h1⟩ else ⟨0, by omega⟩
  apply Finset.card_le_card_of_injOn f
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : ∑ i, ((f S i : Fin q) : ℕ) = S.card := by
      have e : ∀ i, ((f S i : Fin q) : ℕ) = if i ∈ S then 1 else 0 := by
        intro i; simp only [f]; split_ifs <;> rfl
      simp only [e]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    omega
  · intro S hS S' hS' hSS'
    ext i
    have := congrFun hSS' i
    simp only [f] at this
    by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp_all [Fin.ext_iff]

end T16

namespace L315

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

lemma card_eq (e : ι' ≃ ι) : Fintype.card ι' = Fintype.card ι := Fintype.card_congr e

lemma phase_comp {q : ℕ} (e : ι' ≃ ι) (c : ι → ZMod q) :
    phaseState (c ∘ e) = phaseState c ∘ e := by
  funext i; simp [phaseState, card_eq e]

lemma tensorPow_comp {k : ℕ} (e : ι' ≃ ι) (ψ : ι → ℂ) :
    tensorPow (ψ ∘ e) k = tensorPow ψ k ∘ (fun a => e ∘ a) := by
  funext a; rfl

lemma dot_reindex {k : ℕ} (e : ι' ≃ ι) (M : Matrix (Fin k → ι) (Fin k → ι) ℂ)
    (v w : (Fin k → ι) → ℂ) :
    star (v ∘ (fun a => e ∘ a)) ⬝ᵥ ((M.submatrix (fun a => e ∘ a) (fun a => e ∘ a)) *ᵥ
      (w ∘ (fun a => e ∘ a))) = star v ⬝ᵥ (M *ᵥ w) := by
  set E : (Fin k → ι') ≃ (Fin k → ι) := Equiv.arrowCongr (Equiv.refl (Fin k)) e with hE
  have hEf : (fun a : Fin k → ι' => e ∘ a) = E := by funext a; rfl
  rw [hEf]
  rw [Matrix.submatrix_mulVec_equiv]
  have hw : (w ∘ E) ∘ E.symm = w := by funext a; simp
  rw [hw]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Fintype.sum_equiv E _ _ (fun a => rfl)

lemma braket_comp (e : ι' ≃ ι) (φ ψ : ι → ℂ) : braket (φ ∘ e) (ψ ∘ e) = braket φ ψ := by
  simp only [braket, dotProduct, Pi.star_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun a => rfl)

lemma unit_comp (e : ι' ≃ ι) (ψ : ι → ℂ) : IsUnitVec (ψ ∘ e) ↔ IsUnitVec ψ := by
  simp only [IsUnitVec, Function.comp_apply]
  rw [Fintype.sum_equiv e (fun i => ‖ψ (e i)‖ ^ 2) (fun i => ‖ψ i‖ ^ 2) (fun a => rfl)]

lemma tester_transport {q : ℕ} (e : ι' ≃ ι) (C : Submodule (ZMod q) (ι → ZMod q)) (ε : ℝ) (k : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hM : IsTester (PC C) ε k M) :
    IsTester (PC (C.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm))) ε k
      (M.submatrix (fun a => e ∘ a) (fun a => e ∘ a)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  refine ⟨h1.submatrix _, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun a : Fin k → ι' => e ∘ a) :=
      fun a b h => funext fun j => e.injective (congrFun h j)
    have : (1 - M.submatrix (fun a => e ∘ a) (fun a => e ∘ a)) =
        (1 - M).submatrix (fun a => e ∘ a) (fun a => e ∘ a) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
    rw [this]; exact h2.submatrix _
  · rintro φ' ⟨c', hc', rfl⟩
    have hc : c' ∘ e.symm ∈ C := hc'
    have hφ : phaseState c' = phaseState (c' ∘ e.symm) ∘ e := by
      rw [← phase_comp]; congr 1; funext i; simp
    rw [hφ, tensorPow_comp, dot_reindex]
    exact h3 _ ⟨_, hc, rfl⟩
  · intro ψ' hψ' hfar
    set ψ := ψ' ∘ e.symm with hψ
    have hψ'eq : ψ' = ψ ∘ e := by funext i; simp [hψ]
    rw [hψ'eq] at hψ' hfar ⊢
    rw [tensorPow_comp, dot_reindex]
    apply h4 ψ ((unit_comp e ψ).1 hψ')
    rintro φ ⟨c, hc, rfl⟩
    have hc' : (c ∘ e) ∈ C.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm) := by
      show (c ∘ e) ∘ e.symm ∈ C
      have : (c ∘ e) ∘ e.symm = c := by funext i; simp
      rw [this]; exact hc
    have := hfar (phaseState (c ∘ e)) ⟨_, hc', rfl⟩
    rwa [phase_comp, braket_comp] at this


lemma errVec_comp {q t : ℕ} (e : ι' ≃ ι) (a : Fin t → ι') :
    (errVec (e ∘ a) : ι → ZMod q) = (errVec a : ι' → ZMod q) ∘ e.symm := by
  funext x
  simp only [errVec, Finset.sum_apply, Function.comp_apply, Pi.single_apply]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

lemma errorProb_comp {q t : ℕ} (e : ι' ≃ ι) (y : ι' → ZMod q) :
    errorProb q t y = errorProb q t (y ∘ e.symm) := by
  unfold errorProb
  rw [card_eq e]
  congr 2
  apply Finset.card_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) e)
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (Equiv.arrowCongr (Equiv.refl (Fin t)) e) a = e ∘ a := by funext j; rfl
  rw [h1, errVec_comp]
  constructor
  · intro h; rw [h]
  · intro h
    funext x
    have := congrFun h (e x)
    simpa using this

lemma dot_comp {q : ℕ} (e : ι' ≃ ι) (c y : ι → ZMod q) : (c ∘ e) ⬝ᵥ (y ∘ e) = c ⬝ᵥ y := by
  simp only [dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun a => rfl)

lemma dual_comap {q : ℕ} (e : ι' ≃ ι) (C : Submodule (ZMod q) (ι → ZMod q)) :
    dualCode (C.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm)) =
      (dualCode C).comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm) := by
  ext y
  constructor
  · intro h
    show y ∘ e.symm ∈ dualCode C
    intro c hc
    have hc' : c ∘ e ∈ C.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm) := by
      show (c ∘ e) ∘ e.symm ∈ C
      have : (c ∘ e) ∘ e.symm = c := by funext i; simp
      rw [this]; exact hc
    have := h _ hc'
    rw [← dot_comp e c (y ∘ e.symm)]
    have h2 : (y ∘ e.symm) ∘ e = y := by funext i; simp
    rw [h2]; exact this
  · intro h
    have h' : y ∘ e.symm ∈ dualCode C := h
    intro c' hc'
    have hc'' : c' ∘ e.symm ∈ C := hc'
    have := h' _ hc''
    rw [← dot_comp e] at this
    have h2 : (c' ∘ e.symm) ∘ e = c' := by funext i; simp
    have h3 : (y ∘ e.symm) ∘ e = y := by funext i; simp
    rw [h2, h3] at this; exact this

lemma pDecode_comap {q : ℕ} [NeZero q] (t : ℕ) (e : ι' ≃ ι) (V : Submodule (ZMod q) (ι → ZMod q)) :
    pDecode t (V.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm)) = pDecode t V := by
  unfold pDecode
  set V' := V.comap (LinearMap.funLeft (ZMod q) (ZMod q) e.symm) with hV'
  let EV : V' ≃ V :=
    { toFun := fun v => ⟨(v : ι' → ZMod q) ∘ e.symm, v.2⟩
      invFun := fun v => ⟨(v : ι → ZMod q) ∘ e, by
        show ((v : ι → ZMod q) ∘ e) ∘ e.symm ∈ V
        have : ((v : ι → ZMod q) ∘ e) ∘ e.symm = v := by funext i; simp
        rw [this]; exact v.2⟩
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have hcard : Nat.card V' = Nat.card V := Nat.card_congr EV
  rw [hcard]
  let EX : (ι' → ZMod q) ≃ (ι → ZMod q) := Equiv.arrowCongr e (Equiv.refl (ZMod q))
  apply Fintype.sum_equiv EX
  intro x
  congr 1
  apply Equiv.iSup_congr EV
  intro v
  rw [errorProb_comp e]
  congr 1

end L315

/-- Lemma 3.15 (corrected), arXiv:2608.00265v1, p. 16: fix `ε < 1 − π/4`. There are `c > 0` and
`m₀` (depending on `ε` only) such that for all `m ≥ m₀`, every prime `q` and all `d, d₀` with
`d₀ ≤ ⌊(m(q−1)−2)/2⌋` and `2d₀ + 1 ≤ d`, every `ε`-tester for `P_{RM_q[m,d]}` uses at least
`c · max_{0≤r≤m} min{D_{d₀,q}(r), q^{m−r}, q^{m/2}}` copies (printed: inner `max`, no `2d₀+1 ≤ d`). -/
theorem solution (ε : ℝ) (hε : ε < 1 - Real.pi / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (q : ℕ) [Fact q.Prime] (d d₀ : ℕ),
      2 * d₀ + 2 ≤ m * (q - 1) → 2 * d₀ + 1 ≤ d → ∀ r : ℕ, r ≤ m →
      ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
        IsTester (PC (RM q m d)) ε k M →
        c * min (TwoFoldOPI.Supplement.rmCount q r d₀ : ℝ)
          (min ((q : ℝ) ^ (m - r)) ((q : ℝ) ^ ((m : ℝ) / 2))) ≤ k := by
  obtain ⟨N, hN⟩ := theorem_3_5 ε hε (1 / 12) (by norm_num)
  refine ⟨1 / 50, by norm_num, N + 1, ?_⟩
  intro m hm q _ d d₀ hd hdd r hr k M hM
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  set D := (TwoFoldOPI.Supplement.rmCount q r d₀ : ℝ) with hD
  set A := (q : ℝ) ^ (m - r) with hA
  set B := (q : ℝ) ^ ((m : ℝ) / 2) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos hq0 _
  have hApos : 0 < A := by positivity
  set μ := min D (min A B) with hμ
  have hμ0 : 0 ≤ μ := le_min (Nat.cast_nonneg _) (le_min hApos.le hBpos.le)
  set t := ⌊(1 / 50 : ℝ) * μ⌋₊ with ht
  have ht_le : (t : ℝ) ≤ (1 / 50) * μ := Nat.floor_le (by positivity)
  have htD : (t : ℝ) ≤ D / 50 := by have := min_le_left D (min A B); linarith
  have htA : (t : ℝ) ≤ A / 50 := by
    have := min_le_right D (min A B); have := min_le_left A B; linarith
  have htB : (t : ℝ) ≤ B / 50 := by
    have := min_le_right D (min A B); have := min_le_right A B; linarith
  have hm1 : 1 ≤ m := by omega
  have htnat : t ≤ TwoFoldOPI.Supplement.rmCount q r d₀ := by
    have : (t : ℝ) ≤ D := by have := Nat.cast_nonneg (α := ℝ) (TwoFoldOPI.Supplement.rmCount q r d₀); linarith
    rw [hD] at this
    exact_mod_cast this
  have hp := T16.decode_bound hm1 d d₀ r t hdd (by omega) hr htnat
  set n := Fintype.card (Fin m → ZMod q) with hn
  have hnq : (n : ℝ) = (q : ℝ) ^ m := by
    rw [hn, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  let e : Fin n ≃ (Fin m → ZMod q) := (Fintype.equivFin (Fin m → ZMod q)).symm
  have hM' := L315.tester_transport e (RM q m d) ε k M hM
  have hNn : N ≤ n := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (Fact.out : q.Prime).two_le m
    have h3 : n = q ^ m := by rw [hn, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  set p := pDecode t (dualCode (RM q m (d : ℤ))) with hpdef
  have hγ : Real.sqrt (1 - pDecode t (dualCode ((RM q m d).comap
      (LinearMap.funLeft (ZMod q) (ZMod q) e.symm))) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (n : ℝ) ≤
      1 / 3 - 1 / 12 := by
    rw [L315.dual_comap, L315.pDecode_comap]
    have hz : (q : ℝ) ^ (m - r) * (q : ℝ) ^ ((r : ℤ) - m) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hq0.ne']
      rw [show (((m - r : ℕ) : ℤ) + ((r : ℤ) - m)) = 0 by push_cast [Nat.cast_sub hr]; ring]
      simp
    have hzpos : 0 ≤ (q : ℝ) ^ ((r : ℤ) - m) := by positivity
    have e1 : (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤ 1 / 50 := by
      have := mul_le_mul_of_nonneg_right htA hzpos
      rw [hA] at this
      calc (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤ (q : ℝ) ^ (m - r) / 50 * (q : ℝ) ^ ((r : ℤ) - m) := this
        _ = 1 / 50 := by rw [div_mul_eq_mul_div, hz]
    have hsq : 1 - p ^ 2 ≤ 1 / 25 := by nlinarith [sq_nonneg (1 - p)]
    have hsqrt : Real.sqrt (1 - p ^ 2) ≤ 1 / 5 := by
      rw [show (1 / 5 : ℝ) = Real.sqrt ((1 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt; nlinarith
    have hB2 : B ^ 2 = (n : ℝ) := by
      rw [hnq, hB, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hsec : (t : ℝ) * ((t : ℝ) - 1) / (n : ℝ) ≤ 1 / 2500 := by
      have hnpos : (0 : ℝ) < n := by rw [← hB2]; positivity
      rw [div_le_iff₀ hnpos]
      have h1 : (t : ℝ) * ((t : ℝ) - 1) ≤ (t : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
      have h2 : (t : ℝ) ^ 2 ≤ (B / 50) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htB 2
      nlinarith
    linarith
  have hk := hN n hNn q _ t hγ k _ hM'
  have h1 : (1 / 50 : ℝ) * μ < t + 1 := Nat.lt_floor_add_one _
  have h2 : ((t + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h2
  linarith
