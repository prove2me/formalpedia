-- Prove2me | solution 1 for SmolenskyAC.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:48:47.38561+00:00
-- url     : https://prove2.me/submissions/6ac6a1a3-05fc-4c0a-ae3a-756c51bc98e4

import Mathlib
import Definitions.hex_28.hex_c1.Def_SmolenskyAC_UComplete

set_option autoImplicit false

namespace SmolenskyAC

open MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The multilinear indicator polynomial of a point of the cube. -/
noncomputable def cubeInd (x : Cube n) : MvPolynomial (Fin n) F :=
  ∏ i, (if x i then X i else 1 - X i)

lemma eval_cubeInd (x y : Cube n) :
    evalAt (cubeInd (F := F) x) y = if x = y then 1 else 0 := by
  unfold cubeInd evalAt
  rw [map_prod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hx : x i <;> simp [toF, hx]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; exact hxy (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [toF]

/-- Functions that agree outside `E` with a polynomial of total degree at most `D`. -/
def Good (E : Finset (Cube n)) (D : ℕ) : Submodule F (Cube n → F) where
  carrier := {f | ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ D ∧ ∀ x, x ∉ E → evalAt P x = f x}
  add_mem' := by
    rintro f g ⟨P, hP, hPf⟩ ⟨Q, hQ, hQg⟩
    refine ⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ), fun x hx => ?_⟩
    have h1 := hPf x hx
    have h2 := hQg x hx
    simp only [evalAt, map_add, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
  zero_mem' := ⟨0, by simp, fun x _ => by simp [evalAt]⟩
  smul_mem' := by
    rintro c f ⟨P, hP, hPf⟩
    refine ⟨C c * P, (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP),
      fun x hx => ?_⟩
    have h1 := hPf x hx
    simp only [evalAt, map_mul, eval_C, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]

lemma mem_Good (E : Finset (Cube n)) (D : ℕ) (f : Cube n → F) :
    f ∈ Good E D ↔ ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ D ∧
      ∀ x, x ∉ E → evalAt P x = f x := Iff.rfl

lemma Good_mono (E : Finset (Cube n)) {D D' : ℕ} (h : D ≤ D') :
    (Good E D : Submodule F (Cube n → F)) ≤ Good E D' := by
  intro f hf
  obtain ⟨P, hP, hPf⟩ := (mem_Good E D f).1 hf
  exact (mem_Good E D' f).2 ⟨P, hP.trans h, hPf⟩

lemma degOff_le_of_good {E : Finset (Cube n)} {D : ℕ} {f : Cube n → F} (h : f ∈ Good E D) :
    degOff E f ≤ D :=
  Nat.sInf_le ((mem_Good E D f).1 h)

lemma good_degOff (E : Finset (Cube n)) (f : Cube n → F) : f ∈ Good E (degOff E f) := by
  classical
  have hne : ∃ D, f ∈ Good E D := by
    refine ⟨(∑ z, C (f z) * cubeInd (F := F) z).totalDegree, (mem_Good _ _ _).2
      ⟨_, le_rfl, fun x _ => ?_⟩⟩
    have : ∀ z, evalAt (C (f z) * cubeInd (F := F) z) x = f z * (if z = x then 1 else 0) := by
      intro z
      rw [← eval_cubeInd]
      simp [evalAt]
    simp only [evalAt, map_sum] at this ⊢
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨D, hD⟩ := hne
  exact (mem_Good _ _ _).2 (Nat.sInf_mem (s := {d | ∃ P : MvPolynomial (Fin n) F,
    P.totalDegree ≤ d ∧ ∀ x, x ∉ E → evalAt P x = f x}) ⟨D, (mem_Good _ _ _).1 hD⟩)

lemma totalDegree_affProd (c : F) (T : Finset (Fin n)) :
    (∏ i ∈ T, (C c * X i + 1 : MvPolynomial (Fin n) F)).totalDegree ≤ T.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have : ∀ i ∈ T, (C c * X i + 1 : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    intro i _
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  simpa using Finset.sum_le_card_nsmul T _ 1 this

/-- If every partial product `∏_{i ∈ T} Y_i` is good, every function is good. -/
lemma all_good_of_prods (E : Finset (Cube n)) (D : ℕ) (h : F) (h1 : h ≠ 1)
    (hT : ∀ T : Finset (Fin n),
      (fun x : Cube n => ∏ i ∈ T, ((h - 1) * toF (x i) + 1)) ∈ Good E D)
    (f : Cube n → F) : f ∈ Good E D := by
  classical
  have hα : h - 1 ≠ 0 := sub_ne_zero.2 h1
  let y : Finset (Fin n) → Cube n → F := fun T x => ∏ i ∈ T, ((h - 1) * toF (x i) + 1)
  let a : Cube n → Fin n → F := fun z i => if z i then -(h - 1)⁻¹ else 1 + (h - 1)⁻¹
  let b : Cube n → Fin n → F := fun z i => if z i then (h - 1)⁻¹ else -(h - 1)⁻¹
  have hind : ∀ z : Cube n, (fun x : Cube n => if z = x then (1 : F) else 0) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((∏ i ∈ t, b z i) * ∏ i ∈ Finset.univ \ t, a z i) • y t := by
    intro z
    funext x
    have hfac : ∀ i, (if z i = x i then (1 : F) else 0) =
        b z i * ((h - 1) * toF (x i) + 1) + a z i := by
      intro i
      cases hz : z i <;> cases hx : x i <;> simp [a, b, toF, hz] <;> field_simp <;> ring
    have hprod : (if z = x then (1 : F) else 0) = ∏ i, (if z i = x i then (1 : F) else 0) := by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [if_neg hzx]
        obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
          by_contra hc; exact hzx (funext fun i => not_not.1 fun hi => hc ⟨i, hi⟩)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    rw [hprod, Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_add]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hf : f = ∑ z, f z • (fun x : Cube n => if z = x then (1 : F) else 0) := by
    funext x
    simp [Finset.sum_apply]
  rw [hf]
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  rw [hind z]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hT t)

/-- Lemma 3. -/
theorem lemma3 (h : F) (h0 : h ≠ 0) (h1 : h ≠ 1) :
    IsUComplete (fun _ : Unit => fun x : Cube n => ∏ i, ((h - 1) * toF (x i) + 1)) := by
  classical
  intro E u
  simp only [Finset.univ_unique, Finset.sup_singleton]
  set v : Cube n → F := fun x => ∏ i, ((h - 1) * toF (x i) + 1) with hv
  set d := degOff E v
  obtain ⟨V, hVd, hV⟩ := (mem_Good _ _ _).1 (good_degOff E v)
  suffices hu : u ∈ Good E (n / 2 + d) by
    have := degOff_le_of_good hu
    omega
  refine all_good_of_prods E _ h h1 (fun T => ?_) u
  rw [mem_Good]
  by_cases hT : T.card ≤ n / 2
  · refine ⟨∏ i ∈ T, (C (h - 1) * X i + 1), ?_, fun x _ => ?_⟩
    · exact (totalDegree_affProd _ T).trans (by omega)
    · simp [evalAt]
  · refine ⟨V * ∏ i ∈ Tᶜ, (C (h⁻¹ - 1) * X i + 1), ?_, fun x hx => ?_⟩
    · have hc : Tᶜ.card = n - T.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hTn : T.card ≤ n := by
        have := Finset.card_le_univ T
        rwa [Fintype.card_fin] at this
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_affProd (h⁻¹ - 1) Tᶜ
      omega
    · have hVx := hV x hx
      simp only [evalAt] at hVx ⊢
      simp only [map_mul, map_prod, map_add, eval_C, eval_X, map_one, hVx, hv]
      rw [← Finset.prod_mul_prod_compl T, mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one (s := Tᶜ), mul_one]
      intro i _
      cases x i <;> simp [toF, h0]


lemma toF_pow (b : Bool) (k : ℕ) (hk : k ≠ 0) : (toF b : F) ^ k = toF b := by
  cases b <;> simp [toF, hk]

lemma prod_toF_pow (s : Fin n →₀ ℕ) (x : Cube n) :
    ∏ i, (toF (x i) : F) ^ s i = ∏ i ∈ s.support, toF (x i) := by
  rw [← Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero])]
  exact Finset.prod_congr rfl fun i hi => toF_pow _ _ (Finsupp.mem_support_iff.1 hi)

lemma card_support_le (s : Fin n →₀ ℕ) : s.support.card ≤ s.sum fun _ e => e := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

/-- Dimension count: if every function has degree at most `D` off `E`, then the number of points
outside `E` is at most the number of sets of size at most `D`. -/
lemma card_compl_le (E : Finset (Cube n)) (D : ℕ) (hD : ∀ u : Cube n → F, degOff E u ≤ D) :
    Eᶜ.card ≤ Fintype.card {S : Finset (Fin n) // S.card ≤ D} := by
  classical
  let v : {S : Finset (Fin n) // S.card ≤ D} → ({x : Cube n // x ∉ E} → F) :=
    fun S y => ∏ i ∈ S.1, toF (y.1 i)
  have htop : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro g -
    let u : Cube n → F := fun x => if h : x ∈ E then 0 else g ⟨x, h⟩
    obtain ⟨P, hP, hPu⟩ := (mem_Good _ _ _).1 (Good_mono E (hD u) (good_degOff E u))
    have hg : g = ∑ s ∈ P.support.attach, P.coeff s.1 •
        v ⟨s.1.support, (card_support_le s.1).trans ((le_totalDegree s.2).trans hP)⟩ := by
      funext y
      rw [Finset.sum_apply]
      have h1 : g y = u y.1 := by simp [u, y.2]
      rw [h1, ← hPu y.1 y.2, evalAt, eval_eq]
      conv_lhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, v]
      congr 1
      exact Finset.prod_congr rfl fun i hi => toF_pow _ _ (Finsupp.mem_support_iff.1 hi)
    rw [hg]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h1 := finrank_range_le_card (R := F) v
  rw [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h1
  have : (Finset.univ.filter fun x => x ∉ E) = Eᶜ := by ext; simp
  rwa [this] at h1

/-- Counting sets of size at most `D ≤ n/2 + δ`. -/
lemma card_small_le (D δ : ℕ) (hD : D ≤ n / 2 + δ) :
    2 * Fintype.card {S : Finset (Fin n) // S.card ≤ D} ≤
      2 ^ n + 2 * ((δ + 1) * n.choose (n / 2)) := by
  classical
  rw [Fintype.card_subtype]
  set A := Finset.univ.filter fun S : Finset (Fin n) => 2 * S.card < n with hA
  have hcompl : ∀ S : Finset (Fin n), Sᶜ.card = n - S.card := by
    intro S; rw [Finset.card_compl, Fintype.card_fin]
  have hle : ∀ S : Finset (Fin n), S.card ≤ n := by
    intro S; have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
  have hAA : 2 * A.card ≤ 2 ^ n := by
    have hdisj : Disjoint A (A.image compl) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS'
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
      rw [hcompl] at hS
      have := hle T
      omega
    have := Finset.card_le_univ (A ∪ A.image compl)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective,
      Fintype.card_finset, Fintype.card_fin] at this
    omega
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D) ⊆
      A ∪ (Finset.Icc ((n + 1) / 2) D).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.mem_union]
    by_cases h : 2 * S.card < n
    · left; simp [hA, h]
    · right
      rw [Finset.mem_biUnion]
      exact ⟨S.card, Finset.mem_Icc.2 ⟨by omega, hS⟩,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  have hB : ((Finset.Icc ((n + 1) / 2) D).biUnion
      (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n)))).card ≤
      (δ + 1) * n.choose (n / 2) := by
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ k ∈ Finset.Icc ((n + 1) / 2) D,
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card ≤ n.choose (n / 2) := by
      intro k _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_middle k n
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [smul_eq_mul, Nat.card_Icc]
    exact Nat.mul_le_mul_right _ (by omega)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma cb_sq (m : ℕ) : (Nat.centralBinom m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set c := Nat.centralBinom m
    set c' := Nat.centralBinom (m + 1)
    have hpoly : (2 * m + 1) ^ 2 * (3 * m + 4) + m = 4 * (m + 1) ^ 2 * (3 * m + 1) := by ring
    have key : (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1)) = ((m + 1) * c') ^ 2 * (3 * m + 4) := by ring
        _ = 4 * c ^ 2 * ((2 * m + 1) ^ 2 * (3 * m + 4)) := by rw [h]; ring
        _ ≤ 4 * c ^ 2 * (4 * (m + 1) ^ 2 * (3 * m + 1)) :=
            Nat.mul_le_mul_left _ (by rw [← hpoly]; exact Nat.le_add_right _ _)
        _ = 16 * (m + 1) ^ 2 * (c ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma choose_half_sq (n : ℕ) : (n.choose (n / 2)) ^ 2 * (n + 1) ≤ 4 * 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 2 * m / 2 = m := by omega
    rw [hm, ← Nat.centralBinom_eq_two_mul_choose]
    have := cb_sq m
    calc Nat.centralBinom m ^ 2 * (2 * m + 1) ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := this
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ 4 * 4 ^ (2 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    have h1 : (2 * m + 1).choose m ≤ Nat.centralBinom (m + 1) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    have := cb_sq (m + 1)
    calc (2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1) ≤
          Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (by omega)
      _ ≤ 16 ^ (m + 1) := this
      _ = 4 * 4 ^ (2 * m + 1) := by rw [pow_succ, pow_succ, pow_mul]; norm_num; ring

lemma choose_half_real (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ 2 * 2 ^ n / Real.sqrt (n + 1) := by
  have hs : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  have h := choose_half_sq n
  have hR : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ (2 * 2 ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : ((n.choose (n / 2) ^ 2 * (n + 1) : ℕ) : ℝ) ≤ ((4 * 4 ^ n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    calc (n.choose (n / 2) : ℝ) ^ 2 * (n + 1) ≤ 4 * 4 ^ n := this
      _ = (2 * 2 ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hR

end SmolenskyAC

namespace SmolenskyAC

lemma card_bound {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Cube n → F)
    (hv : IsUComplete v) (E : Finset (Cube n)) (M : ℝ) (hM : 0 ≤ M)
    (hdeg : ∀ i, (degOff E (v i) : ℝ) ≤ M) :
    (Eᶜ.card : ℝ) ≤ 2 ^ n / 2 + (M + 1) * (2 * 2 ^ n / Real.sqrt (n + 1)) := by
  classical
  set δ := Finset.univ.sup (fun i => degOff E (v i)) with hδdef
  have hδ : (δ : ℝ) ≤ M := by
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => degOff E (v i))
      rw [hδdef, hi]; exact hdeg i
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hδdef, hne, Finset.sup_empty]
      simpa using hM
  have hD : ∀ u : Cube n → F, degOff E u ≤ n / 2 + δ := fun u => by
    have := hv E u
    omega
  have h1 := card_compl_le E (n / 2 + δ) hD
  have h2 := card_small_le (n := n) (n / 2 + δ) δ le_rfl
  have h3 : (2 * Eᶜ.card : ℝ) ≤ 2 ^ n + 2 * ((δ + 1) * n.choose (n / 2)) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 h1).trans h2
  have h4 := choose_half_real n
  have hc0 : (0 : ℝ) ≤ n.choose (n / 2) := by positivity
  have h5 : ((δ : ℝ) + 1) * n.choose (n / 2) ≤ (M + 1) * (2 * 2 ^ n / Real.sqrt (n + 1)) :=
    mul_le_mul (by linarith) h4 hc0 (by linarith)
  linarith

end SmolenskyAC

open Asymptotics Filter SmolenskyAC in
theorem solution (F : Type*) [Field F] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (v : ∀ n, ι n → Cube n → F) (hv : ∀ n, IsUComplete (v n))
    (E : ∀ n, Finset (Cube n)) (d : ℕ → ℝ) (hd : d =o[atTop] fun n : ℕ => Real.sqrt n)
    (hdeg : ∀ n (i : ι n), (degOff (E n) (v n i) : ℝ) ≤ d n) :
    ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) ∧
      ∀ n, ((E n)ᶜ.card : ℝ) ≤ (2 : ℝ) ^ n / 2 + e n := by
  refine ⟨fun n => (max (d n) 0 + 1) * (2 * 2 ^ n / Real.sqrt (n + 1)), ?_, fun n =>
    card_bound (v n) (hv n) (E n) _ (le_max_right _ _)
      (fun i => (hdeg n i).trans (le_max_left _ _))⟩
  rw [isLittleO_iff]
  intro c hc
  have hd' := hd.def (show 0 < c / 4 by positivity)
  filter_upwards [hd', eventually_ge_atTop ⌈(4 / c) ^ 2⌉₊] with n hn hN
  have hs : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt n ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith)
  have h4c : 4 / c ≤ Real.sqrt (n + 1) := by
    have hceil := Nat.le_ceil ((4 / c) ^ 2)
    have hN' : (⌈(4 / c) ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast hN
    have : (4 / c) ^ 2 ≤ (n : ℝ) + 1 := by linarith
    calc 4 / c = Real.sqrt ((4 / c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hM : max (d n) 0 ≤ c / 4 * Real.sqrt (n + 1) :=
    max_le ((le_abs_self _).trans (hn.trans (by gcongr))) (by positivity)
  have h1 : 1 ≤ c / 4 * Real.sqrt (n + 1) := by
    calc (1 : ℝ) = c / 4 * (4 / c) := by field_simp
      _ ≤ _ := by gcongr
  have hM1 : max (d n) 0 + 1 ≤ c / 2 * Real.sqrt (n + 1) := by linarith
  have hpos : 0 ≤ max (d n) 0 + 1 := by
    have := le_max_right (d n) 0
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc (max (d n) 0 + 1) * (2 * 2 ^ n / Real.sqrt (n + 1)) ≤
        (c / 2 * Real.sqrt (n + 1)) * (2 * 2 ^ n / Real.sqrt (n + 1)) :=
        mul_le_mul_of_nonneg_right hM1 (by positivity)
    _ = c * 2 ^ n := by field_simp

#print axioms solution
