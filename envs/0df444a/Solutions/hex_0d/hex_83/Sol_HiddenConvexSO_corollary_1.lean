-- Prove2me | solution 1 for HiddenConvexSO.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:45:05.536501+00:00
-- url     : https://prove2.me/submissions/d47be5a5-d2a0-42fc-a623-01752d41e4b1

import Mathlib

open Matrix

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private lemma unit_factor {x : Vec n} (hx : x ≠ 0) :
    ∃ (r : ℝ) (u : Vec n), 0 < r ∧ u ⬝ᵥ u = 1 ∧ x = r • u := by
  have h : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hr := Real.sqrt_pos_of_pos h
  refine ⟨√(x ⬝ᵥ x), (√(x ⬝ᵥ x))⁻¹ • x, hr, ?_, (smul_inv_smul₀ hr.ne' x).symm⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private def quad (F : Mat n →ₗ[ℝ] ℝ) (x : Vec n) := F (vecMulVec x x)

private lemma quad_cont (F : Mat n →ₗ[ℝ] ℝ) : Continuous (quad F) :=
  F.continuous_of_finiteDimensional.comp
    (show Continuous (fun x : Vec n => vecMulVec x x) from
      continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j))

private lemma quad_smul (F : Mat n →ₗ[ℝ] ℝ) (r : ℝ) (x : Vec n) :
    quad F (r • x) = r ^ 2 * quad F x := by
  simp only [quad, smul_vecMulVec, vecMulVec_smul, map_smul, smul_eq_mul]
  ring

private def polarForm (F : Mat n →ₗ[ℝ] ℝ) (x : Vec n) : Vec n →ₗ[ℝ] ℝ where
  toFun y := F (vecMulVec x y) + F (vecMulVec y x)
  map_add' y z := by simp only [vecMulVec_add, add_vecMulVec, map_add]; ring
  map_smul' r y := by simp [vecMulVec_smul, smul_vecMulVec, mul_add]

private lemma quad_pair (F : Mat n →ₗ[ℝ] ℝ) (x y : Vec n) (a b : ℝ) :
    quad F (a • x + b • y) =
      a ^ 2 * quad F x + b ^ 2 * quad F y + a * b * polarForm F x y := by
  simp only [quad, polarForm, LinearMap.coe_mk, AddHom.coe_mk, add_vecMulVec, vecMulVec_add,
    smul_vecMulVec, vecMulVec_smul, map_add, map_smul, smul_eq_mul]
  ring

private lemma zero_on_curve (F : Mat n →ₗ[ℝ] ℝ) (p : ℝ → Vec n) (hp : Continuous p)
    (h : quad F (p 0) * quad F (p 1) < 0) : ∃ t, quad F (p t) = 0 := by
  have hc := (quad_cont F).comp hp
  rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact intermediate_value_univ 1 0 hc ⟨h₂.le, h₁.le⟩
  · exact intermediate_value_univ 0 1 hc ⟨h₁.le, h₂.le⟩

private lemma flat_zero (F H : Mat n →ₗ[ℝ] ℝ) {x y : Vec n}
    (hx : quad H x = 0) (hy : quad H y = 0) (hxy : polarForm H x y = 0)
    (hs : quad F x * quad F y < 0) :
    ∃ w : Vec n, w ≠ 0 ∧ quad F w = 0 ∧ quad H w = 0 := by
  let p := fun t : ℝ => (1 - t) • x + t • y
  obtain ⟨t, ht⟩ := zero_on_curve F p (by unfold p; fun_prop) (by simpa [p] using hs)
  refine ⟨p t, ?_, ht, by simp [p, quad_pair, hx, hy, hxy]⟩
  intro he
  have ht₀ : t ≠ 0 := by
    rintro rfl
    have : x = 0 := by simpa [p] using he
    simp [this, quad] at hs
  have he' : (1 - t) • x = -(t • y) := eq_neg_of_add_eq_zero_left he
  rw [← neg_smul] at he'
  have hq := congrArg (quad F) he'
  rw [quad_smul, quad_smul] at hq
  have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht₀) hs
  nlinarith only [hneg, congrArg (fun z => z * quad F x) hq, sq_nonneg ((1 - t) * quad F x)]

-- A projective conic connects the two null directions, possibly by two lines.
private lemma cone_zero (hn : 3 ≤ n) (F H : Mat n →ₗ[ℝ] ℝ) {x y : Vec n}
    (hx : quad H x = 0) (hy : quad H y = 0) (hs : quad F x * quad F y < 0) :
    ∃ w : Vec n, w ≠ 0 ∧ quad F w = 0 ∧ quad H w = 0 := by
  by_cases hxy : polarForm H x y = 0
  · exact flat_zero F H hx hy hxy hs
  let L := (polarForm H x).prod (polarForm H y)
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Vec n) := by
    simp [Vec, Module.finrank_prod]
    omega
  obtain ⟨z, hz, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have hxz : polarForm H x z = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
  have hyz : polarForm H y z = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hz)
  by_cases hz' : quad H z = 0
  · by_cases hf : quad F z = 0
    · exact ⟨z, hnz, hf, hz'⟩
    by_cases h : quad F x * quad F z < 0
    · exact flat_zero F H hx hz' hxz h
    refine flat_zero F H hy hz' hyz ?_
    have hneg := mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero hf)
    by_contra! he
    nlinarith only [hneg, mul_nonneg (not_lt.mp h) he]
  let c := -quad H z / polarForm H x y
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz') hxy
  have hcancel : c * polarForm H x y = -quad H z := div_mul_cancel₀ _ hxy
  let p := fun t : ℝ => (1 - t) ^ 2 • x + (c * t ^ 2) • y + (t * (1 - t)) • z
  obtain ⟨t, ht⟩ := zero_on_curve F p (by unfold p; fun_prop) (by
    simp only [p, sub_zero, one_pow, one_smul, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_smul, add_zero, sub_self, zero_add, mul_one, quad_smul]
    rw [← mul_assoc, mul_comm (quad F x), mul_assoc]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hs)
  refine ⟨p t, ?_, ht, ?_⟩
  · intro he
    have hh := congrArg (polarForm H x) he
    have hxx : polarForm H x x = 0 := by
      change H (vecMulVec x x) + H (vecMulVec x x) = 0
      unfold quad at hx
      rw [hx, zero_add]
    simp [p, hxx, hxz, hxy, hc] at hh
    subst t
    simp [p] at he
    simp [he, quad] at hs
  · have hcross : polarForm H ((1 - t) ^ 2 • x + (c * t ^ 2) • y) z = 0 := by
      have swap (u v : Vec n) : polarForm H u v = polarForm H v u := add_comm _ _
      rw [swap, map_add, map_smul, map_smul, swap z x, swap z y, hxz, hyz]
      simp
    unfold p
    rw [show ∀ v : Vec n, quad H (v + (t * (1 - t)) • z) =
        quad H v + (t * (1 - t)) ^ 2 * quad H z + (t * (1 - t)) * polarForm H v z from
        fun v => by simpa using quad_pair H v z 1 (t * (1 - t)),
      hcross, quad_pair, hx, hy]
    linear_combination (1 - t) ^ 2 * t ^ 2 * hcancel

private lemma joint_aux (hn : 3 ≤ n) (F G : Mat n →ₗ[ℝ] ℝ) {x y : Vec n}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : a * quad F x + b * quad F y = 0) (hg : a * quad G x + b * quad G y = 0)
    (hne : quad F x ≠ 0) :
    ∃ w : Vec n, w ≠ 0 ∧ quad F w = 0 ∧ quad G w = 0 := by
  let H := quad F x • G - quad G x • F
  have h (v : Vec n) : quad H v = quad F x * quad G v - quad G x * quad F v := rfl
  have hx : quad H x = 0 := by rw [h]; ring
  have hy : quad H y = 0 := by
    rw [h]
    apply mul_left_cancel₀ hb.ne'
    linear_combination quad F x * hg - quad G x * hf
  have hs : quad F x * quad F y < 0 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    nlinarith only [mul_pos ha (sq_pos_of_ne_zero hne), congrArg (fun r => quad F x * r) hf]
  obtain ⟨w, hw, hwf, hwh⟩ := cone_zero hn F H hx hy hs
  rw [h, hwf, mul_zero, sub_zero] at hwh
  exact ⟨w, hw, hwf, (mul_eq_zero.mp hwh).resolve_left hne⟩

private lemma joint_unit (hn : 3 ≤ n) (F G : Mat n →ₗ[ℝ] ℝ) {x y : Vec n}
    (hx : x ⬝ᵥ x = 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : a * quad F x + b * quad F y = 0) (hg : a * quad G x + b * quad G y = 0) :
    ∃ u : Vec n, u ⬝ᵥ u = 1 ∧ quad F u = 0 ∧ quad G u = 0 := by
  have h : ∃ w : Vec n, w ≠ 0 ∧ quad F w = 0 ∧ quad G w = 0 := by
    by_cases hfx : quad F x = 0
    · by_cases hgx : quad G x = 0
      · exact ⟨x, by intro he; simp [he] at hx, hfx, hgx⟩
      obtain ⟨w, hw, hwg, hwf⟩ := joint_aux hn G F ha hb hg hf hgx
      exact ⟨w, hw, hwf, hwg⟩
    exact joint_aux hn F G ha hb hf hg hfx
  obtain ⟨w, hw, hwf, hwg⟩ := h
  obtain ⟨r, u, hr, hu, rfl⟩ := unit_factor hw
  rw [quad_smul] at hwf hwg
  exact ⟨u, hu, (mul_eq_zero.mp hwf).resolve_left (pow_ne_zero _ hr.ne'),
    (mul_eq_zero.mp hwg).resolve_left (pow_ne_zero _ hr.ne')⟩

-- The two projected coordinates, after subtracting the desired value times the trace.
private lemma rank_one_chord (hn : 3 ≤ n) (P : Mat n →ₗ[ℝ] ℝ × ℝ) {x y : Vec n}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ z : Vec n, z ⬝ᵥ z = 1 ∧ P (vecMulVec z z) =
      a • P (vecMulVec x x) + b • P (vecMulVec y y) := by
  let T := a • P (vecMulVec x x) + b • P (vecMulVec y y)
  let D (L : ℝ × ℝ →ₗ[ℝ] ℝ) := L.comp P - L T • traceLinearMap (Fin n) ℝ ℝ
  have hd (L : ℝ × ℝ →ₗ[ℝ] ℝ) (v : Vec n) (hv : v ⬝ᵥ v = 1) :
      quad (D L) v = L (P (vecMulVec v v)) - L T := by
    simp [quad, D, trace_vecMulVec, hv]
  have h (L : ℝ × ℝ →ₗ[ℝ] ℝ) : a * quad (D L) x + b * quad (D L) y = 0 := by
    rw [hd L x hx, hd L y hy, mul_sub, mul_sub]
    have ht : L T = a * L (P (vecMulVec x x)) + b * L (P (vecMulVec y y)) := by
      simp [T]
    linear_combination -ht - L T * hab
  obtain ⟨z, hz, h₁, h₂⟩ := joint_unit hn _ _ hx ha hb (h (LinearMap.fst ℝ ℝ ℝ))
    (h (LinearMap.snd ℝ ℝ ℝ))
  rw [hd _ z hz] at h₁ h₂
  exact ⟨z, hz, Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)⟩

private lemma compact_unit (n : ℕ) : IsCompact {v : Vec n | v ⬝ᵥ v = 1} := by
  have box := isCompact_univ_pi (s := fun _ : Fin n => Set.Icc (-1 : ℝ) 1)
    (fun _ => isCompact_Icc)
  apply box.of_isClosed_subset (isClosed_eq (continuous_id.dotProduct continuous_id)
    continuous_const)
  intro v hv
  change v ⬝ᵥ v = 1 at hv
  refine Set.mem_univ_pi.mpr fun i => ?_
  have h : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma compact_SO (n : ℕ) : IsCompact (specialOrthogonalGroup (Fin n) ℝ : Set (Mat n)) := by
  have box := isCompact_univ_pi (s := fun _ : Fin n => {v : Vec n | v ⬝ᵥ v = 1})
    (fun _ => compact_unit n)
  have hbox : IsCompact (Matrix.of '' (Set.univ.pi fun _ : Fin n => {v : Vec n | v ⬝ᵥ v = 1})) :=
    box.image (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  rw [show (specialOrthogonalGroup (Fin n) ℝ : Set (Mat n)) =
    {A : Mat n | A * Aᵀ = 1} ∩ {A : Mat n | A.det = 1} from
    Set.ext fun _ => mem_specialOrthogonalGroup_iff.trans
      (and_congr_left' (mem_orthogonalGroup_iff _ _))]
  apply hbox.of_isClosed_subset
    ((isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const))
  intro A hA
  refine ⟨fun i => A i, Set.mem_univ_pi.mpr fun i => ?_, rfl⟩
  change (A * Aᵀ) i i = 1
  rw [show A * Aᵀ = 1 from hA.1, one_apply_eq]

private def house (u : Vec n) : Mat n := 1 - (2 : ℝ) • vecMulVec u u

private lemma house_sq {u : Vec n} (hu : u ⬝ᵥ u = 1) : house u * house u = 1 := by
  unfold house
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hu, one_smul]
  simp only [two_smul ℝ]
  abel

private lemma house_orth {u : Vec n} (hu : u ⬝ᵥ u = 1) :
    house u ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, show (house u)ᵀ = house u by
    simp [house, transpose_vecMulVec]]
  exact house_sq hu

private lemma house_det {u : Vec n} (hu : u ⬝ᵥ u = 1) : (house u).det = -1 := by
  rw [house, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu, smul_eq_mul]
  norm_num

private lemma double_house {u v : Vec n} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    house u * house v ∈ specialOrthogonalGroup (Fin n) ℝ := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨Submonoid.mul_mem _ (house_orth hu) (house_orth hv), ?_⟩
  rw [det_mul, house_det hu, house_det hv, neg_mul_neg, one_mul]

private lemma col_expansion (A B : Mat n) :
    A * Bᵀ = ∑ i, vecMulVec (A.col i) (B.col i) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

-- A symmetric negative semidefinite functional is minimized at the identity on O(n).
private lemma orth_bound (f : Mat n →ₗ[ℝ] ℝ)
    (hs : ∀ x y : Vec n, f (vecMulVec x y) = f (vecMulVec y x))
    (hq : ∀ x, quad f x ≤ 0) {A : Mat n} (hA : A ∈ orthogonalGroup (Fin n) ℝ) :
    f 1 ≤ f A := by
  have ht : f A = f Aᵀ := by
    have h : f (A * (1 : Mat n)ᵀ) = f (1 * Aᵀ) := by
      rw [col_expansion, col_expansion, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => hs _ _
    simpa using h
  have hn : f ((1 - A) * (1 - A)ᵀ) ≤ 0 := by
    rw [col_expansion, map_sum]
    exact Finset.sum_nonpos fun i _ => hq _
  rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, (mem_orthogonalGroup_iff _ _).mp hA, map_sub, map_sub, map_sub] at hn
  linarith

-- An orientation-reversing orthogonal matrix has a -1 eigenvector.
private lemma trace_neg_det {R : Mat n} (hR : R ∈ orthogonalGroup (Fin n) ℝ)
    (hd : R.det = -1) : R.trace ≤ (1 : Mat n).trace - 2 := by
  have hdet : (R + 1).det = 0 := by
    have h := det_mul R (R + 1)ᵀ
    rw [det_transpose, hd, transpose_add, transpose_one, Matrix.mul_add,
      (mem_orthogonalGroup_iff _ _).mp hR, Matrix.mul_one, add_comm (1 : Mat n)] at h
    linarith
  obtain ⟨v, hv, hRv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨r, u, hr, hu, rfl⟩ := unit_factor hv
  rw [mulVec_smul, smul_eq_zero] at hRv
  have hRu := hRv.resolve_left hr.ne'
  rw [add_mulVec, one_mulVec] at hRu
  have h := orth_bound (-(traceLinearMap (Fin n) ℝ ℝ))
    (fun x y => by simp [trace_vecMulVec, dotProduct_comm x y])
    (fun x => by
      simp only [quad, LinearMap.neg_apply, traceLinearMap_apply, trace_vecMulVec, neg_nonpos]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Submonoid.mul_mem _ hR (house_orth hu))
  simp only [LinearMap.neg_apply, traceLinearMap_apply, house, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, mul_vecMulVec, eq_neg_of_add_eq_zero_left hRu, trace_sub, trace_smul,
    trace_vecMulVec, neg_dotProduct, hu, smul_eq_mul] at h
  linarith

private lemma slope_zero {a b : ℝ} (h : ∀ t : ℝ, a * t + b ≤ 0) : a = 0 := by
  by_contra ha
  have ht := h ((1 - b) / a)
  rw [mul_div_cancel₀ _ ha] at ht
  linarith

private lemma reflect_test (f : Mat n →ₗ[ℝ] ℝ)
    (h : ∀ x y : Vec n, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → f 1 ≤ f (house x * house y))
    (x : Vec n) (hx : x ⬝ᵥ x = 1) (v : Vec n) :
    quad f x * (v ⬝ᵥ v) + quad f v ≤ 2 * (x ⬝ᵥ v) * f (vecMulVec x v) := by
  by_cases hv : v = 0
  · simp [hv, quad]
  obtain ⟨r, y, hr, hy, rfl⟩ := unit_factor hv
  have h₀ := h x y hx hy
  simp only [house, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    map_sub, map_smul, smul_eq_mul] at h₀
  simp only [quad, smul_dotProduct, dotProduct_smul, hy, smul_vecMulVec, vecMulVec_smul,
    map_smul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg r)]

private lemma test_symm (f : Mat n →ₗ[ℝ] ℝ)
    (h : ∀ x : Vec n, x ⬝ᵥ x = 1 → ∀ v : Vec n,
      quad f x * (v ⬝ᵥ v) + quad f v ≤ 2 * (x ⬝ᵥ v) * f (vecMulVec x v))
    (u v : Vec n) : f (vecMulVec u v) = f (vecMulVec v u) := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨r, x, _, hx, rfl⟩ := unit_factor hu
  rw [smul_vecMulVec, vecMulVec_smul, map_smul, map_smul]
  congr 1
  apply sub_eq_zero.mp
  apply slope_zero (b := quad f x * (v ⬝ᵥ v) + quad f v - 2 * (x ⬝ᵥ v) * f (vecMulVec x v))
  intro t
  have ht := h x hx (v + (-t) • x)
  simp only [quad, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hx,
    dotProduct_comm v x, add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul,
    map_add, map_smul, smul_eq_mul] at ht
  unfold quad
  linarith only [ht]

private lemma max_direction (f : Mat n →ₗ[ℝ] ℝ)
    (hs : ∀ x y : Vec n, f (vecMulVec x y) = f (vecMulVec y x))
    {u : Vec n} (hu : u ⬝ᵥ u = 1)
    (hm : ∀ v : Vec n, quad f v ≤ quad f u * (v ⬝ᵥ v)) (v : Vec n) :
    f (vecMulVec u v) = quad f u * (u ⬝ᵥ v) := by
  apply sub_eq_zero.mp
  apply slope_zero (b := (quad f v - quad f u * (v ⬝ᵥ v)) / 2)
  intro t
  have ht := hm (t • u + v)
  simp only [quad, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu,
    dotProduct_comm v u, add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul,
    map_add, map_smul, smul_eq_mul, hs v u] at ht
  unfold quad
  linarith only [ht]

private lemma trace_house (u x y : Vec n) :
    trace (house u * vecMulVec x y) = x ⬝ᵥ y - 2 * (u ⬝ᵥ x) * (u ⬝ᵥ y) := by
  rw [house, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
    trace_sub, trace_smul, trace_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

-- Double reflections suffice to test a supporting functional on the entire group.
private lemma global_bound (hn : 3 ≤ n) (f : Mat n →ₗ[ℝ] ℝ)
    (h : ∀ x y : Vec n, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → f 1 ≤ f (house x * house y))
    {A : Mat n} (hA : A ∈ specialOrthogonalGroup (Fin n) ℝ) : f 1 ≤ f A := by
  obtain ⟨hO, hd⟩ := mem_specialOrthogonalGroup_iff.mp hA
  have test := reflect_test f h
  have hs := test_symm f test
  have hne : {v : Vec n | v ⬝ᵥ v = 1}.Nonempty :=
    ⟨Pi.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  obtain ⟨u, hu, hmax⟩ := (compact_unit n).exists_isMaxOn hne (quad_cont f).continuousOn
  change u ⬝ᵥ u = 1 at hu
  have hm (v : Vec n) : quad f v ≤ quad f u * (v ⬝ᵥ v) := by
    by_cases hv : v = 0
    · simp [hv, quad]
    obtain ⟨r, w, _, hw, rfl⟩ := unit_factor hv
    rw [quad_smul, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul]
    have hwu : quad f w ≤ quad f u := hmax hw
    linarith only [mul_le_mul_of_nonneg_left hwu (sq_nonneg r)]
  by_cases hm₀ : quad f u ≤ 0
  · exact orth_bound f hs (fun v => (hm v).trans (mul_nonpos_of_nonpos_of_nonneg hm₀
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)))) hO
  -- Subtract the sole possible positive direction using a reflected trace.
  let g := f + quad f u • ((traceLinearMap (Fin n) ℝ ℝ).comp (LinearMap.mulLeft ℝ (house u)))
  have hg (B : Mat n) : g B = f B + quad f u * trace (house u * B) := rfl
  have hgs (x y : Vec n) : g (vecMulVec x y) = g (vecMulVec y x) := by
    rw [hg, hg, trace_house, trace_house, hs x y, dotProduct_comm x y]
    ring
  have hgq (v : Vec n) : quad g v ≤ 0 := by
    change g (vecMulVec v v) ≤ 0
    rw [hg, trace_house]
    have hv := test u hu v
    rw [max_direction f hs hu hm v] at hv
    change quad f v + _ ≤ 0
    linarith only [hv]
  have h₁ := orth_bound g hgs hgq hO
  rw [hg, hg, Matrix.mul_one, show trace (house u) = (1 : Mat n).trace - 2 by
    simp [house, trace_sub, trace_smul, trace_vecMulVec, hu]] at h₁
  have h₂ := trace_neg_det (Submonoid.mul_mem _ (house_orth hu) hO)
    (by rw [det_mul, house_det hu, hd, mul_one])
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (le_of_not_ge hm₀)]

private lemma house_chord (hn : 3 ≤ n) (P : Mat n →ₗ[ℝ] ℝ × ℝ) {u v : Vec n}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ A ∈ specialOrthogonalGroup (Fin n) ℝ, P A = a • P 1 + b • P (house u * house v) := by
  let L := P.comp (LinearMap.mulLeft ℝ (house u))
  obtain ⟨z, hz, he⟩ := rank_one_chord hn L hu hv ha hb hab
  refine ⟨_, double_house hu hz, ?_⟩
  have hl (w : Vec n) : P (house u * house w) =
      P (house u) - (2 : ℝ) • L (vecMulVec w w) := by
    change P (house u * (1 - (2 : ℝ) • vecMulVec w w)) = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, map_sub, map_smul]
    rfl
  rw [← house_sq hu, hl, hl, hl, he, smul_sub, smul_sub, smul_add, smul_comm (2 : ℝ) a,
    smul_comm (2 : ℝ) b, ← smul_assoc, ← smul_assoc]
  have hc : a • P (house u) + b • P (house u) = P (house u) := by
    rw [← add_smul, hab, one_smul]
  linear_combination (norm := module) -hc

private def cost (p z : ℝ × ℝ) := (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2

private def gapForm (p z : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  (p.1 - z.1) • LinearMap.fst ℝ ℝ ℝ + (p.2 - z.2) • LinearMap.snd ℝ ℝ ℝ

private lemma chord_min (p q z : ℝ × ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → cost p z ≤ cost ((1 - t) • p + t • q) z) :
    gapForm p z p ≤ gapForm p z q := by
  by_contra! hlt
  let d := gapForm p z p - gapForm p z q
  have hd : 0 < d := sub_pos.mpr hlt
  have hc : 0 ≤ cost q p := by unfold cost; positivity
  let t := d / (1 + cost q p + d)
  have hden : 0 < 1 + cost q p + d := by positivity
  have ht : 0 < t := div_pos hd hden
  have ht' : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hs : t * cost q p < d := by
    have he : t * (1 + cost q p + d) = d := div_mul_cancel₀ d hden.ne'
    nlinarith only [he, ht, mul_pos ht hd]
  have hl : 2 * d ≤ t * cost q p := by
    apply le_of_mul_le_mul_left _ ht
    have hh := h t ht ht'
    simp [cost, d, gapForm] at hh ⊢
    linarith only [hh]
  linarith

private lemma nearest_support (hn : 3 ≤ n) (P : Mat n →ₗ[ℝ] ℝ × ℝ) (z : ℝ × ℝ)
    (hm : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, cost (P 1) z ≤ cost (P A) z)
    {A : Mat n} (hA : A ∈ specialOrthogonalGroup (Fin n) ℝ) :
    gapForm (P 1) z (P 1) ≤ gapForm (P 1) z (P A) := by
  apply global_bound hn ((gapForm (P 1) z).comp P) _ hA
  intro u v hu hv
  apply chord_min
  intro t ht ht'
  obtain ⟨B, hB, he⟩ := house_chord hn P hu hv (sub_pos.mpr ht') ht (sub_add_cancel 1 t)
  rw [← he]
  exact hm B hB

theorem solution(n : ℕ) (hn : 3 ≤ n) (proj : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ × ℝ) :
    Convex ℝ (proj '' (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨A, hA, rfl⟩ := hx
  obtain ⟨B, hB, rfl⟩ := hy
  let z := a • proj A + b • proj B
  have hc : Continuous (fun Y => cost (proj Y) z) := by
    have hp := proj.continuous_of_finiteDimensional
    unfold cost
    fun_prop
  obtain ⟨X, hX, hmin⟩ := (compact_SO n).exists_isMinOn
    ⟨1, Submonoid.one_mem _⟩ hc.continuousOn
  let P := proj.comp (LinearMap.mulLeft ℝ X)
  have hm (Y : Mat n) (hY : Y ∈ specialOrthogonalGroup (Fin n) ℝ) :
      cost (P 1) z ≤ cost (P Y) z := by
    change cost (proj (X * 1)) z ≤ cost (proj (X * Y)) z
    rw [Matrix.mul_one]
    exact hmin (Submonoid.mul_mem _ hX hY)
  have horth := (mem_specialOrthogonalGroup_iff.mp hX).1
  have hXt : Xᵀ ∈ specialOrthogonalGroup (Fin n) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, transpose_transpose, det_transpose]
    exact ⟨(mem_orthogonalGroup_iff' _ _).mp horth, (mem_specialOrthogonalGroup_iff.mp hX).2⟩
  let p := proj X
  have hs (Y : Mat n) (hY : Y ∈ specialOrthogonalGroup (Fin n) ℝ) :
      gapForm p z p ≤ gapForm p z (proj Y) := by
    have h := nearest_support hn P z hm (Submonoid.mul_mem _ hXt hY)
    simpa only [P, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.mul_one,
      ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp horth, Matrix.one_mul] using h
  have hz : gapForm p z p ≤ gapForm p z z := by
    calc
      _ = (a + b) * gapForm p z p := by rw [hab, one_mul]
      _ ≤ a * gapForm p z (proj A) + b * gapForm p z (proj B) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hs A hA) ha)
          (mul_le_mul_of_nonneg_left (hs B hB) hb)
      _ = gapForm p z z := by
        change _ = gapForm p z (a • proj A + b • proj B)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨X, hX, show p = z from ?_⟩
  simp [gapForm] at hz
  apply Prod.ext <;> nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]
