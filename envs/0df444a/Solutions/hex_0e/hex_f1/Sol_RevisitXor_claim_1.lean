-- Prove2me | solution 1 for RevisitXor.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T06:48:48.946756+00:00
-- url     : https://prove2.me/submissions/f7c8cc68-38d7-4812-a608-521c6de07172

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_fe.hex_e2.Def_RevisitXor_mm
import Definitions.hex_fb.hex_48.Def_RevisitXor_validSeqs
import Definitions.hex_e8.hex_06.Def_RevisitXor_Wi
import Theorems.hex_ef.hex_98.Thm_RevisitXor_bounded_variances_W
import Theorems.hex_ad.hex_e5.Thm_RevisitXor_lemma_6_mean
import Theorems.hex_28.hex_3e.Thm_RevisitXor_lemma_6_increments
import Theorems.hex_b0.hex_d7.Thm_RevisitXor_eq_2

set_option autoImplicit false

open RevisitXor OAI.MatchingSmoothing

namespace RevisitXorClaim1

variable {m : ℕ}

/-! ### Matchings and their edge sequences -/

lemma card_cube : Fintype.card (Cube m) = 2 ^ m := by simp [Cube]

lemma two_mul_half (hm : 1 ≤ m) : 2 * (2 ^ m / 2) = 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_one]; omega

lemma sym2_exists_mem {α : Type*} (z : Sym2 α) : ∃ v, v ∈ z :=
  Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) z

lemma mem_validSeqs {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} :
    xs ∈ validSeqs m ↔ IsEdgeSeq xs := by
  simp [validSeqs]

lemma isEdgeSeq_injective {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (h : IsEdgeSeq xs) :
    Function.Injective xs := by
  intro i j hij
  by_contra hne
  obtain ⟨v, hv⟩ := sym2_exists_mem (xs i)
  exact h.2 i j hne v hv (hij ▸ hv)

lemma isEdgeSeq_eq_of_mem {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (h : IsEdgeSeq xs)
    {i j : Fin (2 ^ m / 2)} {v : Cube m} (hi : v ∈ xs i) (hj : v ∈ xs j) : i = j := by
  by_contra hne
  exact h.2 i j hne v hi hj

/-- The edge of `π` through `y` is the edge of `π` through each of its endpoints. -/
lemma edge_eq_of_mem (π : Pairing (Cube m)) {v y : Cube m} (hv : v ∈ s(y, π.1 y)) :
    s(y, π.1 y) = s(v, π.1 v) := by
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · rfl
  · rw [Pairing.partner_partner]; exact Sym2.eq_swap

/-- The edges `{y, π y}` of the matching `π`. -/
noncomputable def edges (π : Pairing (Cube m)) : Finset (Sym2 (Cube m)) :=
  Finset.univ.image fun y => s(y, π.1 y)

lemma mem_edges {π : Pairing (Cube m)} {e : Sym2 (Cube m)} :
    e ∈ edges π ↔ ∃ y, s(y, π.1 y) = e := by
  simp [edges]

/-- A matching of `[2]^m` has `M / 2` edges. -/
lemma two_mul_card_edges (π : Pairing (Cube m)) : 2 * (edges π).card = 2 ^ m := by
  have h := Finset.card_eq_sum_card_image (fun y : Cube m => s(y, π.1 y)) Finset.univ
  have hfib : ∀ b ∈ (Finset.univ.image fun y : Cube m => s(y, π.1 y)),
      (Finset.univ.filter fun a : Cube m => s(a, π.1 a) = b).card = 2 := by
    intro b hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    have hset : (Finset.univ.filter fun a : Cube m => s(a, π.1 a) = s(y, π.1 y)) =
        {y, π.1 y} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ha
        have : a ∈ s(y, π.1 y) := ha ▸ Sym2.mem_mk_left a (π.1 a)
        exact Sym2.mem_iff.mp this
      · intro ha
        exact (edge_eq_of_mem π (Sym2.mem_iff.mpr ha)).symm
    rw [hset, Finset.card_pair (π.partner_ne y).symm]
  rw [Finset.sum_congr rfl hfib, Finset.card_univ, card_cube, Finset.sum_const,
    smul_eq_mul] at h
  unfold edges
  omega

/-- The valid edge sequences that list the edges of the matching `π`. -/
noncomputable def fiber (π : Pairing (Cube m)) : Finset (Fin (2 ^ m / 2) → Sym2 (Cube m)) := by
  classical
  exact (validSeqs m).filter fun xs => ∀ y : Cube m, ∃ j, xs j = s(y, π.1 y)

lemma mem_fiber {π : Pairing (Cube m)} {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} :
    xs ∈ fiber π ↔ IsEdgeSeq xs ∧ ∀ y : Cube m, ∃ j, xs j = s(y, π.1 y) := by
  simp [fiber, mem_validSeqs]

lemma fiber_mem_edges {π : Pairing (Cube m)} {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)}
    (hxs : xs ∈ fiber π) (j : Fin (2 ^ m / 2)) : xs j ∈ edges π := by
  obtain ⟨hv, hc⟩ := mem_fiber.mp hxs
  obtain ⟨v, hvj⟩ := sym2_exists_mem (xs j)
  obtain ⟨j', hj'⟩ := hc v
  have hvj' : v ∈ xs j' := hj' ▸ Sym2.mem_mk_left _ _
  have hjj := isEdgeSeq_eq_of_mem hv hvj hvj'
  subst hjj
  exact mem_edges.mpr ⟨v, hj'.symm⟩

/-- Every matching has exactly `(M/2)!` edge sequences: the orderings of its `M/2` edges. -/
lemma card_fiber (π : Pairing (Cube m)) : (fiber π).card = (2 ^ m / 2).factorial := by
  classical
  have hE : (edges π).card = 2 ^ m / 2 := by have := two_mul_card_edges π; omega
  have himg : fiber π = (Finset.univ : Finset (Fin (2 ^ m / 2) ↪ ↥(edges π))).image
      (fun e => fun j => ((e j : ↥(edges π)) : Sym2 (Cube m))) := by
    ext xs
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hxs
      have hinj := isEdgeSeq_injective (mem_fiber.mp hxs).1
      exact ⟨⟨fun j => ⟨xs j, fiber_mem_edges hxs j⟩,
        fun i j hij => hinj (congrArg Subtype.val hij)⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      rw [mem_fiber]
      have hmem : ∀ j, ∃ y, s(y, π.1 y) = (e j).1 := fun j => mem_edges.mp (e j).2
      refine ⟨And.intro ?_ ?_, ?_⟩
      · intro j hd
        obtain ⟨y, hy⟩ := hmem j
        have hd' : (s(y, π.1 y)).IsDiag := by rw [hy]; exact hd
        exact π.partner_ne y (Sym2.mk_isDiag_iff.mp hd').symm
      · intro i j hij v hvi hvj
        obtain ⟨y, hy⟩ := hmem i
        obtain ⟨y', hy'⟩ := hmem j
        have hvi' : v ∈ s(y, π.1 y) := by rw [hy]; exact hvi
        have hvj' : v ∈ s(y', π.1 y') := by rw [hy']; exact hvj
        have h1 : (e i).1 = s(v, π.1 v) := hy ▸ edge_eq_of_mem π hvi'
        have h2 : (e j).1 = s(v, π.1 v) := hy' ▸ edge_eq_of_mem π hvj'
        exact hij (e.injective (Subtype.ext (h1.trans h2.symm)))
      · intro y
        have hbij : Function.Bijective e :=
          (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp [hE]⟩
        obtain ⟨j, hj⟩ := hbij.2 ⟨s(y, π.1 y), mem_edges.mpr ⟨y, rfl⟩⟩
        exact ⟨j, congrArg Subtype.val hj⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_embedding_eq]
  · simp [hE, Nat.descFactorial_self]
  · intro e e' h
    apply DFunLike.ext
    intro j
    exact Subtype.ext (congrFun h j)

/-- A valid edge sequence lists the edges of at most one matching. -/
lemma fiber_disjoint {π π' : Pairing (Cube m)} (h : π ≠ π') :
    Disjoint (fiber π) (fiber π') := by
  rw [Finset.disjoint_left]
  intro xs h1 h2
  apply h
  obtain ⟨hv, hc⟩ := mem_fiber.mp h1
  obtain ⟨-, hc'⟩ := mem_fiber.mp h2
  apply Pairing.ext
  intro y
  obtain ⟨j, hj⟩ := hc y
  obtain ⟨j', hj'⟩ := hc' y
  have e1 : y ∈ xs j := hj ▸ Sym2.mem_mk_left _ _
  have e2 : y ∈ xs j' := hj' ▸ Sym2.mem_mk_left _ _
  have hjj := isEdgeSeq_eq_of_mem hv e1 e2
  subst hjj
  exact Sym2.congr_right.mp (hj.symm.trans hj')

/-- A valid edge sequence lists the edges of some matching: its `M/2` disjoint edges cover all
`M` vertices. -/
lemma exists_fiber (hm : 1 ≤ m) {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)}
    (hxs : xs ∈ validSeqs m) : ∃ π : Pairing (Cube m), xs ∈ fiber π := by
  classical
  have hv := mem_validSeqs.mp hxs
  have hcover : ∀ y : Cube m, ∃ j, y ∈ xs j := by
    have hcard : (Finset.univ.biUnion fun j => (xs j).toFinset).card =
        Fintype.card (Cube m) := by
      rw [Finset.card_biUnion]
      · have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ m / 2))), (xs j).toFinset.card = 2 :=
          fun j _ => Sym2.card_toFinset_of_not_isDiag _ (hv.1 j)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, card_cube]
        have := two_mul_half hm
        omega
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro v h1 h2
        exact hv.2 i j hij v (Sym2.mem_toFinset.mp h1) (Sym2.mem_toFinset.mp h2)
    have huniv := Finset.eq_univ_of_card _ hcard
    intro y
    have hy : y ∈ Finset.univ.biUnion fun j => (xs j).toFinset := huniv ▸ Finset.mem_univ y
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hy
    exact ⟨j, Sym2.mem_toFinset.mp hj⟩
  choose J hJ using hcover
  set p : Cube m → Cube m := fun y => Sym2.Mem.other (hJ y) with hp
  have hspec : ∀ y, s(y, p y) = xs (J y) := fun y => Sym2.other_spec (hJ y)
  have hJp : ∀ y, J (p y) = J y := fun y =>
    isEdgeSeq_eq_of_mem hv (hJ (p y)) (Sym2.other_mem (hJ y))
  have hinv : Function.Involutive p := by
    intro y
    have h1 : s(p y, p (p y)) = s(p y, y) := by
      rw [hspec (p y), hJp, ← hspec y, Sym2.eq_swap]
    exact Sym2.congr_right.mp h1
  have hne : ∀ y, p y ≠ y := fun y => Sym2.other_ne (hv.1 (J y)) (hJ y)
  exact ⟨⟨hinv.toPerm p, hinv, hne⟩, mem_fiber.mpr ⟨hv, fun y => ⟨J y, (hspec y).symm⟩⟩⟩

lemma pairing_nonempty (hm : 1 ≤ m) : Nonempty (Pairing (Cube m)) := by
  let v : Cube m := Pi.single (⟨0, hm⟩ : Fin m) 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hm⟩
    simp [v] at this
  refine ⟨⟨Equiv.addRight v, ?_, ?_⟩⟩
  · intro y
    funext i
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · intro y h
    exact hv (by simpa using h)

/-- **Uniformity of the induced matching.** If an event `Q` on matchings forces the event `R` on
every edge sequence of the matching, then the probability of `Q` under the uniform law on
matchings is at most the probability of `R` under the uniform law on valid edge sequences. -/
lemma transfer (hm : 1 ≤ m) (Q : Pairing (Cube m) → Prop)
    (R : (Fin (2 ^ m / 2) → Sym2 (Cube m)) → Prop) [DecidablePred R]
    (hQR : ∀ π xs, xs ∈ fiber π → Q π → R xs) :
    (Nat.card {π : Pairing (Cube m) // Q π} : ℝ) / Nat.card (Pairing (Cube m)) ≤
      (((validSeqs m).filter R).card : ℝ) / (validSeqs m).card := by
  classical
  have hne : Nonempty (Pairing (Cube m)) := pairing_nonempty hm
  let _ : Fintype (Pairing (Cube m)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hKpos : 0 < (2 ^ m / 2).factorial := Nat.factorial_pos _
  have hcardA : ∀ A : Finset (Pairing (Cube m)),
      (A.biUnion fiber).card = A.card * (2 ^ m / 2).factorial := by
    intro A
    rw [Finset.card_biUnion (fun π _ π' _ h => fiber_disjoint h),
      Finset.sum_congr rfl (fun π _ => card_fiber π), Finset.sum_const, smul_eq_mul]
  have hall : (Finset.univ : Finset (Pairing (Cube m))).biUnion fiber = validSeqs m := by
    ext xs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, h⟩
      exact mem_validSeqs.mpr (mem_fiber.mp h).1
    · exact exists_fiber hm
  have hsub : (Finset.univ.filter Q).biUnion fiber ⊆ (validSeqs m).filter R := by
    intro xs hxs
    obtain ⟨π, hπ, hx⟩ := Finset.mem_biUnion.mp hxs
    exact Finset.mem_filter.mpr ⟨mem_validSeqs.mpr (mem_fiber.mp hx).1,
      hQR π xs hx (Finset.mem_filter.mp hπ).2⟩
  have h1 : (validSeqs m).card = Fintype.card (Pairing (Cube m)) * (2 ^ m / 2).factorial := by
    rw [← hall, hcardA, Finset.card_univ]
  have h2 : (Finset.univ.filter Q).card * (2 ^ m / 2).factorial ≤
      ((validSeqs m).filter R).card := by
    rw [← hcardA]; exact Finset.card_le_card hsub
  have hN : (0 : ℝ) < Fintype.card (Pairing (Cube m)) := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < ((2 ^ m / 2).factorial : ℝ) := by exact_mod_cast hKpos
  have h2' : ((Finset.univ.filter Q).card : ℝ) * ((2 ^ m / 2).factorial : ℝ) ≤
      (((validSeqs m).filter R).card : ℝ) := by exact_mod_cast h2
  rw [h1]
  push_cast
  rw [div_le_div_iff₀ hN (mul_pos hN hK)]
  nlinarith [mul_le_mul_of_nonneg_right h2' hN.le]

/-! ### The harmonic sum of the variance bounds -/

/-- `∑_{i ≤ M/2} c₀ / (M - 2(i - 1)) = (c₀ / 2) · H_{M/2} ≤ (c₀ / 2)(1 + log M)`. -/
lemma sum_var_bounds (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (hm : 1 ≤ m) :
    0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), c₀ / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) ∧
    ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), c₀ / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) ≤
      c₀ / 2 * (1 + Real.log ((2 : ℝ) ^ m)) := by
  have h2K : 2 * (2 ^ m / 2) = 2 ^ m := two_mul_half hm
  have hR : (2 : ℝ) ^ m = 2 * ((2 ^ m / 2 : ℕ) : ℝ) := by exact_mod_cast h2K.symm
  have hKpos : 1 ≤ 2 ^ m / 2 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), c₀ / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) =
      ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), c₀ / 2 * ((i : ℝ))⁻¹ := by
    refine Finset.sum_nbij' (fun a => 2 ^ m / 2 + 1 - a) (fun a => 2 ^ m / 2 + 1 - a)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha; omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hcast : ((2 ^ m / 2 + 1 - a : ℕ) : ℝ) = ((2 ^ m / 2 : ℕ) : ℝ) + 1 - a := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hle : (a : ℝ) ≤ ((2 ^ m / 2 : ℕ) : ℝ) := by exact_mod_cast ha.2
      have hpos : (0 : ℝ) < ((2 ^ m / 2 : ℕ) : ℝ) + 1 - a := by linarith
      have hden : 2 * ((2 ^ m / 2 : ℕ) : ℝ) - 2 * ((a : ℝ) - 1) =
          2 * (((2 ^ m / 2 : ℕ) : ℝ) + 1 - a) := by ring
      rw [hcast, hR, hden]
      field_simp
  have hharm : ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), ((i : ℝ))⁻¹ = ((harmonic (2 ^ m / 2) : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hsum, ← Finset.mul_sum]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity), ?_⟩
  rw [hharm]
  have h1 := harmonic_le_one_add_log (2 ^ m / 2)
  have h2 : Real.log ((2 ^ m / 2 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ m) := by
    apply Real.log_le_log (by exact_mod_cast hKpos)
    rw [hR]
    have : (0 : ℝ) ≤ ((2 ^ m / 2 : ℕ) : ℝ) := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RevisitXorClaim1

open RevisitXorClaim1 in
theorem solution :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ m : ℕ, 1 ≤ m → ∀ h : Cube m × Cube m → ZMod 2,
      ∀ t : ℝ, c₁ * Real.log ((2 : ℝ) ^ m) ≤ t →
        (Nat.card {π : Pairing (Cube m) // t / (2 : ℝ) ^ m ≤ corr h (mm π)} : ℝ) /
            Nat.card (Pairing (Cube m)) ≤ 2 * (2 : ℝ) ^ (-(c₂ * t)) := by
  obtain ⟨cB, hcB, hBV⟩ := bounded_variances_W
  obtain ⟨c₀, hc₀, hinc⟩ := lemma_6_increments
  refine ⟨9, 1 / (8 * cB * c₀), by norm_num, by positivity, ?_⟩
  intro m hm h t ht
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hM : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hL2 : Real.log 2 ≤ Real.log ((2 : ℝ) ^ m) := by
    apply Real.log_le_log (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have ht6 : 6 ≤ t := by nlinarith
  have hLt : Real.log ((2 : ℝ) ^ m) ≤ t := by nlinarith
  -- from matchings to edge sequences, and from `t ≤ W` to `E[W] + (t - 3) ≤ W`
  have step1 := transfer hm (fun π => t / (2 : ℝ) ^ m ≤ corr h (mm π))
    (fun xs => avg (validSeqs m) (W h) + (t - 3) ≤ W h xs) (by
      intro π xs hxs hQ
      obtain ⟨hv, hc⟩ := mem_fiber.mp hxs
      have e := eq_2 h π xs (mem_validSeqs.mpr hv) hc
      have hmean := lemma_6_mean m h
      have hQ' : t ≤ (2 : ℝ) ^ m * corr h (mm π) := by
        rwa [div_le_iff₀' hM] at hQ
      show avg (validSeqs m) (W h) + (t - 3) ≤ W h xs
      linarith)
  -- the method of bounded variances with `b = c₀` and `vᵢ = c₀ / (M - 2(i - 1))`
  have step2 := hBV m h c₀ (fun i => c₀ / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)))
    (fun ys hys i hi hiM => (hinc m h ys hys i hi hiM).1)
    (fun ys hys i hi hiM => (hinc m h ys hys i hi hiM).2) (t - 3) (by linarith)
  refine step1.trans (step2.trans ?_)
  obtain ⟨hS0, hS1⟩ := sum_var_bounds c₀ hc₀.le hm
  set S : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ m / 2), c₀ / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) with hS
  set D : ℝ := cB * S + cB * c₀ * (t - 3) with hD
  have hD0 : 0 < D := by
    have h1 : 0 ≤ cB * S := mul_nonneg hcB.le hS0
    have h2 : 0 < cB * c₀ * (t - 3) := by
      have : 0 < t - 3 := by linarith
      positivity
    linarith
  have hDle : D ≤ 2 * cB * c₀ * t := by
    have h1 : cB * S ≤ cB * (c₀ / 2 * (1 + Real.log ((2 : ℝ) ^ m))) :=
      mul_le_mul_of_nonneg_left hS1 hcB.le
    have hcc : 0 < cB * c₀ := mul_pos hcB hc₀
    have h3 : (1 + Real.log ((2 : ℝ) ^ m)) / 2 + (t - 3) ≤ 2 * t := by linarith
    have h4 : cB * (c₀ / 2 * (1 + Real.log ((2 : ℝ) ^ m))) + cB * c₀ * (t - 3) =
        cB * c₀ * ((1 + Real.log ((2 : ℝ) ^ m)) / 2 + (t - 3)) := by ring
    have h5 : cB * c₀ * ((1 + Real.log ((2 : ℝ) ^ m)) / 2 + (t - 3)) ≤ cB * c₀ * (2 * t) :=
      mul_le_mul_of_nonneg_left h3 hcc.le
    rw [hD]
    linarith
  have hc2 : 1 / (8 * cB * c₀) * (2 * cB * c₀) = 1 / 4 := by
    field_simp; ring
  have hX : Real.log 2 * (1 / (8 * cB * c₀) * t) * D ≤ (t - 3) ^ 2 := by
    have hc2pos : 0 < 1 / (8 * cB * c₀) := by positivity
    have h1 : Real.log 2 * (1 / (8 * cB * c₀) * t) * D ≤
        1 * (1 / (8 * cB * c₀) * t) * (2 * cB * c₀ * t) := by
      have ha : 0 ≤ 1 / (8 * cB * c₀) * t := by positivity
      have hb : Real.log 2 ≤ 1 := by linarith
      have hc : 0 ≤ Real.log 2 * (1 / (8 * cB * c₀) * t) := by positivity
      calc Real.log 2 * (1 / (8 * cB * c₀) * t) * D
          ≤ Real.log 2 * (1 / (8 * cB * c₀) * t) * (2 * cB * c₀ * t) :=
            mul_le_mul_of_nonneg_left hDle hc
        _ ≤ 1 * (1 / (8 * cB * c₀) * t) * (2 * cB * c₀ * t) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hb ha
    have h2 : 1 * (1 / (8 * cB * c₀) * t) * (2 * cB * c₀ * t) = t ^ 2 / 4 := by
      calc 1 * (1 / (8 * cB * c₀) * t) * (2 * cB * c₀ * t)
          = (1 / (8 * cB * c₀) * (2 * cB * c₀)) * t ^ 2 := by ring
        _ = t ^ 2 / 4 := by rw [hc2]; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 2) (by linarith : (0 : ℝ) ≤ t - 6)]
  have hexp : -(t - 3) ^ 2 / D ≤ Real.log 2 * -(1 / (8 * cB * c₀) * t) := by
    have h1 : Real.log 2 * (1 / (8 * cB * c₀) * t) ≤ (t - 3) ^ 2 / D := (le_div_iff₀ hD0).mpr hX
    rw [neg_div, mul_neg]
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
