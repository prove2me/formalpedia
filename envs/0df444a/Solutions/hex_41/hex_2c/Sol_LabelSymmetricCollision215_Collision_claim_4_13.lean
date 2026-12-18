-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.claim_4_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:14:04.866815+00:00
-- url     : https://prove2.me/submissions/b24a0779-2b1f-407b-a95e-018de2d8afbc

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace C413

attribute [local instance] Classical.propDecidable

lemma mat_apply' {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma mat_apply_fun {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := mat_apply' a v i

variable {M N : ℕ} [NeZero N]

/-- The database with values `y` on `I` (in increasing order) and empty elsewhere. -/
noncomputable def dbOf (I : Finset (Fin M)) (y : Tuple N I.card) : DB M N :=
  fun x => if h : x ∈ I then some (y ((I.orderIsoOfFin rfl).symm ⟨x, h⟩)) else none

lemma dbOf_emb (I : Finset (Fin M)) (y : Tuple N I.card) (j : Fin I.card) :
    dbOf I y (I.orderEmbOfFin rfl j) = some (y j) := by
  have hmem := I.orderEmbOfFin_mem rfl j
  simp only [dbOf, dif_pos hmem]
  congr 2
  have : (⟨I.orderEmbOfFin rfl j, hmem⟩ : I) = I.orderIsoOfFin rfl j := by
    apply Subtype.ext; rfl
  rw [this, OrderIso.symm_apply_apply]

lemma occupied_dbOf (I : Finset (Fin M)) (y : Tuple N I.card) : occupied (dbOf I y) = I := by
  ext x
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and, dbOf]
  by_cases h : x ∈ I <;> simp [h]

lemma eq_dbOf (I : Finset (Fin M)) (y : Tuple N I.card) (d : DB M N) (hocc : occupied d = I)
    (hv : ∀ j, d (I.orderEmbOfFin rfl j) = some (y j)) : d = dbOf I y := by
  funext x
  by_cases h : x ∈ I
  · obtain ⟨j, hj⟩ : ∃ j, I.orderEmbOfFin rfl j = x := by
      have : x ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h
      exact this
    rw [← hj, hv j, dbOf_emb]
  · have hx : d x = none := by
      by_contra hne
      have : x ∈ occupied d := by simp [occupied, hne]
      rw [hocc] at this; exact h this
    rw [hx]; simp [dbOf, h]

lemma dbOf_injective (I : Finset (Fin M)) : Function.Injective (dbOf (N := N) I) := by
  intro y y' h
  funext j
  have := congrFun h (I.orderEmbOfFin rfl j)
  rw [dbOf_emb, dbOf_emb] at this
  exact Option.some.inj this

/-- The tuple of values of a database occupied exactly on `I`. -/
noncomputable def tupOf (I : Finset (Fin M)) (d : DB M N) : Tuple N I.card :=
  fun j => (d (I.orderEmbOfFin rfl j)).getD 0

lemma dbOf_tupOf (I : Finset (Fin M)) (d : DB M N) (hocc : occupied d = I) :
    dbOf I (tupOf I d) = d := by
  symm
  refine eq_dbOf I _ d hocc fun j => ?_
  have hmem : I.orderEmbOfFin rfl j ∈ occupied d := by rw [hocc]; exact I.orderEmbOfFin_mem rfl j
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  simp only [tupOf]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hmem
  rw [hv]; rfl

/-- Sums over databases occupied exactly on `I` are sums over tuples. -/
lemma sum_sector (I : Finset (Fin M)) (F : DB M N → ℂ) :
    ∑ d : DB M N, (if occupied d = I then F d else 0) = ∑ y : Tuple N I.card, F (dbOf I y) := by
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun d : DB M N => occupied d = I) =
      Finset.univ.image (dbOf I) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨tupOf I d, dbOf_tupOf I d h⟩
    · rintro ⟨y, rfl⟩; exact occupied_dbOf I y
  rw [himg, Finset.sum_image fun y _ y' _ h => dbOf_injective I h]

lemma sectorMap_apply {W : Type} [Fintype W] (η : Reg M N W) (I : Finset (Fin M))
    (v : H (Reg M N W × DB M N)) (y : Tuple N I.card) :
    sectorMap η I v y = v (η, dbOf I y) := by
  unfold sectorMap
  rw [mat_apply_fun]
  rw [Finset.sum_eq_single (η, dbOf I y)]
  · rw [if_pos ⟨rfl, occupied_dbOf I y, fun j => dbOf_emb I y j⟩, one_mul]
  · rintro ⟨η', d⟩ _ hne
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2, h3⟩
    exact hne (Prod.ext h1 (eq_dbOf I y d h2 h3))
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sqrtN_ne (N : ℕ) [NeZero N] : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  exact_mod_cast this.ne'

lemma sqrtN_sq (N : ℕ) : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]; simp

/-- The Fourier sum `Σ_p F(z,p) conj F(z',p)`. -/

lemma swap_none_none (N : ℕ) [NeZero N] : swapCell N none none = 0 := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_none_some (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N none (some y) = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_some_none (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N (some y) none = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_some_some (N : ℕ) [NeZero N] (y y' : ZMod N) :
    swapCell N (some y) (some y') = (if y = y' then 1 else 0) - 1 / (N : ℂ) := by
  simp only [swapCell, emptyAmplitude, uniformAmplitude, Option.some.injEq, reduceCtorEq,
    if_false, mul_zero, sub_zero, add_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, sqrtN_sq]

lemma swap_sq (N : ℕ) [NeZero N] : swapCell N * swapCell N = 1 := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  rcases a with _ | y <;> rcases b with _ | y'
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_none, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, if_true]
    rw [div_mul_div_comm, one_mul, hs]; field_simp
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_some, zero_add,
      reduceCtorEq, if_false, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_none, mul_zero, swap_some_some, zero_add,
      reduceCtorEq, if_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_some, swap_some_some, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, hs]
    split_ifs <;> field_simp <;> ring

lemma compress_apply (M N : ℕ) (W : Type) [Fintype W] [NeZero N]
    (v : H (Reg M N W × Input M N)) (r : Reg M N W) (d : DB M N) :
    compress M N W v (r, d) = ∑ f : Input M N, (∏ x, compressCell N (d x) (f x)) * v (r, f) := by
  classical
  unfold compress
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]


lemma swap_real (N : ℕ) [NeZero N] (a b : Option (ZMod N)) : conj (swapCell N a b) = swapCell N a b := by
  simp [swapCell, emptyAmplitude, uniformAmplitude, apply_ite (starRingEnd ℂ), map_sub, map_add,
    map_mul, map_div₀, Complex.conj_ofReal]

lemma swap_symm (N : ℕ) [NeZero N] (a b : Option (ZMod N)) : swapCell N a b = swapCell N b a := by
  simp only [swapCell]
  by_cases h : a = b
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma swap_none_right (N : ℕ) [NeZero N] (a : Option (ZMod N)) :
    swapCell N a none = uniformAmplitude a := by
  rcases a with _ | y
  · rw [swap_none_none]; simp [uniformAmplitude]
  · rw [swap_some_none]; simp [uniformAmplitude]

/-- The cell kernel of `Comp Comp†`. -/
lemma cell_cc (N : ℕ) [NeZero N] (a b : Option (ZMod N)) :
    ∑ z, compressCell N a z * conj (compressCell N b z) =
      (if a = b then 1 else 0) - uniformAmplitude a * uniformAmplitude b := by
  have h := congrFun (congrFun (swap_sq N) a) b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] at h
  simp only [compressCell, swap_real]
  rw [← h, swap_none_right, swap_symm N none b, swap_none_right]
  simp_rw [swap_symm N _ b]
  ring


lemma compress_adjoint_apply {W : Type} [Fintype W] (w : H (Reg M N W × DB M N)) (r : Reg M N W)
    (f : Input M N) :
    (compress M N W).adjoint w (r, f) =
      ∑ d', conj (∏ x, compressCell N (d' x) (f x)) * w (r, d') := by
  set cm : Matrix (Reg M N W × DB M N) (Reg M N W × Input M N) ℂ :=
    Matrix.of (fun a b => if a.1 = b.1 then ∏ x, compressCell N (a.2 x) (b.2 x) else 0) with hcm
  have hc : compress M N W = mat cm := rfl
  have hadj : (compress M N W).adjoint = mat (Matrix.conjTranspose cm) := by
    rw [hc]
    unfold mat
    rw [← LinearMap.adjoint_toContinuousLinearMap]
    convert (congrArg LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint cm)).symm
  rw [hadj, mat_apply', Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hcm, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun d' _ => ?_
    simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun d' _ => ?_
    simp [hr']
  · intro h; exact absurd (Finset.mem_univ r) h

lemma cp_apply {W : Type} [Fintype W] (w : H (Reg M N W × DB M N)) (r : Reg M N W)
    (d : DB M N) :
    compressedProjection M N W w (r, d) = ∑ d', (∏ x, ((if d x = d' x then 1 else 0) -
      uniformAmplitude (d x) * uniformAmplitude (d' x))) * w (r, d') := by
  unfold compressedProjection
  rw [ContinuousLinearMap.comp_apply, compress_apply]
  simp only [compress_adjoint_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => ?_
  simp_rw [← cell_cc]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]


lemma inner_basis_left {ι : Type} [Fintype ι] (i : ι) (u : H ι) :
    inner ℂ (basis i) u = u i := by
  simp [basis, PiLp.inner_apply, Finset.sum_ite_eq']

lemma expand_basis {ι : Type} [Fintype ι] (u : H ι) : u = ∑ i, u i • basis i := by
  apply PiLp.ext; intro j
  simp [basis, Finset.sum_ite_eq']

lemma mem_orth_of_gen {ι : Type} [Fintype ι] (S : Set (H ι)) (u : H ι)
    (h : ∀ g ∈ S, inner ℂ g u = 0) : u ∈ (Submodule.span ℂ S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

lemma freeTensor_proj (s : ℕ) (v : H (Tuple N s)) :
    (freeTensor N s).starProjection v = mask (fun y : Tuple N s => Function.Injective y) v := by
  have hmask : ∀ (p : Tuple N s → Prop) (y : Tuple N s), mask p v y = if p y then v y else 0 := by
    intro p y
    unfold mask
    rw [mat_apply']
    simp [Matrix.diagonal_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [expand_basis (mask (fun y : Tuple N s => Function.Injective y) v)]
    refine Submodule.sum_mem _ fun y _ => ?_
    rw [hmask]
    by_cases hy : Function.Injective y
    · rw [if_pos hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
    · rw [if_neg hy, zero_smul]; exact Submodule.zero_mem _
  · refine mem_orth_of_gen _ _ fun g hg => ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := hg
    rw [inner_basis_left]
    simp only [PiLp.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]
    rw [hmask, if_pos hy, sub_self]

/-- The projection `(1 - J/N)^{⊗ s}`. -/
noncomputable def Pw (N s : ℕ) : Matrix (Tuple N s) (Tuple N s) ℂ :=
  fun y y' => ∏ j, ((if y j = y' j then 1 else 0) - 1 / (N : ℂ))

lemma zeroSum_iff (u : H (ZMod N)) : u ∈ zeroSum N ↔ ∑ z, u z = 0 := by
  unfold zeroSum
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have := congrArg (fun w : H Unit => w ()) h
    simp only [ContinuousLinearMap.coe_coe, mat_apply_fun] at this
    simp only [PiLp.zero_apply, WithLp.ofLp_zero, Pi.zero_apply] at this
    rw [← Finset.mul_sum] at this
    exact (mul_eq_zero.mp this).resolve_left (one_div_ne_zero (sqrtN_ne N))
  · intro h
    apply PiLp.ext; intro i
    simp only [ContinuousLinearMap.coe_coe, mat_apply_fun]
    rw [← Finset.mul_sum, h, mul_zero]; rfl

lemma Pw_prod (s : ℕ) (u : Fin s → H (ZMod N)) (hu : ∀ r, u r ∈ zeroSum N) (y : Tuple N s) :
    ∑ y', Pw N s y y' * ∏ r, u r (y' r) = ∏ r, u r (y r) := by
  simp only [Pw, ← Finset.prod_mul_distrib]
  rw [show (∑ y' : Tuple N s, ∏ x, ((if y x = y' x then (1 : ℂ) else 0) - 1 / (N : ℂ)) *
      (u x) (y' x)) = ∏ x, ∑ z : ZMod N, ((if y x = z then (1 : ℂ) else 0) - 1 / (N : ℂ)) *
      (u x) z from (Fintype.prod_sum (fun x (z : ZMod N) =>
        ((if y x = z then (1 : ℂ) else 0) - 1 / (N : ℂ)) * (u x) z)).symm]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, (zeroSum_iff _).mp (hu r), mul_zero, sub_zero]

lemma Pw_symm (s : ℕ) (y y' : Tuple N s) : Pw N s y y' = Pw N s y' y := by
  simp only [Pw]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : y j = y' j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma Pw_real (s : ℕ) (y y' : Tuple N s) : conj (Pw N s y y') = Pw N s y y' := by
  simp only [Pw, map_prod, map_sub, map_div₀, map_one, map_natCast, apply_ite (starRingEnd ℂ),
    map_zero]

lemma wTensor_proj (s : ℕ) (v : H (Tuple N s)) :
    (wTensor N s).starProjection v = mat (Pw N s) v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · -- `Pw v` is a combination of product vectors
    let g : Tuple N s → H (Tuple N s) := fun y' => WithLp.toLp 2 (fun y => ∏ j,
      (WithLp.toLp 2 (fun z : ZMod N => (if z = y' j then 1 else 0) - 1 / (N : ℂ)) : H (ZMod N))
        (y j))
    have hg : ∀ y', g y' ∈ wTensor N s := by
      intro y'
      refine Submodule.subset_span ⟨fun j => WithLp.toLp 2 (fun z : ZMod N =>
        (if z = y' j then 1 else 0) - 1 / (N : ℂ)), fun j => ?_, rfl⟩
      rw [zeroSum_iff]
      simp only [WithLp.ofLp_toLp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp; ring
    have he : mat (Pw N s) v = ∑ y', v y' • g y' := by
      apply PiLp.ext; intro y
      rw [mat_apply']
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g,
        WithLp.ofLp_toLp, Pw]
      refine Finset.sum_congr rfl fun y' _ => ?_
      ring
    rw [he]
    exact Submodule.sum_mem _ fun y' _ => Submodule.smul_mem _ _ (hg y')
  · refine mem_orth_of_gen _ _ fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    rw [inner_sub_right, sub_eq_zero]
    simp only [PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply, mat_apply']
    have key : ∀ y' : Tuple N s, ∑ y, (starRingEnd ℂ) (∏ r, u r (y r)) * Pw N s y y' =
        (starRingEnd ℂ) (∏ r, u r (y' r)) := by
      intro y'
      rw [← Pw_prod s u hu y', map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Pw_real, Pw_symm, mul_comm]
    symm
    calc ∑ y, (∑ y', Pw N s y y' * v y') * (starRingEnd ℂ) (∏ r, u r (y r))
        = ∑ y', (∑ y, (starRingEnd ℂ) (∏ r, u r (y r)) * Pw N s y y') * v y' := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = ∑ y', v y' * (starRingEnd ℂ) (∏ r, u r (y' r)) := by
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [key, mul_comm]


lemma mask_apply' {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) (a : ι) :
    mask p v a = if p a then v a else 0 := by
  unfold mask
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

lemma mem_I_emb (I : Finset (Fin M)) (x : Fin M) (hx : x ∈ I) :
    ∃ j, I.orderEmbOfFin rfl j = x := by
  have : x ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact this

lemma prod_over_I (I : Finset (Fin M)) (g : Fin M → ℂ) :
    ∏ x ∈ I, g x = ∏ j : Fin I.card, g (I.orderEmbOfFin rfl j) := by
  rw [← Finset.prod_coe_sort I]
  exact (Equiv.prod_comp (I.orderIsoOfFin rfl).toEquiv (fun x : I => g x)).symm

lemma prod_K (I : Finset (Fin M)) (y y' : Tuple N I.card) :
    ∏ x, ((if dbOf I y x = dbOf I y' x then (1 : ℂ) else 0) -
      uniformAmplitude (dbOf I y x) * uniformAmplitude (dbOf I y' x)) = Pw N I.card y y' := by
  rw [← Finset.prod_mul_prod_compl I, prod_over_I]
  have hout : ∏ x ∈ Iᶜ, ((if dbOf I y x = dbOf I y' x then (1 : ℂ) else 0) -
      uniformAmplitude (dbOf I y x) * uniformAmplitude (dbOf I y' x)) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    have hx' : x ∉ I := Finset.mem_compl.mp hx
    simp [dbOf, hx', uniformAmplitude]
  rw [hout, mul_one]
  unfold Pw
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dbOf_emb, dbOf_emb]
  simp only [Option.some.injEq, uniformAmplitude, reduceCtorEq, if_false]
  rw [div_mul_div_comm, one_mul, sqrtN_sq]

lemma collision_dbOf (I : Finset (Fin M)) (y : Tuple N I.card) :
    HasCollision (dbOf I y) ↔ ¬ Function.Injective y := by
  constructor
  · rintro ⟨x₁, x₂, z, hlt, h1, h2⟩ hinj
    have hx₁ : x₁ ∈ I := by
      by_contra h; simp [dbOf, h] at h1
    have hx₂ : x₂ ∈ I := by
      by_contra h; simp [dbOf, h] at h2
    obtain ⟨j₁, rfl⟩ := mem_I_emb I x₁ hx₁
    obtain ⟨j₂, rfl⟩ := mem_I_emb I x₂ hx₂
    rw [dbOf_emb] at h1 h2
    have : y j₁ = y j₂ := by rw [Option.some.inj h1, Option.some.inj h2]
    have := hinj this
    rw [this] at hlt
    exact lt_irrefl _ hlt
  · intro hni
    rw [Function.Injective] at hni
    push_neg at hni
    obtain ⟨j₁, j₂, heq, hne⟩ := hni
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, _, y j₁, (I.orderEmbOfFin rfl).strictMono hlt, dbOf_emb I y j₁,
        by rw [dbOf_emb, heq]⟩
    · exact ⟨_, _, y j₂, (I.orderEmbOfFin rfl).strictMono hlt, dbOf_emb I y j₂,
        by rw [dbOf_emb, heq]⟩

end C413

open C413 in
theorem solution {M N : ℕ} {W : Type} [Fintype W] [NeZero N] (hM : 0 < M)
    (η : Reg M N W) (I : Finset (Fin M)) :
    (sectorMap η I).comp ((compressedProjection M N W).comp (sectorProjection η I)) =
      (wTensor N I.card).starProjection.comp ((sectorMap η I).comp (sectorProjection η I)) ∧
    (sectorMap η I).comp ((freeProjection M N W).comp (sectorProjection η I)) =
      (freeTensor N I.card).starProjection.comp ((sectorMap η I).comp (sectorProjection η I)) := by
  classical
  constructor
  · ext1 v
    apply PiLp.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply]
    rw [sectorMap_apply, cp_apply, wTensor_proj, mat_apply']
    simp only [sectorMap_apply]
    unfold sectorProjection
    simp only [mask_apply', true_and, mul_ite, mul_zero]
    rw [sum_sector]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [if_pos (occupied_dbOf I y'), prod_K]
  · ext1 v
    apply PiLp.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply]
    rw [sectorMap_apply, freeTensor_proj]
    unfold freeProjection sectorProjection
    rw [mask_apply', mask_apply', mask_apply', sectorMap_apply, mask_apply']
    simp only [true_and, occupied_dbOf, if_true]
    rw [collision_dbOf]
    by_cases h : Function.Injective y <;> simp [h]
