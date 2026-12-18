-- Prove2me | solution 1 for GradDynFPA.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:58:53.091606+00:00
-- url     : https://prove2.me/submissions/4c9455c4-d2b7-493d-a893-9d42c1e1564f

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential

open GradDynFPA Finset

namespace D2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-! ### Multilinear sums -/

noncomputable def Phi {B : ι → Type*} [∀ i, Fintype (B i)] (w : (∀ j, B j) → ℝ) (F : Profile B) : ℝ :=
  ∑ a : (∀ j, B j), (∏ j, F j (a j)) * w a

noncomputable def pure {α : Type*} [DecidableEq α] (b : α) : α → ℝ := fun c => if c = b then 1 else 0

lemma sum_prod_eq {B : ι → Type*} [∀ i, Fintype (B i)] (F : Profile B) :
    ∑ a : (∀ j, B j), ∏ j, F j (a j) = ∏ j, ∑ b, F j b := by
  rw [Finset.prod_univ_sum]; simp

lemma utilGrad_eq_Phi {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (u : ι → (∀ i, B i) → ℝ) (i : ι) (x : Profile B) (ai : B i) :
    utilGrad u i x ai = Phi (u i) (Function.update x i (pure ai)) := by
  unfold Phi utilGrad
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ j ∈ univ.erase i, Function.update x i (pure ai) j (a j) =
      ∏ j ∈ univ.erase i, x j (a j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self, pure]
  split_ifs <;> simp

/-- Restricting a multilinear sum to profiles supported on `S`. -/
lemma Phi_sub (S : ∀ i, Finset (A i)) (w : (∀ j, A j) → ℝ) (F : Profile A)
    (hF : ∀ j a, a ∉ S j → F j a = 0) :
    Phi w F = Phi (fun b : (∀ j, {a // a ∈ S j}) => w (fun j => (b j).1))
      (fun j (b : {a // a ∈ S j}) => F j b.1) := by
  classical
  unfold Phi
  let emb : (∀ j, {a // a ∈ S j}) ↪ (∀ j, A j) :=
    ⟨fun b j => (b j).1, fun b b' h => by funext j; exact Subtype.ext (congrFun h j)⟩
  have himg : ∑ a : (∀ j, A j), (∏ j, F j (a j)) * w a =
      ∑ a ∈ univ.map emb, (∏ j, F j (a j)) * w a := by
    symm; apply sum_subset (subset_univ _)
    intro a _ ha
    have : ∃ j, a j ∉ S j := by
      by_contra hcon; push Not at hcon
      exact ha (mem_map.2 ⟨fun j => ⟨a j, hcon j⟩, mem_univ _, rfl⟩)
    obtain ⟨j, hj⟩ := this
    rw [prod_eq_zero (mem_univ j) (hF j _ hj), zero_mul]
  rw [himg, sum_map]
  rfl

lemma sum_abs_simplex {α : Type*} [Fintype α] {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ b, |y b| = 1 := by
  rw [← hy.2]; exact sum_congr rfl fun b _ => abs_of_nonneg (hy.1 b)

/-! ### Padding -/

lemma pad_mem (S : ∀ i, Finset (A i)) {y : Profile (fun i => {a // a ∈ S i})}
    (hy : y ∈ mixedProfiles (fun i => {a // a ∈ S i})) : pad S y ∈ mixedProfiles A := by
  intro i
  refine ⟨fun a => ?_, ?_⟩
  · simp only [pad]; split_ifs with h
    · exact (hy i).1 _
    · exact le_rfl
  · rw [← (hy i).2]
    have : ∑ a, pad S y i a = ∑ a ∈ S i, pad S y i a := by
      symm; apply sum_subset (subset_univ _); intro a _ ha; simp [pad, ha]
    rw [this, ← Finset.sum_coe_sort (S i)]
    exact sum_congr rfl fun b _ => by simp [pad]

lemma pad_zero (S : ∀ i, Finset (A i)) (y : Profile (fun i => {a // a ∈ S i})) :
    ∀ i, ∀ a ∉ S i, pad S y i a = 0 := fun i a ha => by simp [pad, ha]

lemma pad_val (S : ∀ i, Finset (A i)) (y : Profile (fun i => {a // a ∈ S i})) (i : ι)
    (b : {a // a ∈ S i}) : pad S y i b.1 = y i b := by simp [pad]

lemma pad_add_smul (S : ∀ i, Finset (A i)) (y z : Profile (fun i => {a // a ∈ S i})) (t : ℝ) :
    pad S (y + t • z) = pad S y + t • pad S z := by
  funext i a; simp only [pad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- utility gradients of the subgame are those of the game at padded profiles -/
lemma utilGrad_pad (u : ι → (∀ i, A i) → ℝ) (S : ∀ i, Finset (A i))
    (y : Profile (fun i => {a // a ∈ S i})) (i : ι) (b : {a // a ∈ S i}) :
    utilGrad u i (pad S y) b.1 = utilGrad (subUtil u S) i y b := by
  rw [utilGrad_eq_Phi, utilGrad_eq_Phi]
  have hF : ∀ j a, a ∉ S j → Function.update (pad S y) i (pure b.1) j a = 0 := by
    intro j a ha
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, pure]
      rw [if_neg]; intro h; exact ha (h ▸ b.2)
    · rw [Function.update_of_ne hj]; exact pad_zero S y j a ha
  rw [Phi_sub S _ _ hF]
  unfold Phi subUtil
  refine sum_congr rfl fun c _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  beta_reduce
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self, pure]
    by_cases h : c j = b
    · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
  · simp only [Function.update_of_ne hj, pad_val]

/-! ### Tangent vectors have zero sums -/

lemma tc_sum_zero {B : ι → Type*} [∀ i, Fintype (B i)] {y v : Profile B}
    (hv : v ∈ tangentCone (mixedProfiles B) y) (hy : y ∈ mixedProfiles B) (i : ι) :
    ∑ a, v i a = 0 := by
  have hcont : Continuous (fun v : Profile B => ∑ a, v i a) := by fun_prop
  have hclosed : IsClosed {v : Profile B | ∑ a, v i a = 0} := isClosed_eq hcont continuous_const
  refine closure_minimal ?_ hclosed hv
  rintro _ ⟨y', hy', γ, _, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sum,
    sum_sub_distrib, (hy' i).2, (hy i).2, sub_self, mul_zero]

/-! ### Generic facts -/

lemma profile_decomp {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (z : Profile B) :
    z = ∑ i, ∑ a, z i a • (Pi.single i (Pi.single a (1:ℝ)) : Profile B) := by
  funext j b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Pi.single_apply, hab.symm]
    · simp
  · intro i _ hij
    apply sum_eq_zero
    intro a _
    simp [Pi.single_apply, hij.symm]
  · simp

lemma fderiv_expand {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (h : Profile B → ℝ) (y z : Profile B) :
    fderiv ℝ h y z = ∑ i, ∑ a, pgrad h y i a * z i a := by
  conv_lhs => rw [profile_decomp z]
  simp only [map_sum, map_smul, smul_eq_mul, pgrad]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  ring

lemma mem_update_pure {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {y : Profile B} (hy : y ∈ mixedProfiles B) (i : ι) (b : B i) :
    Function.update y i (pure b) ∈ mixedProfiles B := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]
    refine ⟨fun c => by simp only [pure]; split_ifs <;> norm_num, ?_⟩
    simp [pure]
  · rw [Function.update_of_ne hj]; exact hy j

lemma convex_mixed {B : ι → Type*} [∀ i, Fintype (B i)] : Convex ℝ (mixedProfiles B) := by
  have : mixedProfiles B = Set.univ.pi (fun i => stdSimplex ℝ (B i)) := by
    ext x; simp [mixedProfiles]
  rw [this]; exact convex_pi fun i _ => convex_stdSimplex ℝ (B i)

/-! ### Matching gradients at padded points -/

section Match

variable (S : ∀ i, Finset (A i)) (h : Profile (fun i => {a // a ∈ S i}) → ℝ)
  (hh : Profile A → ℝ)

lemma dir_eq (hext : ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S i}), hh (pad S y) = h y)
    {y z : Profile (fun i => {a // a ∈ S i})} (hy : y ∈ mixedProfiles _)
    (hz : z ∈ mixedProfiles _) (hd : DifferentiableAt ℝ h y)
    (hdd : DifferentiableAt ℝ hh (pad S y)) :
    fderiv ℝ h y (z - y) = fderiv ℝ hh (pad S y) (pad S (z - y)) := by
  set d := z - y
  have h1 : HasDerivAt (fun t : ℝ => h (y + t • d)) (fderiv ℝ h y d) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add y
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => hh (pad S y + t • pad S d)) (fderiv ℝ hh (pad S y) (pad S d)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => pad S y + t • pad S d) (pad S d) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (pad S d)).const_add (pad S y)
    exact hdd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have heq : Set.EqOn (fun t : ℝ => hh (pad S y + t • pad S d)) (fun t : ℝ => h (y + t • d))
      (Set.Icc 0 1) := by
    intro t ht
    simp only
    rw [← pad_add_smul]
    apply hext
    have : y + t • d = (1 - t) • y + t • z := by
      simp only [d, smul_sub]; module
    rw [this]
    exact convex_mixed hy hz (by linarith [ht.2]) ht.1 (by ring)
  have h2' := h2.hasDerivWithinAt (s := Set.Icc 0 1)
  have h1' : HasDerivWithinAt (fun t : ℝ => hh (pad S y + t • pad S d)) (fderiv ℝ h y d)
      (Set.Icc 0 1) 0 :=
    h1.hasDerivWithinAt.congr heq (heq (Set.left_mem_Icc.2 zero_le_one))
  exact (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.2 zero_le_one)).eq_deriv _ h1' h2'

lemma sum_sub (i : ι) (f : A i → ℝ) (hf : ∀ a ∉ S i, f a = 0) :
    ∑ a, f a = ∑ b : {a // a ∈ S i}, f b.1 := by
  rw [← sum_subset (subset_univ (S i)) (fun a _ ha => hf a ha), ← Finset.sum_coe_sort (S i)]

lemma sum_pad_mul (w : Profile (fun i => {a // a ∈ S i})) (i : ι) (f : A i → ℝ) :
    ∑ a, f a * pad S w i a = ∑ b, f b.1 * w i b := by
  rw [sum_sub S i _ (fun a ha => by rw [pad_zero S w i a ha, mul_zero])]
  exact sum_congr rfl fun b _ => by rw [pad_val]

lemma grad_eq (hext : ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S i}), hh (pad S y) = h y)
    (hne : ∀ i, Nonempty {a // a ∈ S i})
    {y : Profile (fun i => {a // a ∈ S i})} (hy : y ∈ mixedProfiles _)
    (htanh : IsTangentialP h) (htan : IsTangentialP hh)
    (hz0 : ∀ i, ∀ a ∉ S i, pgrad hh (pad S y) i a = 0) (i : ι) (b : {a // a ∈ S i}) :
    pgrad hh (pad S y) i b.1 = pgrad h y i b := by
  have hpy := pad_mem S hy
  set G : Profile (fun i => {a // a ∈ S i}) := fun i b => pgrad hh (pad S y) i b.1 with hG
  set v : Profile (fun i => {a // a ∈ S i}) := fun i b => pgrad h y i b - G i b with hv
  have hexp : ∀ z ∈ mixedProfiles (fun i => {a // a ∈ S i}),
      ∑ j, ∑ c, v j c * (z - y) j c = 0 := by
    intro z hz
    have := dir_eq S h hh hext hy hz (htanh y hy).1 (htan _ hpy).1
    rw [fderiv_expand, fderiv_expand] at this
    simp only [sum_pad_mul] at this
    simp only [hv, sub_mul, sum_sub_distrib, hG]
    rw [this, sub_self]
  have hsum1 : ∀ j, ∑ c, pgrad h y j c = 0 := fun j => tc_sum_zero (htanh y hy).2 hy j
  have hsum2 : ∀ j, ∑ c, G j c = 0 := fun j => by
    rw [← sum_sub S j _ (hz0 j)]; exact tc_sum_zero (htan _ hpy).2 hpy j
  have hconst : ∀ c, v i c = ∑ e, v i e * y i e := by
    intro c
    have := hexp _ (mem_update_pure hy i c)
    rw [sum_eq_single i (fun j _ hj => by
      simp [Function.update_of_ne hj])  (by simp)] at this
    simp only [Pi.sub_apply, Function.update_self, mul_sub, sum_sub_distrib, pure, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    linarith
  have hK : ∑ e, v i e * y i e = 0 := by
    have h0 : ∑ c, v i c = 0 := by
      simp only [hv, sum_sub_distrib, hsum1, hsum2, sub_self]
    rw [sum_congr rfl (fun c _ => hconst c), sum_const, nsmul_eq_mul] at h0
    have hc : (0:ℝ) < Fintype.card {a // a ∈ S i} := by
      have := hne i; exact_mod_cast Fintype.card_pos
    rw [card_univ] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  have := hconst b
  rw [hK] at this
  simp only [hv, hG] at this
  linarith

end Match

lemma rate_pad (u : ι → (∀ i, A i) → ℝ) (S : ∀ i, Finset (A i))
    (h : Profile (fun i => {a // a ∈ S i}) → ℝ) (hh : Profile A → ℝ)
    (hext : ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S i}), hh (pad S y) = h y)
    (hne : ∀ i, Nonempty {a // a ∈ S i})
    {y : Profile (fun i => {a // a ∈ S i})} (hy : y ∈ mixedProfiles _)
    (htanh : IsTangentialP h) (htan : IsTangentialP hh)
    (hz0 : ∀ i, ∀ a ∉ S i, pgrad hh (pad S y) i a = 0) :
    rate u hh (pad S y) = rate (subUtil u S) h y := by
  unfold rate
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub S i _ (fun a ha => by rw [hz0 i a ha, zero_mul])]
  refine sum_congr rfl fun b _ => ?_
  rw [grad_eq S h hh hext hne hy htanh htan hz0 i b, utilGrad_pad]

/-! ### Probabilities -/

lemma elim_eq {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (E : ∀ i, Finset (B i)) {x : Profile B}
    (hx : x ∈ mixedProfiles B) :
    elimMass E x = 1 - ∏ i, ∑ b, (if b ∈ E i then 0 else x i b) := by
  unfold elimMass
  have hI : ∀ a : (∀ j, B j), (if ∃ i, a i ∈ E i then (1:ℝ) else 0) =
      1 - ∏ i, (if a i ∈ E i then (0:ℝ) else 1) := by
    intro a
    by_cases h : ∃ i, a i ∈ E i
    · obtain ⟨i, hi⟩ := h
      have h0 : ∏ j, (if a j ∈ E j then (0:ℝ) else 1) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      rw [if_pos ⟨i, hi⟩, h0]; ring
    · push Not at h
      rw [if_neg (by push Not; exact h), prod_eq_one (fun i _ => if_neg (h i))]; ring
  simp only [hI, mul_sub, mul_one, sum_sub_distrib]
  have h1 : ∑ a : (∀ j, B j), ∏ j, x j (a j) = 1 := by
    rw [sum_prod_eq]; exact prod_eq_one fun i _ => (hx i).2
  rw [h1, ← sum_prod_eq (fun i b => if b ∈ E i then 0 else x i b)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma marginal (x : Profile A) (hx : x ∈ mixedProfiles A) (S : ∀ i, Finset (A i)) (i : ι) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) * (if a i ∉ S i then 1 else 0) =
      ∑ c, (if c ∉ S i then x i c else 0) := by
  set F : Profile A := Function.update x i (fun c => if c ∉ S i then x i c else 0)
  have hF : ∀ a : (∀ j, A j), (∏ j, x j (a j)) * (if a i ∉ S i then 1 else 0) =
      ∏ j, F j (a j) := by
    intro a
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => F j (a j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, F j (a j) = ∏ j ∈ univ.erase i, x j (a j) :=
      prod_congr rfl fun j hj => by simp only [F]; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this]; simp only [F, Function.update_self]
    split_ifs <;> ring
  simp only [hF]
  rw [sum_prod_eq, Fintype.prod_eq_single i]
  · simp [F]
  · intro j hj; simp only [F]; rw [Function.update_of_ne hj]; exact (hx j).2

lemma sq_le_sum_abs {α : Type*} [Fintype α] (f : α → ℝ) : ∑ a, f a ^ 2 ≤ (∑ a, |f a|) ^ 2 := by
  calc ∑ a, f a ^ 2 = ∑ a, |f a| ^ 2 := sum_congr rfl fun a _ => (sq_abs _).symm
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg _

lemma pl2_le_l1 (v : Profile A) : pl2 v ≤ ∑ i, ∑ a, |v i a| := by
  unfold pl2
  rw [Real.sqrt_le_left (sum_nonneg fun i _ => sum_nonneg fun a _ => abs_nonneg _)]
  calc ∑ i, ∑ a, v i a ^ 2 ≤ ∑ i, (∑ a, |v i a|) ^ 2 :=
        sum_le_sum fun i _ => sq_le_sum_abs _
    _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => sum_nonneg fun a _ => abs_nonneg _

end D2

open D2 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (S E : ∀ i, Finset (A i)) (h : Profile (fun i => {a // a ∈ S i}) → ℝ)
    (hh : Profile A → ℝ)
    (hES : ∀ i, E i ⊆ S i)
    (helim : EliminatesViaPotential (subUtil u S)
      (fun i => univ.filter (fun b : {a // a ∈ S i} => b.1 ∈ E i)) h)
    (hext : ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S i}), hh (pad S y) = h y)
    (hlip : LipschitzDifferentiableP hh) (htan : IsTangentialP hh)
    (hzero : ∀ x ∈ mixedProfiles A, (∀ i, ∀ a ∉ S i, x i a = 0) →
      ∀ i, ∀ a ∉ S i, pgrad hh x i a = 0)
    (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
      |rate u hh x - rate u hh y| ≤ W * pl2 (x - y)) :
    ∀ x ∈ mixedProfiles A,
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
          ((if ∃ i, a i ∈ E i then 1 else 0) - ∑ i, 2 * W * (if a i ∉ S i then 1 else 0)) ≤
        rate u hh x := by
  intro x hx
  obtain ⟨hsub, -, -, htanh, hly⟩ := helim
  have hne : ∀ i, Nonempty {a // a ∈ S i} := fun i => by
    obtain ⟨b, -, -⟩ := exists_of_ssubset (hsub i); exact ⟨b⟩
  let e : ∀ i, {a // a ∈ S i} := fun i => Classical.choice (hne i)
  set m : ι → ℝ := fun i => ∑ c, (if c ∉ S i then x i c else 0) with hm
  have hm0 : ∀ i, 0 ≤ m i := fun i => sum_nonneg fun c _ => by
    split_ifs <;> first | exact (hx i).1 c | exact le_rfl
  have hmS : ∀ i, ∑ b : {a // a ∈ S i}, x i b.1 + m i = 1 := by
    intro i
    rw [← (hx i).2, Finset.sum_coe_sort (S i) (x i), hm]
    have h1 : ∑ c, (if c ∈ S i then x i c else 0) = ∑ c ∈ S i, x i c := by
      rw [sum_ite_mem, univ_inter]
    show _ + ∑ c, _ = _
    rw [← h1, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp_all
  set y : Profile (fun i => {a // a ∈ S i}) :=
    fun i b => x i b.1 + (if b = e i then m i else 0) with hydef
  have hy : y ∈ mixedProfiles (fun i => {a // a ∈ S i}) := by
    intro i
    refine ⟨fun b => add_nonneg ((hx i).1 _) (by split_ifs; exacts [hm0 i, le_rfl]), ?_⟩
    simp only [hydef, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    exact hmS i
  have hpy := pad_mem S hy
  have hz0 := hzero _ hpy (pad_zero S y)
  have hrate := rate_pad u S h hh hext hne hy htanh htan hz0
  have hly' := hly y hy
  have hWx := hW x hx _ hpy
  -- distance
  have hdist : pl2 (x - pad S y) ≤ 2 * ∑ i, m i := by
    refine (pl2_le_l1 _).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ a, |(x - pad S y) i a| =
        (if a ∉ S i then x i a else 0) + (if ha : a ∈ S i then (if (⟨a, ha⟩ : {a // a ∈ S i}) = e i then m i else 0) else 0) := by
      intro a
      simp only [Pi.sub_apply, pad, hydef]
      by_cases ha : a ∈ S i
      · simp only [ha, not_true_eq_false, if_false, dif_pos, zero_add, sub_add_cancel_left, abs_neg]
        split_ifs
        · exact abs_of_nonneg (hm0 i)
        · simp
      · simp only [ha, not_false_eq_true, if_true, dif_neg, sub_zero, add_zero]
        exact abs_of_nonneg ((hx i).1 a)
    simp only [this, sum_add_distrib]
    rw [sum_sub S i (fun a => if ha : a ∈ S i then (if (⟨a, ha⟩ : {a // a ∈ S i}) = e i then m i else 0) else 0)
      (fun a ha => dif_neg ha)]
    have hs : ∑ b : {a // a ∈ S i}, (if h : b.1 ∈ S i then
        (if (⟨b.1, h⟩ : {a // a ∈ S i}) = e i then m i else 0) else 0) = m i := by
      rw [sum_congr rfl (fun b _ => dif_pos b.2)]; simp
    rw [hs]
    show m i + m i = 2 * m i
    ring
  -- monotonicity of the elimination probability
  have hmono : elimMass E x ≤ elimMass (fun i => univ.filter (fun b : {a // a ∈ S i} => b.1 ∈ E i)) y := by
    rw [elim_eq _ hx, elim_eq _ hy]
    apply sub_le_sub_left
    apply prod_le_prod
    · intro i _; exact sum_nonneg fun b _ => by split_ifs; exacts [le_rfl, (hy i).1 b]
    intro i _
    have hx2 : ∑ a, (if a ∈ E i then 0 else x i a) =
        ∑ b : {a // a ∈ S i}, (if b.1 ∈ E i then 0 else x i b.1) + m i := by
      have : ∀ a, (if a ∈ E i then 0 else x i a) =
          (if a ∈ S i then (if a ∈ E i then 0 else x i a) else 0) + (if a ∉ S i then x i a else 0) := by
        intro a
        by_cases ha : a ∈ S i
        · simp [ha]
        · have : a ∉ E i := fun h' => ha (hES i h')
          simp [ha, this]
      rw [sum_congr rfl (fun a _ => this a), sum_add_distrib,
        sum_sub S i _ (fun a ha => if_neg ha)]
      congr 1
      exact sum_congr rfl fun b _ => if_pos b.2
    rw [hx2]
    simp only [mem_filter, mem_univ, true_and, hydef]
    have : ∀ b : {a // a ∈ S i}, (if b.1 ∈ E i then 0 else x i b.1 + (if b = e i then m i else 0)) ≤
        (if b.1 ∈ E i then 0 else x i b.1) + (if b = e i then m i else 0) := by
      intro b; split_ifs <;> linarith [hm0 i]
    refine (sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_eq']; simp
  -- the left-hand side
  have hLHS : ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
          ((if ∃ i, a i ∈ E i then 1 else 0) - ∑ i, 2 * W * (if a i ∉ S i then 1 else 0)) =
      elimMass E x - 2 * W * ∑ i, m i := by
    unfold elimMass
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    show _ = 2 * W * (∑ c, (if c ∉ S i then x i c else 0))
    rw [← marginal x hx S i, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [hLHS]
  have h1 := (abs_le.1 hWx).1
  have h2 : W * pl2 (x - pad S y) ≤ W * (2 * ∑ i, m i) := mul_le_mul_of_nonneg_left hdist hW0
  unfold LyapunovCond at hly
  linarith
