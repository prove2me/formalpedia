-- Prove2me | solution 1 for MayersQKD.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:48:52.250643+00:00
-- url     : https://prove2.me/submissions/a178efa3-4e87-4075-9ec2-16d3feefa354

import Mathlib
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_28.hex_5d.Def_MayersQKD_transcript
import Definitions.hex_30.hex_45.Def_MayersQKD_HasSmallDistance

open MayersQKD MayersBC Matrix Classical
open scoped ComplexConjugate
set_option maxHeartbeats 700000

private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma orth (y : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) = if y = 0 then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, χ]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change y i ≠ 0 at hi
    simp_rw [chiDot]
    rw [← Fintype.prod_sum (fun j (b : Bit) => χ (b * y j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv (fun b => χ (b * y i)), Fin.sum_univ_two]
    change χ (0 * y i) + χ (1 * y i) = 0
    simp [χ, hi]

private lemma delta (y z : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) * χ (x ⬝ᵥ z) =
      if y = z then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  have eq : y + z = 0 ↔ y = z := by simp [funext_iff, CharTwo.add_eq_zero]
  simp_rw [← chiAdd, ← dotProduct_add, orth, eq]

variable {n N r m : ℕ}
private noncomputable def fiber (f : HashMatrix r m N) (l : Fin r ⊕ Fin m → Bit) :=
  Finset.univ.filter fun x : Bits N => f *ᵥ x = l

private lemma fiberFourier (f : HashMatrix r m N) (l : Fin r ⊕ Fin m → Bit) (z : Bits N) :
    (Fintype.card (Fin r ⊕ Fin m → Bit) : ℂ) * (∑ x ∈ fiber f l, χ (z ⬝ᵥ x)) =
    ∑ u : Fin r ⊕ Fin m → Bit, χ (u ⬝ᵥ l) * ∑ x : Bits N, χ (x ⬝ᵥ (u ᵥ* f + z)) := by
  unfold fiber
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (u : Fin r ⊕ Fin m → Bit) :
      χ (u ⬝ᵥ l) * χ (x ⬝ᵥ (u ᵥ* f + z)) =
        χ (u ⬝ᵥ (f *ᵥ x)) * χ (u ⬝ᵥ l) * χ (z ⬝ᵥ x) := by
    rw [dotProduct_comm x, add_dotProduct, chiAdd, dotProduct_mulVec]
    ring
  simp_rw [he, ← Finset.sum_mul, delta]
  split <;> simp

private lemma same (f : HashMatrix r m N) (l l' : Fin r ⊕ Fin m → Bit) (z : Bits N)
    (hz : ∀ u, u ≠ 0 → u ᵥ* f ≠ z) :
    ∑ x ∈ fiber f l, χ (z ⬝ᵥ x) = ∑ x ∈ fiber f l', χ (z ⬝ᵥ x) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin r ⊕ Fin m → Bit) : ℂ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α := Fin r ⊕ Fin m → Bit)).ne')
  rw [fiberFourier, fiberFourier]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u = 0
  · simp [h]
  have he : u ᵥ* f + z ≠ 0 := by
    intro hh
    apply hz u h
    funext i
    simpa only [Pi.add_apply,Pi.zero_apply,CharTwo.add_eq_zero] using congrFun hh i
  rw [orth, if_neg he, mul_zero, mul_zero]

private lemma weighted {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : HashMatrix r m N) (l l' : Fin r ⊕ Fin m → Bit) (a : I → Bits N) (v : I → H)
    (h : ∀ i j, v i ≠ 0 → v j ≠ 0 → ∀ u, u ≠ 0 → u ᵥ* f ≠ a i + a j) :
    let state := fun x : Bits N => ∑ i, χ (a i ⬝ᵥ x) • v i
    ∑ x ∈ fiber f l, ‖state x‖^2 = ∑ x ∈ fiber f l', ‖state x‖^2 := by
  intro state
  have he (s : Fin r ⊕ Fin m → Bit) :
      ∑ x ∈ fiber f s, inner ℂ (state x) (state x) =
        ∑ i, ∑ j, inner ℂ (v i) (v j) * ∑ x ∈ fiber f s, χ ((a i + a j) ⬝ᵥ x) := by
    have ex (x : Bits N) : inner ℂ (state x) (state x) =
        ∑ i, ∑ j, inner ℂ (v i) (v j) * χ ((a i + a j) ⬝ᵥ x) := by
      unfold state
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc (x : Bit) : conj (χ x) = χ x := chiStar x
      rw [inner_smul_left,inner_smul_right,hc,add_dotProduct,chiAdd]
      ring
    simp_rw [ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have eq : ∑ x ∈ fiber f l, inner ℂ (state x) (state x) =
      ∑ x ∈ fiber f l', inner ℂ (state x) (state x) := by
    rw [he,he]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    rw [same f l l' _ (h i j hi hj)]
  have hx (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum, hx] using congrArg Complex.re eq
private noncomputable def loc (E : Finset (Fin n)) (h : E.card = N) := (E.orderIsoOfFin h).toEquiv
private noncomputable def readE (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) : Bits N :=
  fun i => w (loc E h i)
private noncomputable def put (E : Finset (Fin n)) (h : E.card = N) (u : Bits n) (x : Bits N) : Bits n :=
  fun i => if hi : i ∈ E then x ((loc E h).symm ⟨i,hi⟩) else u i

private lemma readPut (E : Finset (Fin n)) (h : E.card = N) (u : Bits n) (x : Bits N) :
    readE E h (put E h u x) = x := by
  funext i
  simp [readE,put,(loc E h i).property]

private lemma putRead (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) :
    put E h (offBlock E w) (readE E h w) = w := by
  funext i; by_cases hi : i ∈ E <;> simp [put,readE,offBlock,hi]

private lemma restrictEq (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) :
    restrictTo N E w = readE E h w := by
  funext i; unfold restrictTo; rw [dif_pos h]; rfl

private lemma smallWeight (E : Finset (Fin n)) (h : E.card = N) (a b w : Bits n) :
    hammingNorm (readE E h a + readE E h b) ≤ posDist E a w + posDist E b w := by
  unfold hammingNorm posDist
  refine le_trans ?_ (Finset.card_union_le _ _)
  apply Finset.card_le_card_of_injOn (fun i => (loc E h i).val) _
    (Subtype.val_injective.comp (loc E h).injective).injOn
  intro i hi
  have ht := (Finset.mem_filter.mp hi).2
  simp only [Pi.add_apply,readE,ne_eq,CharTwo.add_eq_zero] at ht
  simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_filter,(loc E h i).property,true_and]
  by_cases ha : a (loc E h i) = w (loc E h i)
  · exact Or.inr fun hb => ht (ha.trans hb.symm)
  exact Or.inl ha
private lemma changeBit (x y : Bit) (a t : Bool) (h : a ≠ t) :
    bb84Amp a x y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * bb84Amp t b y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0,h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> cases t <;> first | contradiction | (simp [bb84Amp, χ, show (1:Bit).val = 1 by rfl] <;> field_simp <;> ring_nf <;> norm_num [hs])

private noncomputable def amp (a t : Bool) (x b : Bit) : ℂ :=
  if a = t then (if b = x then 1 else 0) else χ (b*x) * (Real.sqrt 2 : ℂ)⁻¹

private lemma expandBit (x y : Bit) (a t : Bool) :
    bb84Amp a x y = ∑ b : Bit, amp a t x b * bb84Amp t b y := by
  by_cases h : a = t
  · subst a; simp [amp,ite_mul]
  rw [changeBit x y a t h]
  simp only [amp,if_neg h,mul_assoc]

private lemma expandAll (θ φ : Bases n) (w : Bits n) :
    bb84State θ w = ∑ b : Bits n, (∏ i, amp (θ i) (φ i) (w i) (b i)) • bb84State φ b := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,bb84State,WithLp.ofLp_toLp]
  conv_lhs =>
    enter [2,i]
    rw [expandBit _ _ _ (φ i)]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private noncomputable def baseAmp (θ φ : Bases n) (E : Finset (Fin n)) (u b : Bits n) :=
  ∏ i, if i ∈ E then (Real.sqrt 2 : ℂ)⁻¹ else amp (θ i) (φ i) (u i) (b i)

private lemma expandBlock (θ φ : Bases n) (E : Finset (Fin n)) (h : E.card = N)
    (hop : ∀ i ∈ E, θ i ≠ φ i) (u : Bits n) (x : Bits N) :
    bb84State θ (put E h u x) = ∑ b : Bits n, χ (readE E h b ⬝ᵥ x) •
      (baseAmp θ φ E u b • bb84State φ b) := by
  rw [expandAll θ φ]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_smul, chiDot]
  have he : (∏ j, χ (readE E h b j * x j)) =
      ∏ i : Fin n, if hi : i ∈ E then χ (b i * x ((loc E h).symm ⟨i,hi⟩)) else 1 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ E)]
    have ho (i : {i // i ∉ E}) : i.val ∉ E := i.property
    simp only [dif_pos (Subtype.property _), dif_neg (ho _), Finset.prod_const_one, mul_one]
    apply Finset.prod_bij' (fun j _ => loc E h j) (fun i _ => (loc E h).symm i)
    · intro _ _; simp
    · intro _ _; simp
    · exact fun _ _ => (loc E h).symm_apply_apply _
    · exact fun _ _ => (loc E h).apply_symm_apply _
    · intro j _; simp [readE]
  rw [he,baseAmp,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · simp [amp,hop i hi,hi,put]
  · simp [put,hi]

private lemma projected {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Photons n →ₗ[ℂ] H) (θ φ : Bases n) (E : Finset (Fin n)) (h : E.card = N)
    (hop : ∀ i ∈ E, θ i ≠ φ i) (u w : Bits n) (τ : ℝ)
    (f : HashMatrix r m N) (hd : ∀ z, z ≠ 0 → 2*τ < (hammingNorm (vecMul z f) : ℝ))
    (l l' : Fin r ⊕ Fin m → Bit) :
    let U := T.comp (LinearMap.id - proj false φ w E τ)
    ∑ x ∈ fiber f l, ‖U (bb84State θ (put E h u x))‖^2 =
    ∑ x ∈ fiber f l', ‖U (bb84State θ (put E h u x))‖^2 := by
  intro U
  let v := fun b : Bits n => U (baseAmp θ φ E u b • bb84State φ b)
  have low (b : Bits n) (hb : v b ≠ 0) : (posDist E b w : ℝ) ≤ τ := by
    by_contra! hh
    have hm : bb84State φ b ∈ Lsub false φ w E τ :=
      Submodule.subset_span ⟨b,rfl,hh⟩
    have hp : proj false φ w E τ (bb84State φ b) = bb84State φ b :=
      Submodule.starProjection_eq_self_iff.mpr hm
    apply hb
    unfold v
    rw [map_smul]
    have hz : U (bb84State φ b) = 0 := by
      change T (bb84State φ b - proj false φ w E τ (bb84State φ b)) = 0
      rw [hp,sub_self,map_zero]
    rw [hz,smul_zero]
  have hx (x : Bits N) : U (bb84State θ (put E h u x)) =
      ∑ b, χ (readE E h b ⬝ᵥ x) • v b := by
    rw [expandBlock θ φ E h hop, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  simp_rw [hx]
  apply weighted f l l' (readE E h) v
  intro a b ha hb z hz eq
  have ht := hd z hz
  rw [eq] at ht
  have hu : (hammingNorm (readE E h a + readE E h b) : ℝ) ≤
      (posDist E a w : ℝ) + posDist E b w := by exact_mod_cast smallWeight E h a b w
  linarith [low a ha,low b hb]

section
variable (A : Attack n r m) (δ : ℝ) (s : A.Seed) (what : Bits n)
    (R : Finset (Fin n)) (θ : Bases n) (E0 E : Finset (Fin n))
    (f : HashMatrix r m (blockLen n)) (sv : Bits r) (av : Bits m) (u : Bits n) (y : A.Y)

private def recT : Transcript A.Seed n r m :=
  (s, what, R, some (θ, some ((E0,E), true, f, sv, av, u)))

local notation "ttv" => recT A s what R θ E0 E f sv av u

private lemma rigid (c : Bool) (s' : A.Seed) (b : Bits m) (w : Bits n) (θ' : Bases n)
    (R' : Finset (Fin n)) (f' : HashMatrix r m (blockLen n)) (what' : Bits n)
    (he : transcript A δ b w θ' R' f' c s' what' = ttv) :
    c = true ∧ s' = s ∧ θ' = θ ∧ R' = R ∧ f' = f ∧ what' = what := by
  unfold transcript recT at he
  split at he
  · cases hsel : A.sel s' what' R' θ' <;> simp [hsel] at he
    exact ⟨he.2.2.2.2.2.1,he.1,he.2.2.2.1,he.2.2.1,he.2.2.2.2.2.2.1,he.2.1⟩
  · simp at he

private noncomputable def raw (b : Bits m) : Finset (Bits n) :=
  Finset.univ.filter fun w => transcript A δ b w θ R f true s what = ttv

private lemma rawProb (b : Bits m) :
    viewProb A δ b (ttv,y) =
      (1/2 * A.seedLaw.prob s) * ((1/4:ℝ)^n * (1/2:ℝ)^n * (1/2:ℝ)^((r+m)*blockLen n)) *
        ∑ w ∈ raw A δ s what R θ E0 E f sv av u b,
          ‖A.K ttv y (A.M s what (bb84State θ w))‖^2 := by
  unfold viewProb mass raw
  rw [Finset.mul_sum]
  let run := fun w : Bits n => ((true,s,b,w,θ,R,f,what,y) : Sample A)
  symm
  apply Finset.sum_bij' (fun w _ => run w) (fun ω _ => ω.2.2.2.1)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp [run,viewOf,hw]
  · rintro ⟨c,s',b',w,θ',R',f',what',y'⟩ hw
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,viewOf,Prod.mk.injEq] at hw
    obtain ⟨rfl,hv,rfl⟩ := hw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := rigid A δ s what R θ E0 E f sv av u _ _ _ _ _ _ _ _ hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  · exact fun _ _ => rfl
  · rintro ⟨c,s',b',w,θ',R',f',what',y'⟩ hw
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,viewOf,Prod.mk.injEq] at hw
    obtain ⟨rfl,hv,rfl⟩ := hw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := rigid A δ s what R θ E0 E f sv av u _ _ _ _ _ _ _ _ hv
    rfl
  · intro w hw
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hw
    simp only [run,runKernel,hw,mul_assoc]
private def label (sv : Bits r) (av b : Bits m) : Fin r ⊕ Fin m → Bit :=
  Sum.elim sv (b + av)

private lemma labelEq (sv : Bits r) (av b : Bits m) (x : Fin r ⊕ Fin m → Bit) :
    ((fun i => x (Sum.inl i)) = sv ∧ b + (fun i => x (Sum.inr i)) = av) ↔
      x = label sv av b := by
  have inv (a : Bits m) : b + (b+a) = a := by
    funext i
    simp [← add_assoc, CharTwo.add_eq_zero]
  constructor
  · rintro ⟨hs,ha⟩
    funext i
    cases i with
    | inl j => exact congrFun hs j
    | inr j =>
      rw [← ha]
      unfold label
      rw [inv]
      rfl
  · intro hx
    subst x
    exact ⟨rfl,inv av⟩

local notation "setW" => raw A δ s what R θ E0 E f sv av u
private lemma rawIff (b : Bits m) (w : Bits n) :
    w ∈ setW b ↔ A.sel s what R θ = some (E0,E) ∧
      TestAccepted δ θ (A.commit s) w what R ∧ offBlock E w = u ∧
      f *ᵥ restrictTo (blockLen n) E w = label sv av b := by
  unfold raw
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← labelEq]
  unfold transcript recT
  by_cases ht : TestAccepted δ θ (A.commit s) w what R
  · cases hs : A.sel s what R θ with
    | none => simp [ht]
    | some pair =>
      by_cases hp : pair = (E0,E)
      · subst pair; simp [ht]; tauto
      · simp [hp,ht]
  · simp [ht]

private lemma acceptedOff (w : Bits n) (hv : IsValidPair θ (A.commit s) R E0 E) :
    TestAccepted δ θ (A.commit s) (offBlock E w) what R ↔
    TestAccepted δ θ (A.commit s) w what R := by
  have he : R.filter (fun i => θ i = A.commit s i ∧ offBlock E w i ≠ what i) =
      R.filter (fun i => θ i = A.commit s i ∧ w i ≠ what i) := by
    apply Finset.filter_congr
    intro i hi
    have hn : i ∉ E := fun h => (Finset.mem_sdiff.mp (hv.2.1 h)).2 hi
    simp [offBlock,hn]
  unfold TestAccepted testErrors
  rw [he]

private lemma pairOK (hs : A.sel s what R θ = some (E0,E)) :
    IsValidPair θ (A.commit s) R E0 E := by
  have h := A.sel_valid s what R θ
  rw [hs] at h
  exact h

private lemma rawBlock (b : Bits m) (F : Bits n → ℝ)
    (hs : A.sel s what R θ = some (E0,E))
    (ht : TestAccepted δ θ (A.commit s) u what R) (hu : offBlock E u = u)
    (h : E.card = blockLen n) :
    ∑ w ∈ setW b, F w =
      ∑ x ∈ fiber f (label sv av b), F (put E h u x) := by
  have hv := pairOK A s what R θ E0 E hs
  apply Finset.sum_bij' (fun w _ => readE E h w) (fun x _ => put E h u x)
  · intro w hw
    have ha := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.2
    rw [restrictEq E h] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  · intro x hx
    have ho : offBlock E (put E h u x) = u := by
      refine Eq.trans ?_ hu
      funext i; by_cases hi : i ∈ E <;> simp [offBlock,put,hi]
    rw [rawIff]
    refine ⟨hs,?_,ho,?_⟩
    · rw [← acceptedOff A δ s what R θ E0 E _ hv,ho]
      exact ht
    · rw [restrictEq E h,readPut]
      exact (Finset.mem_filter.mp hx).2
  · intro w hw
    have ho := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.1
    rw [← ho,putRead]
  · exact fun x _ => readPut E h u x
  · intro w hw
    have ho := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.1
    rw [← ho,putRead]

private lemma compareRaw (ε : ℝ)
    (hd : ∀ z : Fin r ⊕ Fin m → ZMod 2, z ≠ 0 →
      2 * (ε * n) < (hammingNorm (Matrix.vecMul z f) : ℝ))
    (hsd : HasSmallDistance A δ ε s what R f true E ttv y) (b b' : Bits m) :
    ∑ w ∈ setW b, ‖A.K ttv y (A.M s what (bb84State θ w))‖^2 =
    ∑ w ∈ setW b', ‖A.K ttv y (A.M s what (bb84State θ w))‖^2 := by
  let T := (A.K ttv y).comp (A.M s what)
  let U := T.comp (LinearMap.id - proj false (A.commit s) what E (ε*n))
  have changeOp (l : Bits m) :
      ∑ w ∈ setW l, ‖A.K ttv y (A.M s what (bb84State θ w))‖^2 =
      ∑ w ∈ setW l, ‖U (bb84State θ w)‖^2 := by
    apply Finset.sum_congr rfl
    intro w hw
    have hz := hsd l w θ (Finset.mem_filter.mp hw).2
    simp only [U,T,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,hz,sub_zero]
  rw [changeOp,changeOp]
  by_cases ok : A.sel s what R θ = some (E0,E) ∧
      TestAccepted δ θ (A.commit s) u what R ∧ offBlock E u = u
  · obtain ⟨hs,ht,hu⟩ := ok
    have hv := pairOK A s what R θ E0 E hs
    have h := hv.2.2.2
    have hop (i) (hi : i ∈ E) : θ i ≠ A.commit s i :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hv.2.1 hi)).1).2
    have he (l) := rawBlock A δ s what R θ E0 E f sv av u l
      (fun w => ‖U (bb84State θ w)‖^2) hs ht hu h
    rw [he b,he b']
    exact projected T θ (A.commit s) E h hop u what (ε*n) f hd _ _
  · have empty (l) : setW l = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hs,ht,ho,_⟩ := (rawIff A δ s what R θ E0 E f sv av u l w).mp hw
      apply ok
      rw [← ho]
      refine ⟨hs,(acceptedOff A δ s what R θ E0 E w (pairOK A s what R θ E0 E hs)).mpr ht,?_⟩
      funext i; by_cases hi : i ∈ E <;> simp [offBlock,hi]
    simp [empty]
end

theorem solution {n r m : ℕ} (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (what : Bits n)
    (R : Finset (Fin n)) (θ : Bases n) (E0 E1 : Finset (Fin n))
    (f : HashMatrix r m (blockLen n)) (sv : Bits r) (av : Bits m) (u : Bits n) (y : A.Y)
    (hd : ∀ z : Fin r ⊕ Fin m → ZMod 2, z ≠ 0 →
      2 * (ε * n) < (hammingNorm (Matrix.vecMul z f) : ℝ))
    (hsd : HasSmallDistance A δ ε s what R f true E1
      (s, what, R, some (θ, some ((E0, E1), true, f, sv, av, u))) y)
    (b b' : Bits m) :
    viewProb A δ b ((s, what, R, some (θ, some ((E0, E1), true, f, sv, av, u))), y) =
      viewProb A δ b' ((s, what, R, some (θ, some ((E0, E1), true, f, sv, av, u))), y) := by
  change viewProb A δ b (recT A s what R θ E0 E1 f sv av u,y) =
    viewProb A δ b' (recT A s what R θ E0 E1 f sv av u,y)
  rw [rawProb,rawProb,compareRaw A δ s what R θ E0 E1 f sv av u y ε hd hsd b b']
