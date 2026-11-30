-- Prove2me | solution 1 for RennerKoenig.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:27:20.384336+00:00
-- url     : https://prove2.me/submissions/5d8ba4cf-a589-41c3-8a5d-bac5f491a873

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_33.hex_79.Def_RennerKoenig_nonUnif
import Definitions.hex_4e.hex_4a.Def_RennerKoenig_S0
import Definitions.hex_d8.hex_8e.Def_RennerKoenig_S2
import Definitions.hex_f3.hex_0b.Def_RennerKoenig_IsTwoUniversal
import Definitions.hex_a1.hex_44.Def_RennerKoenig_IndepOf
import Theorems.hex_9a.hex_ff.Thm_RennerKoenig_lemma_4_3
import Theorems.hex_b5.hex_e0.Thm_RennerKoenig_lemma_4_5
import Theorems.hex_f0.hex_04.Thm_RennerKoenig_lemma_4_7

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace

open ContinuousLinearMap
open scoped ComplexOrder ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem parseval_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have hh := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert hh using 1
  · ext i
    change _ = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [mul_comm, ← inner_conj_symm x (b i), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖x‖^2 = ((Complex.ofReal ‖x‖)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem density_norm {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) : ‖T‖ ≤ 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left, hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖^2) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re] using (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  have bound : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hsq := (parseval_sq b (S x)).summable.tsum_le_tsum
      (g := fun i => ‖S (b i)‖^2*‖x‖^2) (fun i => by
        rw [← adjoint_inner_left, hs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2) (mass.summable.mul_right _)
    simpa [(parseval_sq b (S x)).tsum_eq, tsum_mul_right, mass.tsum_eq] using hsq
  rw [← hs2]; exact (norm_mul_le _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr bound) (norm_nonneg S)])

private theorem block_norm {α : Type*} (x : α) (T : H →L[ℂ] H) : ‖block x T‖ ≤ ‖T‖ := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 x
  have hj : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun v => by
    simp [J,lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)])
  change ‖J ∘L T ∘L J.adjoint‖ ≤ _
  calc
    _ ≤ ‖J‖ * (‖T‖ * ‖J.adjoint‖) := (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by rw [adjoint.norm_map]; gcongr
    _ = _ := by ring

private theorem weighted_sum {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : Summable (fun i => ((P i).toReal : ℂ) • F i) :=
  (ENNReal.summable_toReal P.tsum_coe_ne_top).of_norm_bounded (fun i => by
    rw [norm_smul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hF i))

private theorem rep_sum {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) (x : H) :
    HasSum (fun i => inner ℂ (v i) x • u i) (T x) := by
  apply Summable.hasSum_iff _ |>.2 (hr.2 x).symm
  apply (hr.1.mul_right ‖x‖).of_norm_bounded
  intro i
  rw [norm_smul]
  calc _ ≤ (‖v i‖*‖x‖)*‖u i‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm ..) (norm_nonneg _)
       _ = _ := by ring

private theorem pack_sum {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (u v : ι → H) (s : Set ι) (e : s → ℕ) (inj : Function.Injective e)
    (hz : ∀ i ∉ s, u i = 0 ∨ v i = 0) (f : H → H → M)
    (f0 : ∀ x, f x 0 = 0) (f1 : ∀ x, f 0 x = 0) {a : M}
    (h : HasSum (fun i => f (u i) (v i)) a) :
    HasSum (fun n => f (Function.extend e (fun i : s => u i) 0 n)
      (Function.extend e (fun i : s => v i) 0 n)) a := by
  classical
  have sub : Function.support (fun i => f (u i) (v i)) ⊆ s := by
    intro i hi; by_contra ho
    rcases hz i ho with h0 | h0
    · exact hi (by simp [h0,f1])
    · exact hi (by simp [h0,f0])
  have hh := (hasSum_subtype_iff_of_support_subset sub).mpr h
  have hz' (n : ℕ) (hn : n ∉ Set.range e) : f (Function.extend e (fun i : s => u i) 0 n)
      (Function.extend e (fun i : s => v i) 0 n) = 0 := by
    simp [Function.extend_apply' _ _ _ hn,f0]
  apply (inj.hasSum_iff hz').mp
  simpa [Function.comp_def,inj.extend_apply] using hh

private theorem pack {ι : Type*} (T : H →L[ℂ] H) (u v : ι → H)
    (hc : Summable fun i => ‖u i‖*‖v i‖)
    (hs : ∀ x, HasSum (fun i => inner ℂ (v i) x • u i) (T x)) :
    ∃ U V : ℕ → H, NuclearRepresentation T U V ∧
       (∑' n, ‖U n‖*‖V n‖) = ∑' i, ‖u i‖*‖v i‖ := by
  classical
  let s := Function.support (fun i => ‖u i‖*‖v i‖)
  letI := hc.countable_support.toEncodable
  let e := Encodable.encode (α := s)
  have inj : Function.Injective e := Encodable.encode_injective
  let U := Function.extend e (fun i : s => u i) 0
  let V := Function.extend e (fun i : s => v i) 0
  have hz (i : ι) (hi : i ∉ s) : u i = 0 ∨ v i = 0 := by
    change ¬ (‖u i‖*‖v i‖ ≠ 0) at hi
    simpa using not_not.mp hi
  have cc := pack_sum u v s e inj hz (fun a b => ‖a‖*‖b‖) (by simp) (by simp) hc.hasSum
  exact ⟨U,V,⟨cc.summable,fun x => (pack_sum u v s e inj hz (fun a b => inner ℂ b x • a) (by simp) (by simp) (hs x)).tsum_eq.symm⟩,cc.tsum_eq⟩

private theorem assemble {ι : Type*} (T : H →L[ℂ] H) (B : ι → H →L[ℂ] H)
    (u v : ι → ℕ → H) (hc : ∀ i, NuclearRepresentation (B i) (u i) (v i))
    (hcost : Summable (fun i => ∑' j, ‖u i j‖*‖v i j‖))
    (hT : ∀ x, HasSum (fun i => B i x) (T x)) :
    ∃ U V : ℕ → H, NuclearRepresentation T U V ∧
      (∑' j, ‖U j‖*‖V j‖) = ∑' i, ∑' j, ‖u i j‖*‖v i j‖ := by
  let a (p : ι × ℕ) := ‖u p.1 p.2‖*‖v p.1 p.2‖
  have ha : Summable a := (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ⟨fun i => (hc i).1,hcost⟩
  have hs (x : H) : HasSum (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) (T x) := by
    have hj : Summable (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) := by
      apply (ha.mul_right ‖x‖).of_norm_bounded
      intro p; rw [norm_smul]; dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (v p.1 p.2) x) (norm_nonneg (u p.1 p.2))]
    apply hj.hasSum_iff.mpr
    rw [← (hT x).tsum_eq, hj.tsum_prod' (fun i => (rep_sum (hc i) x).summable)]
    exact tsum_congr fun i => (rep_sum (hc i) x).tsum_eq
  obtain ⟨U,V,hr,he⟩ := pack T (fun p : ι × ℕ => u p.1 p.2) (fun p => v p.1 p.2) ha hs
  exact ⟨U,V,hr,he.trans (ha.tsum_prod' (fun i => (hc i).1))⟩

private theorem weigh_rep {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) (a : ℂ) :
    NuclearRepresentation (a • T) (fun i => a • u i) v ∧
    (∑' j, ‖a • u j‖*‖v j‖) = ‖a‖ * ∑' j, ‖u j‖*‖v j‖ := by
  constructor
  · constructor
    · simpa only [norm_smul,mul_assoc] using hr.1.mul_left ‖a‖
    · intro x
      change a • T x = _
      rw [← ((rep_sum hr x).const_smul a).tsum_eq]
      exact tsum_congr fun i => smul_comm a _ _
  · simp only [norm_smul,mul_assoc,tsum_mul_left]
  
private theorem density_rep {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) :
    ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ (∑' i, ‖u i‖*‖v i‖) = 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left,hs,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖*‖S (b i)‖) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re,pow_two] using
      (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  obtain ⟨u,v,h,he⟩ := pack T (fun i => S (b i)) (fun i => S (b i)) mass.summable (fun x => by
    convert (b.hasSum_repr (S x)).mapL S using 1
    · ext i; simp only [map_smul,b.repr_apply_apply]
      rw [← adjoint_inner_left,hs]
    · rw [← hs2]; rfl)
  exact ⟨u,v,h,he.trans mass.tsum_eq⟩

private def BoundedRep (T : H →L[ℂ] H) (b : ℝ) : Prop :=
  ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ (∑' j, ‖u j‖*‖v j‖) ≤ b

private theorem cap_mix {ι : Type*} (p b : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (F : ι → H →L[ℂ] H) (T : H →L[ℂ] H) (hr : ∀ i, BoundedRep (F i) (b i))
    (hs : Summable fun i => p i*b i) (ht : ∀ x, HasSum (fun i => (p i : ℂ) • F i x) (T x)) :
    BoundedRep T (∑' i, p i*b i) := by
  choose u v hrep hle using hr
  let U (i : ι) (j : ℕ) := (p i : ℂ) • u i j
  have wr i := weigh_rep (hrep i) (p i : ℂ)
  have hc i : (∑' j, ‖U i j‖*‖v i j‖) ≤ p i*b i := by
    change (∑' j, ‖(p i : ℂ) • u i j‖*‖v i j‖) ≤ _
    rw [(wr i).2,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hle i) (hp i)
  have summ := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc hs
  obtain ⟨u',v',hh,eq⟩ := assemble T (fun i => (p i : ℂ) • F i) U v (fun i => (wr i).1) summ ht
  exact ⟨u',v',hh,eq.le.trans (summ.tsum_le_tsum hc hs)⟩

private theorem cap_sub {A B : H →L[ℂ] H} {a b : ℝ}
    (ha : BoundedRep A a) (hb : BoundedRep B b) : BoundedRep (A-B) (a+b) := by
  classical
  obtain ⟨u,v,hv,hcost⟩ := hb
  have hn := weigh_rep hv (-1)
  let F : Bool → H →L[ℂ] H := fun i => if i then A else (-1:ℂ) • B
  let c : Bool → ℝ := fun i => if i then a else b
  have hc (i : Bool) : BoundedRep (F i) (c i) := by
    cases i
    · exact ⟨_,_,hn.1,hn.2.le.trans (by simpa [c] using hcost)⟩
    · exact ha
  have h := cap_mix (fun _ : Bool => (1:ℝ)) c (by simp) F (A-B) hc (hasSum_fintype _).summable (fun x => by
    apply ((hasSum_fintype _).summable).hasSum_iff.mpr
    simp [tsum_fintype,F,sub_eq_add_neg,add_comm])
  simpa [c,tsum_fintype,add_comm] using h

private theorem adj_single {α : Type*} [DecidableEq α] (i : α) (v : Reg α H) :
    (lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i).adjoint v = v i := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,lp.singleContinuousLinearMap_apply,lp.inner_single_left]

open scoped Classical in
private theorem block_action {α : Type*} (i : α) (T : H →L[ℂ] H) (v : Reg α H) :
    block i T v = lp.single 2 i (T (v i)) := by
  simp [block,comp_apply,adj_single,lp.singleContinuousLinearMap_apply]

private theorem block_rep {α : Type*} (i : α) {T : H →L[ℂ] H} {u v} (h : NuclearRepresentation T u v) :
    BoundedRep (block i T) (∑' j, ‖u j‖*‖v j‖) := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i
  have Jn (x : H) : ‖J x‖ = ‖x‖ := lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)) _ _
  refine ⟨fun j => J (u j),fun j => J (v j),⟨by simpa only [Jn] using h.1,?_⟩,by simp only [Jn,le_refl]⟩
  intro x
  have eq (j) : inner ℂ (J (v j)) x = inner ℂ (v j) (x i) := lp.inner_single_left _ _ _
  simp_rw [eq]
  rw [block_action]
  exact (by simpa only [map_smul] using ((rep_sum h (x i)).mapL J).tsum_eq.symm : J (T (x i)) = _)

private theorem reg_pair {α : Type*} (u v : Reg α H) :
    Summable (fun i => ‖u i‖*‖v i‖) ∧ ∑' i, ‖u i‖*‖v i‖ ≤ ‖u‖*‖v‖ := by
  have sq (w : Reg α H) : HasSum (fun i => ‖w i‖^2) (‖w‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) w
  have hb (s : Finset α) : ∑ i ∈ s, ‖u i‖*‖v i‖ ≤ ‖u‖*‖v‖ := by
    have hl (w : Reg α H) : Real.sqrt (∑ i ∈ s, ‖w i‖^2) ≤ ‖w‖ := by
      rw [Real.sqrt_le_iff]; exact ⟨norm_nonneg _, ((sq w).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq (sq w).tsum_eq⟩
    exact (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖u i‖) (fun i => ‖v i‖)).trans
      (mul_le_mul (hl u) (hl v) (Real.sqrt_nonneg _) (norm_nonneg _))
  exact ⟨summable_of_sum_le (fun _ => by positivity) hb, Real.tsum_le_of_sum_le (fun _ => by positivity) hb⟩

private noncomputable def sliceOp {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (i : α) : H →L[ℂ] H := ∑' a : X ⁻¹' {i}, ((P a).toReal : ℂ) • F a

private theorem avg_coord {Ω α : Type*} (P : PMF Ω) (X : Ω → α)
    (F : Ω → H →L[ℂ] H) (hF : ∀ i, ‖F i‖ ≤ 1) (v : Reg α H) (i : α) :
    avg P (withReg X F) v i = sliceOp P X F i (v i) := by
  classical
  let E := X ⁻¹' {i}
  have h := ((weighted_sum P (withReg X F) (fun j => (block_norm _ _).trans (hF j))).hasSum.mapL
    (ContinuousLinearMap.apply ℂ (Reg α H) v)).mapL (lp.evalCLM ℂ (fun _ : α => H) 2 i)
  have hs : Summable (fun j : E => ((P j).toReal : ℂ) • F j) := (weighted_sum P F hF).subtype E
  have hright := hs.hasSum.mapL (ContinuousLinearMap.apply ℂ H (v i))
  rw [← show lp.evalCLM ℂ (fun _ : α => H) 2 i ((ContinuousLinearMap.apply ℂ (Reg α H) v) (avg P (withReg X F))) =
    (avg P (withReg X F) v) i from rfl, avg, ← h.tsum_eq]
  change _ = (ContinuousLinearMap.apply ℂ H (v i)) (∑' j : E, ((P j).toReal : ℂ) • F j)
  rw [← hright.tsum_eq]
  change _ = ∑' j : E, ((P j).toReal : ℂ) • F j (v i)
  rw [tsum_subtype E (fun j => ((P j).toReal : ℂ) • F j (v i))]
  apply tsum_congr; intro j
  change ((P j).toReal : ℂ) • ((block (X j) (F j) v) i) = _
  rw [block_action,lp.single_apply]
  by_cases hi : X j=i
  · simp [E,hi,Pi.single_eq_same]
  · simp [E,hi,Pi.single_eq_of_ne (Ne.symm hi)]

private theorem ideal_coord {α : Type*} [Fintype α] (T : H →L[ℂ] H) (v : Reg α H) (i : α) :
    ((ideal α T) v) i = (Fintype.card α : ℂ)⁻¹ • T (v i) := by
  classical
  simp only [ideal,smul_apply,lp.coeFn_smul,Pi.smul_apply,sum_apply,lp.coeFn_sum,Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [block_action,lp.single_apply]
  · intro j _ hj; simp [block_action,lp.single_apply,Pi.single_eq_of_ne hj.symm]
  · simp

private theorem avg_cap {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hr : ∀ i, BoundedRep (F i) 1) (hn : ∀ i, ‖F i‖ ≤ 1) : BoundedRep (avg P F) 1 := by
  have hp := ENNReal.summable_toReal P.tsum_coe_ne_top
  have h := cap_mix (fun i => (P i).toReal) (fun _ => 1) (fun _ => ENNReal.toReal_nonneg) F _ hr
    (by simpa using hp) (fun x => (weighted_sum P F hn).hasSum.mapL (ContinuousLinearMap.apply ℂ H x))
  simpa [avg,← ENNReal.tsum_toReal_eq (fun i => P.apply_ne_top i), P.tsum_coe] using h

private noncomputable def keyRow {Ω α : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α)
    (F : Ω → H →L[ℂ] H) (i : α) := sliceOp P X F i - (Fintype.card α : ℂ)⁻¹ • avg P F

private theorem positive_density {T : H →L[ℂ] H} (h : ScutaruFid.IsDensityOperator (chosenBasis H) T) : 0 ≤ T := by
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from h.2.1.1)
  exact (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := h.2.1.2 x; rw [← adjoint_inner_left T x x,h.2.1.1] at hh; exact hh⟩))

private theorem psd_scale {T : H →L[ℂ] H} (h : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ (c : ℂ) • T :=
  (nonneg_iff_isPositive _).2 (((nonneg_iff_isPositive _).1 h).smul_of_nonneg (by exact_mod_cast hc))

private theorem slice_sum {Ω α : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : ∑ i, sliceOp P X F i = avg P F := by
  simpa only [tsum_fintype,sliceOp,avg] using ((weighted_sum P F hF).hasSum.tsum_fiberwise X).tsum_eq

private theorem slice_pos {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, 0 ≤ F i) (i : α) : 0 ≤ sliceOp P X F i :=
  tsum_nonneg fun i => psd_scale (hF i) ENNReal.toReal_nonneg

private theorem trace_rep {T : H →L[ℂ] H} {u v} (h : NuclearRepresentation T u v) :
    tr T = ∑' i, inner ℂ (v i) (u i) := by
  let b := chosenBasis H
  let I := (exists_hilbertBasis ℂ H).choose
  let z (n : ℕ) (i : I) := inner ℂ (v n) (b i) * inner ℂ (b i) (u n)
  have normz (n : ℕ) (i : I) : ‖z n i‖ = ‖(b.repr (v n)) i‖ * ‖(b.repr (u n)) i‖ := by
    dsimp only [z]; rw [norm_mul,b.repr_apply_apply,b.repr_apply_apply,norm_inner_symm (v n)]
  have row (n : ℕ) : Summable (fun i => ‖z n i‖) ∧ ∑' i, ‖z n i‖ ≤ ‖u n‖*‖v n‖ := by
    simp_rw [normz]
    simpa only [LinearIsometryEquiv.norm_map,mul_comm (‖v n‖)] using reg_pair (b.repr (v n)) (b.repr (u n))
  have hab : Summable (Function.uncurry z) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun i => norm_nonneg _)).mpr ⟨fun n => (row n).1,
      Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) (fun n => (row n).2) h.1⟩
  have col (i : I) : HasSum (fun n => z n i) (inner ℂ (b i) (T (b i))) := by
    simpa only [z,innerSL_apply_apply,inner_smul_right] using ((rep_sum h (b i)).mapL (innerSL ℂ (b i)))
  change ∑' i, inner ℂ (b i) (T (b i)) = _
  calc
    _ = ∑' i, ∑' n, z n i := tsum_congr fun i => (col i).tsum_eq.symm
    _ = ∑' n, ∑' i, z n i := hab.tsum_comm
    _ = _ := tsum_congr fun n => (b.hasSum_inner_mul_inner (v n) (u n)).tsum_eq

private theorem trace_abs {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) : ‖tr T‖ ≤ b := by
  obtain ⟨u,v,hr,hc⟩ := h
  rw [trace_rep hr]
  have le i := (norm_inner_le_norm (𝕜 := ℂ) (v i) (u i)).trans_eq (mul_comm ..)
  have ss := Summable.of_nonneg_of_le (fun i => norm_nonneg (inner ℂ (v i) (u i))) le hr.1
  exact (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum le hr.1).trans hc)

private theorem prod_left {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) (A : H →L[ℂ] H) :
    BoundedRep (A*T) (‖A‖*b) := by
  obtain ⟨u,v,hr,hc⟩ := h
  have le i : ‖A (u i)‖*‖v i‖ ≤ ‖A‖*(‖u i‖*‖v i‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
  have ss := Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) le (hr.1.mul_left _)
  refine ⟨fun i => A (u i),v,⟨ss,fun x => ?_⟩,?_⟩
  · change A (T x) = _
    simpa only [map_smul] using ((rep_sum hr x).mapL A).tsum_eq.symm
  · exact (ss.tsum_le_tsum le (hr.1.mul_left _)).trans (by rw [tsum_mul_left]; gcongr)

private theorem sq_real {T : H →L[ℂ] H} (h : T.adjoint = T) : 
    tr (T*T) = ((∑' i, ‖T (chosenBasis H i)‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr; intro i
  change inner ℂ _ (T (T _)) = _
  rw [← adjoint_inner_left,h,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

private theorem diag_adj {α : Type*} (F : α → H →L[ℂ] H) (D : Reg α H →L[ℂ] Reg α H)
    (act : ∀ v i, (D v) i = F i (v i)) (hf : ∀ i, (F i).adjoint = F i) : D.adjoint = D := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (D x) y = inner ℂ x (D y)
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro i; rw [act,act,← adjoint_inner_left,hf]

private theorem row_action {Ω α : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hn : ∀ i, ‖F i‖ ≤ 1) (v : Reg α H) (i : α) :
    ((avg P (withReg X F) - ideal α (avg P F)) v) i = keyRow P X F i (v i) := by
  change (avg P (withReg X F) v) i - (ideal α (avg P F) v) i = _
  rw [avg_coord P X F hn,ideal_coord]; rfl

private theorem bscale {T : H →L[ℂ] H} {c : ℝ} (hh : BoundedRep T c) (z : ℂ) : BoundedRep (z • T) (‖z‖*c) := by
  obtain ⟨u,v,h,hc⟩ := hh
  have hh := weigh_rep h z
  exact ⟨_,_,hh.1,hh.2.le.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))⟩

private theorem cap_fin {α : Type*} [Fintype α] (F : α → H →L[ℂ] H)
    (h : ∀ i, ∃ c, BoundedRep (F i) c) : ∃ c, BoundedRep (∑ i, F i) c := by
  choose c hh using h
  exact ⟨_,cap_mix (fun _ => 1) c (by simp) F (∑ i, F i) hh (hasSum_fintype _).summable
    (fun x => by simpa [sum_apply] using hasSum_fintype (fun i => F i x))⟩

private noncomputable def expect {Ω : Type*} (P : PMF Ω) (g : Ω → ℝ) := ∑' i, (P i).toReal*g i

private theorem weights {Ω : Type*} (P : PMF Ω) : HasSum (fun i => (P i).toReal) 1 := by
  apply (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq (fun i => P.apply_ne_top i),P.tsum_coe,ENNReal.toReal_one]

private theorem ex_sum {Ω : Type*} (P : PMF Ω) {g : Ω → ℝ} {b : ℝ} (h : ∀ i, |g i| ≤ b) :
    Summable fun i => (P i).toReal*g i := by
  apply ((weights P).summable.mul_right b).of_norm_bounded
  intro i; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

private theorem norm_cap {T : H →L[ℂ] H} {c : ℝ} (h : BoundedRep T c) : ‖T‖ ≤ c := by
  obtain ⟨u,v,hr,hc⟩ := h
  apply opNorm_le_bound _ ((tsum_nonneg (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hc)
  intro x
  have le i : ‖inner ℂ (v i) x • u i‖ ≤ (‖u i‖*‖v i‖)*‖x‖ := by
    rw [norm_smul]; linarith only [mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (v i) x) (norm_nonneg (u i))]
  have ss := Summable.of_nonneg_of_le (fun i => norm_nonneg _) le (hr.1.mul_right ‖x‖)
  rw [hr.2 x]
  exact (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum le (hr.1.mul_right _)).trans
    (by rw [tsum_mul_right]; gcongr))

private theorem hs_uniform {Ω α : Type*} [Fintype α] (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hd : ∀ i, ScutaruFid.IsDensityOperator (chosenBasis H) (F i)) :
    ∃ C : ℝ, ∀ X : Ω → α, 0 ≤ hsNonUnif P X F ∧ hsNonUnif P X F ≤ C := by
  classical
  let A := avg P F
  let B := ideal α A
  have hn i := density_norm _ (hd i)
  have cap i : BoundedRep (F i) 1 := by obtain ⟨u,v,hh,he⟩ := density_rep _ (hd i); exact ⟨u,v,hh,he.le⟩
  have capA := avg_cap P F cap hn
  obtain ⟨u,v,hr,_⟩ := capA
  obtain ⟨b,hb⟩ := cap_fin (fun i : α => block i A) (fun i => ⟨_, block_rep i hr⟩)
  let b' := ‖(Fintype.card α : ℂ)⁻¹‖*b
  have capB : BoundedRep B b' := bscale hb _
  refine ⟨(1+b')*(1+b'),fun X => ?_⟩
  let J := avg P (withReg X F)
  let D := J-B
  have cw i : BoundedRep (withReg X F i) 1 := by
    obtain ⟨u,v,hr,e⟩ := density_rep _ (hd i); rw [← e]; exact block_rep (X i) hr
  have cd : BoundedRep D (1+b') := cap_sub (avg_cap P _ cw (fun i => (block_norm _ _).trans (hn i))) capB
  have hs := slice_sum P X F hn
  have pos i := slice_pos P X F (fun i => positive_density (hd i)) i
  have posA : 0 ≤ A := by change 0 ≤ avg P F; rw [← hs]; exact Finset.sum_nonneg fun i _ => pos i
  have symD := diag_adj _ D (row_action P X F hn) (fun i => by
    unfold keyRow; rw [map_sub,map_smulₛₗ,show (sliceOp P X F i).adjoint = _ from (pos i).isSelfAdjoint,
      show (avg P F).adjoint = avg P F from posA.isSelfAdjoint]; simp)
  change 0 ≤ (tr (D*D)).re ∧ (tr (D*D)).re ≤ _
  refine ⟨?_,?_⟩
  · rw [sq_real symD,Complex.ofReal_re]; exact tsum_nonneg fun _ => sq_nonneg _
  · have hc' : 0 ≤ 1+b' := (norm_nonneg _).trans (norm_cap cd)
    exact (Complex.re_le_norm _).trans ((trace_abs (prod_left cd D)).trans (mul_le_mul_of_nonneg_right (norm_cap cd) hc'))

private theorem mean_sqrt {Ω : Type*} (P : PMF Ω) (g : Ω → ℝ) {C : ℝ}
    (hh : ∀ i, 0 ≤ g i ∧ g i ≤ C) : expect P (fun i => Real.sqrt (g i)) ≤ Real.sqrt (expect P g) := by
  let p (i : Ω) := (P i).toReal
  have hp i : 0 ≤ p i := ENNReal.toReal_nonneg
  have ss := ex_sum P (fun i => by rw [abs_of_nonneg (hh i).1]; exact (hh i).2)
  apply Real.tsum_le_of_sum_le (fun i => mul_nonneg (hp _) (Real.sqrt_nonneg _))
  intro s
  have h1 : ∑ i ∈ s, p i ≤ 1 := ((weights P).summable.sum_le_tsum s (fun i _ => hp i)).trans_eq (weights P).tsum_eq
  have h2 := ss.sum_le_tsum s (fun i _ => mul_nonneg (hp i) (hh i).1)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*Real.sqrt (g i))
  simp only [mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hh _).1,← mul_assoc,Real.mul_self_sqrt (hp _)] at hcs
  exact hcs.trans (by
    calc
      _ ≤ Real.sqrt 1 * Real.sqrt (expect P g) := mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp)

theorem solution {Ω Z : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PMF Ω) (Zv : Ω → Z) (ρ : Ω → H →L[ℂ] H)
    (hρ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (ρ ω))
    (s : ℕ)
    (F : Ω → Z → (Fin s → Bool))
    (hF : IsTwoUniversal P F)
    (hind : IndepOf P F (fun ω => (Zv ω, ρ ω)))
    (hfin : FiniteDimensional ℂ (LinearMap.range ((avg P ρ : H →L[ℂ] H) : H →ₗ[ℂ] H))) :
    nonUnif P (fun ω => F ω (Zv ω)) (withReg F ρ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (S2 (avg P (withReg Zv ρ)) - S0 (avg P ρ) - (s : ℝ))) := by
  classical
  let Hs (w : Ω) := hsNonUnif P (fun i => F w (Zv i)) ρ
  let A := avg P ρ
  let B := avg P (withReg Zv ρ)
  let L := 2⁻¹ * (2:ℝ)^(S0 A/2) * Real.sqrt (Fintype.card (Fin s → Bool))
  obtain ⟨C,hC⟩ := hs_uniform (α := Fin s → Bool) P ρ hρ
  have hb (w : Ω) : 0 ≤ Hs w ∧ Hs w ≤ C := hC _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hfixed (w : Ω) : nonUnif P (fun i => F w (Zv i)) ρ ≤ L * Real.sqrt (Hs w) := by
    have hh := RennerKoenig.lemma_4_5 P (fun i => F w (Zv i)) ρ hρ hfin
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
    dsimp [L,Hs,A]; linarith only [hh]
  have hmean : (∑' w, (P w).toReal * nonUnif P (fun i => F w (Zv i)) ρ) ≤ L*expect P (fun w => Real.sqrt (Hs w)) := by
    have pos (w : Ω) : 0 ≤ nonUnif P (fun i => F w (Zv i)) ρ := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have sum := ex_sum P (g := fun w => L*Real.sqrt (Hs w)) (b := L*Real.sqrt C)
      (fun w => by rw [abs_of_nonneg (mul_nonneg hL (Real.sqrt_nonneg _))]; gcongr; exact (hb w).2)
    have sb := Summable.of_nonneg_of_le (fun w => mul_nonneg ENNReal.toReal_nonneg (pos w))
      (fun w => mul_le_mul_of_nonneg_left (hfixed w) ENNReal.toReal_nonneg) sum
    apply (sb.tsum_le_tsum (fun w => mul_le_mul_of_nonneg_left (hfixed w) ENNReal.toReal_nonneg) sum).trans_eq
    unfold expect; rw [← tsum_mul_left]; apply tsum_congr; intro w; ring
  have hcoll := RennerKoenig.lemma_4_7 P Zv ρ hρ F hF hind
  change expect P Hs ≤ (2:ℝ)^(-S2 B) at hcoll
  rw [RennerKoenig.lemma_4_3 P Zv ρ hρ F hind]
  apply (hmean.trans (mul_le_mul_of_nonneg_left ((mean_sqrt P Hs hb).trans (Real.sqrt_le_sqrt hcoll)) hL)).trans_eq
  dsimp only [L,A,B]
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  simp only [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 2 <;> ring
