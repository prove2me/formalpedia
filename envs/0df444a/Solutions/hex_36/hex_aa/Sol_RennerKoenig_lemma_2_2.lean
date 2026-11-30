-- Prove2me | solution 1 for RennerKoenig.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:19:27.015792+00:00
-- url     : https://prove2.me/submissions/9661f164-9fd9-4f46-815a-7174065db729

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_66.hex_44.Def_RennerKoenig_avg
import Definitions.hex_c2.hex_01.Def_RennerKoenig_cond
import Definitions.hex_0e.hex_2b.Def_RennerKoenig_prob
import Definitions.hex_cc.hex_67.Def_RennerKoenig_withReg
import Definitions.hex_84.hex_ec.Def_RennerKoenig_traceDist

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

private theorem weighted_cond {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (E : Set Ω) :
    ((prob P E : ℝ) : ℂ) • cond P F E = ∑' v : E, ((P v).toReal : ℂ) • F v := by
  classical
  rw [RennerKoenig.cond, smul_smul, ← tsum_subtype]
  by_cases h : prob P E = 0
  · have hsum := (ENNReal.summable_toReal P.tsum_coe_ne_top).subtype E
    have hz : ∑' v : E, (P v).toReal = 0 := by simpa [prob, ← tsum_subtype] using h
    have hv (i : E) : (P i).toReal = 0 := le_antisymm
      ((hsum.le_tsum i (fun _ _ => ENNReal.toReal_nonneg)).trans_eq hz) ENNReal.toReal_nonneg
    simp [h,hv]
  · simp [h]

private def costs (T : H →L[ℂ] H) : Set ℝ≥0∞ :=
  {a | ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ a = ∑' i, ENNReal.ofReal (‖u i‖*‖v i‖)}

private theorem rep_sum {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) (x : H) :
    HasSum (fun i => inner ℂ (v i) x • u i) (T x) := by
  apply Summable.hasSum_iff _ |>.2 (hr.2 x).symm
  apply (hr.1.mul_right ‖x‖).of_norm_bounded
  intro i
  rw [norm_smul]
  calc _ ≤ (‖v i‖*‖x‖)*‖u i‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm ..) (norm_nonneg _)
       _ = _ := by ring

private theorem cost_eq {u v : ℕ → H} (hc : Summable fun i => ‖u i‖*‖v i‖) :
    ∑' i, ENNReal.ofReal (‖u i‖*‖v i‖) = ENNReal.ofReal (∑' i, ‖u i‖*‖v i‖) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hc).symm

private theorem rep_le {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) :
    traceNormValue T ≤ ∑' i, ‖u i‖*‖v i‖ := by
  have mem : ENNReal.ofReal (∑' i, ‖u i‖*‖v i‖) ∈ costs T := ⟨u,v,hr,(cost_eq hr.1).symm⟩
  change (sInf (costs T)).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity : 0 ≤ ∑' i, ‖u i‖*‖v i‖)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (sInf_le mem)

private theorem near_rep {T : H →L[ℂ] H} (ht : IsTraceClass T) {ε : ℝ} (he : 0 < ε) :
    ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ ∑' i, ‖u i‖*‖v i‖ < traceNormValue T + ε := by
  obtain ⟨u,v,hr⟩ := ht
  have mem : ENNReal.ofReal (∑' i, ‖u i‖*‖v i‖) ∈ costs T := ⟨u,v,hr,(cost_eq hr.1).symm⟩
  have hf := (lt_of_le_of_lt (sInf_le mem) ENNReal.ofReal_lt_top).ne
  have hn : 0 ≤ traceNormValue T := ENNReal.toReal_nonneg
  have hh : sInf (costs T) < ENNReal.ofReal (traceNormValue T+ε) := by
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg _ |>.2
    · change traceNormValue T < _; linarith
    · exact ENNReal.toReal_nonneg
  obtain ⟨a,⟨u',v',hrep,rfl⟩,ha⟩ := exists_lt_of_csInf_lt ⟨_,mem⟩ hh
  rw [cost_eq hrep.1] at ha
  exact ⟨u',v',hrep,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (tsum_nonneg fun _ => by positivity)).mp ha⟩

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

private theorem cap_le {T : H →L[ℂ] H} {c : ℝ} (h : BoundedRep T c) : traceNormValue T ≤ c := by
  obtain ⟨_,_,hr,he⟩ := h; exact (rep_le hr).trans he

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

private theorem cond_cap {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (E : Set Ω)
    (hF : ∀ i, ScutaruFid.IsDensityOperator (chosenBasis H) (F i)) : BoundedRep (RennerKoenig.cond P F E) 1 := by
  let p (i : E) := (prob P E)⁻¹ * (P i).toReal
  have hP := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hsum : HasSum (fun i : E => (P i).toReal) (prob P E) :=
    (hP.subtype E).hasSum_iff.mpr (tsum_subtype E (fun w => (P w).toReal))
  have hpos : 0 ≤ prob P E := hsum.tsum_eq ▸ tsum_nonneg fun i => ENNReal.toReal_nonneg
  have mass : HasSum p ((prob P E)⁻¹ * prob P E) := hsum.mul_left _
  have bound := cap_mix p (fun _ => 1) (fun i => mul_nonneg (inv_nonneg.mpr hpos) ENNReal.toReal_nonneg)
    (fun i : E => F i) (RennerKoenig.cond P F E) (fun i => by
      obtain ⟨u,v,hr,he⟩ := density_rep _ (hF i); exact ⟨u,v,hr,he.le⟩)
    (by simpa using mass.summable) (fun x => by
      unfold RennerKoenig.cond
      rw [← tsum_subtype]
      have hf : Summable (fun i : E => ((P i).toReal : ℂ) • F i) :=
        (weighted_sum P F (fun i => density_norm _ (hF i))).subtype E
      have ev := (hf.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).const_smul (((prob P E : ℝ) : ℂ)⁻¹)
      simpa [p,mul_smul,smul_apply] using ev)
  obtain ⟨u,v,hr,he⟩ := bound
  refine ⟨u,v,hr,he.trans ?_⟩
  simp only [mul_one,mass.tsum_eq]
  by_cases hz : prob P E=0 <;> simp [hz]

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

private theorem diagonal_norm {α : Type*} (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : Summable p)
    (F : α → H →L[ℂ] H) (C : ℝ) (hf : ∀ i, BoundedRep (F i) C)
    (D : Reg α H →L[ℂ] Reg α H) (hd : ∀ x i, (D x) i = (p i : ℂ) • F i (x i)) :
    traceNormValue D = ∑' i, p i*traceNormValue (F i) := by
  classical
  have hn (i) : 0 ≤ traceNormValue (F i) := ENNReal.toReal_nonneg
  have summ : Summable (fun i => p i*traceNormValue (F i)) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (hn i))
      (fun i => mul_le_mul_of_nonneg_left (cap_le (hf i)) (hp i)) (hm.mul_right C)
  have caps (ε : ℝ) (he : 0 < ε) : BoundedRep D ((∑' i, p i*traceNormValue (F i))+(∑' i, p i)*ε) := by
    have each i : BoundedRep (block i (F i)) (traceNormValue (F i)+ε) := by
      obtain ⟨u,v,hr,_⟩ := hf i
      obtain ⟨u,v,hr,hb⟩ := near_rep ⟨u,v,hr⟩ he
      obtain ⟨u',v',hr',hle⟩ := block_rep i hr
      exact ⟨u',v',hr',hle.trans hb.le⟩
    have total : HasSum (fun i => p i*(traceNormValue (F i)+ε)) ((∑' i, p i*traceNormValue (F i))+(∑' i,p i)*ε) := by
      simpa only [mul_add,one_mul] using summ.hasSum.add (hm.hasSum.mul_right ε)
    rw [← total.tsum_eq]
    apply cap_mix p _ hp _ D each total.summable
    intro x
    convert lp.hasSum_single (p := 2) (by norm_num) (D x) using 1
    ext1 i
    rw [hd,block_action]
    exact ((lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i).map_smul (p i : ℂ) _).symm
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    have sp : 0 ≤ ∑' i,p i := tsum_nonneg hp
    have dp : 0 < (∑' i,p i)+1 := by linarith
    have b := cap_le (caps (ε/((∑' i,p i)+1)) (div_pos he dp))
    apply b.trans
    apply add_le_add_right
    rw [← mul_div_assoc,div_le_iff₀ dp]; linarith
  · obtain ⟨U,V,hr,_⟩ := caps 1 one_pos
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨u,v,hr,hcost⟩ := near_rep ⟨U,V,hr⟩ he
    have hj (i : α) : Summable (fun n => ‖(u n) i‖*‖(v n) i‖) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun n =>
        mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _) (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)) hr.1
    have proj (i : α) : NuclearRepresentation ((p i : ℂ) • F i) (fun n => (u n) i) (fun n => (v n) i) := by
      refine ⟨hj i,fun x => ?_⟩
      have h := (rep_sum hr (lp.single 2 i x)).mapL (lp.evalCLM ℂ (fun _ : α => H) 2 i)
      have eq := h.tsum_eq.symm
      change (D (lp.single 2 i x)) i = ∑' n, inner ℂ (v n) (lp.single 2 i x) • (u n) i at eq
      simpa only [lp.inner_single_right,hd,lp.single_apply,Pi.single_eq_same,smul_apply] using eq
    have point (i : α) : p i*traceNormValue (F i) ≤ ∑' n, ‖(u n) i‖*‖(v n) i‖ := by
      by_cases h0 : p i = 0
      · simpa [h0] using (tsum_nonneg (fun n => mul_nonneg (norm_nonneg ((u n) i)) (norm_nonneg ((v n) i))))
      have hp' := lt_of_le_of_ne (hp i) (Ne.symm h0)
      have hv := weigh_rep (proj i) ((p i : ℂ)⁻¹)
      have h := (rep_le hv.1).trans_eq hv.2
      rw [smul_smul,inv_mul_cancel₀ (by exact_mod_cast h0),one_smul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hp',le_inv_mul_iff₀ hp'] at h
      exact h
    have row (n : ℕ) := reg_pair (u n) (v n)
    have total : Summable (fun a : ℕ × α => ‖(u a.1) a.2‖*‖(v a.1) a.2‖) :=
      (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨fun n => (row n).1,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun n => (row n).2) hr.1⟩
    calc
      _ ≤ ∑' i, ∑' n, ‖(u n) i‖*‖(v n) i‖ := summ.tsum_le_tsum point total.prod_symm.prod
      _ = ∑' n, ∑' i, ‖(u n) i‖*‖(v n) i‖ := total.tsum_comm
      _ ≤ _ := (total.prod.tsum_le_tsum (fun n => (row n).2) hr.1).trans hcost.le

private noncomputable def sliceOp {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (i : α) : H →L[ℂ] H := ∑' a : X ⁻¹' {i}, ((P a).toReal : ℂ) • F a

private theorem pmass {Ω α : Type*} (P : PMF Ω) (X : Ω → α) :
    HasSum (fun i => prob P {ω | X ω = i}) 1 := by
  have h : HasSum (fun ω => (P ω).toReal) 1 := by
    apply (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum_iff.mpr
    rw [← ENNReal.tsum_toReal_eq (fun ω => P.apply_ne_top ω),P.tsum_coe,ENNReal.toReal_one]
  have he : (fun i : α => ∑' w : X ⁻¹' {i}, (P w).toReal) =
      (fun i => prob P {w | X w=i}) := funext fun i => tsum_subtype (X ⁻¹' {i}) (fun w => (P w).toReal)
  rw [← he]; exact h.tsum_fiberwise X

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

theorem solution {Ω α : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PMF Ω) (X : Ω → α) (ρ σ : Ω → H →L[ℂ] H)
    (hρ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (ρ ω))
    (hσ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (σ ω)) :
    traceDist (avg P (withReg X ρ)) (avg P (withReg X σ)) =
      ∑' x, prob P {ω | X ω = x} * traceDist (cond P ρ {ω | X ω = x}) (cond P σ {ω | X ω = x}) := by
  classical
  let p (i : α) := prob P {ω | X ω=i}
  let F (i : α) := RennerKoenig.cond P ρ {ω | X ω=i} - RennerKoenig.cond P σ {ω | X ω=i}
  have hp (i) : 0 ≤ p i := tsum_nonneg fun j => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  have caps (i) : BoundedRep (F i) 2 := by
    convert cap_sub (cond_cap P ρ {ω | X ω=i} hρ) (cond_cap P σ {ω | X ω=i} hσ) using 1 <;> norm_num
  have eq := diagonal_norm p hp (pmass P X).summable F 2 caps
    (avg P (withReg X ρ) - avg P (withReg X σ)) (fun v i => by
      change (avg P (withReg X ρ) v) i - (avg P (withReg X σ) v) i = _
      rw [avg_coord P X ρ (fun i => density_norm _ (hρ i)),avg_coord P X σ (fun i => density_norm _ (hσ i))]
      dsimp only [p,F]
      rw [sub_apply,smul_sub]
      congr 1 <;> exact congrArg (fun T : H →L[ℂ] H => T (v i)) (weighted_cond P _ {ω | X ω=i}).symm)
  unfold traceDist
  rw [eq,← tsum_mul_left]
  exact tsum_congr fun i => by dsimp only [F,p]; ring
