-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkWeakStrictSignedLogAndRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:51:47.870746+00:00
-- url     : https://prove2.me/submissions/3c049f73-c134-4788-8c74-2e40ddb3c869

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Theorems.hex_c3.hex_57.Thm_Kyprianou_Ch06_finiteReversalExtremumIndices
import Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
import Theorems.hex_1b.hex_6f.Thm_Kyprianou_Ch06_geometricWalkFirstMaximumSplit
import Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch06_geometricWalkJointLogAndRoots
import Theorems.hex_72.hex_e4.Thm_Kyprianou_Ch06_geometricWalkLastMaximumSplit
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Theorems.hex_a4.hex_ff.Thm_Kyprianou_Ch06_signedLogarithmicCharacterRoots
open MeasureTheory Set Filter Function Finset Kyprianou.Ch06
open scoped ENNReal BigOperators Topology NNReal
set_option autoImplicit false

/-- Convolution of nonnegative integer-time laws has the finite
Cauchy convolution of the spatial time-slice measures as its coefficient. -/
private theorem localSlice (mu nu : Measure (Nat × Real)) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (n : Nat) :
    let slice (m : Measure (Nat × Real)) (i : Nat) :=
      (m.restrict {z | z.1=i}).map Prod.snd
    slice (mu.conv nu) n =
      ∑ i ∈ Finset.range (n+1), (slice mu i).conv (slice nu (n-i)) := by
  dsimp only
  let A (i : Nat) : Set (Nat × Real) := {z | z.1=i}
  have hA (i : Nat) : MeasurableSet (A i) := measurable_fst (measurableSet_singleton i)
  let slice (m : Measure (Nat × Real)) (i : Nat) := (m.restrict (A i)).map Prod.snd
  change slice (mu.conv nu) n = _
  apply Measure.ext
  intro B hB
  rw [Measure.finsetSum_apply]
  have hpre : MeasurableSet ((Prod.snd : Nat × Real → Real) ⁻¹' B) := measurable_snd hB
  have hAdd : Measurable (fun z : (Nat × Real) × (Nat × Real) => z.1+z.2) :=
    measurable_fst.add measurable_snd
  let F : Set (Real × Real) := {z | z.1+z.2 ∈ B}
  have hF : MeasurableSet F := (measurable_fst.add measurable_snd) hB
  let C (i : Nat) : Set ((Nat × Real) × (Nat × Real)) :=
    (fun z : (Nat × Real) × (Nat × Real) => (z.1.2,z.2.2)) ⁻¹' F ∩
      (A i ×ˢ A (n-i))
  have hm (i : Nat) : MeasurableSet (C i) :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd) hF).inter
      ((hA i).prod (hA (n-i)))
  have hd : (↑(Finset.range (n+1)) : Set Nat).PairwiseDisjoint C := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hij ((show z.1.1=i from hz.2.1).symm.trans (show z.1.1=j from hz'.2.1))
  have hcover : (fun z : (Nat × Real) × (Nat × Real) => z.1+z.2) ⁻¹'
        (Prod.snd ⁻¹' B ∩ A n) = ⋃ i ∈ Finset.range (n+1), C i := by
    ext z
    constructor
    · intro hz
      have ht : z.1.1+z.2.1=n := hz.2
      exact mem_iUnion.mpr ⟨z.1.1,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
        hz.1,rfl,by show z.2.1=n-z.1.1; omega⟩⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      obtain ⟨hi,hz⟩ := mem_iUnion.mp hi
      have h1 : z.1.1=i := hz.2.1
      have h2 : z.2.1=n-i := hz.2.2
      exact ⟨hz.1,by change z.1.1+z.2.1=n; have := Finset.mem_range.mp hi; omega⟩
  change (Measure.map Prod.snd ((mu.conv nu).restrict (A n))) B = _
  rw [Measure.map_apply measurable_snd hB,Measure.restrict_apply hpre,Measure.conv,
    Measure.map_apply hAdd (hpre.inter (hA n)),hcover,
    measure_biUnion_finset hd (fun i _ => hm i)]
  apply Finset.sum_congr rfl
  intro i hi
  change (mu.prod nu) (C i) = ((slice mu i).conv (slice nu (n-i))) B
  unfold Measure.conv
  have hAddR : Measurable (fun z : Real × Real => z.1+z.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hAddR hB]
  change (mu.prod nu) (C i) = ((slice mu i).prod (slice nu (n-i))) F
  dsimp [slice]
  have hmap : Measurable (Prod.map (Prod.snd : Nat × Real → Real) (Prod.snd : Nat × Real → Real)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_prod_map _ _ measurable_snd measurable_snd,
    Measure.map_apply hmap hF,Measure.prod_restrict,
    Measure.restrict_apply (hmap hF)]
  rfl

/-- Two normalized convolution factorizations with complementary supports
are uniquely determined degree by degree. -/
private theorem localCoeff (a b c d : Nat → Measure Real)
    (ha : ∀ n, IsFiniteMeasure (a n)) (hb : ∀ n, IsFiniteMeasure (b n))
    (hc : ∀ n, IsFiniteMeasure (c n)) (hd : ∀ n, IsFiniteMeasure (d n))
    (h0a : a 0 = Measure.dirac 0) (h0b : b 0 = Measure.dirac 0)
    (h0c : c 0 = Measure.dirac 0) (h0d : d 0 = Measure.dirac 0)
    (U : Set Real) (hU : MeasurableSet U)
    (hsa : ∀ n > 0, ∀ᵐ x ∂a n, x ∈ U)
    (hsb : ∀ n > 0, ∀ᵐ x ∂b n, x ∈ Uᶜ)
    (hsc : ∀ n > 0, ∀ᵐ x ∂c n, x ∈ U)
    (hsd : ∀ n > 0, ∀ᵐ x ∂d n, x ∈ Uᶜ)
    (he : ∀ n : Nat, (∑ i ∈ Finset.range (n+1), (a i).conv (b (n-i))) =
        ∑ i ∈ Finset.range (n+1), (c i).conv (d (n-i))) :
    ∀ n, a n = c n ∧ b n = d n := by
  let (n : Nat) : IsFiniteMeasure (a n) := ha n
  let (n : Nat) : IsFiniteMeasure (b n) := hb n
  let (n : Nat) : IsFiniteMeasure (c n) := hc n
  let (n : Nat) : IsFiniteMeasure (d n) := hd n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,h0a,h0b,h0c,h0d]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hmid : (∑ i ∈ Finset.range k, (a (i+1)).conv (b (k-i))) =
          ∑ i ∈ Finset.range k, (c (i+1)).conv (d (k-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [(ih (i+1) (by omega)).1,(ih (k-i) (by omega)).2]
      have hsplit (f g : Nat → Measure Real)
          (hf : f 0 = Measure.dirac 0) (hg : g 0 = Measure.dirac 0)
          (hF : IsFiniteMeasure (f (k+1))) (hG : IsFiniteMeasure (g (k+1))) :
          (∑ i ∈ Finset.range (k+1+1), (f i).conv (g (k+1-i))) =
          (∑ i ∈ Finset.range k, (f (i+1)).conv (g (k-i))) + g (k+1) + f (k+1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hg, Measure.conv_dirac_zero]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero,hf,Measure.dirac_zero_conv]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [show k+1-(i+1)=k-i by omega]
      have h := (hsplit a b h0a h0b (ha _) (hb _)).symm.trans
        ((he (k+1)).trans (hsplit c d h0c h0d (hc _) (hd _)))
      rw [hmid] at h
      have hsum : a (k+1)+b (k+1) = c (k+1)+d (k+1) := by
        ext A hA
        have hh := congrArg (fun mu : Measure Real => mu A) h
        simp only [Measure.add_apply,Measure.finsetSum_apply] at hh ⊢
        have hfin : (∑ i ∈ Finset.range k, ((c (i+1)).conv (d (k-i))) A) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
        apply (ENNReal.add_right_inj hfin).mp
        simpa only [add_assoc,add_left_comm,add_comm] using hh
      have hsupport (mu : Measure Real) (V : Set Real)
          (hm : ∀ᵐ x ∂mu, x ∈ V) : mu.restrict Vᶜ = 0 := by
        apply Measure.restrict_eq_zero.mpr
        exact ae_iff.mp hm
      have hap := Measure.restrict_eq_self_of_ae_mem (hsa (k+1) (by omega))
      have hcp := Measure.restrict_eq_self_of_ae_mem (hsc (k+1) (by omega))
      have hbn := Measure.restrict_eq_self_of_ae_mem (hsb (k+1) (by omega))
      have hdn := Measure.restrict_eq_self_of_ae_mem (hsd (k+1) (by omega))
      have haz := hsupport _ _ (hsa (k+1) (by omega))
      have hcz := hsupport _ _ (hsc (k+1) (by omega))
      have hbz := hsupport _ _ (hsb (k+1) (by omega))
      have hdz := hsupport _ _ (hsd (k+1) (by omega))
      constructor
      · have hh := congrArg (fun mu : Measure Real => mu.restrict U) hsum
        simpa [Measure.restrict_add,hap,hcp,show (b (k+1)).restrict U = 0 by simpa only [compl_compl] using hbz,show (d (k+1)).restrict U = 0 by simpa only [compl_compl] using hdz] using hh
      · have hh := congrArg (fun mu : Measure Real => mu.restrict Uᶜ) hsum
        simpa [Measure.restrict_add,haz,hcz,hbn,hdn] using hh

/-- Probability factors on complementary signed time-position supports
with positive zero atoms are uniquely determined by their convolution. -/
private theorem localFactor (a b c d : Measure (Nat × Real))
    [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] [IsProbabilityMeasure d]
    (U : Set Real) (hU : MeasurableSet U)
    (ha : ∀ᵐ z ∂a, z=0 ∨ 0<z.1 ∧ z.2∈U)
    (hb : ∀ᵐ z ∂b, z=0 ∨ 0<z.1 ∧ z.2∈Uᶜ)
    (hc : ∀ᵐ z ∂c, z=0 ∨ 0<z.1 ∧ z.2∈U)
    (hd : ∀ᵐ z ∂d, z=0 ∨ 0<z.1 ∧ z.2∈Uᶜ)
    (hpa : 0<a {0}) (hpb : 0<b {0}) (hpc : 0<c {0}) (hpd : 0<d {0})
    (he : a.conv b = c.conv d) : a=c ∧ b=d := by
  let A (n : Nat) : Set (Nat × Real) := {z | z.1=n}
  have hA (n : Nat) : MeasurableSet (A n) := measurable_fst (measurableSet_singleton n)
  let slice (m : Measure (Nat × Real)) (n : Nat) := (m.restrict (A n)).map Prod.snd
  let H (V : Set Real) : Set (Nat × Real) := {z | z=0 ∨ 0<z.1 ∧ z.2∈V}
  have hslice0 (m : Measure (Nat × Real)) (V : Set Real)
      (hm : ∀ᵐ z ∂m, z ∈ H V) : slice m 0 = m {0} • Measure.dirac 0 := by
    have he : A 0 =ᵐ[m] ({0} : Set (Nat × Real)) := by
      filter_upwards [hm] with z hz
      apply propext
      change z.1=0 ↔ z=0
      constructor
      · intro hn
        rcases hz with hz|hz
        · exact hz
        · omega
      · rintro rfl
        rfl
    dsimp [slice]
    rw [Measure.restrict_congr_set he,Measure.restrict_singleton,Measure.map_smul,
      Measure.map_dirac' measurable_snd]
    rfl
  have hsupp (m : Measure (Nat × Real)) (V : Set Real) (hV : MeasurableSet V)
      (hm : ∀ᵐ z ∂m, z ∈ H V) (n : Nat) (hn : 0<n) :
      ∀ᵐ x ∂slice m n, x∈V := by
    change ∀ᵐ x ∂(m.restrict (A n)).map Prod.snd, x∈V
    exact (ae_map_iff (p := fun x : Real => x∈V) measurable_snd.aemeasurable hV).mpr (by
      apply (ae_restrict_iff' (hA n)).mpr
      filter_upwards [hm] with z hz hzn
      have hzn' : z.1=n := hzn
      rcases hz with hz|hz
      · rw [hz] at hzn'
        change 0 = n at hzn'
        omega
      · exact hz.2)
  let w (m : Measure (Nat × Real)) : ENNReal := m {0}
  have hfin (m : Measure (Nat × Real)) [IsProbabilityMeasure m] : w m ≠ ⊤ := measure_ne_top _ _
  have hsc0 (m : Measure (Nat × Real)) [IsProbabilityMeasure m] (V : Set Real)
      (hm : ∀ᵐ z ∂m, z∈H V) (hp : 0<w m) :
      (w m)⁻¹ • slice m 0 = Measure.dirac 0 := by
    rw [hslice0 m V hm,smul_smul,ENNReal.inv_mul_cancel (ne_of_gt hp) (hfin m),one_smul]
  have hsf (m : Measure (Nat × Real)) [IsProbabilityMeasure m]
      (hp : 0<w m) (n : Nat) : IsFiniteMeasure ((w m)⁻¹ • slice m n) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ne_of_gt hp)).lt_top
      (measure_lt_top _ _)
  have hconv (m t : Measure (Nat × Real)) [IsProbabilityMeasure m] [IsProbabilityMeasure t] (n : Nat) :
      slice (m.conv t) n = ∑ i ∈ Finset.range (n+1), (slice m i).conv (slice t (n-i)) :=
    localSlice m t n
  have hprod (m t : Measure (Nat × Real)) [IsProbabilityMeasure m] [IsProbabilityMeasure t]
      (V W : Set Real) (hm : ∀ᵐ z ∂m, z∈H V) (ht : ∀ᵐ z ∂t, z∈H W) :
      slice (m.conv t) 0 = (w m*w t) • Measure.dirac 0 := by
    rw [hconv m t 0]
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero,
      hslice0 m V hm,hslice0 t W ht]
    rw [Measure.conv_smul_left,Measure.conv_smul_right,Measure.dirac_zero_conv,smul_smul]
  have hmprod : w a*w b = w c*w d := by
    have hh := congrArg (fun m => slice m 0) he
    rw [hprod a b U Uᶜ ha hb,hprod c d U Uᶜ hc hd] at hh
    have ht := congrArg (fun m : Measure Real => m univ) hh
    simpa [Measure.smul_apply,smul_eq_mul] using ht
  have hcoeff (m t : Measure (Nat × Real)) [IsProbabilityMeasure m] [IsProbabilityMeasure t]
      (hm : 0<w m) (ht : 0<w t) (n : Nat) :
      (∑ i ∈ Finset.range (n+1), ((w m)⁻¹ • slice m i).conv ((w t)⁻¹ • slice t (n-i))) =
        (w m*w t)⁻¹ • slice (m.conv t) n := by
    have (i : Nat) : IsFiniteMeasure ((w t)⁻¹ • slice t i) := hsf t ht i
    rw [hconv m t n,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Measure.conv_smul_left,Measure.conv_smul_right,smul_smul,ENNReal.mul_inv]
    · exact Or.inl (ne_of_gt hm)
    · exact Or.inl (hfin m)
  have hncoeff (n : Nat) :
      (∑ i ∈ Finset.range (n+1), ((w a)⁻¹ • slice a i).conv ((w b)⁻¹ • slice b (n-i))) =
      ∑ i ∈ Finset.range (n+1), ((w c)⁻¹ • slice c i).conv ((w d)⁻¹ • slice d (n-i)) := by
    rw [hcoeff a b hpa hpb,hcoeff c d hpc hpd,hmprod,he]
  have hnorm := localCoeff (fun n => (w a)⁻¹ • slice a n) (fun n => (w b)⁻¹ • slice b n)
    (fun n => (w c)⁻¹ • slice c n) (fun n => (w d)⁻¹ • slice d n)
    (hsf a hpa) (hsf b hpb) (hsf c hpc) (hsf d hpd)
    (hsc0 a U ha hpa) (hsc0 b Uᶜ hb hpb) (hsc0 c U hc hpc) (hsc0 d Uᶜ hd hpd)
    U hU
    (fun n hn => Measure.ae_smul_measure (hsupp a U hU ha n hn) _)
    (fun n hn => Measure.ae_smul_measure (hsupp b Uᶜ hU.compl hb n hn) _)
    (fun n hn => Measure.ae_smul_measure (hsupp c U hU hc n hn) _)
    (fun n hn => Measure.ae_smul_measure (hsupp d Uᶜ hU.compl hd n hn) _) hncoeff
  have hdet (m t : Measure (Nat × Real)) (hs : ∀ n, slice m n = slice t n) : m=t := by
    apply Measure.ext
    intro B hB
    let C (n : Nat) := B ∩ A n
    have hm (n : Nat) : MeasurableSet (C n) := hB.inter (hA n)
    have hdis : Pairwise (Disjoint on C) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact hij ((show z.1=i from hi.2).symm.trans (show z.1=j from hj.2))
    have hcover : B = ⋃ n, C n := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.1,hz,rfl⟩
      · intro hz
        obtain ⟨n,hn⟩ := mem_iUnion.mp hz
        exact hn.1
    rw [hcover,measure_iUnion hdis hm,measure_iUnion hdis hm]
    apply tsum_congr
    intro n
    let D : Set Real := (fun x => (n,x)) ⁻¹' B
    have hD : MeasurableSet D := (measurable_const.prodMk measurable_id) hB
    have hEq : C n = Prod.snd ⁻¹' D ∩ A n := by
      ext z
      constructor
      · rintro ⟨hz,hn⟩
        have hn' : z.1=n := hn
        exact ⟨by simpa [D,← hn'] using hz,hn⟩
      · rintro ⟨hz,hn⟩
        have hn' : z.1=n := hn
        exact ⟨by simpa [D,← hn'] using hz,hn⟩
    rw [hEq,← Measure.restrict_apply (measurable_snd hD),← Measure.restrict_apply (measurable_snd hD),
      ← Measure.map_apply measurable_snd hD,← Measure.map_apply measurable_snd hD]
    exact congrArg (fun m : Measure Real => m D) (hs n)
  have hnormlaw (m t : Measure (Nat × Real)) [IsProbabilityMeasure m] [IsProbabilityMeasure t]
      (hm : 0<w m) (ht : 0<w t) (hs : ∀ n, (w m)⁻¹ • slice m n = (w t)⁻¹ • slice t n) :
      m=t := by
    have hh : (w m)⁻¹ • m = (w t)⁻¹ • t := by
      apply hdet
      intro n
      dsimp [slice]
      rw [Measure.restrict_smul,Measure.restrict_smul,Measure.map_smul,Measure.map_smul]
      exact hs n
    have hw := congrArg (fun m : Measure (Nat × Real) => m univ) hh
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hw
    have hw' : w m = w t := by simpa using congrArg Inv.inv hw
    rw [← hw'] at hh
    have hmul := congrArg (fun k : Measure (Nat × Real) => w m • k) hh
    simpa only [smul_smul,ENNReal.mul_inv_cancel (ne_of_gt hm) (hfin m),one_smul] using hmul
  exact ⟨hnormlaw a c hpa hpc (fun n => (hnorm n).1),
    hnormlaw b d hpb hpd (fun n => (hnorm n).2)⟩

/-- Bounded complex coefficients are determined by their power series on
the real interval (0,1). Extract one coefficient at a time at zero. -/
private theorem localUniqueness (a b : Nat → Complex) (C : Real) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (he : ∀ s : Real, 0 < s → s < 1 →
      (∑' n, (s : Complex)^n * a n) = ∑' n, (s : Complex)^n * b n) :
    ∀ n, a n = b n := by
  let r (j : Nat) : Real := 1/((j : Real)+2)
  have hr (j : Nat) : 0 < r j := by dsimp [r]; positivity
  have hr2 (j : Nat) : r j ≤ 1/2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < (j : Real)+2)).mpr
    nlinarith [Nat.cast_nonneg (α := Real) j]
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)
    have ht : Tendsto (fun j : Nat => j+1) atTop atTop := tendsto_add_atTop_nat 1
    simpa [r, Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h.comp ht
  have hsum (s : Real) (hs : 0 ≤ s) (hs1 : s < 1) (f : Nat → Complex)
      (hf : ∀ n, ‖f n‖ ≤ C) : Summable (fun n => (s : Complex)^n*f n) := by
    apply (summable_geometric_of_lt_one hs hs1).mul_right C |>.of_norm_bounded
    intro n
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg hs _)
  have ht (f : Nat → Complex) (hf : ∀ n, ‖f n‖ ≤ C) (n : Nat) :
      Tendsto (fun j => ∑' k : Nat, (r j : Complex)^k*f (k+n)) atTop
        (𝓝 (f n)) := by
    have hlim : Tendsto (fun j => ∑' k : Nat, (r j : Complex)^k*f (k+n)) atTop
        (𝓝 (∑' k : Nat, (0 : Complex)^k*f (k+n))) := by
      apply tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : Real))
          (by norm_num : (1/2 : Real)<1)).mul_right C)
      · intro k
        exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrlim).pow k).mul
          tendsto_const_nhds
      · filter_upwards [] with j k
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr j)]
        exact mul_le_mul (pow_le_pow_left₀ (hr j).le (hr2 j) k) (hf _) (norm_nonneg _) (by positivity)
    have hzero : (∑' k : Nat, (0 : Complex)^k*f (k+n)) = f n := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        rw [zero_pow hk,zero_mul]
    rwa [hzero] at hlim
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail (j : Nat) :
        (∑' k : Nat, (r j : Complex)^k*a (k+n)) =
          ∑' k : Nat, (r j : Complex)^k*b (k+n) := by
      have hs1 : r j < 1 := (hr2 j).trans_lt (by norm_num)
      have hh := he (r j) (hr j) hs1
      have hsa := hsum (r j) (hr j).le hs1 a ha
      have hsb := hsum (r j) (hr j).le hs1 b hb
      rw [← hsa.sum_add_tsum_nat_add n,← hsb.sum_add_tsum_nat_add n] at hh
      have hfin : (∑ k ∈ Finset.range n, (r j : Complex)^k*a k) =
          ∑ k ∈ Finset.range n, (r j : Complex)^k*b k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih k (Finset.mem_range.mp hk)]
      rw [hfin] at hh
      have ht' := add_left_cancel hh
      simp_rw [pow_add, mul_assoc, mul_left_comm ((r j : Complex)^_) ((r j : Complex)^n)] at ht'
      rw [tsum_mul_left,tsum_mul_left] at ht'
      exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (ne_of_gt (hr j)))) ht'
    have ha' := ht a ha n
    have hb' := ht b hb n
    exact tendsto_nhds_unique ha' (hb'.congr fun j => (htail j).symm)


/-- The mixed probability generating and Fourier transform determines a
probability measure on nonnegative integer time and real position. -/
private theorem localMixed (mu nu : Measure (Nat × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (h : ∀ s theta : Real, 0 < s → s < 1 →
      (∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂mu) =
      ∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂nu) :
    mu = nu := by
  let A (n : Nat) : Set (Nat × Real) := {z | z.1=n}
  have hA (n : Nat) : MeasurableSet (A n) := measurable_fst (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => hij ((show z.1=i from hi).symm.trans (show z.1=j from hj))
  have hu : (⋃ n, A n) = univ := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨z.1,rfl⟩
  let slice (m : Measure (Nat × Real)) (n : Nat) := (m.restrict (A n)).map Prod.snd
  let f (theta : Real) (x : Real) := Complex.exp (Complex.I*(↑(theta*x) : Complex))
  have hf (theta : Real) : Measurable (f theta) := by dsimp [f]; fun_prop
  have hnorm (theta x : Real) : ‖f theta x‖ = 1 := by
    simp [f,Complex.norm_exp,Complex.mul_re]
  have hbound (m : Measure (Nat × Real)) [IsProbabilityMeasure m] (theta : Real) (n : Nat) :
      ‖∫ x, f theta x ∂slice m n‖ ≤ 1 := by
    calc
      _ ≤ ∫ x, ‖f theta x‖ ∂slice m n := norm_integral_le_integral_norm _
      _ = ((m (A n)).toReal) := by
        simp_rw [hnorm]
        rw [integral_const,measureReal_def]
        simp [slice,Measure.map_apply measurable_snd MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ]
      _ ≤ 1 := by
        have hh := ENNReal.toReal_mono (by simp : m univ ≠ ⊤) (measure_mono (subset_univ (A n)))
        simpa using hh
  have hseries (m : Measure (Nat × Real)) [IsProbabilityMeasure m] (s theta : Real)
      (hs : 0 < s) (hs1 : s < 1) :
      (∫ z, (s : Complex)^z.1*f theta z.2 ∂m) =
        ∑' n, (s : Complex)^n*(∫ x, f theta x ∂slice m n) := by
    let g (z : Nat × Real) := (s : Complex)^z.1*f theta z.2
    have hg : Measurable g := ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul ((hf theta).comp measurable_snd)
    have hi : Integrable g m := (integrable_const (1 : Real)).mono'
      hg.aestronglyMeasurable (Eventually.of_forall fun z => by
        dsimp [g]
        rw [norm_mul,hnorm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
        exact pow_le_one₀ hs.le hs1.le)
    have hh := integral_iUnion hA hd (hi.integrableOn (s := ⋃ n, A n))
    rw [hu,Measure.restrict_univ] at hh
    change (∫ z, g z ∂m) = _
    rw [hh]
    apply tsum_congr
    intro n
    have he : (∫ z in A n, g z ∂m) =
        ∫ z in A n, (s : Complex)^n*f theta z.2 ∂m :=
      setIntegral_congr_fun (hA n) (fun z hz => by
        have hz' : z.1=n := hz
        simp [g,hz'])
    rw [he,integral_const_mul]
    congr 1
    exact (integral_map measurable_snd.aemeasurable (hf theta).aestronglyMeasurable).symm
  have hslice (n : Nat) : slice mu n = slice nu n := by
    apply Measure.ext_of_charFun
    funext theta
    have hh := localUniqueness (fun k => ∫ x, f theta x ∂slice mu k)
      (fun k => ∫ x, f theta x ∂slice nu k) 1 (by norm_num)
      (hbound mu theta) (hbound nu theta) (fun s hs hs1 => by
        rw [← hseries mu s theta hs hs1,← hseries nu s theta hs hs1]
        exact h s theta hs hs1) n
    simpa [charFun_apply_real,f,mul_comm] using hh
  apply Measure.ext
  intro B hB
  let C (n : Nat) : Set (Nat × Real) := B ∩ A n
  have hm (n : Nat) : MeasurableSet (C n) := hB.inter (hA n)
  have hdis : Pairwise (Disjoint on C) := by
    intro i j hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  have hcover : B = ⋃ n, C n := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨z.1,hz,rfl⟩
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact hn.1
  rw [hcover,measure_iUnion hdis hm,measure_iUnion hdis hm]
  apply tsum_congr
  intro n
  let D : Set Real := (fun x => (n,x)) ⁻¹' B
  have hD : MeasurableSet D := (measurable_const.prodMk measurable_id) hB
  have hEq : C n = Prod.snd ⁻¹' D ∩ A n := by
    ext z
    constructor
    · rintro ⟨hz,hn⟩
      have hn' : z.1=n := hn
      exact ⟨by simpa [D,← hn'] using hz,hn⟩
    · rintro ⟨hz,hn⟩
      have hn' : z.1=n := hn
      exact ⟨by simpa [D,← hn'] using hz,hn⟩
  rw [hEq,← Measure.restrict_apply (measurable_snd hD),← Measure.restrict_apply (measurable_snd hD),
    ← Measure.map_apply measurable_snd hD,← Measure.map_apply measurable_snd hD]
  exact congrArg (fun m : Measure Real => m D) (hslice n)

/-- A finite intensity on a measurable additive commutative monoid produces
a compound Poisson probability law for every bounded multiplicative character. -/
private theorem localCP {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] [MeasurableSingletonClass E] (Λ : Measure E) [IsFiniteMeasure Λ]
    (H : Set E) (hH : MeasurableSet H) (hzero : (0 : E) ∈ H)
    (haddH : ∀ x y, x ∈ H → y ∈ H → x+y ∈ H)
    (hΛH : ∀ᵐ x ∂Λ, x ∈ H) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ 0 < ν {0} ∧ (∀ᵐ x ∂ν, x ∈ H) ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂ν) = Complex.exp (∫ x, (f x - 1) ∂Λ) := by
  let a : Real := (Λ Set.univ).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hΛ : Λ Set.univ = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal (measure_ne_top Λ _)).symm
  let sumMap (k : Nat) (x : Fin k → E) : E := ∑ i, x i
  have hsum (k : Nat) : Measurable (sumMap k) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  let weight (k : Nat) : Real := Real.exp (-a) / (k.factorial : Real)
  have hw (k : Nat) : 0 ≤ weight k := by dsimp [weight]; positivity
  let C (k : Nat) : Measure E := ENNReal.ofReal (weight k) •
    Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)
  let ν := Measure.sum C
  have hmass (k : Nat) : C k Set.univ =
      ENNReal.ofReal (Real.exp (-a) * (a^k / (k.factorial : Real))) := by
    change (ENNReal.ofReal (weight k) •
      Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)) Set.univ = _
    rw [Measure.smul_apply, Measure.map_apply (hsum k) MeasurableSet.univ]
    simp only [Set.preimage_univ, Measure.pi_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hΛ, smul_eq_mul]
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (hw k)]
    congr 1
    dsimp [weight]
    ring
  have hseries : HasSum (fun k : Nat => Real.exp (-a) *
      (a^k / (k.factorial : Real))) 1 := by
    have hh := (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-a))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    exact hh
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change (Measure.sum C) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hmass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hseries.summable,
      hseries.tsum_eq, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := hprob
  have hmassH : Λ H = Λ Set.univ := by
    have hn : Λ Hᶜ = 0 := ae_iff.mp hΛH
    have hh := measure_add_measure_compl (μ := Λ) hH
    rw [hn,add_zero] at hh
    exact hh
  have hC (k : Nat) : C k Hᶜ = 0 := by
    have hs : MeasurableSet (Set.pi Set.univ (fun _ : Fin k => H)) :=
      MeasurableSet.pi (Set.to_countable _) (fun _ _ => hH)
    have hmass' : (Measure.pi fun _ : Fin k => Λ) (Set.pi Set.univ (fun _ : Fin k => H)) =
        (Measure.pi fun _ : Fin k => Λ) Set.univ := by
      rw [Measure.pi_pi,Measure.pi_univ]
      simp_rw [hmassH]
    have hnull : (Measure.pi fun _ : Fin k => Λ) (Set.pi Set.univ (fun _ : Fin k => H))ᶜ = 0 := by
      rw [measure_compl hs (measure_ne_top _ _),hmass',tsub_self]
    change (ENNReal.ofReal (weight k) • Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ)) Hᶜ = 0
    rw [Measure.smul_apply,Measure.map_apply (hsum k) hH.compl]
    have hh : (Measure.pi fun _ : Fin k => Λ) ((sumMap k) ⁻¹' Hᶜ) = 0 := by
      apply measure_mono_null _ hnull
      intro x hx hx'
      apply hx
      change sumMap k x ∈ H
      dsimp [sumMap]
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simpa using hzero
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi]
        exact haddH _ _ (hx' i (Set.mem_univ i)) ih
    rw [hh,smul_zero]
  have hνH : ∀ᵐ x ∂ν, x ∈ H := by
    apply ae_iff.mpr
    change (Measure.sum C) Hᶜ = 0
    rw [Measure.sum_apply _ hH.compl]
    simp_rw [hC]
    simp
  have hpos : 0 < ν {0} := by
    have he : C 0 {0} = ENNReal.ofReal (Real.exp (-a)) := by
      change (ENNReal.ofReal (weight 0) • Measure.map (sumMap 0) (Measure.pi fun _ : Fin 0 => Λ)) {0} = _
      rw [Measure.smul_apply,Measure.map_apply (hsum 0) (measurableSet_singleton 0)]
      have hpre : sumMap 0 ⁻¹' {0} = Set.univ := by ext x; simp [sumMap]
      rw [hpre,Measure.pi_univ]
      simp [weight]
    have hh : C 0 {0} ≤ ν {0} := by
      change C 0 {0} ≤ Measure.sum C {0}
      rw [Measure.sum_apply _ (measurableSet_singleton 0)]
      exact ENNReal.le_tsum 0
    rw [he] at hh
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hh
  refine ⟨ν, hprob, hpos, hνH, ?_⟩
  intro f hf hb h0 hadd
  have mapSum (k : Nat) (x : Fin k → E) : f (sumMap k x) = ∏ i, f (x i) := by
    dsimp [sumMap]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hadd, ih]
  have hfν : Integrable f ν := (integrable_const (1 : Real)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hfΛ : Integrable f Λ := (integrable_const (1 : Real)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  let z : Complex := ∫ x, f x ∂Λ
  have hterm (k : Nat) : (∫ x, f x ∂C k) =
      Complex.exp (-(a : Complex)) * (z^k / (k.factorial : Complex)) := by
    change (∫ x, f x ∂(ENNReal.ofReal (weight k) •
      Measure.map (sumMap k) (Measure.pi fun _ : Fin k => Λ))) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw k),
      integral_map (hsum k).aemeasurable hf.aestronglyMeasurable]
    simp_rw [mapSum]
    rw [integral_fintype_prod_eq_pow]
    simp only [Fintype.card_fin, z, weight, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hz : (∫ x, (f x - 1) ∂Λ) = z - (a : Complex) := by
    rw [integral_sub hfΛ (integrable_const _), integral_const]
    simp [z,a,measureReal_def,Complex.real_smul]
  change (∫ x, f x ∂Measure.sum C) = _
  rw [integral_sum_measure hfν]
  simp_rw [hterm]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, hz]
  congr 1
  ring

/-- Signed logarithmic jumps clipped outside the sign event produce a
supported probability measure with positive atom at the additive identity. -/
private theorem localSupported {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (A : Nat → Set Omega) (hA : ∀ n, MeasurableSet (A n))
    (H : Set E) (hH : MeasurableSet H) (hzero : (0 : E) ∈ H)
    (haddH : ∀ x y, x∈H → y∈H → x+y∈H)
    (hXA : ∀ n w, w∈A n → X n w∈H) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧ 0 < nu {0} ∧
      (∀ᵐ x ∂nu, x∈H) ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x*f y) →
        (∫ x, f x ∂nu) = Complex.exp (-(∑' n : Nat,
          ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            ∫ w, (A n).indicator (fun w => 1-f (X n w)) w ∂P)) := by
  classical
  let Y (n : Nat) : Omega → E := fun w => if w ∈ A n then X n w else 0
  have hY (n : Nat) : Measurable (Y n) :=
    Measurable.ite (hA n) (hX n) measurable_const
  let mu (n : Nat) := P.map (Y n)
  have hm (n : Nat) : IsProbabilityMeasure (mu n) :=
    Measure.isProbabilityMeasure_map (hY n).aemeasurable
  let w (n : Nat) : Real := q^(n+1)/(n+1 : Real)
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  have hs : Summable w := by
    apply Summable.of_nonneg_of_le hw _ (summable_geometric_of_lt_one hq hq1)
    intro n
    dsimp [w]
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity : 0 < (n : Real)+1)).mpr
    have hn : 0 ≤ q^n := pow_nonneg hq _
    nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := Real) n)]
  let L := Measure.sum fun n => ENNReal.ofReal (w n) • mu n
  have hL : IsFiniteMeasure L := by
    constructor
    change (Measure.sum _) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,smul_eq_mul]
    have he (n : Nat) : mu n Set.univ = 1 := (hm n).measure_univ
    simp_rw [he,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure L := hL
  have hLH : ∀ᵐ x ∂L, x∈H := by
    apply ae_iff.mpr
    change (Measure.sum _) Hᶜ = 0
    rw [Measure.sum_apply _ hH.compl]
    have hn (n : Nat) : mu n Hᶜ = 0 := by
      dsimp [mu]
      rw [Measure.map_apply (hY n) hH.compl]
      have he : Y n ⁻¹' Hᶜ = ∅ := by
        ext x
        simp only [Set.mem_preimage,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_not]
        by_cases hx : x∈A n
        · simpa [Y,hx] using hXA n x hx
        · simp [Y,hx,hzero]
      simp [he]
    simp [Measure.smul_apply,hn]
  obtain ⟨nu,hnu,hpos,hnuH,hchar⟩ := localCP L H hH hzero haddH hLH
  refine ⟨nu,hnu,hpos,hnuH,?_⟩
  intro f hf hb h0 hadd
  rw [hchar f hf hb h0 hadd]
  have hi : Integrable (fun x => f x-1) L :=
    (integrable_const (2 : Real)).mono' (hf.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        calc ‖f x-1‖ ≤ ‖f x‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
             _ ≤ 2 := by norm_num; linarith [hb x])
  congr 1
  change (∫ x, f x-1 ∂Measure.sum _) = _
  rw [integral_sum_measure hi,← tsum_neg]
  apply tsum_congr
  intro n
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hw n),Complex.real_smul]
  have hmeas : Measurable (fun x => f x - 1) := hf.sub measurable_const
  change (w n : Complex) * (∫ x, f x - 1 ∂P.map (Y n)) = _
  rw [integral_map (hY n).aemeasurable hmeas.aestronglyMeasurable]
  have he : (∫ x, f (Y n x)-1 ∂P) =
      -(∫ x, (A n).indicator (fun x => 1-f (X n x)) x ∂P) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈A n <;> simp [Y,hx,h0] <;> ring
  rw [he]
  dsimp [w]
  ring

/-- Identify complementary signed factors from the joint logarithmic
transform using supported compound Poisson candidates and coefficient uniqueness. -/
private theorem localIdent {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (q : Real) (hq : 0≤q) (hq1 : q<1)
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (a b : Measure (Nat × Real)) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (U : Set Real) (hU : MeasurableSet U)
    (hAddU : ∀ x y : Real, x∈U → y∈U → x+y∈U)
    (hAddUc : ∀ x y : Real, x∈Uᶜ → y∈Uᶜ → x+y∈Uᶜ)
    (ha : ∀ᵐ z ∂a, z=0 ∨ 0<z.1 ∧ z.2∈U)
    (hb : ∀ᵐ z ∂b, z=0 ∨ 0<z.1 ∧ z.2∈Uᶜ)
    (hpa : 0<a {0}) (hpb : 0<b {0})
    (hTotal : ∀ s theta : Real, 0<s → s≤1 →
      (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂a.conv b) =
      Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
        ∫ w, 1-(s : Complex)^(n+1)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P))) :
    (∀ s theta : Real, 0<s → s≤1 →
      (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂a) =
      Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
        ∫ w, ({w | S (n+1) w∈U} : Set Omega).indicator
          (fun w => 1-(s : Complex)^(n+1)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex))) w ∂P))) ∧
    (∀ s theta : Real, 0<s → s≤1 →
      (∫ z, (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂b) =
      Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
        ∫ w, ({w | S (n+1) w∈Uᶜ} : Set Omega).indicator
          (fun w => 1-(s : Complex)^(n+1)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex))) w ∂P))) := by
  classical
  let H (V : Set Real) : Set (Nat × Real) := {z | z=0 ∨ 0<z.1 ∧ z.2∈V}
  have hH (V : Set Real) (hV : MeasurableSet V) : MeasurableSet (H V) :=
    (measurableSet_singleton 0).union ((measurableSet_lt measurable_const measurable_fst).inter (measurable_snd hV))
  have hzero (V : Set Real) : (0 : Nat × Real) ∈ H V := Or.inl rfl
  have haddH (V : Set Real) (hV : ∀ x y : Real, x∈V → y∈V → x+y∈V)
      (x y : Nat × Real) (hx : x∈H V) (hy : y∈H V) : x+y∈H V := by
    rcases hx with hx|hx
    · simpa [hx] using hy
    rcases hy with hy|hy
    · simpa [hy] using (show x ∈ H V from Or.inr hx)
    exact Or.inr ⟨by change 0<x.1+y.1; omega, hV _ _ hx.2 hy.2⟩
  let X (n : Nat) (w : Omega) := (n+1,S (n+1) w)
  have hX (n : Nat) : Measurable (X n) := measurable_const.prodMk (hS (n+1))
  let A (V : Set Real) (n : Nat) := {w | S (n+1) w∈V}
  have hA (V : Set Real) (hV : MeasurableSet V) (n : Nat) : MeasurableSet (A V n) := hS _ hV
  have hXA (V : Set Real) (n : Nat) (w : Omega) (hw : w∈A V n) : X n w∈H V :=
    Or.inr ⟨Nat.succ_pos _,hw⟩
  obtain ⟨c,hc,hpc,hcH,hcchar⟩ := localSupported P q hq hq1 X hX (A U) (hA U hU)
    (H U) (hH U hU) (hzero U) (haddH U hAddU) (hXA U)
  obtain ⟨d,hd,hpd,hdH,hdchar⟩ := localSupported P q hq hq1 X hX (A Uᶜ) (hA Uᶜ hU.compl)
    (H Uᶜ) (hH Uᶜ hU.compl) (hzero Uᶜ) (haddH Uᶜ hAddUc) (hXA Uᶜ)
  let _ : IsProbabilityMeasure c := hc
  let _ : IsProbabilityMeasure d := hd
  let wgt (n : Nat) : Real := q^(n+1)/(n+1 : Real)
  have hwt (n : Nat) : 0 ≤ wgt n := by dsimp [wgt]; positivity
  have hws : Summable wgt := by
    apply Summable.of_nonneg_of_le hwt _ (summable_geometric_of_lt_one hq hq1)
    intro n
    dsimp [wgt]
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity : 0 < (n : Real)+1)).mpr
    have hn : 0 ≤ q^n := pow_nonneg hq _
    nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := Real) n)]
  let F (s theta : Real) (z : Nat × Real) := (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex))
  have hF (s theta : Real) : Measurable (F s theta) :=
    ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul (by fun_prop)
  have hbF (s theta : Real) (hs : 0<s) (hs1 : s≤1) (z : Nat × Real) : ‖F s theta z‖ ≤ 1 := by
    have he : ‖Complex.exp (Complex.I*(↑(theta*z.2) : Complex))‖ = 1 := by simp [Complex.norm_exp,Complex.mul_re]
    dsimp [F]
    rw [norm_mul,he,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact pow_le_one₀ hs.le hs1
  have hF0 (s theta : Real) : F s theta 0 = 1 := by simp [F]
  have hFm (s theta : Real) (x y : Nat × Real) : F s theta (x+y) = F s theta x * F s theta y := by
    dsimp [F]
    rw [pow_add,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  let I (V : Set Real) (s theta : Real) (n : Nat) :=
    ∫ w, (A V n).indicator (fun w => 1-F s theta (X n w)) w ∂P
  have hbound (V : Set Real) (s theta : Real) (hs : 0<s) (hs1 : s≤1) (n : Nat) :
      ‖I V s theta n‖ ≤ 2 := by
    dsimp [I]
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := (2:Real))
      (f := (A V n).indicator (fun w => 1-F s theta (X n w)))
      (Eventually.of_forall fun z => by
        by_cases hz : z∈A V n
        · rw [Set.indicator_of_mem hz]
          exact (norm_sub_le _ _).trans (by simp; linarith [hbF s theta hs hs1 (X n z)])
        · simp [Set.indicator_of_notMem hz])
    simpa using h
  have hsumm (V : Set Real) (s theta : Real) (hs : 0<s) (hs1 : s≤1) :
      Summable (fun n => (wgt n : Complex)*I V s theta n) := by
    apply (hws.mul_right 2).of_norm_bounded
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwt n)]
    exact mul_le_mul_of_nonneg_left (hbound V s theta hs hs1 n) (hwt n)
  have hsplit (s theta : Real) (hs : 0<s) (hs1 : s≤1) (n : Nat) :
      I U s theta n + I Uᶜ s theta n = ∫ w, 1-F s theta (X n w) ∂P := by
    have hi : Integrable (fun w => 1-F s theta (X n w)) P :=
      (integrable_const (2 : Real)).mono' ((measurable_const.sub ((hF s theta).comp (hX n))).aestronglyMeasurable)
        (Eventually.of_forall fun z => (norm_sub_le _ _).trans (by simp; linarith [hbF s theta hs hs1 (X n z)]))
    dsimp [I]
    rw [← integral_add (hi.indicator (hA U hU n)) (hi.indicator (hA Uᶜ hU.compl n))]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z∈A U n
    · have hz' : z∉A Uᶜ n := by
        change ¬ ¬ S (n+1) z ∈ U
        exact not_not_intro hz
      simp [hz,hz']
    · have hz' : z∈A Uᶜ n := hz
      simp [hz,hz']
  have hconvchar (s theta : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ z, F s theta z ∂c.conv d) = (∫ z, F s theta z ∂c)*(∫ z, F s theta z ∂d) := by
    have hi : Integrable (F s theta) (c.conv d) :=
      (integrable_const (1 : Real)).mono' (hF s theta).aestronglyMeasurable (Eventually.of_forall (hbF s theta hs hs1))
    rw [integral_conv hi]
    simp_rw [hFm,integral_const_mul,integral_mul_const]
  have hprod : a.conv b = c.conv d := by
    apply localMixed
    intro s theta hs hs1
    change (∫ z, F s theta z ∂a.conv b) = ∫ z, F s theta z ∂c.conv d
    rw [hTotal s theta hs hs1.le,hconvchar s theta hs hs1.le,
      hcchar _ (hF s theta) (hbF s theta hs hs1.le) (hF0 s theta) (hFm s theta),
      hdchar _ (hF s theta) (hbF s theta hs hs1.le) (hF0 s theta) (hFm s theta),
      ← Complex.exp_add]
    congr 1
    change -(∑' n, (wgt n : Complex)* (∫ w, 1-F s theta (X n w) ∂P)) =
      -(∑' n, (wgt n : Complex)*I U s theta n) + -(∑' n, (wgt n : Complex)*I Uᶜ s theta n)
    rw [← neg_add, ← (hsumm U s theta hs hs1.le).tsum_add (hsumm Uᶜ s theta hs hs1.le)]
    congr 1
    apply tsum_congr
    intro n
    rw [← mul_add,hsplit s theta hs hs1.le n]
  obtain ⟨hac,hbd⟩ := localFactor a b c d U hU ha hb hcH hdH hpa hpb hpc hpd hprod
  constructor
  · intro s theta hs hs1
    rw [hac]
    exact hcchar (F s theta) (hF s theta) (hbF s theta hs hs1) (hF0 s theta) (hFm s theta)
  · intro s theta hs hs1
    rw [hbd]
    exact hdchar (F s theta) (hF s theta) (hbF s theta hs hs1) (hF0 s theta) (hFm s theta)
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 ≤ S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega < 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) := by
  dsimp only
  let q : Real := 1-p
  have hq : 0≤q := sub_nonneg.mpr hp.2.le
  have hq1 : q<1 := sub_lt_self 1 hp.1
  let K (w : Omega) := sSup {j : Nat | j ≤ Gamma w ∧ S j w =
    sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
  let M (w : Omega) := sInf {j : Nat | j ≤ Gamma w ∧ S j w =
    sInf ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
  let U : Set Real := Set.Ici 0
  have hU : MeasurableSet U := measurableSet_Ici
  have hAddU (x y : Real) (hx : x∈U) (hy : y∈U) : x+y∈U := by
    change 0 ≤ x+y
    exact add_nonneg (show 0 ≤ x from hx) (show 0 ≤ y from hy)
  have hAddUc (x y : Real) (hx : x∈Uᶜ) (hy : y∈Uᶜ) : x+y∈Uᶜ := by
    simp only [U, Set.compl_Ici, Set.mem_Iio] at hx hy ⊢
    exact add_neg hx hy
  obtain ⟨hHigh,hLow,hLast,hLowLast,hFirst,hLowFirst,hN⟩ :=
    geometricWalkSelectorsMeasurable P S Gamma p hp hSMeas hGammaMeas hZero
      hIncrements hGeo hGeoIndependent
  have hK : Measurable K := hLast
  have hM : Measurable M := hLowFirst
  have hKle (w : Omega) : K w ≤ Gamma w := by
    have hh := finiteReversalExtremumIndices (fun j => S j w) (Gamma w)
    exact hh.2.1
  have hcriterion (w : Omega) :
      (∀ j : Nat, j < K w → S j w ≤ S (K w) w) ∧
      (∀ j : Nat, 0 < j → j ≤ Gamma w-K w →
        S (K w+j) w-S (K w) w < 0) := by
    have h := (finiteWalkMaximumSelectorEvents (fun j => S j w) (K w) (Gamma w-K w)).2
    have he : K w+(Gamma w-K w) = Gamma w := by have := hKle w; omega
    simp only [he] at h
    exact h.mp rfl
  let Y (w : Omega) := (K w,S (K w) w)
  let Z (w : Omega) := (Gamma w-K w,S (Gamma w) w-S (K w) w)
  let V (w : Omega) := (M w,S (M w) w)
  have hEval (J : Omega → Nat) (hJ : Measurable J) : Measurable (fun w => S (J w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp
      (hJ.prodMk measurable_id)
  have hY : Measurable Y := hK.prodMk (hEval K hK)
  have hZ : Measurable Z := (hGammaMeas.sub hK).prodMk ((hEval Gamma hGammaMeas).sub (hEval K hK))
  have hV : Measurable V := hM.prodMk (hEval M hM)
  let a := P.map Y
  let b := P.map Z
  let _ : IsProbabilityMeasure a := Measure.isProbabilityMeasure_map hY.aemeasurable
  let _ : IsProbabilityMeasure b := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hsplit := geometricWalkLastMaximumSplit P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  dsimp only at hsplit
  have hbV : b = P.map V := hsplit.2
  have hInd : ProbabilityTheory.IndepFun Y Z P :=
    ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr hsplit.1
  have hconv : a.conv b = P.map (fun w => (Gamma w,S (Gamma w) w)) := by
    unfold Measure.conv
    change (a.prod b).map (fun x => x.1+x.2) = _
    rw [← hInd.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]
    have hadd : Measurable (fun x : (Nat × Real) × (Nat × Real) => x.1+x.2) :=
      measurable_fst.add measurable_snd
    rw [Measure.map_map hadd (hY.prodMk hZ)]
    congr 1
    funext w
    change (K w+(Gamma w-K w),S (K w) w+(S (Gamma w) w-S (K w) w)) = _
    apply Prod.ext
    · dsimp only
      exact Nat.add_sub_of_le (hKle w)
    · dsimp only
      ring
  have hsupport (W : Set Real) (hW : MeasurableSet W) :
      MeasurableSet {z : Nat × Real | z=0 ∨ 0<z.1 ∧ z.2∈W} :=
    (measurableSet_singleton 0).union ((measurableSet_lt measurable_const measurable_fst).inter (measurable_snd hW))
  have ha : ∀ᵐ z ∂a, z=0 ∨ 0<z.1 ∧ z.2∈U := by
    change ∀ᵐ z ∂P.map Y, z=0 ∨ 0<z.1 ∧ z.2∈U
    apply (ae_map_iff hY.aemeasurable (hsupport U hU)).mpr
    filter_upwards [hZero] with w hw
    by_cases hk : K w=0
    · left
      simp [Y,hk,hw]
    · right
      refine ⟨Nat.pos_of_ne_zero hk,?_⟩
      have hh := (hcriterion w).1 0 (Nat.pos_of_ne_zero hk)
      rw [hw] at hh
      exact hh
  have hb : ∀ᵐ z ∂b, z=0 ∨ 0<z.1 ∧ z.2∈Uᶜ := by
    change ∀ᵐ z ∂P.map Z, z=0 ∨ 0<z.1 ∧ z.2∈Uᶜ
    apply (ae_map_iff hZ.aemeasurable (hsupport Uᶜ hU.compl)).mpr
    filter_upwards [] with w
    by_cases hk : Gamma w-K w=0
    · left
      have he : Gamma w=K w := by have := hKle w; omega
      simp [Z,hk,he]
    · right
      refine ⟨Nat.pos_of_ne_zero hk,?_⟩
      have hh := (hcriterion w).2 (Gamma w-K w) (Nat.pos_of_ne_zero hk) le_rfl
      rw [show K w+(Gamma w-K w)=Gamma w by have := hKle w; omega] at hh
      simpa [Z,U,Set.compl_Ici] using hh
  have hzeroP : 0<P {w | Gamma w=0} := by
    rw [hGeo 0]
    simp [hp.1]
  have hpa : 0<a {0} := by
    change 0<(P.map Y) {0}
    rw [Measure.map_apply hY (measurableSet_singleton 0)]
    have he : ∀ᵐ w ∂P, Gamma w=0 → Y w=0 := by
      filter_upwards [hZero] with w hw hg
      have hk : K w=0 := by have := hKle w; omega
      simp [Y,hk,hw]
    exact hzeroP.trans_le (measure_mono_ae he)
  have hpb : 0<b {0} := by
    change 0<(P.map Z) {0}
    rw [Measure.map_apply hZ (measurableSet_singleton 0)]
    have he : ∀ᵐ w ∂P, Gamma w=0 → Z w=0 := by
      filter_upwards [] with w hg
      have hk : K w=0 := by have := hKle w; omega
      simp [Z,hg,hk]
    exact hzeroP.trans_le (measure_mono_ae he)
  let F (s theta : Real) (z : Nat × Real) := (s : Complex)^z.1*Complex.exp (Complex.I*(↑(theta*z.2) : Complex))
  have hF (s theta : Real) : Measurable (F s theta) :=
    ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul (by fun_prop)
  have hbF (s theta : Real) (hs : 0<s) (hs1 : s≤1) (z : Nat × Real) : ‖F s theta z‖ ≤ 1 := by
    have he : ‖Complex.exp (Complex.I*(↑(theta*z.2) : Complex))‖ = 1 := by simp [Complex.norm_exp,Complex.mul_re]
    dsimp [F]
    rw [norm_mul,he,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact pow_le_one₀ hs.le hs1
  have hF0 (s theta : Real) : F s theta 0 = 1 := by simp [F]
  have hFm (s theta : Real) (x y : Nat × Real) : F s theta (x+y) = F s theta x*F s theta y := by
    dsimp [F]
    rw [pow_add,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  have hTotal (s theta : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ z, F s theta z ∂a.conv b) =
        Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
        ∫ w, 1-(s : Complex)^(n+1)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P)) := by
    rw [hconv,integral_map (hGammaMeas.prodMk (hEval Gamma hGammaMeas)).aemeasurable (hF s theta).aestronglyMeasurable]
    have hh := (geometricWalkJointLogAndRoots P S Gamma p hp hSMeas hGammaMeas hZero
      hIncrements hGeo hGeoIndependent).1 s theta hs hs1
    change (∫ w, (s : Complex)^Gamma w*Complex.exp (Complex.I*(↑(theta*S (Gamma w) w) : Complex)) ∂P) = _
    simp only [Complex.ofReal_pow] at hh
    rw [hh]
    congr 2
    apply tsum_congr
    intro n
    congr 1
    have hi : Integrable (fun w => F s theta (n+1,S (n+1) w)) P :=
      (integrable_const (1 : Real)).mono' ((hF s theta).comp (measurable_const.prodMk (hSMeas _))).aestronglyMeasurable
        (Eventually.of_forall fun w => hbF s theta hs hs1 _)
    have hone : (∫ _w : Omega, (1 : Complex) ∂P) = 1 := by simp
    rw [integral_sub (integrable_const _) hi,hone]
    change _ = 1 - ∫ w, (s : Complex)^(n+1)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) ∂P
    rw [integral_const_mul]
  obtain ⟨hpos,hneg⟩ := localIdent P q hq hq1 S hSMeas a b U hU hAddU hAddUc ha hb hpa hpb hTotal
  have hpos' (s theta : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ w, (↑(s^K w) : Complex)*Complex.exp (Complex.I*(↑(theta*S (K w) w) : Complex)) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1 : Real)) : Complex) *
        ∫ w, if 0 ≤ S (n+1) w then 1-(↑(s^(n+1)) : Complex)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) else 0 ∂P)) := by
    have hh := hpos s theta hs hs1
    change (∫ z, F s theta z ∂P.map Y) = _ at hh
    rw [integral_map hY.aemeasurable (hF s theta).aestronglyMeasurable] at hh
    simpa [F,Y,U,Set.indicator,Complex.ofReal_pow] using hh
  have hneg' (s theta : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ w, (↑(s^M w) : Complex)*Complex.exp (Complex.I*(↑(theta*S (M w) w) : Complex)) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1 : Real)) : Complex) *
        ∫ w, if S (n+1) w < 0 then 1-(↑(s^(n+1)) : Complex)*Complex.exp (Complex.I*(↑(theta*S (n+1) w) : Complex)) else 0 ∂P)) := by
    have hh := hneg s theta hs hs1
    rw [hbV] at hh
    change (∫ z, F s theta z ∂P.map V) = _ at hh
    rw [integral_map hV.aemeasurable (hF s theta).aestronglyMeasurable] at hh
    simpa [F,V,U,Set.compl_Ici,Set.indicator,Complex.ofReal_pow] using hh
  refine ⟨hpos',hneg',?_,?_⟩
  · intro m hm
    obtain ⟨nu,hnu,hr⟩ := signedLogarithmicCharacterRoots P q hq hq1
      (fun n w => (n+1,S (n+1) w)) (fun n => measurable_const.prodMk (hSMeas _))
      (fun n => {w | S (n+1) w∈U}) (fun n => hSMeas _ hU) m hm
    refine ⟨nu,hnu,?_⟩
    intro s theta hs hs1
    rw [hpos' s theta hs hs1]
    have hh := hr (F s theta) (hF s theta) (hbF s theta hs hs1) (hF0 s theta) (hFm s theta)
    simpa [F,U,Set.indicator,Complex.ofReal_pow] using hh.symm
  · intro m hm
    obtain ⟨nu,hnu,hr⟩ := signedLogarithmicCharacterRoots P q hq hq1
      (fun n w => (n+1,S (n+1) w)) (fun n => measurable_const.prodMk (hSMeas _))
      (fun n => {w | S (n+1) w∈Uᶜ}) (fun n => hSMeas _ hU.compl) m hm
    refine ⟨nu,hnu,?_⟩
    intro s theta hs hs1
    rw [hneg' s theta hs hs1]
    have hh := hr (F s theta) (hF s theta) (hbF s theta hs hs1) (hF0 s theta) (hFm s theta)
    simpa [F,U,Set.compl_Ici,Set.indicator,Complex.ofReal_pow] using hh.symm
