-- Prove2me | solution 1 for Kyprianou.Ch06.strictRecordLadderRenewalCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:43:22.584663+00:00
-- url     : https://prove2.me/submissions/dce77df3-4a8c-4852-93a2-08240d27f51c

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice.Nat
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Extend weighted increment rectangles to arbitrary tests of two
consecutive blocks of increments, including empty blocks. -/
private theorem blockMap {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (h : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    :
    (P.restrict A).map (fun w => ((fun i : Fin k => I i.val w),
      (fun j : Fin l => I (k+j.val) w))) =
      P A • ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) := by
  let W : Omega → Fin (k+l) → Real := fun w i => I i.val w
  have hW : Measurable W := measurable_pi_lambda _ fun i => hI _
  have hmap : (P.restrict A).map W = P A • Measure.pi (fun _ : Fin (k+l) => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin (k+l) => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin (k+l)) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hW hb,Measure.restrict_apply (hW hb),Measure.smul_apply,Measure.pi_pi]
      simpa [W,Set.inter_comm,Set.preimage,Set.mem_univ_pi,smul_eq_mul] using h B hm
    · rw [Measure.map_apply hW MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
        Measure.smul_apply,Measure.pi_univ]
      simp
  let e : (Fin (k+l) → Real) ≃ᵐ ((Fin k → Real) × (Fin l → Real)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real))
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin l => Real) (fun _ => mu) finSumFinEquiv.symm
  have h2 := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin l => mu)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real)).symm
  have hE : MeasurePreserving e (Measure.pi fun _ : Fin (k+l) => mu)
      ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) :=
    h2.comp h1
  have he (x : Fin (k+l) → Real) :
      e x = (fun i : Fin k => x (Fin.castAdd l i),fun j : Fin l => x (Fin.natAdd k j)) := by
    apply Prod.ext
    · funext i
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inl i) = _
      simpa only [finSumFinEquiv_symm_apply_castAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.castAdd l i))
    · funext j
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inr j) = _
      simpa only [finSumFinEquiv_symm_apply_natAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.natAdd k j))
  have heq : (fun w => ((fun i : Fin k => I i.val w),
      (fun j : Fin l => I (k+j.val) w))) = e ∘ W := by
    funext w
    exact (he (W w)).symm
  rw [heq,← Measure.map_map e.measurable hW,hmap,Measure.map_smul,hE.map_eq]

/-- Integrate a product of measurable functions of two consecutive blocks
against a weighted finite product law. -/
private theorem blockExpectation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (hmap : (P.restrict A).map (fun w => ((fun i : Fin k => I i.val w),
      (fun j : Fin l => I (k+j.val) w))) =
      P A • ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)))
    (f : (Fin k → Real) → Complex) (g : (Fin l → Real) → Complex)
    (hf : Measurable f) (hg : Measurable g) :
    (∫ w in A, f (fun i : Fin k => I i.val w) *
      g (fun i : Fin l => I (k+i.val) w) ∂P) =
      (↑(P A).toReal : Complex) *
        (∫ v, f v ∂Measure.pi (fun _ : Fin k => mu)) *
        (∫ v, g v ∂Measure.pi (fun _ : Fin l => mu)) := by
  let W : Omega → (Fin k → Real) × (Fin l → Real) :=
    fun w => (fun i => I i.val w, fun j => I (k+j.val) w)
  have hW : Measurable W :=
    (measurable_pi_lambda _ fun i => hI _).prodMk
      (measurable_pi_lambda _ fun i => hI _)
  let F : (Fin k → Real) × (Fin l → Real) → Complex :=
    fun v => f v.1 * g v.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  change (∫ w, F (W w) ∂P.restrict A) = _
  rw [← integral_map hW.aemeasurable hF.aestronglyMeasurable]
  change (∫ v, F v ∂(P.restrict A).map W) = _
  rw [show (P.restrict A).map W =
    P A • ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) from hmap]
  rw [integral_smul_measure]
  change (P A).toReal • (∫ v, f v.1 * g v.2 ∂(Measure.pi fun _ : Fin k => mu).prod
    (Measure.pi fun _ : Fin l => mu)) = _
  rw [integral_prod_mul, Complex.real_smul, mul_assoc]

/-- Weighted consecutive block expectations factor into the two initial-block
expectations, including empty blocks. -/
private theorem iidBlockFactor {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (hRect : ∀ n : Nat, ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P {w | ∀ i : Fin n, I i.val w ∈ B i} = ∏ i : Fin n, mu (B i))
    (A : Set Omega) (k l : Nat)
    (hA : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    (f : (Fin k → Real) → Complex) (g : (Fin l → Real) → Complex)
    (hf : Measurable f) (hg : Measurable g) :
    (∫ w in A, f (fun i : Fin k => I i.val w) *
      g (fun i : Fin l => I (k+i.val) w) ∂P) =
      (↑(P A).toReal : Complex) *
        (∫ w, f (fun i : Fin k => I i.val w) ∂P) *
        (∫ w, g (fun i : Fin l => I i.val w) ∂P) := by
  have hsingle (n : Nat) (F : (Fin n → Real) → Complex) (hF : Measurable F) :
      (∫ w, F (fun i : Fin n => I i.val w) ∂P) =
        ∫ v, F v ∂Measure.pi (fun _ : Fin n => mu) := by
    have hmap := blockMap P I hI mu univ n 0 (by
      intro B hB
      simpa only [univ_inter, measure_univ, one_mul] using hRect (n+0) B hB)
    have he := blockExpectation P I hI mu univ n 0 hmap F (fun _ => (1:Complex)) hF measurable_const
    simpa only [mul_one, Measure.restrict_univ, measure_univ, ENNReal.toReal_one,
      Complex.ofReal_one, one_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using he
  rw [hsingle k f hf, hsingle l g hg]
  exact blockExpectation P I hI mu A k l (blockMap P I hI mu A k l hA) f g hf hg

/-- A strict positive record has a unique first strict ascending epoch;
the suffix from that epoch ends at another strict record (possibly zero). -/
private theorem recordPartition (S : Nat → Real) (hZero : S 0 = 0) (n : Nat) (hn : 0 < n) :
    (∀ i : Nat, i < n → S i < S n) ↔
      ∃! j : Nat, (0 < j ∧ j ≤ n ∧ 0 < S j ∧
        (∀ i : Nat, 0 < i → i < j → S i ≤ 0) ∧
        (∀ i : Nat, i < n-j → S (j+i)-S j < S n-S j)) := by
  constructor
  · intro h
    have hs := h 0 hn
    rw [hZero] at hs
    let A : Set Nat := {j | 0 < j ∧ 0 < S j}
    have hA : A.Nonempty := ⟨n,hn,hs⟩
    let j := sInf A
    have hj : j ∈ A := Nat.sInf_mem hA
    have hjn : j ≤ n := Nat.sInf_le (show n ∈ A from ⟨hn,hs⟩)
    have hp : ∀ i : Nat, 0 < i → i < j → S i ≤ 0 := by
      intro i hi hij
      by_contra! he
      exact (not_le_of_gt hij) (Nat.sInf_le (show i ∈ A from ⟨hi,he⟩))
    refine ⟨j,⟨hj.1,hjn,hj.2,hp,?_⟩,?_⟩
    · intro i hi
      exact sub_lt_sub_right (h _ (by omega)) _
    · intro k hk
      apply le_antisymm
      · by_contra! hlt
        exact (not_lt_of_ge (hk.2.2.2.1 j hj.1 hlt)) hj.2
      · exact Nat.sInf_le (show k ∈ A from ⟨hk.1,hk.2.2.1⟩)
  · rintro ⟨j,hj,_⟩ i hi
    obtain ⟨hjpos,hjn,hSj,hprev,hsuffix⟩ := hj
    have hs : 0 < S n := by
      by_cases h : j=n
      · simpa [← h] using hSj
      · have h0 := hsuffix 0 (by omega)
        simp only [Nat.add_zero,sub_self] at h0
        linarith
    by_cases h : i<j
    · by_cases hi0 : i=0
      · simpa [hi0,hZero] using hs
      · exact lt_of_le_of_lt (hprev _ (Nat.pos_of_ne_zero hi0) h) hs
    · have hlt : i-j < n-j := by omega
      have he := hsuffix (i-j) hlt
      rw [show j+(i-j)=i by omega] at he
      linarith

/-- The strict-record characteristic coefficients satisfy the first-ladder renewal equation. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ n : Nat, ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P {w | ∀ i : Fin n, S (i.val+1) w - S i.val w ∈ B i} =
        ∏ i : Fin n, P {w | S 1 w ∈ B i})
    (theta : Real) :
    let a : Nat → Complex := fun j =>
      ∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P
    let b : Nat → Complex := fun n =>
      ∫ w, if ∀ i : Nat, i < n → S i w < S n w
        then Complex.exp (Complex.I * (↑(theta*S n w) : Complex)) else 0 ∂P
    b 0 = 1 ∧ (∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j * b (n-j)) := by
  classical
  let I (i : Nat) (w : Omega) := S (i+1) w-S i w
  have hI (i : Nat) : Measurable (I i) := (hS _).sub (hS _)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  have hr (n : Nat) (B : Fin n → Set Real) (hB : ∀ i, MeasurableSet (B i)) :
      P {w | ∀ i : Fin n, I i.val w ∈ B i} = ∏ i, mu (B i) := by
    simp only [mu, Measure.map_apply (hS 1) (hB _)]
    exact hRect n B hB
  let F (n : Nat) (v : Fin n → Real) (j : Nat) : Real :=
    ∑ i ∈ Finset.range j, if h : i < n then v ⟨i,h⟩ else 0
  have hF (n j : Nat) : Measurable (fun v => F n v j) := by
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i < n
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin n))
    · simp [h]
  have htel (k n j : Nat) (hj : j ≤ n) (w : Omega) :
      F n (fun i : Fin n => I (k+i.val) w) j = S (k+j) w - S k w := by
    change (∑ i ∈ Finset.range j, if h : i < n then
      S (k+i+1) w-S (k+i) w else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i < n then
        S (k+i+1) w-S (k+i) w else 0) =
        ∑ i ∈ Finset.range j, (S (k+i+1) w-S (k+i) w) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    rw [he]
    exact Finset.sum_range_sub (fun i => S (k+i) w) j
  let c (x : Real) : Complex := Complex.exp (Complex.I * (↑(theta*x) : Complex))
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hcNorm (x : Real) : ‖c x‖ = 1 := by simp [c,Complex.norm_exp,Complex.mul_re]
  have hcAdd (x y : Real) : c x * c y = c (x+y) := by
    dsimp [c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  let L (k : Nat) (v : Fin k → Real) : Prop :=
    0 < F k v k ∧ ∀ i : Nat, 0 < i → i < k → F k v i ≤ 0
  let R (k : Nat) (v : Fin k → Real) : Prop :=
    ∀ i : Nat, i < k → F k v i < F k v k
  let f (k : Nat) (v : Fin k → Real) : Complex := if L k v then c (F k v k) else 0
  let g (k : Nat) (v : Fin k → Real) : Complex := if R k v then c (F k v k) else 0
  have hL (k : Nat) : MeasurableSet {v | L k v} := by
    change MeasurableSet ({v | 0 < F k v k} ∩ {v | ∀ i : Nat, 0 < i → i < k → F k v i ≤ 0})
    apply (measurableSet_lt measurable_const (hF k k)).inter
    rw [show {v : Fin k → Real | ∀ i : Nat, 0 < i → i < k → F k v i ≤ 0} =
      ⋂ i : Nat, {v | 0 < i → i < k → F k v i ≤ 0} by ext v; simp]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : 0 < i ∧ i < k
    · simpa [hi.1,hi.2] using measurableSet_le (hF k i) measurable_const
    · simp only [not_and_or] at hi
      rcases hi with hi|hi <;> simp [hi]
  have hR (k : Nat) : MeasurableSet {v | R k v} := by
    change MeasurableSet {v | ∀ i : Nat, i < k → F k v i < F k v k}
    rw [show {v : Fin k → Real | ∀ i : Nat, i < k → F k v i < F k v k} =
      ⋂ i : Nat, {v | i < k → F k v i < F k v k} by ext v; simp]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i<k
    · simpa [hi] using measurableSet_lt (hF k i) (hF k k)
    · simp [hi]
  have hf (k : Nat) : Measurable (f k) := (hc.comp (hF k k)).ite (hL k) measurable_const
  have hg (k : Nat) : Measurable (g k) := (hc.comp (hF k k)).ite (hR k) measurable_const
  let U (k : Nat) (w : Omega) := fun i : Fin k => I i.val w
  let V (k l : Nat) (w : Omega) := fun i : Fin l => I (k+i.val) w
  have hU (k : Nat) : Measurable (U k) := measurable_pi_lambda _ fun i => hI _
  have hV (k l : Nat) : Measurable (V k l) := measurable_pi_lambda _ fun i => hI _
  have htel0 (k j : Nat) (hj : j ≤ k) (w : Omega) (hw : S 0 w = 0) :
      F k (U k w) j = S j w := by
    simpa only [Nat.zero_add,hw,sub_zero,U] using htel 0 k j hj w
  let a (j : Nat) : Complex := ∫ w, f (j+1) (U (j+1) w) ∂P
  let b (n : Nat) : Complex := ∫ w, g n (U n w) ∂P
  have ha (j : Nat) : a j =
      ∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then c (S (j+1) w) else 0 ∂P := by
    apply integral_congr_ae
    filter_upwards [hZero] with w hw
    have hL' : L (j+1) (U (j+1) w) ↔
        0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0) := by
      simp only [L,htel0 _ _ le_rfl w hw]
      constructor
      · rintro ⟨h,hp⟩; exact ⟨h,fun i hi hil => by simpa [htel0 _ _ hil.le w hw] using hp i hi hil⟩
      · rintro ⟨h,hp⟩; exact ⟨h,fun i hi hil => by simpa [htel0 _ _ hil.le w hw] using hp i hi hil⟩
    simp [f,hL',htel0 _ _ le_rfl w hw]
  have hb (n : Nat) : b n =
      ∫ w, if ∀ i : Nat, i < n → S i w < S n w then c (S n w) else 0 ∂P := by
    apply integral_congr_ae
    filter_upwards [hZero] with w hw
    have hR' : R n (U n w) ↔ ∀ i : Nat, i < n → S i w < S n w := by
      constructor <;> intro h i hi
      · simpa [htel0 _ _ hi.le w hw,htel0 _ _ le_rfl w hw] using h i hi
      · simpa [R,htel0 _ _ hi.le w hw,htel0 _ _ le_rfl w hw] using h i hi
    simp [g,hR',htel0 _ _ le_rfl w hw]
  change (∫ w, if ∀ i : Nat, i < 0 → S i w < S 0 w then c (S 0 w) else 0 ∂P) = 1 ∧ _
  rw [← hb 0]
  have hb0 : b 0 = 1 := by
    rw [hb]
    have he : (fun w => if ∀ i : Nat, i < 0 → S i w < S 0 w then c (S 0 w) else 0) =ᵐ[P] fun _ => (1:Complex) := by
      filter_upwards [hZero] with w hw
      simp [hw,c]
    rw [integral_congr_ae he]
    simp
  refine ⟨hb0,?_⟩
  intro n
  change (∫ w, if ∀ i : Nat, i < n+1 → S i w < S (n+1) w then c (S (n+1) w) else 0 ∂P) = _
  rw [← hb (n+1)]
  -- Each first-ladder choice is an independent prefix and suffix product.
  let t (j : Nat) (w : Omega) :=
    f (j+1) (U (j+1) w) * g (n-j) (V (j+1) (n-j) w)
  have ht (j : Nat) : Measurable (t j) :=
    ((hf _).comp (hU _)).mul ((hg _).comp (hV _ _))
  have hti (j : Nat) : Integrable (t j) P := (integrable_const (1:Real)).mono'
    (ht j).aestronglyMeasurable (Eventually.of_forall fun w => by
      dsimp [t,f,g]
      split_ifs <;> simp [hcNorm])
  have htint (j : Nat) : (∫ w, t j w ∂P) = a j * b (n-j) := by
    have he := iidBlockFactor P I hI mu hr univ (j+1) (n-j)
      (by intro B hB; simpa only [univ_inter,measure_univ,one_mul] using hr _ B hB)
      (f (j+1)) (g (n-j)) (hf _) (hg _)
    simpa only [t,U,V,a,b,Measure.restrict_univ,measure_univ,ENNReal.toReal_one,
      Complex.ofReal_one,one_mul] using he
  have hsum : b (n+1) = ∑ j ∈ Finset.range (n+1), ∫ w, t j w ∂P := by
    rw [hb, ← integral_finsetSum (Finset.range (n+1)) (fun j _ => hti j)]
    apply integral_congr_ae
    filter_upwards [hZero] with w hw
    let C (j : Nat) : Prop :=
      0 < j ∧ j ≤ n+1 ∧ 0 < S j w ∧
        (∀ i : Nat, 0 < i → i < j → S i w ≤ 0) ∧
        (∀ i : Nat, i < n+1-j → S (j+i) w-S j w < S (n+1) w-S j w)
    have hpart := recordPartition (fun i => S i w) hw (n+1) (by omega)
    change (∀ i : Nat, i < n+1 → S i w < S (n+1) w) ↔ ∃! j, C j at hpart
    have ht' (j : Nat) (hj : j ∈ Finset.range (n+1)) :
        t j w = if C (j+1) then c (S (n+1) w) else 0 := by
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have he : j+1+(n-j) = n+1 := by omega
      have hLj : L (j+1) (U (j+1) w) ↔
          0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0) := by
        simp only [L,htel0 _ _ le_rfl w hw]
        constructor
        · rintro ⟨h,hp⟩; exact ⟨h,fun i hi hil => by simpa [htel0 _ _ hil.le w hw] using hp i hi hil⟩
        · rintro ⟨h,hp⟩; exact ⟨h,fun i hi hil => by simpa [htel0 _ _ hil.le w hw] using hp i hi hil⟩
      have hRj : R (n-j) (V (j+1) (n-j) w) ↔
          ∀ i : Nat, i < n+1-(j+1) →
            S (j+1+i) w-S (j+1) w < S (n+1) w-S (j+1) w := by
        have he2 : n+1-(j+1) = n-j := by omega
        rw [he2]
        constructor <;> intro h i hi
        · have hh := h i hi
          change F (n-j) (V (j+1) (n-j) w) i < F (n-j) (V (j+1) (n-j) w) (n-j) at hh
          simpa only [V,htel _ _ _ hi.le,htel _ _ _ le_rfl,he] using hh
        · change F (n-j) (V (j+1) (n-j) w) i < F (n-j) (V (j+1) (n-j) w) (n-j)
          simpa only [V,htel _ _ _ hi.le,htel _ _ _ le_rfl,he] using h i hi
      have hC : C (j+1) ↔ L (j+1) (U (j+1) w) ∧ R (n-j) (V (j+1) (n-j) w) := by
        rw [hLj,hRj]
        simp only [C]
        constructor
        · rintro ⟨_,_,h,hp,hr'⟩; exact ⟨⟨h,hp⟩,hr'⟩
        · rintro ⟨⟨h,hp⟩,hr'⟩; exact ⟨by omega,by omega,h,hp,hr'⟩
      dsimp only [t,f,g]
      by_cases h : L (j+1) (U (j+1) w) <;> by_cases h' : R (n-j) (V (j+1) (n-j) w)
      · rw [if_pos h,if_pos h',if_pos (hC.mpr ⟨h,h'⟩),htel0 _ _ le_rfl w hw]
        rw [show F (n-j) (V (j+1) (n-j) w) (n-j) = S (n+1) w-S (j+1) w by
          simpa only [V,he] using htel (j+1) (n-j) (n-j) le_rfl w]
        rw [hcAdd]; congr 1; ring
      · simp [h,h',hC]
      · simp [h,h',hC]
      · simp [h,h',hC]
    by_cases hrec : ∀ i : Nat, i<n+1 → S i w<S (n+1) w
    · obtain ⟨k,hk,huniq⟩ := hpart.mp hrec
      have hkpos : 0<k := hk.1
      have hkle : k≤n+1 := hk.2.1
      let j := k-1
      have hj : j∈Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [j]; omega)
      have he : j+1=k := by dsimp [j]; omega
      rw [if_pos hrec,Finset.sum_eq_single j]
      · rw [ht' j hj,he,if_pos hk]
      · intro i hi hij
        rw [ht' i hi,if_neg]
        intro hiC
        have hki := huniq _ hiC
        omega
      · exact fun hn => (hn hj).elim
    · rw [if_neg hrec]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [ht' j hj,if_neg]
      intro hjC
      apply hrec
      apply hpart.mpr
      refine ⟨j+1,hjC,?_⟩
      intro k hk
      by_contra hne
      have hle : k < j+1 ∨ j+1 < k := by omega
      rcases hle with hlt|hlt
      · exact (not_lt_of_ge (hjC.2.2.2.1 k hk.1 hlt)) hk.2.2.1
      · exact (not_lt_of_ge (hk.2.2.2.1 (j+1) hjC.1 hlt)) hjC.2.2.1
  rw [hsum]
  simp_rw [htint]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ha,hb]
