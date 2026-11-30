-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.driverExplicitCountMarkLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:44:17.318516+00:00
-- url     : https://prove2.me/submissions/09cfd891-d482-4f59-96ef-9eb20e14f4c2

import Theorems.hex_cc.hex_e4.Thm_Kyprianou_Ch06_WorkerA_driverIsSourceLevyProcess
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_66.hex_6d.Thm_levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_f2.hex_fa.Thm_AvramDividend_Classical_avram_a06_compoundPoissonCadlagAE_public
import Theorems.hex_fe.hex_4c.Thm_AvramDividend_Classical_avram_a06_compoundPoissonStartsZeroAE_public
import Theorems.hex_fe.hex_02.Thm_Kyprianou_Ch01_aggregateClaims_hasIndependentIncrements
import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch01
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem count_vector_mark_independent
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (τ Y : ℕ → Omega → ℝ) (r : NNReal) (F : Measure Real)
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y r F P)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    IndepFun (fun ω (i : Fin n) => LevyFoundations.jumpCount
      (fun j => LevyFoundations.arrival τ j ω) (t i : ℝ))
      (fun ω (j : ℕ) => Y j ω) P := by
  let blk : Bool → Set (ℕ ⊕ ℕ) := fun b =>
    if b then Set.range Sum.inl else Set.range Sum.inr
  have hall : ∀ i : ℕ ⊕ ℕ, Measurable (Sum.elim τ Y i) := by
    intro i
    cases i with
    | inl k => exact hd.measurable_interarrival k
    | inr k => exact hd.measurable_mark k
  have hS : Pairwise (Function.onFun Disjoint blk) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨a, rfl⟩ ⟨c, hc⟩
      cases hc
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨a, rfl⟩ ⟨c, hc⟩
      cases hc
    · exact absurd rfl hij
  have hgroup := levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint
    hall hd.indep hS
  have hTT := hgroup.indepFun (by decide : true ≠ false)
  have hGτm : Measurable (fun (x : ↥(blk true) → ℝ) (i : ℕ) =>
      x ⟨Sum.inl i, (show Sum.inl i ∈ blk true from ⟨i, rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hGYm : Measurable (fun (x : ↥(blk false) → ℝ) (i : ℕ) =>
      x ⟨Sum.inr i, (show Sum.inr i ∈ blk false from ⟨i, rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hTY : IndepFun (fun ω (i : ℕ) => τ i ω)
      (fun ω (i : ℕ) => Y i ω) P :=
    hTT.comp hGτm hGYm
  have hj : Measurable (fun x : ℕ → ℝ =>
      (fun i : Fin n => LevyFoundations.jumpCount
        (fun j => LevyFoundations.arrival (fun k y => y k) j x) (t i : ℝ))) := by
    refine measurable_pi_iff.2 ?_
    intro i
    exact AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public
      (fun j (x : ℕ → ℝ) => x j)
      (fun j => measurable_pi_apply j) (t i : ℝ)
  exact hTY.comp hj measurable_id
theorem solution
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q) :
    let N : NNReal → Lambda → Nat := fun t w => LevyFoundations.jumpCount
      (fun k => LevyFoundations.arrival tau k w) (t : Real)
    (∀ t, Measurable (N t)) ∧
    (∀ t : NNReal, ∀ n : Nat, Q {w | N t w = n} =
      ProbabilityTheory.poissonMeasure (r*t) {n}) ∧
    (∀ i j : Nat, Q.map (Y i) = Q.map (Y j)) ∧
    (∀ n : Nat, ∀ A : Fin n → Set Real, (∀ i, MeasurableSet (A i)) →
      Q {w | ∀ i : Fin n, Y i w ∈ A i} = ∏ i : Fin n, Q {w | Y i w ∈ A i}) ∧
    (∀ s t : NNReal, ∀ n : Nat, Q {w | N (s+t) w - N s w = n} =
      ProbabilityTheory.poissonMeasure (r*t) {n}) ∧
    (∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ counts : Fin k → Set Nat, (∀ i, MeasurableSet (counts i)) →
      Q {w | ∀ i : Fin k, N (times i.succ) w - N (times i.castSucc) w ∈ counts i} =
        ∏ i : Fin k, Q {w | N (times i.succ) w - N (times i.castSucc) w ∈ counts i}) ∧
    (∀ (k m : Nat) (times : Fin k → NNReal) (counts : Fin k → Nat) (A : Fin m → Set Real),
      (∀ i, MeasurableSet (A i)) →
      Q {w | (∀ j : Fin k, N (times j) w = counts j) ∧
          (∀ i : Fin m, Y i w ∈ A i)} =
      Q {w | ∀ j : Fin k, N (times j) w = counts j} *
      Q {w | ∀ i : Fin m, Y i w ∈ A i}) := by
  classical
  dsimp only
  let N : NNReal → Lambda → Nat := fun t w => LevyFoundations.jumpCount
    (fun k => LevyFoundations.arrival tau k w) (t : Real)
  have hN (t : NNReal) : Measurable (N t) :=
    AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public
      tau hd.measurable_interarrival (t : Real)
  have hCount (t : NNReal) (n : Nat) : Q {w | N t w = n} =
      poissonMeasure (r*t) {n} := by
    have h := levy_foundations_compoundPoissonJumpCountLaw hd hr t
    change Q.map (N t) = _ at h
    have he := congrArg (fun m : Measure Nat => m {n}) h
    rwa [Measure.map_apply (hN t) (measurableSet_singleton n)] at he
  have hmono : ∀ᵐ w ∂Q, Monotone (fun t => N t w) := by
    filter_upwards [levy_foundations_compoundDriverArrivalStrictMono hd hr,
      levy_foundations_compoundDriverArrivalDiverges hd hr] with w hT hdiv
    intro a b hab
    by_contra! h
    have h1 := (levy_foundations_jumpCountLtIff _ hT hdiv (N b w) (a : Real)).mp h
    exact (lt_irrefl _) ((levy_foundations_jumpCountLtIff _ hT hdiv (N b w) (b : Real)).mpr
      (h1.trans (NNReal.coe_le_coe.mpr hab)))
  let U : Nat → Lambda → Real := fun _ _ => 1
  let D : Measure Real := Measure.dirac 1
  letI : IsProbabilityMeasure D := by dsimp [D]; infer_instance
  have hD : LevyFoundations.IsCompoundPoissonDriver tau U r D Q := by
    refine ⟨hd.measurable_interarrival,fun _ => measurable_const,?_,hd.law_interarrival,?_⟩
    · let f : Nat ⊕ Nat → Real → Real := Sum.elim (fun _ => id) (fun _ _ => 1)
      have hm (i : Nat ⊕ Nat) : Measurable (f i) := by
        cases i <;> simp [f] <;> fun_prop
      have hi := hd.indep.comp f hm
      convert hi using 1
      funext i w
      cases i <;> rfl
    · intro i
      refine ⟨measurable_const.aemeasurable,?_⟩
      simp [U,D,Measure.map_const]
  let Z : NNReal → Lambda → Real := fun t => LevyFoundations.compoundPoisson 0 tau U (t : Real)
  have hZ := Kyprianou.Ch06.WorkerA.driverIsSourceLevyProcess Q r D tau U hr hD
  have hZeq (t : NNReal) (w : Lambda) : Z t w = (N t w : Real) := by
    simp [Z, N, U, LevyFoundations.compoundPoisson, LevyFoundations.piecewisePath]
  have hZinc (s t : NNReal) (hst : s ≤ t) :
      ∀ᵐ w ∂Q, Z t w - Z s w = ((N t w - N s w : Nat) : Real) := by
    filter_upwards [hmono] with w hw
    rw [hZeq,hZeq,Nat.cast_sub (hw hst)]
  refine ⟨hN,hCount,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [(hd.law_mark i).map_eq,(hd.law_mark j).map_eq]
  · intro n A hA
    have hI : iIndepFun (fun i : Fin n => Y i.val) Q :=
      ((hd.indep.precomp (g := Sum.inr) Sum.inr_injective).precomp
        (g := fun i : Fin n => i.val) Fin.val_injective)
    have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hI Finset.univ
      (fun i _ => hA i)
    have heq : (⋂ i ∈ (Finset.univ : Finset (Fin n)), Y i.val ⁻¹' A i) =
        {w | ∀ i : Fin n, Y i w ∈ A i} := by ext w; simp
    rw [heq] at h
    exact h
  · intro s t n
    have h : Q.map (fun w => Z (s+t) w - Z s w) = Q.map (Z t) := hZ.2.2.1 s t
    have hh := congrArg (fun m : Measure Real => m {(n : Real)}) h
    have hm : Measurable (fun w => Z (s+t) w - Z s w) := (hZ.1 (s+t)).sub (hZ.1 s)
    have hm2 : Measurable (Z t) := hZ.1 t
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hm2 (measurableSet_singleton _)] at hh
    have hl : ((fun w => Z (s+t) w-Z s w) ⁻¹' {(n:Real)}) =ᵐ[Q]
        {w | N (s+t) w - N s w = n} := by
      filter_upwards [hZinc s (s+t) (le_add_of_nonneg_right (show 0 ≤ t from bot_le))] with w hw
      apply propext
      change (Z (s+t) w-Z s w = (n:Real)) ↔ N (s+t) w-N s w = n
      rw [hw]
      exact Nat.cast_inj
    have hright : Z t ⁻¹' {(n:Real)} = {w | N t w = n} := by
      ext w
      change (Z t w = (n:Real)) ↔ N t w = n
      rw [hZeq]
      exact Nat.cast_inj
    rw [measure_congr hl,hright,hCount] at hh
    exact hh
  · intro k times htimes counts hcounts
    let B : Fin k → Set Real := fun i => (fun n : Nat => (n : Real)) '' counts i
    have hB (i : Fin k) : MeasurableSet (B i) :=
      ((Set.to_countable (counts i)).image _).measurableSet
    have h := hZ.2.2.2.1 k times htimes B hB
    have hcoord (i : Fin k) :
        {w | Z (times i.succ) w-Z (times i.castSucc) w ∈ B i} =ᵐ[Q]
        {w | N (times i.succ) w-N (times i.castSucc) w ∈ counts i} := by
      filter_upwards [hZinc (times i.castSucc) (times i.succ)
        (htimes.monotone (Fin.castSucc_le_succ i))] with w hw
      apply propext
      change (Z (times i.succ) w-Z (times i.castSucc) w ∈ B i) ↔ _
      rw [hw]
      simp [B,Set.mem_image] <;> rfl
    have hAll :
        {w | ∀ i : Fin k, Z (times i.succ) w-Z (times i.castSucc) w ∈ B i} =ᵐ[Q]
        {w | ∀ i : Fin k, N (times i.succ) w-N (times i.castSucc) w ∈ counts i} := by
      have hc : ∀ᵐ w ∂Q, ∀ i : Fin k,
        (w ∈ {w | Z (times i.succ) w-Z (times i.castSucc) w ∈ B i}) =
        (w ∈ {w | N (times i.succ) w-N (times i.castSucc) w ∈ counts i}) :=
        ae_all_iff.mpr hcoord
      filter_upwards [hc] with w hw
      apply propext
      exact forall_congr' (fun i => Iff.of_eq (hw i))
    rw [measure_congr hAll] at h
    refine h.trans (Finset.prod_congr rfl (fun i _ => measure_congr (hcoord i)))
  · intro k m times counts A hA
    let G : Set (Fin k → Nat) := {z | ∀ j : Fin k, z j = counts j}
    let H : Set (Nat → Real) := {z | ∀ i : Fin m, z i.val ∈ A i}
    have hG : MeasurableSet G := by
      rw [show G = ⋂ j : Fin k, (fun z : Fin k → Nat => z j) ⁻¹' {counts j} by
        ext z; simp [G]]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
    have hH : MeasurableSet H := by
      rw [show H = ⋂ i : Fin m, (fun z : Nat → Real => z i.val) ⁻¹' A i by
        ext z; simp [H]]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i.val (hA i)
    have hi := count_vector_mark_independent Q tau Y r F hd k times
    let f : Lambda → Fin k → Nat := fun w j => N (times j) w
    let g : Lambda → Nat → Real := fun w i => Y i w
    have hi' : IndepFun f g Q := hi
    have hh := (Indep_iff _ _ Q).mp ((IndepFun_iff_Indep _ _ Q).mp hi')
      (f ⁻¹' G) (g ⁻¹' H) ⟨G,hG,rfl⟩ ⟨H,hH,rfl⟩
    exact hh
