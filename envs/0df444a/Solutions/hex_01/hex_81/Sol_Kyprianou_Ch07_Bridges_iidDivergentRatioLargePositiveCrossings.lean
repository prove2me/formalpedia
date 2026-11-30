-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidDivergentRatioLargePositiveCrossings
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:12:05.588649+00:00
-- url     : https://prove2.me/submissions/95c7dca7-7f60-4839-844a-0def022e9bf3

import Theorems.hex_8b.hex_b7.Thm_Kyprianou_Ch07_Bridges_iidNegativePartRenewalAndSignedPairLaw
import Theorems.hex_d9.hex_68.Thm_Kyprianou_Ch07_Bridges_renewalTruncatedMeanProductBounds
import Theorems.hex_17.hex_69.Thm_Kyprianou_Ch07_Bridges_divergentRatioImpliesRenewalHalfCrossingIntegral
import Theorems.hex_c3.hex_e7.Thm_Kyprianou_Ch05_renewalEpochPairLawV1
import Theorems.hex_70.hex_c3.Thm_Kyprianou_Ch07_Bridges_renewalCrossingProbabilitySum
import Theorems.hex_a7.hex_5d.Thm_Kyprianou_Ch07_Bridges_iidNegativePartCrossingLagProduct
import Theorems.hex_ab.hex_1d.Thm_Kyprianou_Ch07_Bridges_lagProductDivergenceQuadraticBlocks
import Theorems.hex_bb.hex_07.Thm_Kyprianou_Ch07_Bridges_dependentBorelCantelliUniformQuadraticBlocks
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0})
    (hD : let F := P.map (X 0)
      let G := P.map (fun w => max 0 (-X 0 w))
      (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
        (∫⁻ z, ENNReal.ofReal (min z x) ∂G) ∂F)=⊤) :
    (1/4:ENNReal)/5 ≤ P {w | ∀ N : Nat, ∃ n≥N, 0 < X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w))≤X n w/2} := by
  classical
  let Z (n : Nat) (w : Omega) := max 0 (-X n w)
  let S := renewalEpoch Z
  let F := P.map (X 0)
  let G := P.map (Z 0)
  let m (x : Real) := ∫⁻ z,ENNReal.ofReal (min z x) ∂G
  let U (x : Real) := renewalMeasure G (Icc 0 x)
  let E (n : Nat) : Set Omega := {w | 0 < X n w ∧ S n w ≤ X n w/2}
  obtain ⟨hR,hDiv,hPair⟩ :=
    Kyprianou.Ch07.Bridges.iidNegativePartRenewalAndSignedPairLaw P X hm hi hId hNeg
  have hz (n : Nat) : Measurable (Z n) := measurable_const.max (hm n).neg
  have hS (n : Nat) : Measurable (S n) :=
    Finset.measurable_fun_sum _ fun i _ => hz i
  let : IsProbabilityMeasure F := Measure.isProbabilityMeasure_map (hm 0).aemeasurable
  let : IsProbabilityMeasure G := Measure.isProbabilityMeasure_map (hz 0).aemeasurable
  have hM : Monotone m := by
    intro x y h
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (min_le_min_left z h)
  have hFin (x : Real) (hx : 0 < x) : m x < ⊤ := by
    calc
      m x ≤ ∫⁻ _ : Real,ENNReal.ofReal x ∂G :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal x := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hGpos : 0 < G (Ioi (0:Real)) := by
    rw [Measure.map_apply (hz 0) measurableSet_Ioi]
    apply hNeg.trans_le
    apply measure_mono
    intro w hw
    change X 0 w < 0 at hw
    exact (neg_pos.mpr hw).trans_le (le_max_right _ _)
  have hPos (x : Real) (hx : 0 < x) : 0 < m x := by
    dsimp [m]
    have hMeas : Measurable (fun z : Real => ENNReal.ofReal (min z x)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const)
    rw [lintegral_pos_iff_support hMeas]
    have he : Function.support (fun z : Real => ENNReal.ofReal (min z x))=Ioi 0 := by
      ext z
      simp [Function.mem_support,ENNReal.ofReal_eq_zero,hx]
    rwa [he]
  have hLow (x : Real) (hx : 0 < x) : ENNReal.ofReal x ≤ m x*U x :=
    (Kyprianou.Ch07.Bridges.renewalTruncatedMeanProductBounds P Z G hR hDiv x hx).1
  have hU := Kyprianou.Ch07.Bridges.divergentRatioImpliesRenewalHalfCrossingIntegral
    F m U hM hFin hPos hLow hD
  let mu (n : Nat) := P.map (S n)
  let : ∀ n, IsProbabilityMeasure (mu n) :=
    fun n => Measure.isProbabilityMeasure_map (hS n).aemeasurable
  have hmu (n : Nat) : mu n=renewalConvolutionPower G n := by
    have h := congrArg (Measure.map Prod.fst)
      (Kyprianou.Ch05.renewalEpochPairLawV1 P Z G hR n)
    rw [Measure.map_map measurable_fst ((hS n).prodMk (hz n)),Measure.map_fst_prod,
      measure_univ,one_smul] at h
    exact h
  have hSum := Kyprianou.Ch07.Bridges.renewalCrossingProbabilitySum
    P S X F mu hS hm hPair 2 (by norm_num)
  have hE (n : Nat) : {w | 0 < X n w ∧ 0 ≤ S n w ∧ S n w ≤ X n w/2}=E n := by
    ext w
    have hs : 0 ≤ S n w := Finset.sum_nonneg fun i _ => le_max_left _ _
    simp [E,hs]
  simp_rw [hE] at hSum
  have heU : Measure.sum mu=renewalMeasure G := by
    unfold renewalMeasure
    congr 1
    funext n
    exact hmu n
  rw [heU] at hSum
  have hInf : (∑' n,P (E n))=⊤ := hSum.trans hU
  obtain ⟨hEm,hLag⟩ := Kyprianou.Ch07.Bridges.iidNegativePartCrossingLagProduct
    P X hm hi hId 2 (by norm_num)
  have hBlocks := Kyprianou.Ch07.Bridges.lagProductDivergenceQuadraticBlocks P E hLag hInf
  exact Kyprianou.Ch07.Bridges.dependentBorelCantelliUniformQuadraticBlocks
    P E hEm 5 (by norm_num) (by norm_num) hBlocks
