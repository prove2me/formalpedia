-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidFiniteRatioCrossingProbabilitySummable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:08:52.42561+00:00
-- url     : https://prove2.me/submissions/17f5d0c0-5492-44cb-b46c-01ea350a9baf

import Theorems.hex_8b.hex_b7.Thm_Kyprianou_Ch07_Bridges_iidNegativePartRenewalAndSignedPairLaw
import Theorems.hex_d9.hex_68.Thm_Kyprianou_Ch07_Bridges_renewalTruncatedMeanProductBounds
import Theorems.hex_c3.hex_e7.Thm_Kyprianou_Ch05_renewalEpochPairLawV1
import Theorems.hex_70.hex_c3.Thm_Kyprianou_Ch07_Bridges_renewalCrossingProbabilitySum
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false


theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0})
    (c : Real) (hc : 0 < c) (hc1 : c ≤ 1)
    (hD : let F := P.map (X 0)
      let G := P.map (fun w => max 0 (-X 0 w))
      (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
        (∫⁻ z, ENNReal.ofReal (min z x) ∂G) ∂F) < ⊤) :
    (∑' n, P {w | 0 < X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w)) ≤ X n w/c}) < ⊤ := by
  classical
  let Z (n : Nat) (w : Omega) := max 0 (-X n w)
  let S := renewalEpoch Z
  let F := P.map (X 0)
  let G := P.map (Z 0)
  let m (x : Real) := ∫⁻ z,ENNReal.ofReal (min z x) ∂G
  let U (x : Real) := renewalMeasure G (Icc 0 x)
  let E (n : Nat) : Set Omega := {w | 0 < X n w ∧ S n w ≤ X n w/c}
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
  have hU : (∫⁻ x in Ioi (0:Real),U (x/c) ∂F) < ⊤ := by
    let K := ENNReal.ofReal (2/c)
    have hK : K < ⊤ := ENNReal.ofReal_lt_top
    have hpt : ∀ᵐ x ∂(F.restrict (Ioi (0:Real))),
        U (x/c) ≤ K*(ENNReal.ofReal x/m x) := by
      filter_upwards [ae_restrict_mem (μ:=F) measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hy : 0 < x/c := div_pos hx' hc
      have hxy : x ≤ x/c := (le_div_iff₀ hc).2 (by nlinarith)
      have hB := (Kyprianou.Ch07.Bridges.renewalTruncatedMeanProductBounds
        P Z G hR hDiv (x/c) hy).2
      change m (x/c)*U (x/c) ≤ ENNReal.ofReal (2*(x/c)) at hB
      have hB' : U (x/c)*m x ≤ ENNReal.ofReal (2*(x/c)) := by
        calc
          _ ≤ U (x/c)*m (x/c) := by gcongr; exact hM hxy
          _ = m (x/c)*U (x/c) := mul_comm _ _
          _ ≤ _ := hB
      have he : ENNReal.ofReal (2*(x/c)) = K*ENNReal.ofReal x := by
        rw [show 2*(x/c)=(2/c)*x by ring, ENNReal.ofReal_mul (by positivity)]
      rw [he] at hB'
      have hh := (ENNReal.le_div_iff_mul_le (Or.inl (hPos x hx').ne') (Or.inl (hFin x hx').ne)).2 hB'
      simpa only [div_eq_mul_inv,mul_assoc] using hh
    calc
      _ ≤ ∫⁻ x in Ioi (0:Real), K*(ENNReal.ofReal x/m x) ∂F :=
        lintegral_mono_ae hpt
      _ = K*(∫⁻ x in Ioi (0:Real), ENNReal.ofReal x/m x ∂F) :=
        lintegral_const_mul' _ _ hK.ne
      _ < ⊤ := ENNReal.mul_lt_top hK hD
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
    P S X F mu hS hm hPair c hc
  have hE (n : Nat) : {w | 0 < X n w ∧ 0 ≤ S n w ∧ S n w ≤ X n w/c}=E n := by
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
  exact hSum.trans_lt hU
