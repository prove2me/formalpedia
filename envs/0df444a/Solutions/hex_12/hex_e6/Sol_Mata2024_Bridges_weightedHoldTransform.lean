-- Prove2me | solution 1 for Mata2024.Bridges.weightedHoldTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:43.138319+00:00
-- url     : https://prove2.me/submissions/bdb6f7b1-e112-4c73-bd8b-fc4b1ed09d23

import Theorems.hex_92.hex_ab.Thm_Mata2024_Bridges_switchHistoryHoldJoint
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ) (a : ℝ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (∫⁻ ω in B ∩ C, ENNReal.ofReal (Real.exp (-a*(epoch S (n+1) ω : ℝ))) ∂P) =
      c * (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) ∂P) *
        ∫⁻ t, ENNReal.ofReal (Real.exp (-a*t)) ∂expMeasure (exitRate S j) := by
  dsimp only
  let P := S.Pmap i
  let B : Set Ω := {ω | S.state n ω = j}
  let C : Set Ω := {ω | S.state (n+1) ω = l}
  let W := chainHistory S n
  let Z (ω : Ω) : ℝ := S.hold n ω
  let c := ENNReal.ofReal (S.rate j l / exitRate S j)
  let d (h : (Fin (n+1) → E) × (Fin n → ℝ≥0)) : ℝ :=
    ∑ k : Fin n, (h.2 k : ℝ)
  let f (z : ((Fin (n+1) → E) × (Fin n → ℝ≥0))×ℝ) :=
    ENNReal.ofReal (Real.exp (-a*d z.1))*ENNReal.ofReal (Real.exp (-a*z.2))
  have hmD : Measurable d := Finset.measurable_sum _ fun k _ =>
    measurable_coe_nnreal_real.comp ((measurable_pi_apply k).comp measurable_snd)
  have hc : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-a*z))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hmF : Measurable f := (hc.comp (hmD.comp measurable_fst)).mul (hc.comp measurable_snd)
  have hW : Measurable W :=
    (measurable_pi_lambda _ (fun k : Fin (n+1) => (hS.2.2.2.1 k.val).1)).prodMk
      (measurable_pi_lambda _ (fun k : Fin n => (hS.2.2.2.1 k.val).2))
  have hZ : Measurable Z := measurable_coe_nnreal_real.comp (hS.2.2.2.1 n).2
  have hm : Measurable (fun ω => (W ω,Z ω)) := hW.prodMk hZ
  have hde (ω : Ω) : d (W ω) = (epoch S n ω : ℝ) := by
    dsimp [d,W,chainHistory,epoch]
    push_cast
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (S.hold i ω : ℝ)) n
  have hEq (ω : Ω) : epoch S (n+1) ω = epoch S n ω + S.hold n ω :=
    Finset.sum_range_succ _ _
  have HE (ω : Ω) : ENNReal.ofReal (Real.exp (-a*(epoch S (n+1) ω : ℝ))) = f (W ω,Z ω) := by
    dsimp [f,Z]
    rw [hde,hEq,NNReal.coe_add,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  letI : IsProbabilityMeasure (expMeasure (exitRate S j)) :=
    isProbabilityMeasure_expMeasure (hS.2.2.1 j).2.2.2.1
  have H := Mata2024.Bridges.switchHistoryHoldJoint S hS i j l hjl n
  calc
    (∫⁻ ω in B ∩ C, ENNReal.ofReal (Real.exp (-a*(epoch S (n+1) ω : ℝ))) ∂P) =
        ∫⁻ ω, f (W ω,Z ω) ∂(P.restrict (B∩C)) := lintegral_congr_ae (ae_of_all _ HE)
    _ = ∫⁻ u, f u ∂((P.restrict (B∩C)).map (fun ω => (W ω,Z ω))) := (lintegral_map hmF hm).symm
    _ = _ := by
      change ∫⁻ u, f u ∂((P.restrict (B∩C)).map (fun ω => (W ω,Z ω))) = _
      rw [H,lintegral_prod _ hmF.aemeasurable]
      simp only [f]
      simp_rw [lintegral_const_mul'' _ hc.aemeasurable]
      have E := lintegral_mul_const'' (μ := c • ((P.restrict B).map W)) (∫⁻ y, ENNReal.ofReal (Real.exp (-a*y)) ∂expMeasure (exitRate S j))
        (f := fun z => ENNReal.ofReal (Real.exp (-a*d z))) ((hc.comp hmD).aemeasurable)
      rw [E,lintegral_smul_measure,smul_eq_mul,lintegral_map
        (show Measurable (fun z => ENNReal.ofReal (Real.exp (-a*d z))) from hc.comp hmD) hW]
      simp only [hde,c,B,P,mul_assoc]
