-- Prove2me | solution 1 for Mata2024.Bridges.switchArbitraryPolicyUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:36.946477+00:00
-- url     : https://prove2.me/submissions/71aed133-ad0a-4165-8e09-cf00b3765ce1

import Theorems.hex_39.hex_d2.Thm_Mata2024_Bridges_switchPolicyFirstLegAdmissible
import Theorems.hex_80.hex_3e.Thm_Mata2024_Bridges_switchArbitrarySettlement
import Theorems.hex_d0.hex_a7.Thm_Mata2024_Bridges_switchArbitraryPolicyTailBound
import Theorems.hex_db.hex_88.Thm_Mata2024_Bridges_switchArbitraryContinuationMean
import Theorems.hex_1d.hex_2c.Thm_Mata2024_Bridges_weightedTailCashUpper
import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Theorems.hex_da.hex_10.Thm_Mata2024_Bridges_terminalRewardFromIntegrableVersion
import Theorems.hex_b8.hex_f6.Thm_Mata2024_Bridges_finiteWeightedOccupation
import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (hx : 0 ≤ x) :
    switchOpt S β x i ≤ terminalOpt (S.single i) (S.q i) (exitRate S i) β x
      (fun u => hat S β (V S β) u i) := by
  unfold switchOpt
  apply iSup_le
  intro z
  let π := z.val
  have hπ := z.property
  let r := exitRate S i
  let q := S.q i
  let α := q+r
  let M := S.single i
  let P := S.Psingle i
  let PM := S.Pmap i
  let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  let J := Finset.univ.filter (fun j => j ≠ i)
  let p (j : E) := S.rate i j/r
  let D := P.map (fun ω t => M.X t ω)
  let Tlaw := (expMeasure r).map Real.toNNReal
  let μ (j : E) := (ENNReal.ofReal (p j) • Tlaw).prod (D.prod (S.jumpLaw i j))
  let T (j : E) : Set Ω := {ω | S.state 1 ω = j}
  let w (a : C) := Real.exp (-q*(a.1:ℝ))
  have hmW : Measurable w := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst))
  letI : IsProbabilityMeasure P := (hS.1.2.2.1 i).1
  obtain ⟨L,R,hmL,hmR,hρ,eL,eR,hFirst⟩ :=
    Mata2024.Bridges.switchPolicyFirstLegAdmissible S hS.1 i x π hπ
  let ρ : Policy Ω := ⟨fun t ω => L (t,fun s => M.X s ω),fun t ω => R (t,fun s => M.X s ω)⟩
  have ha : Admissible M α x ρ := hρ
  obtain ⟨B,hmB,hB,hEq⟩ := Mata2024.Bridges.switchArbitrarySettlement S hS.1 i x π hπ
    L R hmL hmR hFirst ρ ha (ae_of_all _ (fun _ _ => ⟨rfl,rfl⟩))
  have e (j : E) (hj : j ∈ J) :=
    Mata2024.Bridges.switchArbitraryPolicyTailBound S hS β hβ i j
      (Finset.mem_filter.mp hj).2.symm x hx π hπ L R hmL hmR hFirst
  choose Y A B' hmY hmA hmB' hY hDom hCashL hCashR using e
  let dL (j : E) := ∫⁻ ω in T j,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure (fun u => π.L u ω)) ∂PM
  let dR (j : E) := ∫⁻ ω in T j,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure (fun u => π.R u ω)) ∂PM
  let kL (j : E) := if hj : j ∈ J then ∫⁻ a,ENNReal.ofReal (w a)*A j hj a ∂μ j else 0
  let kR (j : E) := if hj : j ∈ J then ∫⁻ a,ENNReal.ofReal (w a)*B' j hj a ∂μ j else 0
  have hStep := hS.1.2.2.2.2.2.2.1 i
  have hZero : PM (T i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hStep] with ω ho
    exact fun ht => (ho.2.1 0).2 (ht.trans ho.1.symm)
  have hSets (j : E) : MeasurableSet (T j) :=
    (hS.1.2.1 {j}).preimage (hS.1.2.2.2.1 1).1
  have hPart (f : Ω→ℝ≥0∞) : (∫⁻ ω,f ω ∂PM) = ∑ j ∈ J,∫⁻ ω in T j,f ω ∂PM := by
    rw [Mata2024.Bridges.finiteStateIntegralPartition PM (S.state 1) hSets f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have H : j = i := by
      by_contra hn
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    subst j
    rw [Measure.restrict_eq_zero.mpr hZero,lintegral_zero_measure]
  have hTL : switchNPV S i π.L = ∑ j ∈ J,(dL j+kL j) := by
    unfold switchNPV
    rw [hPart]
    exact Finset.sum_congr rfl (fun j hj => by simpa only [kL,dif_pos hj] using hCashL j hj π.L (fun _ _ => rfl))
  have hTR : switchNPV S i π.R = ∑ j ∈ J,(dR j+kR j) := by
    unfold switchNPV
    rw [hPart]
    exact Finset.sum_congr rfl (fun j hj => by simpa only [kR,dif_pos hj] using hCashR j hj)
  have hDL : dividendNPV P α ρ = ∑ j ∈ J,dL j := by
    rw [← eL]
    exact hPart _
  have hDR : injectionNPV P α ρ = ∑ j ∈ J,dR j := by
    rw [← eR]
    exact hPart _
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have finL := (hFin x hx).2.2 π hπ
  have finR := hπ.2.2
  have hfin (d k : E→ℝ≥0∞) (hf : (∑ j ∈ J,(d j+k j)) < ⊤) (j : E) (hj : j ∈ J) :
      d j < ⊤ ∧ k j < ⊤ := ENNReal.add_lt_top.mp
    ((Finset.single_le_sum (f:=fun a => d a+k a) (fun _ _ => bot_le) hj).trans_lt hf)
  have fL (j : E) (hj : j ∈ J) := hfin dL kL (hTL ▸ finL) j hj
  have fR (j : E) (hj : j ∈ J) := hfin dR kR (hTR ▸ finR) j hj
  have finDL : dividendNPV P α ρ < ⊤ := by
    rw [hDL]
    exact ENNReal.sum_lt_top.mpr (fun j hj => (fL j hj).1)
  have finDR := ha.2.2
  let H (j : E) (u : ℝ) := ∫ z,affineExtend β (V S β) (u+z) j ∂S.jumpLaw i j
  let U (j : E) (t : ℝ) (ω : Ω) := Real.exp (-α*t)*H j (reserve M x ρ t.toNNReal ω)
  have hC (j : E) (hj : j ∈ J) :=
    Mata2024.Bridges.switchArbitraryContinuationMean S hS β hβ i j (Finset.mem_filter.mp hj).2.symm x
      B R hmB hmR ρ ha (ae_of_all _ (fun _ _ => rfl)) hB
  have hUpper (j : E) (hj : j ∈ J) :
      (kL j).toReal-β*(kR j).toReal ≤ p j*r*fullOccupation M α x ρ (H j) := by
    have he := hEq j (Finset.mem_filter.mp hj).2.symm (Y j hj) (hmY j hj) (hY j hj)
    have hD := (hDom j hj).mp (he.mono (fun _ hv => fun hw => hv ▸ hw.2.2))
    have hu := Mata2024.Bridges.weightedTailCashUpper (μ j) w hmW (fun _ => Real.exp_nonneg _)
      (A j hj) (B' j hj) (hmA j hj) (hmB' j hj)
      (by simpa only [kL,dif_pos hj] using (fL j hj).2)
      (by simpa only [kR,dif_pos hj] using (fR j hj).2)
      β (fun a => affineExtend β (V S β) (B (a.1,a.2.1)+a.2.2) j) (hC j hj).1 hD
    rw [(hC j hj).2.1] at hu
    simpa only [kL,kR,dif_pos hj] using hu
  have hOcc := Mata2024.Bridges.finiteWeightedOccupation P (volume.restrict (Ici (0:ℝ))) J p U
    (fun j hj _ => (hC j hj).2.2.1) (fun j hj _ => (hC j hj).2.2.2.1)
  have hOccEq : fullOccupation M α x ρ (fun u => hat S β (V S β) u i) =
      ∑ j ∈ J,p j*fullOccupation M α x ρ (H j) := by
    unfold fullOccupation occupation hat
    simp only [WithTop.coe_lt_top,if_true]
    rw [← hOcc]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω => integral_congr_ae (Eventually.of_forall (fun t => by
      simp only [U,J,p,H]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)))
  have hG (j : E) (hj : j ∈ J) := (hC j hj).2.2.2.2
  let D0 := volume.restrict (Ici (0:ℝ))
  have hg (j : E) : ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G (P.prod D0) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂D0, G (ω,t) = if j ∈ J then U j t ω else 0 := by
    by_cases hj : j ∈ J
    · simpa only [if_pos hj] using hG j hj
    · exact ⟨fun _ => 0,measurable_const,integrable_zero _ _ _,by simp [hj]⟩
  choose G hmG hiG heG using hg
  have hAll : ∀ᵐ ω ∂P, ∀ᵐ t ∂D0, ∀ j ∈ J, G j (ω,t) = U j t ω := by
    have h : ∀ᵐ ω ∂P, ∀ j : E, ∀ᵐ t ∂D0, G j (ω,t) = if j ∈ J then U j t ω else 0 :=
      ae_all_iff.mpr heG
    filter_upwards [h] with ω ho
    exact (ae_all_iff.mpr ho).mono (fun t ht j hj => (ht j).trans (if_pos hj))
  let GS (a : Ω×ℝ) := ∑ j ∈ J,p j*G j a
  have hmGS : Measurable GS := Finset.measurable_sum _ (fun j _ => measurable_const.mul (hmG j))
  have hiGS : Integrable GS (P.prod D0) := integrable_finset_sum _ (fun j _ => (hiG j).const_mul (p j))
  have heGS : ∀ᵐ ω ∂P, ∀ᵐ t ∂D0,
      GS (ω,t) = Real.exp (-α*t)*hat S β (V S β) (reserve M x ρ t.toNNReal ω) i := by
    filter_upwards [hAll] with ω ho
    filter_upwards [ho] with t ht
    simp only [GS,hat,J,Finset.mul_sum,U,H,← mul_assoc]
    exact Finset.sum_congr rfl (fun j hj => by rw [ht j hj]; ring)
  have hSigned := Mata2024.Bridges.terminalRewardFromIntegrableVersion P (S.Fsingle i) M α x
    ρ (fun u => hat S β (V S β) u i) GS hmGS heGS hiGS
  refine le_trans ?_ (le_iSup (fun η : {π : Policy Ω // Admissible M α x π} =>
    terminalValue M q r β x (fun u => hat S β (V S β) u i) η.1) ⟨ρ,ha⟩)
  change switchValue S β i π ≤ terminalValue M q r β x (fun u => hat S β (V S β) u i) ρ
  have hReg (d k : E→ℝ≥0∞) (hd : ∀ j ∈ J,d j < ⊤) (hk : ∀ j ∈ J,k j < ⊤) :
      (∑ j ∈ J,(d j+k j)).toReal = (∑ j ∈ J,d j).toReal + ∑ j ∈ J,(k j).toReal := by
    rw [Finset.sum_add_distrib,ENNReal.toReal_add
      (ENNReal.sum_ne_top.mpr (fun j hj => (hd j hj).ne))
      (ENNReal.sum_ne_top.mpr (fun j hj => (hk j hj).ne)),ENNReal.toReal_sum (fun j hj => (hk j hj).ne)]
  have hSums := Finset.sum_le_sum hUpper
  have heL := hReg dL kL (fun j hj => (fL j hj).1) (fun j hj => (fL j hj).2)
  have heR := hReg dR kR (fun j hj => (fR j hj).1) (fun j hj => (fR j hj).2)
  unfold switchValue terminalValue value AvramDividend.BailOut.policyValue
  change _ ≤ (dividendNPV P α ρ : EReal) - (β:EReal)*(injectionNPV P α ρ : EReal) +
    (r:EReal)*terminalReward M α x ρ (fun u => hat S β (V S β) u i)
  rw [hSigned,← EReal.coe_ennreal_toReal finL.ne,← EReal.coe_ennreal_toReal finR.ne,
    ← EReal.coe_ennreal_toReal finDL.ne,← EReal.coe_ennreal_toReal finDR.ne,
    ← EReal.coe_mul,← EReal.coe_sub,← EReal.coe_mul,← EReal.coe_sub,
    ← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff,
    hTL,hTR,hDL,hDR,heL,heR,hOccEq]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hSums
  rw [Finset.mul_sum]
  have he : (∑ j ∈ J,r*(p j*fullOccupation M α x ρ (H j))) =
      ∑ j ∈ J,p j*r*fullOccupation M α x ρ (H j) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  linarith
