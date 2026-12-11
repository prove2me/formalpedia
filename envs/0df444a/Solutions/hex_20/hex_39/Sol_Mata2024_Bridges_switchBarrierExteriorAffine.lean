-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierExteriorAffine
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:43.864498+00:00
-- url     : https://prove2.me/submissions/2e1acf29-73c2-4b0b-9766-ec588061cc96

import Theorems.hex_6e.hex_58.Thm_Mata2024_Bridges_switchBarrierShiftAbove
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (y : ℝ) (hy : b i ≤ y)
    (x : ℝ) (hyx : y ≤ x) :
    Vb S β b x i = Vb S β b y i+(x-y) := by
  let π := switchBarrier S i b y
  let δ := x-y
  let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
  let π' := switchBarrier S i b x
  have H := Mata2024.map_reflection S hS β hβ b hb y i
  have H' := Mata2024.map_reflection S hS β hβ b hb x i
  obtain ⟨hρ,hLρ⟩ := Mata2024.Bridges.switchBarrierShiftAbove S hS.1 i b hb x y hy hyx π H.1
  have hEq := H'.2.2.2 ρ hρ
  have hL : switchNPV S i π'.L = switchNPV S i ρ.L := by
    unfold switchNPV
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    have H : (fun t => π'.L t ω) = (fun t => ρ.L t ω) :=
      funext (fun t => (ho t).1.symm)
    rw [H]
  have hR : switchNPV S i π'.R = switchNPV S i π.R := by
    unfold switchNPV
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    have H : (fun t => π'.R t ω) = (fun t => π.R t ω) :=
      funext (fun t => (ho t).2.symm)
    rw [H]
  let L := switchNPV S i π.L
  let R := switchNPV S i π.R
  have hLf : L < ⊤ := H.2.2.1
  have hRf : R < ⊤ := H.2.1.2.2
  have hδ : 0 ≤ δ := sub_nonneg.mpr hyx
  have hL' : switchNPV S i π'.L = L+ENNReal.ofReal δ := hL.trans hLρ
  have hd : ((ENNReal.ofReal δ : ℝ≥0∞):EReal) = (δ:EReal) := by
    rw [←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ]
  have Hlt : Vb S β b x i = L.toReal+δ-β*R.toReal := by
    change ((switchNPV S i π'.L : EReal) - (β : EReal)*(switchNPV S i π'.R:EReal)).toReal = _
    rw [hL',hR,EReal.coe_ennreal_add,hd,← EReal.coe_ennreal_toReal hLf.ne,← EReal.coe_ennreal_toReal hRf.ne,
      ← EReal.coe_add,← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  have Hly : Vb S β b y i = L.toReal-β*R.toReal := by
    change ((L : EReal) - (β:EReal)*(R:EReal)).toReal = _
    rw [← EReal.coe_ennreal_toReal hLf.ne,← EReal.coe_ennreal_toReal hRf.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  rw [Hlt,Hly]
  dsimp [δ]
  ring
