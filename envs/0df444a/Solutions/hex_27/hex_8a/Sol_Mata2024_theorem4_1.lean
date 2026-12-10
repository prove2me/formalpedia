-- Prove2me | solution 1 for Mata2024.theorem4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:45:40.49148+00:00
-- url     : https://prove2.me/submissions/81b0c87a-a74c-4ee8-81f8-e1ba59ca1bb5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_a9.hex_42.Thm_Mata2024_lemma4_1
import Theorems.hex_34.hex_48.Thm_Mata2024_proposition4_4
import Theorems.hex_05.hex_73.Thm_Mata2024_remark4_5
import Theorems.hex_4d.hex_a9.Thm_Mata2024_proposition4_1
import Theorems.hex_92.hex_48.Thm_Mata2024_proposition4_2
import Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
import Theorems.hex_4b.hex_7d.Thm_Mata2024_lemma4_2
import Theorems.hex_96.hex_0e.Thm_Mata2024_corollary4_1
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  ∃ b : E → ℝ, Barriers S b ∧
    ∀ x ≥ 0, ∀ i, switchAdmissible S i x (switchBarrier S i b x) ∧
      switchOpt S β x i = switchValue S β i (switchBarrier S i b x) ∧
      V S β x i = Vb S β b x i := by
  obtain ⟨lo,hi,hlo,hhi,hlohi,hbounds,_⟩ := Mata2024.lemma4_1 S hS β hβ
  have hDV := (Mata2024.proposition4_4 S hS β hβ lo hi hlo hhi hlohi (fun x hx i => (hbounds x hx i).2)).2.2.2.2
  obtain ⟨b,hb,hbG⟩ := (Mata2024.remark4_5 S hS β hβ (V S β) hDV).2
  have hfix (x : ℝ) (hx : 0 ≤ x) (i : E) :
      V S β x i = Tb S β b (V S β) x i :=
    (Mata2024.proposition4_1 S hS β hβ x hx i).2.trans (hbG x hx i)
  have hfixb := Mata2024.proposition4_2 S hS β hβ b hb
  obtain ⟨hV,hOpt,_,hB⟩ := Mata2024.map_value_bounds S hS β hβ
  have hfin := Mata2024.lemma4_2 S hS β hβ b hb
  obtain ⟨hK0,hK1,hC⟩ := Mata2024.corollary4_1 S hS β hβ
  let D := supDist (V S β) (Vb S β b)
  have hDfin : D ≠ ⊤ := hfin.ne
  have heq : supDist (Tb S β b (V S β)) (Tb S β b (Vb S β b)) = D := by
    unfold supDist D
    apply iSup_congr
    intro x
    apply iSup_congr
    intro i
    by_cases hx : 0 ≤ x
    · simp [hx,← hfix x hx i,← hfixb x hx i]
    · simp [hx]
  have hle : D ≤ ENNReal.ofReal (K S) * D := by
    simpa only [heq] using hC b (V S β) (Vb S β b) hb hV (hB b hb) hfin
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK0.le] at hr
  have hD0 : D = 0 := by
    by_contra hn
    have hp : 0 < D.toReal := ENNReal.toReal_pos hn hDfin
    have H := mul_lt_mul_of_pos_right hK1 hp
    linarith
  refine ⟨b,hb,fun x hx i => ?_⟩
  have he : V S β x i = Vb S β b x i := by
    have hcomp : ENNReal.ofReal |V S β x i - Vb S β b x i| ≤ D := by
      calc
        _ = (if 0 ≤ x then ENNReal.ofReal |V S β x i - Vb S β b x i| else 0) := by simp [hx]
        _ ≤ D := le_iSup_of_le x (le_iSup (fun j : E => if 0 ≤ x then
          ENNReal.ofReal |V S β x j - Vb S β b x j| else 0) i)
    rw [hD0,le_zero_iff,ENNReal.ofReal_eq_zero,abs_nonpos_iff,sub_eq_zero] at hcomp
    exact hcomp
  obtain ⟨_,had,hL,_⟩ := Mata2024.map_reflection S hS β hβ b hb x i
  refine ⟨had,?_,he⟩
  rw [hOpt x hx i,he]
  let π := switchBarrier S i b x
  have hR : switchNPV S i π.R < ⊤ := had.2.2
  change ((switchValue S β i π).toReal : EReal) = switchValue S β i π
  have hfinE : switchValue S β i π =
      (((switchNPV S i π.L).toReal - β*(switchNPV S i π.R).toReal : ℝ) : EReal) := by
    rw [switchValue,EReal.coe_sub,EReal.coe_mul,EReal.coe_ennreal_toReal hL.ne,
      EReal.coe_ennreal_toReal hR.ne]
  rw [hfinE,EReal.toReal_coe]
