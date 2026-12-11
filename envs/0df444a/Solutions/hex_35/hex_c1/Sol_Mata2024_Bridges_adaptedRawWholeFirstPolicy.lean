-- Prove2me | solution 1 for Mata2024.Bridges.adaptedRawWholeFirstPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:03.173577+00:00
-- url     : https://prove2.me/submissions/00773076-6197-45b8-8d95-b778f21bc0c6

import Theorems.hex_8a.hex_6c.Thm_Mata2024_Bridges_adaptedTimingLimit
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_c1.hex_66.Thm_Mata2024_Bridges_rawStrictPolicyPrefixLocality
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (G : (t : ℝ≥0)→(Iic t→ℝ)→ℝ)
    (hmG : ∀ t, Measurable (G t)) (A : ℝ≥0×(ℝ≥0→ℝ)→ℝ) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ t Y, A (t,Y) = limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val))) →
    ∃ B : ℝ≥0→Ω→ℝ, Adapted (S.Fmap i) B ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω, B t ω = A (t,S.driver (0,i) ω) := by
  dsimp only
  intro hA
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let I (t : ℝ≥0) (ω : Ω) := G t (fun s => S.X s.val ω)
  let F := S.Fmap i
  have H := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ := H
  letI : F.IsRightContinuous := (hF i).2.2.1
  have hI : Adapted F I := fun t => (hmG t).comp
    (@measurable_pi_lambda Ω (Iic t) (fun _ => ℝ) (F t) (fun _ => inferInstance) _
      (fun s => ((hF i).1 s.val).mono (F.mono s.property) le_rfl))
  let B (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun n => I (d n (C n t)) ω)
  have hB : Adapted F B := Mata2024.Bridges.adaptedTimingLimit F I hI
    (fun n t => d n (C n t)) (fun t => ((Mata2024.Bridges.strictDyadicApproximants).2 t).2)
  refine ⟨B,hB,?_⟩
  filter_upwards [Mata2024.Bridges.switchFirstLegObservation S hS i] with ω ho
  intro t ht
  rw [hA]
  exact Mata2024.Bridges.rawStrictPolicyPrefixLocality G (fun s => S.X s ω) (S.driver (0,i) ω) _
    t ht (fun s hs => congrArg Prod.fst (ho s hs))
