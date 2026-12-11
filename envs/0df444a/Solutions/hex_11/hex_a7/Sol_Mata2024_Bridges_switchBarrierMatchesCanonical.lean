-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierMatchesCanonical
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:40:57.04659+00:00
-- url     : https://prove2.me/submissions/a33efdd3-fb79-4831-8c8f-200eb294fd30

import Theorems.hex_98.hex_d8.Thm_Mata2024_Bridges_switchCanonicalPathwiseBarrier
import Theorems.hex_b2.hex_a6.Thm_Mata2024_Bridges_variableUpperPolicyPathBundle
import Theorems.hex_6d.hex_50.Thm_Mata2024_Bridges_variableUpperStieltjesPairUnique
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π) :
    ∀ᵐ ω ∂S.Pmap i,
      let τ (n : ℕ) := (epoch S n ω : ℝ)
      let d (n : ℕ) := τ (n+1)-τ n
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
      let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
        ∀ t : ℝ≥0, let n := segmentIndex S t ω
          π.L t ω = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n) ∧
          π.R t ω = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n) := by
  filter_upwards [hπ.1.2.2,hπ.2,Mata2024.Bridges.switchCanonicalPathwiseBarrier S hS i x b hb]
    with ω hPol hBand hCanon
  let a (t : ℝ≥0) := b (S.H t ω)
  let Y (t : ℝ≥0) := x+S.X t ω
  let y (t : ℝ) := if t < 0 then 0 else Y t.toNNReal
  have ha (t : ℝ≥0) : 0 ≤ a t := (hb (S.H t ω)).elim (fun h => h.le) (fun h => h.1.symm.le)
  obtain ⟨U,V,hUn,hVn,hUV,hB₁,hUc,hVc,hS₁⟩ :=
    Mata2024.Bridges.variableUpperPolicyPathBundle Y _ _ a ha
      hPol.1 hPol.2.1 hPol.2.2.1 hPol.2.2.2.1 hPol.2.2.2.2.1 hPol.2.2.2.2.2
      hBand.1 hBand.2.1 hBand.2.2.1 hBand.2.2.2
  obtain ⟨L,R,hL,hR,hB,hLm,hRm,hS₂,hCanon⟩ := hCanon
  have hB₂ (t : ℝ) : y t-L t+R t ∈ Icc 0 (a t.toNNReal) := by
    by_cases h : t < 0
    · simpa only [y,if_pos h,hL t h,hR t h,sub_zero,add_zero] using ⟨le_rfl,ha t.toNNReal⟩
    · simpa only [y,if_neg h] using hB t (le_of_not_gt h)
  have hLc : L.measure {t | y t-L t+R t < a t.toNNReal} = 0 := by
    refine measure_mono_null ?_ hLm
    intro t ht hs
    have H : y t-L t+R t < a t.toNNReal := ht
    simp only [y,if_neg (not_lt.mpr hs.1)] at H
    exact H.ne hs.2
  have hRc : R.measure {t | 0 < y t-L t+R t} = 0 := by
    refine measure_mono_null ?_ hRm
    intro t ht hs
    have H : 0 < y t-L t+R t := ht
    simp only [y,if_neg (not_lt.mpr hs.1)] at H
    exact H.ne' hs.2
  obtain ⟨hUL,hVR⟩ := Mata2024.Bridges.variableUpperStieltjesPairUnique y (fun t => a t.toNNReal)
    U V L R hUn hVn hL hR hB₁ hB₂ hUc hVc hLc hRc hS₁ hS₂
  dsimp only
  intro t
  exact ⟨(hUV t).1.symm.trans ((congrArg (fun A : StieltjesFunction ℝ => A (t:ℝ)) hUL).trans (hCanon t).1),
    (hUV t).2.symm.trans ((congrArg (fun A : StieltjesFunction ℝ => A (t:ℝ)) hVR).trans (hCanon t).2)⟩
