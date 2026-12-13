-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonInterpolantDonskerRescaling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:00:13.07491+00:00
-- url     : https://prove2.me/submissions/a4dbcf2f-7e0a-4701-bf12-ff21972c3256

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_f4.hex_cd.Thm_RefractedLevy2010_Bridges_polygonalCountExpansion
import Definitions.hex_30.hex_80.Def_DurrettProbability_Donsker
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
open MeasureTheory Set Filter DurrettProbability
open scoped Topology NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (T n : ℕ) (hT : 0<T) (hn : 0<n) (ω : Ω) (s : ℝ) (hs : s∈Icc 0 (T:ℝ)) :
    let u := (n:ℝ)^2*s
    let k : ℝ := (⌊u⌋₊:ℕ)
    let v := u-k
    let τ : Icc (0:ℝ) 1 :=
      ⟨s/T,div_nonneg hs.1 (Nat.cast_nonneg _),(div_le_one (Nat.cast_pos.mpr hT)).mpr hs.2⟩
    ((1-v)*(N ω k-k)+v*(N ω (k+1)-(k+1)))/(n:ℝ) =
      Real.sqrt T * (walkPath (fun j w => N w ((j:ℝ)+1)-N w j-1) (n^2*T) ω) τ := by
  intro u k v τ
  have hT' : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 ≤ u := mul_nonneg (sq_nonneg _) hs.1
  have hu' : u ≤ ((n^2*T:ℕ):ℝ) := by
    dsimp [u]
    push_cast
    exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
  have he₁ : (↑(n^2*T) : ℝ)*((τ : Icc (0:ℝ) 1):ℝ) = u := by
    change (↑(n^2*T) : ℝ)*(s/(T:ℝ))=u
    push_cast
    dsimp [u]
    field_simp [hT'.ne']
  have he₂ : Real.sqrt ((n^2*T:ℕ):ℝ) = (n:ℝ)*Real.sqrt T := by
    push_cast
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn'.le]
  change _ = Real.sqrt T * (walkInterp (fun j w => N w ((j:ℝ)+1)-N w j-1) (n^2*T) ω
    ((↑(n^2*T) : ℝ)*((τ : Icc (0:ℝ) 1):ℝ)) /
      Real.sqrt ((n^2*T:ℕ):ℝ))
  rw [he₁,he₂]
  have hI := RefractedLevy2010.Bridges.polygonalCountExpansion (N ω) (hN.zero ω) (n^2*T) u hu hu'
  change walkInterp (fun j w => N w ((j:ℝ)+1)-N w j-1) (n^2*T) ω u = _ at hI
  rw [hI]
  dsimp only [u,k,v]
  field_simp [hn'.ne',(Real.sqrt_pos.mpr hT').ne']
