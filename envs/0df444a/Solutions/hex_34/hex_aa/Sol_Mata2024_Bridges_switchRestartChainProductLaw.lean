-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartChainProductLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:34.3322+00:00
-- url     : https://prove2.me/submissions/99fe1f43-0c61-49ec-9578-c39a2ce21ff3

import Theorems.hex_86.hex_94.Thm_Mata2024_Bridges_finitePrefixRectangleMeasureExt
import Theorems.hex_7c.hex_17.Thm_Mata2024_Bridges_switchRestartWordRectangle
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) :
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let B : Set Ω := {ω | S.state 1 ω = j}
    ((S.Pmap i).restrict B).map (fun ω => (S.hold 0 ω,G 1 ω)) =
      (((S.Pmap i).restrict B).map (S.hold 0)).prod ((S.Pmap j).map (G 0)) := by
  classical
  dsimp only
  let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
  let B : Set Ω := {ω | S.state 1 ω = j}
  let P := S.Pmap i
  let Q := S.Pmap j
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  letI : IsProbabilityMeasure Q := (hS.2.2.1 j).2.1
  let μ := (P.restrict B).map (fun ω => (S.hold 0 ω,G 1 ω))
  let p := (P.restrict B).map (S.hold 0)
  let q := Q.map (G 0)
  let ν := p.prod q
  have hmG (m : ℕ) : Measurable (G m) := measurable_pi_lambda _ (fun k =>
    ((hS.2.2.2.1 (m+k+1)).1).prodMk (hS.2.2.2.1 (m+k)).2)
  change μ = ν
  apply Mata2024.Bridges.finitePrefixRectangleMeasureExt μ ν
  intro T n D F hT hD hF
  let K (u : Fin n → E) : Set (ℕ → E×ℝ≥0) :=
    {z | ∀ k : Fin n, (z k).1 = u k ∧ (z k).2 ∈ F k}
  let A (u : Fin n → E) := if ∀ k : Fin n, u k ∈ D k then T ×ˢ K u else ∅
  have hK (u : Fin n → E) : MeasurableSet (K u) := by
    have H (k : Fin n) : MeasurableSet {z : ℕ → E×ℝ≥0 | (z k).1 = u k ∧ (z k).2 ∈ F k} :=
      ((hS.2.1 {u k}).preimage (measurable_fst.comp (measurable_pi_apply k.val))).inter
      ((hF k k.isLt).preimage (measurable_snd.comp (measurable_pi_apply k.val)))
    exact (MeasurableSet.iInter H).congr (by ext z; simp [K])
  have hmA (u : Fin n → E) : MeasurableSet (A u) := by
    by_cases h : ∀ k : Fin n, u k ∈ D k
    · simpa only [A,if_pos h] using hT.prod (hK u)
    · simp [A,h]
  have hDis : Pairwise (fun u v => Disjoint (A u) (A v)) := by
    intro u v huv
    by_cases h : ∀ k : Fin n, u k ∈ D k
    · by_cases h' : ∀ k : Fin n, v k ∈ D k
      · simp only [A,if_pos h,if_pos h']
        apply Set.disjoint_left.mpr
        intro z hu hv
        apply huv
        funext k
        exact (hu.2 k).1.symm.trans (hv.2 k).1
      · simp [A,h']
    · simp [A,h]
  have hUnion : T ×ˢ {z | ∀ k < n, (z k).1 ∈ D k ∧ (z k).2 ∈ F k} = ⋃ u, A u := by
    ext z
    constructor
    · intro hz
      let u (k : Fin n) := (z.2 k).1
      have hd (k : Fin n) : u k ∈ D k := (hz.2 k k.isLt).1
      exact mem_iUnion.mpr ⟨u,by simp only [A,if_pos hd]; exact ⟨hz.1,fun k => ⟨rfl,(hz.2 k k.isLt).2⟩⟩⟩
    · intro hz
      obtain ⟨u,hu⟩ := mem_iUnion.mp hz
      by_cases h : ∀ k : Fin n, u k ∈ D k
      · simp only [A,if_pos h] at hu
        exact ⟨hu.1,fun k hk =>
          ⟨(hu.2 ⟨k,hk⟩).1.symm ▸ h ⟨k,hk⟩,(hu.2 ⟨k,hk⟩).2⟩⟩
      · simpa [A,h] using hu
  rw [hUnion,measure_iUnion hDis hmA,measure_iUnion hDis hmA]
  apply tsum_congr
  intro u
  by_cases h : ∀ k : Fin n, u k ∈ D k
  · simp only [A,if_pos h]
    change μ (T ×ˢ K u) = (p.prod q) (T ×ˢ K u)
    rw [Measure.prod_prod]
    exact Mata2024.Bridges.switchRestartWordRectangle S hS i j n u F hF T hT
  · simp [A,h]
