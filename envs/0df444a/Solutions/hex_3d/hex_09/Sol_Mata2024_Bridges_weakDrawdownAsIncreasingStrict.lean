-- Prove2me | solution 1 for Mata2024.Bridges.weakDrawdownAsIncreasingStrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:08:56.393668+00:00
-- url     : https://prove2.me/submissions/fe45918a-a081-4129-b3c6-eaa59ca2354f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (D : ℝ≥0 → Ω → ℝ) (hA : Adapted F D)
    (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t)
    (hZ : ∀ᵐ ω ∂P, D 0 ω = 0)
    (hQL : ∀ (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0),
      IsStoppingTime F T → (∀ n, IsStoppingTime F (Tn n)) →
      (∀ ω, Monotone (fun n => Tn n ω)) →
      (∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        Tendsto (fun n => D ((Tn n ω).untopD 0) ω) atTop (𝓝 (D ((T ω).untopD 0) ω)))
    (a : ℝ) (ha : 0 < a) (b : ℕ → ℝ) (hB : Monotone b)
    (hba : ∀ n, b n < a) (hb : Tendsto b atTop (𝓝 a)) :
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧
      (∀ ω, Tendsto (fun n => firstAbove D (b n) ω) atTop (𝓝 (T ω))) ∧
      ∀ᵐ ω ∂P, (T ω = sInf {t : WithTop ℝ≥0 |
        ∃ s : ℝ≥0, a ≤ D s ω ∧ t = (s : WithTop ℝ≥0)}) ∧
      ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a := by
  let Tn (n : ℕ) := firstAbove D (b n)
  let T (ω : Ω) : ℝ≥0∞ := ⨆ n, (Tn n ω : ℝ≥0∞)
  have hTn (n : ℕ) : IsStoppingTime F (Tn n) :=
    Noba2021.Bridges.adaptedStrictPassageStopping M D _ hA hR
  have hT : IsStoppingTime F T := by
    intro t
    have he : {ω | T ω ≤ (t:ℝ≥0∞)} = ⋂ n : ℕ, {ω | Tn n ω ≤ (t:WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq,mem_iInter]
      change (⨆ n, (Tn n ω : ℝ≥0∞)) ≤ (t:ℝ≥0∞) ↔ ∀ n, (Tn n ω : ℝ≥0∞) ≤ (t:ℝ≥0∞)
      exact iSup_le_iff
    change MeasurableSet[F t] {ω | T ω ≤ (t:ℝ≥0∞)}
    rw [he]
    exact MeasurableSet.iInter (fun n => hTn n t)
  have hmo (ω : Ω) : Monotone (fun n => Tn n ω) := by
    intro i j hij
    exact (Noba2021.Bridges.strictPassageOrder D D ω _ _ (hB hij) (fun _ => le_rfl)).1
  have hlim (ω : Ω) : Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)) :=
    tendsto_atTop_iSup (hmo ω)
  refine ⟨T,hT,hlim,?_⟩
  filter_upwards [hR,hZ,hQL T Tn hT hTn hmo hlim] with ω hr hz hq
  let W : Set (WithTop ℝ≥0) := {t | ∃ s : ℝ≥0, a ≤ D s ω ∧ t = (s : WithTop ℝ≥0)}
  have hle : T ω ≤ sInf W := by
    apply iSup_le
    intro n
    apply le_sInf
    rintro u ⟨s,hs,rfl⟩
    have hpos : 0 < s := by
      by_contra hn
      have hz' : s = 0 := le_antisymm (not_lt.mp hn) bot_le
      rw [hz',hz] at hs
      exact ha.not_ge hs
    exact sInf_le ⟨s,hpos,(hba n).trans_le hs,rfl⟩
  have he : T ω = sInf W := by
    refine le_antisymm hle ?_
    by_cases hfin : T ω = ⊤
    · rw [hfin]; exact le_top
    · have witness (u : WithTop ℝ≥0) (hu : u ≠ ⊤) :
          u = ((u.untopD (0:ℝ≥0):ℝ≥0):WithTop ℝ≥0) := by
        cases u with
        | top => exact (hu rfl).elim
        | coe r => simp only [WithTop.untopD_coe]
      have hY (n : ℕ) : b n ≤ D ((Tn n ω).untopD 0) ω := by
        have hn : Tn n ω ≠ ⊤ := ne_top_of_le_ne_top hfin (le_iSup (fun n => Tn n ω) n)
        exact (Noba2021.Bridges.strictPassageContact D ω (b n) hr).2 _ (witness _ hn)
      have hd : a ≤ D ((T ω).untopD 0) ω :=
        le_of_tendsto_of_tendsto hb (hq hfin) (Eventually.of_forall hY)
      exact sInf_le ⟨_,hd,witness _ hfin⟩
  refine ⟨he,fun s hs => lt_of_not_ge (fun hn => hs.not_ge ?_)⟩
  rw [he]
  exact sInf_le ⟨s,hn,rfl⟩
