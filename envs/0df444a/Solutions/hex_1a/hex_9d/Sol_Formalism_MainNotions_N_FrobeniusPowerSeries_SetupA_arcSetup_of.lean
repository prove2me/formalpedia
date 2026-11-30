-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.arcSetup_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:57.553489+00:00
-- url     : https://prove2.me/submissions/01c0734a-a50c-496c-8157-f012b80a221b

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_74.hex_d2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_rr_le
import Theorems.hex_35.hex_5d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kill_cut
import Theorems.hex_bf.hex_25.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_arcBasic_core
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_2a.hex_78.Thm_Formalism_MainNotions_LiftingTheory_lone_HOne0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution [NeZero n] [Fintype (K →ₐ[Qp] LL)] [FiniteDimensional Qp LL]
    (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR) (hJmp : Formalism.MainNotions.CrystallineLiftingBounds.coreJumps PD LL O)
    (hT₂ : ∀ (τ : K →ₐ[Qp] LL) (a : ℤ), IsJumpV PD T₂.ρ τ a → IsJumpV PD T₁.ρ τ a) :
    let A := arcOf b w S η up size
    A.OK ∧ Win W A T₁ ∧ Win W A T₂ ∧ (∑ c ∈ A.cuts, A.len c) = n ∧
    (Alt b η up size → ∀ c ∈ A.cuts, A.len c ≤ 3) ∧
    (∀ R : ℕ, 1 ≤ R → One b η R up size → ∀ c ∈ A.cuts, A.len c ≤ R) ∧
    (A.σ PD.p : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ∧
    ∃ rr : ℕ, (rr : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ∧
      (∀ c ∈ A.cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W rr)) ∧
      ∀ (Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L) (cc : G → T₂.V),
        cc ∈ latticeCocycles T₂.L → IsCrys PD Y.ρ → Formalism.MainNotions.LiftingTheory.IsExtOf W ι π cc →
          Win W A Y ∧ ∀ c ∈ A.cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W π c (Formalism.MainNotions.LiftingTheory.lp W rr) := by
  intro A
  have hB' := hB
  obtain ⟨hl, ⟨-, hSur, hηs, hJ1, -, hthin, -⟩, h20w, -, -, hex⟩ := hB
  obtain ⟨hOK, hsum, hAlt, hOne, hσ⟩ := arcBasic_core W F hB'
  obtain ⟨hcrone, hjone⟩ := Formalism.MainNotions.LiftingTheory.lone_HOne0 W
  have hwin : ∀ i, (A.ty i).win A.G₀ A.S A.η =
      (if up i then Set.Icc (size i : ℤ) ((size i : ℤ) + S) ∪ Set.Icc (-(η : ℤ)) η
        else Set.Icc (-(size i : ℤ) - S) (-(size i : ℤ)) ∪ Set.Icc (-(η : ℤ)) η) := by
    intro i
    show Formalism.MainNotions.LocalTheoryWindows.LT.win (w + S) S η
      (if up i then Formalism.MainNotions.LocalTheoryWindows.LT.up (size i) else Formalism.MainNotions.LocalTheoryWindows.LT.down (size i)) = _
    split <;> rfl
  have h0win : ∀ i, (0:ℤ) ∈ (A.ty i).win A.G₀ A.S A.η := by
    intro i
    rw [hwin i]
    split
    · exact Set.mem_union_right _ (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    · exact Set.mem_union_right _ (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hG : w + S ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := by
    unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
    split_ifs <;> omega
  have hsizeB : ∀ i, size i + S ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := by
    intro i
    by_cases hT : Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i
    · have hex' : ∃ i, Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i := ⟨i, hT⟩
      unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
      rw [if_pos hex']
      have := hT.2
      omega
    · have := hthin i hT
      unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
      split_ifs <;> omega
  have hηB : η + 1 ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := by
    obtain ⟨i, hi⟩ := hex
    have h1 := hthin i hi
    have h2 := hηs i
    omega
  obtain ⟨Mi', hMi'⟩ : ∃ f : ZMod n → ℕ, ∀ i, f i = if up i then η else size i + S :=
    ⟨_, fun i => rfl⟩
  obtain ⟨hi', hhi'⟩ : ∃ f : ZMod n → ℕ, ∀ i, f i = if up i then size i + S else η :=
    ⟨_, fun i => rfl⟩
  have hMH : ∀ i, Mi' i + hi' i = size i + S + η := by
    intro i; rw [hMi' i, hhi' i]; split_ifs <;> omega
  have hHb : ∀ i, Mi' i + hi' i ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size + η := by
    intro i; rw [hMH i]; have := hsizeB i; omega
  have hcb : ∀ c ∈ A.cuts, Mi' (c + 1) + hi' (c + 1) ≤ w + S + η := by
    intro c hc
    rw [hMH (c + 1)]
    have := hthin (c + 1) (Finset.mem_filter.mp hc).2
    omega
  have hJL : ∀ T : LocLat G Qp LL O, Win W A T → Formalism.MainNotions.LiftingTheory.JumpsLet W T Mi' hi' := by
    intro T hT i τ hτ a ha
    have hm := hT.2 i τ hτ a ha
    rw [hwin i] at hm
    have hsi := hηs i
    rw [Set.mem_Icc, hMi' i, hhi' i]
    by_cases hu : up i = true
    · rw [if_pos hu] at hm
      rw [if_pos hu, if_pos hu]
      rcases hm with hm | hm <;> rw [Set.mem_Icc] at hm <;> constructor <;> omega
    · rw [if_neg hu] at hm
      rw [if_neg hu, if_neg hu]
      rcases hm with hm | hm <;> rw [Set.mem_Icc] at hm <;> constructor <;> omega
  have hW1 : Win W A T₁ := by
    unfold Formalism.MainNotions.ArcLiftingSetup.Win
    refine ⟨hSur.1, fun i => ?_⟩
    rw [hwin i]
    exact hJ1 i
  have hW2 : Win W A T₂ := by
    unfold Formalism.MainNotions.ArcLiftingSetup.Win
    refine ⟨hSur.2.1, fun i τ hτ a ha => ?_⟩
    exact hW1.2 i τ hτ a (hT₂ τ a ha)
  have hrrB : rrB PD.p (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) w S η ≤
      3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size :=
    (rr_le PD.p hl (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) w S η 0 0 hηB (Nat.zero_le _) (Nat.zero_le _)
      _ _ le_rfl le_rfl).2
  have hrrB0 : 0 ≤ rrB PD.p (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) w S η := by
    unfold rrB
    have hp11 : (11:ℝ) ≤ PD.p := by exact_mod_cast hl
    have hp : (1:ℝ) < PD.p := by linarith
    have hB1 : (1:ℝ) ≤ (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ) := by
      exact_mod_cast (show 1 ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size by omega)
    have hL := Real.logb_nonneg hp (show (1:ℝ) ≤ 2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ) by linarith)
    have q1 : 0 ≤ 2 * ((w:ℝ) + S + η) / PD.p := by positivity
    have q2 : 0 ≤ 2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ) / (PD.p : ℝ) ^ 2 := by positivity
    linarith
  refine ⟨hOK, hW1, hW2, hsum, hAlt, hOne, hσ, ⌊rrB PD.p (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) w S η⌋₊,
    le_trans (Nat.floor_le hrrB0) hrrB, ?_, ?_⟩
  · intro c hc
    exact kill_cut W hcase CR hWR F hSur Mi' hi' (hJL T₁ hW1) hl _ w S η hηB hHb c (hcb c hc)
  · intro Y ι π cc _ hY hext
    obtain ⟨hses, -⟩ := hext
    have hses' := hses
    obtain ⟨-, -, honto, -, -⟩ := hses'
    have hWY : Win W A Y := by
      unfold Formalism.MainNotions.ArcLiftingSetup.Win
      refine ⟨hY, fun i τ hτ a ha => ?_⟩
      rcases (hJmp T₂ Y W.one ι π hses hSur.2.1 hY hcrone τ a).mp ha with h2 | h1
      · exact hW2.2 i τ hτ a h2
      · rw [hjone τ a h1]
        exact h0win i
    refine ⟨hWY, fun c hc => ?_⟩
    have hSπ : Formalism.MainNotions.LiftingTheory.Sur W π := by
      unfold Formalism.MainNotions.LiftingTheory.Sur
      exact ⟨hY, hcrone, honto⟩
    exact kill_cut W hcase CR hWR π hSπ Mi' hi' (hJL Y hWY) hl _ w S η hηB hHb c (hcb c hc)
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
