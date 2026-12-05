-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceUpperPassageTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:44:42.800806+00:00
-- url     : https://prove2.me/submissions/81c35c68-9890-4928-8c4d-74bc532c3e2f

import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    (∀ q : ℝ, 0 ≤ q → IsScaleTransformDomainBridge ψ q) ∧
    (∀ q : ℝ, 0 ≤ q → ∀ a : ℝ, 0 ≤ a →
      (∫ ω, discountedAt q (tauPlus D.X a ω) ∂P) = Real.exp (-Phi ψ q * a)) := by
  obtain ⟨F, A, hX, hExp⟩ := Kyprianou.Ch08.StageB.source_result81_filtered_avram_model Ω P D ψ hψ
  have hnA : ¬ (∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 => A.X t ω)) := by
    intro hn
    apply D.excludesNegativeSubordinator
    filter_upwards [hn, hX] with ω hm heq
    intro s t hst
    simpa only [heq s, heq t] using (hm hst)
  have hRootSet (q : ℝ) : RightRootSet A.ψ q = RightRootSet ψ q := by
    ext β
    change (0 ≤ β ∧ A.ψ β = q) ↔ (0 ≤ β ∧ ψ β = q)
    exact ⟨fun ⟨hb, he⟩ => ⟨hb, (hExp β hb).symm.trans he⟩,
      fun ⟨hb, he⟩ => ⟨hb, (hExp β hb).trans he⟩⟩
  have hPhi (q : ℝ) : Phi A.ψ q = Phi ψ q := congrArg sSup (hRootSet q)
  have hRoot_A := (Kyprianou.Ch08.StageB.source_result81_levy_root_domain A hnA).2
  have hRoot (q : ℝ) (hq : 0 ≤ q) : IsScaleTransformDomainBridge ψ q := by
    obtain ⟨⟨hq, hmem, hmax⟩, hdom⟩ := hRoot_A q hq
    rw [hPhi q, hRootSet q] at hmem hmax
    exact ⟨⟨hq, hmem, hmax⟩, fun β hb => by simpa only [hPhi q, hExp β hb] using hdom β hb⟩
  refine ⟨hRoot, ?_⟩
  intro q hq a ha
  obtain ⟨r, hr, hre, hrmax, hLap⟩ :=
    Kyprianou.Ch03.upwardFirstPassageLaplaceTransform P F A hnA q hq
  have hreq : r = Phi A.ψ q := by
    have hb := (hRoot_A q hq).1
    exact le_antisymm (hb.2.2 r ⟨hr, hre⟩) (hrmax _ hb.2.1.1 hb.2.1.2)
  let τ : Ω → WithTop ℝ≥0 := Kyprianou.Ch03.firstHittingTime A.X (Ioi a)
  have hClock : ∀ᵐ ω ∂P, tauPlus D.X a ω = τ ω := by
    filter_upwards [hX] with ω heq
    have hs : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ a < D.X u ω} =
        (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {u : ℝ≥0 | 0 < u ∧ A.X u ω ∈ Ioi a} := by
      ext t
      constructor
      · rintro ⟨u, hu, he, hlt⟩
        exact ⟨u, ⟨hu, by simpa only [mem_Ioi, heq u] using hlt⟩, he⟩
      · rintro ⟨u, ⟨hu, hlt⟩, he⟩
        exact ⟨u, hu, he, by simpa only [mem_Ioi, heq u] using hlt⟩
    exact congrArg sInf hs
  let ft : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
  have hft (ω : Ω) (ht : τ ω ≠ ⊤) : τ ω = (ft ω : WithTop ℝ≥0) := by
    dsimp [ft]
    generalize τ ω = z at ht ⊢
    cases z with
    | top => exact (ht rfl).elim
    | coe u => rfl
  have hL := hLap a ha ft (fun w hw => hft w (bne_iff_ne.mp hw))
  rw [hreq, hPhi] at hL
  rw [← hL]
  apply integral_congr_ae
  filter_upwards [hClock] with ω he
  rw [he]
  change discountedAt q (τ ω) = if τ ω = ⊤ then 0 else Real.exp (-q * (ft ω : ℝ))
  dsimp [ft]
  generalize τ ω = z
  cases z with
  | top => simp [discountedAt, WithTop.coe_ne_top]
  | coe u =>
    rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]
    rfl
