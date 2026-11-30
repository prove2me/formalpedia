-- Prove2me | solution 1 for GlobalTheory.PshLocal.isPsh_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:40.735248+00:00
-- url     : https://prove2.me/submissions/e5482a65-b813-4f65-a91e-24483b1a9412

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshOfLocallyIsPsh
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_PshLocal_usc_of_local
import Theorems.hex_c8.hex_dc.Thm_GlobalTheory_PshLocal_two_le_top
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_T_psh_limit_is_psh
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PshLocal
open ReciprocityTheory.AnForm.A Metric Filter Topology Set
namespace GlobalTheory.PshLocal
theorem _root_.solution : ∀ (D : ℕ) (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ), IsOpen U →
    (∀ z ∈ U, ∃ V : Set (Fin D → ℂ), IsOpen V ∧ z ∈ V ∧ ReciprocityTheory.AnForm.A.IsPsh V φ) →
    ReciprocityTheory.AnForm.A.IsPsh U φ := by
  intro D U φ hU hloc
  classical
  let ρ : Mollifier D := (mollifierInhabit_thm D).some
  let 𝒱 : Type := {V : Set (Fin D → ℂ) // IsOpen V ∧ IsPsh V φ}
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let Vn : ℕ → Set (Fin D → ℂ) := fun n => ⋃ V : 𝒱, shrink V.1 (ε n)
  let ψ : ℕ → (Fin D → ℂ) → ℝ := fun n => molli ρ (ε n) φ
  have M1 := fun (V : 𝒱) => mollify_thm D ρ V.1 φ V.2.1 V.2.2
  have hopen : ∀ n, IsOpen (Vn n) := fun n => isOpen_iUnion fun V => ((M1 V).1 (ε n) (hε n)).1

  have hpsh : ∀ n, IsPsh (Vn n) (ψ n) := by
    intro n
    have hcd : ContDiffOn ℝ 2 (ψ n) (Vn n) := by
      apply contDiffOn_of_locally_contDiffOn
      intro x hx
      obtain ⟨V, hxV⟩ := mem_iUnion.1 hx
      obtain ⟨ho, hc, -, -⟩ := (M1 V).1 (ε n) (hε n)
      exact ⟨_, ho, hxV, (hc.of_le two_le_top).mono inter_subset_right⟩
    refine (isPsh_iff_isLeviPsh_thm D _ _ (hopen n) hcd).2 ⟨hcd, fun z hz w => ?_⟩
    obtain ⟨V, hzV⟩ := mem_iUnion.1 hz
    obtain ⟨ho, hc, hp, -⟩ := (M1 V).1 (ε n) (hε n)
    have hc2 : ContDiffOn ℝ 2 (ψ n) (shrink V.1 (ε n)) := hc.of_le two_le_top
    exact ((isPsh_iff_isLeviPsh_thm D _ _ ho hc2).1 hp).2 z hzV w
  have huscAt : ∀ z ∈ U, UpperSemicontinuousAt φ z :=
    usc_of_local U φ fun z hz => by
      obtain ⟨V, a, b, c⟩ := hloc z hz
      exact ⟨V, a, b, c.1⟩
  have husc : UpperSemicontinuousOn φ U := fun z hz =>
    (huscAt z hz).upperSemicontinuousWithinAt U
  refine GlobalTheory.T.psh_limit_is_psh D U φ ψ Vn hU husc hpsh ?_ ?_
  · intro K hK hKU
    have hcov : K ⊆ ⋃ V : 𝒱, V.1 := fun z hz => by
      obtain ⟨V, a, b, c⟩ := hloc z (hKU hz)
      exact mem_iUnion.2 ⟨⟨V, a, c⟩, b⟩
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK (fun V : 𝒱 => V.2.1) hcov
    have hδ2 : 0 ≤ δ / 2 := by positivity
    have hK'c : IsCompact (cthickening (δ / 2) K) := hK.cthickening
    have huscK' : UpperSemicontinuousOn φ (cthickening (δ / 2) K) := by
      intro x hx
      rw [hK.cthickening_eq_biUnion_closedBall hδ2] at hx
      obtain ⟨y, hyK, hxy⟩ := mem_iUnion₂.1 hx
      obtain ⟨V, hV⟩ := hball y hyK
      have hxV : x ∈ V.1 := hV (closedBall_subset_ball (by linarith) hxy)
      have : UpperSemicontinuousAt φ x := by
        intro t ht
        have := V.2.2.1 x hxV t ht
        rwa [nhdsWithin_eq_nhds.2 (V.2.1.mem_nhds hxV)] at this
      exact this.upperSemicontinuousWithinAt _
    obtain ⟨M, hM⟩ := huscK'.bddAbove_of_isCompact hK'c
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < δ / 2)
    refine ⟨N, M, fun n hn => ?_⟩
    have hεn : ε n ≤ δ / 2 := by
      have : ε n ≤ ε N := Nat.one_div_le_one_div hn
      exact this.trans hN.le
    have key : ∀ z ∈ K, ∃ V : 𝒱, z ∈ shrink V.1 (ε n) := fun z hz => by
      obtain ⟨V, hV⟩ := hball z hz
      exact ⟨V, (closedBall_subset_ball (by linarith)).trans hV⟩
    refine ⟨fun z hz => mem_iUnion.2 (key z hz), fun z hz => ?_⟩
    obtain ⟨V, hzV⟩ := key z hz
    have h1 : ψ n z ≤ polyMax φ z (ε n) := (((M1 V).1 (ε n) (hε n)).2.2.2 z hzV).2
    refine h1.trans (csSup_le ⟨φ z, mem_image_of_mem _ (mem_closedBall_self (hε n).le)⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hM (mem_image_of_mem _
      (closedBall_subset_cthickening hz (δ / 2) (closedBall_subset_closedBall hεn hx)))
  · intro z hz
    obtain ⟨V, a, b, c⟩ := hloc z hz
    refine ((M1 ⟨V, a, c⟩).2 z b).comp ?_
    exact tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => hε n⟩
end GlobalTheory.PshLocal
