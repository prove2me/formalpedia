-- Prove2me | solution 1 for exists_phaseLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:44.315368+00:00
-- url     : https://prove2.me/submissions/d3587611-5cdc-4fca-8a15-440894959a84

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f6.hex_06.Thm_phase_window
public import Theorems.hex_e1.hex_41.Thm_exists_level_unit
public import Theorems.hex_e7.hex_c8.Thm_IsPhaseLift_extend

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
theorem _root_.solution (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) :
    ∃ lam : Fin n → ℝ → ℝ, IsPhaseLift V A b lam := by
  classical
  set p : ℝ → ℝ := fun t => projIcc 0 b hb t with hpdef
  have hp : ∀ t, p t ∈ Icc 0 b := fun t => Subtype.mem _
  have hpeq : ∀ t ∈ Icc 0 b, p t = t := fun t ht => by simp [p, projIcc_of_mem hb ht]
  have hVpc : Continuous fun t => V (p t) :=
    hVc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hp
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := b))
    (c := fun β : ℝ => {t : ℝ | IsUnit (1 - exp (-(β * I)) • V (p t))})
     (fun β => Units.isOpen.preimage
       ((continuous_const : Continuous (fun _ : ℝ => (1 : F →L[ℂ] F))).sub
         (hVpc.const_smul (exp (-(β * I)) : ℂ))))
    (fun t ht => by
      obtain ⟨β, hβ⟩ := exists_level_unit (V t)
      exact mem_iUnion.2 ⟨β, by simp only [mem_setOf_eq, hpeq t ht]; exact hβ⟩)
  have key : ∀ N : ℕ, ∃ lam : Fin n → ℝ → ℝ, IsPhaseLift V A (min b (N * (δ / 2))) lam := by
    intro N
    induction N with
    | zero =>
      have h0 : min b ((0 : ℕ) * (δ / 2)) = 0 := by simp [hb]
      rw [h0]
      refine ⟨fun _ _ => 0, fun k => rfl, fun k => continuousOn_const, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        refine ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn), fun k => ?_⟩
        simp [ht0, hV0]
      · intro t ht
        exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
    | succ N ih =>
      obtain ⟨lam, hl⟩ := ih
      set s := min b (N * (δ / 2)) with hsdef
      set s₂ := min b ((N + 1 : ℕ) * (δ / 2)) with hs₂def
      have hs0 : 0 ≤ s := le_min hb (by positivity)
      have hss : s ≤ s₂ := min_le_min le_rfl (by gcongr; linarith)
      have hsb : s₂ ≤ b := min_le_left _ _
      have hgap : s₂ ≤ s + δ / 2 := by
        calc s₂ ≤ min (b + δ / 2) (N * (δ / 2) + δ / 2) :=
              min_le_min (by linarith) (by push_cast; linarith)
          _ = s + δ / 2 := min_add_add_right _ _ _
      obtain ⟨β, hβ⟩ := hcov s ⟨hs0, hss.trans hsb⟩
      have hunit : ∀ t ∈ Icc s s₂, IsUnit (1 - exp (-(β * I)) • V t) := by
        intro t ht
        have htb : t ∈ Icc 0 b := ⟨hs0.trans ht.1, ht.2.trans hsb⟩
        have hball : t ∈ Metric.ball s δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have := hβ hball
        simpa [hpeq t htb] using this
      have hsub : Icc s s₂ ⊆ Icc 0 b := Icc_subset_Icc hs0 hsb
      have hsub' : Ico s s₂ ⊆ Ico 0 b := Ico_subset_Ico hs0 hsb
      obtain ⟨φ, hφc, hφe, hφd, -⟩ := phase_window hn hss (fun t ht => hVu t (hsub ht))
        (hVc.mono hsub) (fun t ht => hVd t (hsub' ht)) (fun t ht => hAs t (hsub' ht)) hunit
      exact hl.extend hs0 hss hφc hφe hφd
  obtain ⟨N, hN⟩ := exists_nat_ge (b / (δ / 2))
  obtain ⟨lam, hl⟩ := key N
  have : min b (N * (δ / 2)) = b :=
    min_eq_left (by rwa [div_le_iff₀ (by positivity)] at hN)
  rw [this] at hl
  exact ⟨lam, hl⟩
