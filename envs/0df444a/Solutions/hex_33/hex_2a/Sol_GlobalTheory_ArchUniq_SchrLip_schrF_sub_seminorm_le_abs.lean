-- Prove2me | solution 1 for GlobalTheory.ArchUniq.SchrLip.schrF_sub_seminorm_le_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:34.697051+00:00
-- url     : https://prove2.me/submissions/b83a7e48-2a7d-48b5-8d70-1af80eaf0644

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_5f.hex_03.Thm_GlobalTheory_ArchUniq_SchrLip_seminorm_schrF_sub_le
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
namespace GlobalTheory.ArchUniq.SchrLip
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (u : V × V) (s₀ : Finset (ℕ × ℕ)),
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (t : ℝ), |t| ≤ 1 → ∀ (h g : 𝓢(V, ℂ)),
      ⇑g = GlobalTheory.ArchUniq.schrF P (t • u) ⇑h →
        (s₀.sup (schwartzSeminormFamily ℂ V ℂ)) (g - h) ≤ C * |t| * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by
  intro V _ _ _ P hP u s₀
  choose C hC0 hC using fun p : ℕ × ℕ => seminorm_schrF_sub_le hP u p.1 p.2
  refine ⟨Finset.Iic (s₀.sup Prod.fst + 1, s₀.sup Prod.snd + 1), ∑ p ∈ s₀, C p,
    Finset.sum_nonneg fun p _ => hC0 p, fun t ht h g hg => ?_⟩
  have hsum0 : 0 ≤ ∑ p ∈ s₀, C p := Finset.sum_nonneg fun p _ => hC0 p
  refine Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hsum0 (abs_nonneg t)) (apply_nonneg _ _))
    fun p hp => ?_
  have hsub : Finset.Iic (p.1 + 1, p.2 + 1) ⊆ Finset.Iic (s₀.sup Prod.fst + 1, s₀.sup Prod.snd + 1) :=
    Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr
      ⟨Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hp) 1,
       Nat.add_le_add_right (Finset.le_sup (f := Prod.snd) hp) 1⟩)
  have hmono : (Finset.Iic (p.1 + 1, p.2 + 1)).sup (schwartzSeminormFamily ℂ V ℂ) h ≤
      (Finset.Iic (s₀.sup Prod.fst + 1, s₀.sup Prod.snd + 1)).sup (schwartzSeminormFamily ℂ V ℂ) h :=
    Seminorm.le_def.mp (Finset.sup_mono hsub) h
  have hCp : C p ≤ ∑ q ∈ s₀, C q := Finset.single_le_sum (fun q _ => hC0 q) hp
  calc schwartzSeminormFamily ℂ V ℂ p (g - h) = SchwartzMap.seminorm ℂ p.1 p.2 (g - h) := rfl
    _ ≤ C p * |t| * (Finset.Iic (p.1 + 1, p.2 + 1)).sup (schwartzSeminormFamily ℂ V ℂ) h := hC p t ht h g hg
    _ ≤ (∑ q ∈ s₀, C q) * |t| *
        (Finset.Iic (s₀.sup Prod.fst + 1, s₀.sup Prod.snd + 1)).sup (schwartzSeminormFamily ℂ V ℂ) h := by
      gcongr
end GlobalTheory.ArchUniq.SchrLip
