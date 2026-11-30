-- Prove2me | solution 1 for GlobalTheory.KumDlog.AlmostGal.rep_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:28:01.768954+00:00
-- url     : https://prove2.me/submissions/e79bc138-3f8b-4b17-b2b3-a28989adff64

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_61.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferencesStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_f8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinates
import Theorems.hex_69.hex_04.Thm_GlobalTheory_KumDlog_AlmostGal_rep_const
import Theorems.hex_98.hex_3d.Thm_GlobalTheory_KumDlog_AlmostGal_rep_eval
import Theorems.hex_d4.hex_4b.Thm_GlobalTheory_KumDlog_AlmostGal_rep_add
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_KumDlog_AlmostGal_rep_mul
import Theorems.hex_c8.hex_d5.Thm_GlobalTheory_KumDlog_AlmostGal_gal_mem_C
import Theorems.hex_d2.hex_2e.Thm_GlobalTheory_KumDlog_AlmostGal_eq_on_C
import Theorems.hex_e9.hex_49.Thm_GlobalTheory_KumDlog_IsDer_smul
import Theorems.hex_9a.hex_3c.Thm_GlobalTheory_KumDlog_IsDer_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.KumDlog GlobalTheory.KumDlog.AlmostGal
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {C : Subalgebra (O0 p) Ω} {H : Subgroup (Gal p Ω)}
namespace GlobalTheory.KumDlog.AlmostGal
theorem _root_.solution {T : Tower p Ω} {n : ℕ} {r : Ω}
    (hH : ∀ h ∈ Hinf T, ∃ i : ℕ, h r = T.ζ n ^ i * r) {g : Gal p Ω} (hg : g ∈ Hinf T) {y : Ω}
    (hy : y ∈ Submodule.span (FixI (Hfix T r)) {y : Ω | ∃ x ∈ FixI (Hfix T r), y = g x - x}) :
    ∃ F : Gal p Ω → Ω, Rep (FixI (Hfix T r)) (Hinf T) F ∧ F 1 = y ∧
      ∀ h ∈ Hinf T, h r = g r → F h = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨fun h => g x + (-1) * h x, rep_add (rep_const (gal_mem_C hH hg hx))
      (rep_mul (rep_const (neg_mem (Subalgebra.one_mem _))) (rep_eval hx)), ?_, ?_⟩
    · simp only [AlgEquiv.one_apply]; ring
    · intro h hh hr
      simp only [eq_on_C hg hh hr hx]; ring
  | zero => exact ⟨fun _ => 0, rep_const (Subalgebra.zero_mem _), rfl, fun _ _ _ => rfl⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨F, hF, hF1, hF0⟩ := ihy
    obtain ⟨G, hG, hG1, hG0⟩ := ihz
    exact ⟨fun h => F h + G h, rep_add hF hG, by simp [hF1, hG1],
      fun h hh hr => by simp [hF0 h hh hr, hG0 h hh hr]⟩
  | smul a y _ ih =>
    obtain ⟨F, hF, hF1, hF0⟩ := ih
    exact ⟨fun h => (a : Ω) * F h, rep_mul (rep_const a.2) hF,
      by simp [hF1, Subalgebra.smul_def], fun h hh hr => by simp [hF0 h hh hr]⟩
end GlobalTheory.KumDlog.AlmostGal
