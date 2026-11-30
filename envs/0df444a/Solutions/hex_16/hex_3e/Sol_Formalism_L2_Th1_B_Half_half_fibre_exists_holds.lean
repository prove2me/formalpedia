-- Prove2me | solution 1 for Formalism.L2.Th1.B.Half.half_fibre_exists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:28:23.086108+00:00
-- url     : https://prove2.me/submissions/e7d29394-d098-411e-aabb-5a107ede4f4f

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Theorems.hex_d3.hex_25.Thm_Formalism_L2_Th1_B_Half_exists_transversal
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)
namespace Formalism.L2.Th1.B.Half
theorem _root_.solution : HalfFibreExists := by
  classical
  intro L α ω₀ hα hst _ hno
  obtain ⟨S, hS1, _, hS3⟩ := Formalism.L2.Th1.F.kerRepsExist L α hα hst
  set Q0 : ℂ := (ω₀ / 2) / α with hQ0
  have hαQ0 : α * Q0 = ω₀ / 2 := by rw [hQ0]; field_simp
  obtain ⟨Sq, h0, h1, h2⟩ :=
    exists_transversal L.lattice (insert Q0 (S.image (fun P => Q0 + P)))
  have hfib : ∀ c ∈ insert Q0 (S.image (fun P => Q0 + P)), α * c - ω₀ / 2 ∈ L.lattice := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [hαQ0, sub_self]; exact L.lattice.zero_mem
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hc
      have : α * (Q0 + P) - ω₀ / 2 = α * P := by rw [mul_add, hαQ0]; ring
      rw [this]; exact (hS1 P hP).1
  refine ⟨Sq, ?_, h1, ?_⟩
  · intro Q hQ
    exact ⟨hfib Q (h0 hQ), hno Q (hfib Q (h0 hQ))⟩
  · intro z hz
    have hker : α * (z - Q0) ∈ L.lattice := by
      have : α * (z - Q0) = α * z - ω₀ / 2 := by rw [mul_sub, hαQ0]
      rw [this]; exact hz
    obtain ⟨c, hc, hzc⟩ : ∃ c ∈ insert Q0 (S.image (fun P => Q0 + P)), z - c ∈ L.lattice := by
      by_cases hz0 : z - Q0 ∈ L.lattice
      · exact ⟨Q0, Finset.mem_insert_self _ _, hz0⟩
      · obtain ⟨P, hP, h⟩ := hS3 (z - Q0) hker hz0
        refine ⟨Q0 + P, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨P, hP, rfl⟩), ?_⟩
        have : z - (Q0 + P) = z - Q0 - P := by ring
        rw [this]; exact h
    obtain ⟨Q, hQ, h⟩ := h2 c hc
    refine ⟨Q, hQ, ?_⟩
    rcases h with h | h
    · left
      have : z - Q = (z - c) + (c - Q) := by ring
      rw [this]; exact L.lattice.add_mem hzc h
    · right
      have : z + Q = (z - c) + (c + Q) := by ring
      rw [this]; exact L.lattice.add_mem hzc h
end Formalism.L2.Th1.B.Half
