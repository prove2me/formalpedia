-- Prove2me | solution 1 for GlobalTheory.StripGrowth.strip_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:38:19.623971+00:00
-- url     : https://prove2.me/submissions/60da898e-b201-4bfe-b864-e17ba1409bd3

import Mathlib
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependentStatement
import Definitions.hex_fb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromyStatement
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialGrowthOfPeriodicIntegralSpans
import Theorems.hex_85.hex_ec.Thm_GlobalTheory_StripGrowth_int_coord_const
import Theorems.hex_0a.hex_cd.Thm_GlobalTheory_T_polyGrowth_strip_of_integral_monodromy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.StripGrowth
namespace GlobalTheory.StripGrowth
theorem _root_.solution : ∀ (g m : ℕ) (lam : ℂ → Fin m → Fin g → ℂ) (C : ℝ) (k : ℕ), ContinuousOn lam {s : ℂ | s.re < 0} → (∀ s : ℂ, s.re < 0 → LinearIndependent ℝ (lam s)) → (∀ s : ℂ, s.re < 0 → ∀ z : Fin g → ℂ, (∃ n : Fin m → ℤ, z = ∑ j, n j • lam (s + 2 * Real.pi * Complex.I) j) ↔ ∃ n : Fin m → ℤ, z = ∑ j, n j • lam s j) → (∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ Real.pi → ‖lam s‖ ≤ C * (1 + ‖s‖) ^ k) → ∀ R : ℝ, ∃ C' : ℝ, ∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ R → ‖lam s‖ ≤ C' * (1 + ‖s‖) ^ k := by
  intro g m lam C k hcont hli hspan hB
  have hU : IsPreconnected {s : ℂ | s.re < 0} := (convex_halfSpace_re_lt 0).isPreconnected
  have hre : ∀ s : ℂ, (s + 2 * Real.pi * Complex.I).re = s.re := by intro s; simp
  have hshift : ContinuousOn (fun s => lam (s + 2 * Real.pi * Complex.I)) {s : ℂ | s.re < 0} :=
    hcont.comp (continuousOn_id.add continuousOn_const) (fun s hs => by
      simpa [Set.mem_setOf_eq, hre] using hs)
  have hli' : ∀ s ∈ {s : ℂ | s.re < 0}, LinearIndependent ℝ (lam (s + 2 * Real.pi * Complex.I)) :=
    fun s hs => hli _ (by simpa [hre] using hs)
  have hsingle : ∀ (v : Fin m → Fin g → ℂ) (j : Fin m), v j = ∑ i, (Pi.single j 1 : Fin m → ℤ) i • v i := by
    intro v j
    classical
    simp [Pi.single_apply]
  obtain ⟨P, hP⟩ := int_coord_const g m _ hU lam (fun s => lam (s + 2 * Real.pi * Complex.I)) hcont hshift
    (fun s hs => hli s hs) (fun s hs j => (hspan s hs _).1 ⟨Pi.single j 1, hsingle _ j⟩)
  obtain ⟨Q, hQ⟩ := int_coord_const g m _ hU (fun s => lam (s + 2 * Real.pi * Complex.I)) lam hshift hcont
    hli' (fun s hs j => (hspan s hs _).2 ⟨Pi.single j 1, hsingle _ j⟩)
  exact GlobalTheory.T.polyGrowth_strip_of_integral_monodromy g m lam C k P Q (fun s hs j => hP s hs j) (fun s hs j => hQ s hs j) hB
end GlobalTheory.StripGrowth
