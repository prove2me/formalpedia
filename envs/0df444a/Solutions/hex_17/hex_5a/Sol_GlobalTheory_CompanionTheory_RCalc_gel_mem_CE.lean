-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.gel_mem_CE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:20:38.158916+00:00
-- url     : https://prove2.me/submissions/941cade8-dffa-4b10-a340-066768b74789

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_91.hex_cc.Thm_GlobalTheory_CompanionTheory_RCalc_gel_eq
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_CompanionTheory_RCalc_gel_contDiffOn
import Theorems.hex_76.hex_af.Thm_GlobalTheory_CompanionTheory_RCalc_gel_post
import Theorems.hex_8b.hex_a1.Thm_GlobalTheory_CompanionTheory_RCalc_mapsTo_mulR
import Theorems.hex_99.hex_64.Thm_GlobalTheory_CompanionTheory_RCalc_gel_right
import Theorems.hex_fe.hex_ea.Thm_GlobalTheory_CompanionTheory_RCalc_unitary_mem_GLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (E : KMod n) {f : Mat n → E.V} (hf : f ∈ CE E) (s : Bool) (m : ℕ) : gel s m f ∈ CE E := by
  refine ⟨gel_contDiffOn s m hf.1, fun g hg k => ?_⟩
  have hk := unitary_mem_GLs k
  rw [← gel_right s m hk hf.1 hg, ← gel_post (E.ρ k⁻¹) s m hf.1 hg]
  have h1 : ContDiffOn ℝ ∞ (fun y => f (y * k.1)) (GLs n) := hf.1.comp (mulR k.1).contDiff.contDiffOn (mapsTo_mulR hk)
  have h2 : ContDiffOn ℝ ∞ (fun y => E.ρ k⁻¹ (f y)) (GLs n) := ((E.ρ k⁻¹).restrictScalars ℝ).contDiff.comp_contDiffOn hf.1
  have e : res h1 = res h2 := Sm_ext fun y hy => by
    rw [res_apply _ hy, res_apply _ hy]
    exact hf.2 y hy k
  rw [gel_eq s m h1 hg, gel_eq s m h2 hg, e]
end GlobalTheory.CompanionTheory.RCalc
