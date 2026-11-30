-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.modPow_strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:42:29.721821+00:00
-- url     : https://prove2.me/submissions/03def01a-73d6-4c14-89f6-e2522ee73ae3

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution (x : IdeleGroup k) (b c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, b ≤ z.re → z.re ≤ c → ‖modPow x z‖ ≤ M := by
  have hr : (0 : ℝ) < (IdeleGroup.ideleModule k x : ℝ) := (IdeleGroup.ideleModule k x).2
  set r : ℝ := (IdeleGroup.ideleModule k x : ℝ) with hrdef
  refine ⟨r ^ b + r ^ c, by positivity, fun z hb hc => ?_⟩
  have e : ‖modPow x z‖ = r ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hr z
  rw [e]
  have h1 : 0 ≤ r ^ b := by positivity
  have h2 : 0 ≤ r ^ c := by positivity
  rcases le_total 1 r with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hc
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hr h hb
    linarith
end GlobalTheory.CompanionTheory.EisCore
