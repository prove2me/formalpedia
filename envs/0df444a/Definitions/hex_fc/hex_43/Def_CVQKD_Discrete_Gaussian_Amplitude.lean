-- Prove2me | Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
-- name    : CVQKD_Discrete_Gaussian_Amplitude
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:46.852018+00:00
-- url     : https://prove2.me/theorems/fc439de7-41ac-524e-8a1a-c12c48581145
-- title:
--   CVQKD definitions for Discrete / Gaussian / Amplitude
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Gaussian.Amplitude` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `amplitude`, `amplitude_adjoint`, `columnAdjoint`, `columns`, `columns_bound` (5 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian-reference amplitude, disturbance, frame, and recovered-state constructions for discrete modulation layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Gaussian.Amplitude` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Amplitude.lean#L15-L62

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Linear map from Eve to the conjugate occupation coordinates of Alice.
The order of the inner product matters for complex columns. -/
def columns (ψ : EveSpace (Occupation M) E) (u : E) : Space M := by
  refine ⟨fun d => inner ℂ (ψ d) u, memℓp_gen ?_⟩
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  have hd (d : Occupation M) : ‖inner ℂ (ψ d) u‖ ^ 2 ≤ ‖ψ d‖ ^ 2 * ‖u‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (ψ d) u) 2
  simpa using (hs.mul_right (‖u‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hd

omit [CompleteSpace E] in
theorem columns_bound (ψ : EveSpace (Occupation M) E) (u : E) :
    ‖columns ψ u‖ ≤ ‖ψ‖ * ‖u‖ := by
  have hs : Summable (fun d => ‖ψ d‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num)
  have hc : Summable (fun d => ‖columns ψ u d‖ ^ 2) := by
    simpa using (lp.memℓp (columns ψ u)).summable (by norm_num)
  have hn : ‖columns ψ u‖ ^ 2 = ∑' d, ‖columns ψ u d‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (columns ψ u)
  have hp : ‖ψ‖ ^ 2 = ∑' d, ‖ψ d‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  apply le_of_sq_le_sq _ (by positivity)
  rw [hn,mul_pow,hp,← tsum_mul_right]
  apply hc.tsum_le_tsum _ (hs.mul_right _)
  intro d
  change ‖inner ℂ (ψ d) u‖ ^ 2 ≤ _
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (ψ d) u) 2

def columnAdjoint (ψ : EveSpace (Occupation M) E) : E →L[ℂ] Space M :=
  LinearMap.mkContinuous
    { toFun := columns ψ
      map_add' := by
        intro u v
        ext d
        exact inner_add_right _ _ _
      map_smul' := by
        intro c u
        ext d
        exact inner_smul_right _ _ _ }
    ‖ψ‖ (columns_bound ψ)

def amplitude (ψ : EveSpace (Occupation M) E) : Space M →L[ℂ] E :=
  adjoint (columnAdjoint ψ)

theorem amplitude_adjoint (ψ : EveSpace (Occupation M) E) (u : E) (d : Occupation M) :
    adjoint (amplitude ψ) u d = inner ℂ (ψ d) u := by
  rw [amplitude,adjoint_adjoint]
  rfl

end CVQKD.Discrete


