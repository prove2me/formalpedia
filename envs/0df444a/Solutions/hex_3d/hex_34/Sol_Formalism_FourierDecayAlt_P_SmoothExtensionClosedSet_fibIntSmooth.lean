-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.fibIntSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:23:58.700386+00:00
-- url     : https://prove2.me/submissions/630aee39-f757-4fdd-a462-db27d84ff124

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_a1.hex_79.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_local_smooth
import Theorems.hex_ab.hex_34.Thm_Formalism_FourierDecayAlt_P_PBI_continuous_gPoly
import Theorems.hex_58.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBI_gf_eq_gPoly
import Theorems.hex_b1.hex_1c.Thm_Formalism_FourierDecayAlt_P_PBI_support_phi_zero_subset
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f2.hex_c0.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_exists_smoothExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution : PBI.FibIntSmooth := by
  intro k r Wp Wq _ _ _ _ _ _ Bs ν' m₀ μ0 μ0' sec F _ hμ0 hμ0' hsec hF
  obtain ⟨hFsm, ⟨R, hR⟩, ε, hε, hεG⟩ := hF
  obtain ⟨Ft, hFt, hFtF⟩ := exists_smoothExt F hFsm
  rw [contDiff_iff_contDiffAt]
  intro Z₀
  by_cases hZ₀ : 0 < PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z₀)
  · exact local_smooth Bs ν' m₀ μ0 μ0' hμ0 hμ0' sec hsec F R hR Ft hFt hFtF Z₀ hZ₀
  · have hopen : IsOpen {Z : G.Mat (r + 1) | PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z) < ε} :=
      isOpen_lt (PBI.continuous_gPoly r _) continuous_const
    have hmem : Z₀ ∈ {Z : G.Mat (r + 1) | PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z) < ε} := by
      show PBI.gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z₀) < ε
      linarith [not_lt.1 hZ₀]
    have hev : PBI.phi0 Bs μ0 μ0' sec F =ᶠ[𝓝 Z₀] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hmem] with Z hZ
      by_contra hne
      obtain ⟨g, hg, hFg, hZg⟩ := PBI.support_phi_zero_subset Bs ν' m₀ μ0 μ0' hμ0 hμ0' sec hsec F Z hne
      have h1 := hεG g hg hFg
      rw [PBI.gf_eq_gPoly, hZg] at h1
      exact absurd hZ (not_lt.2 h1)
    exact contDiffAt_const.congr_of_eventuallyEq hev
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
