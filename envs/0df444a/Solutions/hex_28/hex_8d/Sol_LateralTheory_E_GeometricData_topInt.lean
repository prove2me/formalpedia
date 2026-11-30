-- Prove2me | solution 1 for LateralTheory.E.GeometricData.topInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:48.230646+00:00
-- url     : https://prove2.me/submissions/1e57dd83-934f-48f0-a19e-7436bffcc893

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_0c.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_GeometricDataOfLines
import Theorems.hex_8b.hex_80.Thm_LateralTheory_E_GeometricData_rA_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.GeometricData
namespace LateralTheory.E.GeometricData
theorem _root_.solution : TopInt := by
  intro A _ _ Z p hIL
  obtain ⟨L, u, l, hu, hl, rfl⟩ := hIL
  have : UniversallyClosed u := (IsIntegralHom.iff_universallyClosed_and_isAffineHom.mp hu).1
  have : UniversallyClosed l := hl.1.toUniversallyClosed
  have h1 := isIntegral_appTop_of_universallyClosed (u ≫ l)
  rw [rA_top]
  refine RingHom.IsIntegral.trans _ _ ?_ h1
  exact RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.surjective
end LateralTheory.E.GeometricData
