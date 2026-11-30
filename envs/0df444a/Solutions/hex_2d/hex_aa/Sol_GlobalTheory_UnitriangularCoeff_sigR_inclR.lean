-- Prove2me | solution 1 for GlobalTheory.UnitriangularCoeff.sigR_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:30.110874+00:00
-- url     : https://prove2.me/submissions/8c5bb66c-c14e-447c-984f-6b0eba6cd5ea

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriangularCoeff
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.UnitriangularCoeff
theorem _root_.solution (e : E) : sigR R σ (inclR R e) = inclR R (σ e) := by
  simp [sigR, inclR]
end GlobalTheory.UnitriangularCoeff
