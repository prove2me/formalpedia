-- Prove2me | Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
-- name    : Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:57:53.773553+00:00
-- url     : https://prove2.me/theorems/35af39d3-127e-50e9-ba8b-45e6e621a529
-- title:
--   PCDense
-- statement:
--   Definitions and structural lemmas for PCDense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/PCDense.lean

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped ComplexOrder
noncomputable section
namespace CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section UJ
variable {n : ℕ} (ε : Fin n → Bool)
def thetaC : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Formalism.REAL.Jm ε * xᴴ * Formalism.REAL.Jm ε
      map_add' := fun a b => by rw [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul]; rfl }
variable {ε} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end UJ
end CompanionTheory.D.gk.HC


