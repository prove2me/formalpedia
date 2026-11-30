-- Prove2me | Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:33:55.159274+00:00
-- url     : https://prove2.me/theorems/3ddb7c5a-1f6c-4589-ab35-7c3d027b40b1
-- title:
--   Automorphic In Spherical Level
-- statement:
--   Definitions and structural lemmas for Automorphic In Spherical Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
section alg
variable {k r : ℕ}
def mm (A B : Mt k r) : Mt k r := fun i j => ∑ l, A i l * B l j
def ct (A : Mt k r) : Mt k r := fun i j => Complex.conjCLE (A j i)
def hinvM (A : Mt k r) : Mt k r := mm (mm (Matrix.of.symm (Hpk k r)) (ct A)) (Matrix.of.symm (Hpk k r))
def sgsP (p : B.SS k r) (g : Mt k r) : Mt k r := mm (mm (mm (mm (hinvM p.1.1) (hinvM p.1.2)) g) p.2.2) p.2.1
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
end alg
section sand
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def sand (A : Wp →L[ℂ] Wp) (B' : Wq →L[ℂ] Wq) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  ContinuousLinearMap.compL ℂ (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp)
    (ContinuousLinearMap.compL ℂ Wq Wp Wp A) ((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip B')
end sand
section main
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def fR (Bs : B.RealPlaceData k r Wp Wq) (p : B.SS k r) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  sand (Bs.π (Matrix.of p.1.1)) (Bs.π' (Matrix.of (hinvM p.2.1)))
def automorphic_in_spherical_level (Bs : B.RealPlaceData k r Wp Wq) (p : B.SS k r) : Prop :=
  Matrix.of p.1.1 ∈ UWset k r Bs.z ∧ Matrix.of p.1.2 ∈ C2.N0set k r Bs.z ∧
    Matrix.of p.2.1 ∈ UWset k r Bs.z' ∧ Matrix.of p.2.2 ∈ C2.N0set k r Bs.z'
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end main
section final
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end final
end
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


