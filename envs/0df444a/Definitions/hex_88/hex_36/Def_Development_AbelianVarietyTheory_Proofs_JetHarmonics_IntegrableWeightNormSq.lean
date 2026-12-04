-- Prove2me | Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:18:39.094327+00:00
-- url     : https://prove2.me/theorems/88368c64-e450-5b7d-a37c-e8cf7428bafb
-- title:
--   Integrable Weight Norm Sq
-- statement:
--   Definitions and structural lemmas for Integrable Weight Norm Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegrableWeightNormSq.lean

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormsFromXi
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
variable (hXi : B.XiExists)
include hXi
section beta
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.JCx4
open scoped ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end
end beta
section one
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.PBF
open scoped ENNReal NNReal Matrix
end one
section wave
open Matrix Finset Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBG
open scoped ComplexConjugate
section pairing
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter)
end pairing
section deg
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
  (w : List C.Letter) (h h' : C.LPt) (hh : D.ptSize h = j) (hh' : D.ptSize h' = j) (s : ℂ)
  (Mo : (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) →ₗ[ℂ]
      (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)))
end deg
end wave
end GlobalTheory.FormsFromXi
end


