-- Prove2me | Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:00.498039+00:00
-- url     : https://prove2.me/theorems/0b9c0e20-1c31-52f2-88e6-30afd732c7fc
-- title:
--   Frame Block Pairing Sign
-- statement:
--   Definitions and structural lemmas for Frame Block Pairing Sign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean

import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix
section Place
variable {m n : ℕ}
def T1 (A : Matrix (Fin m) (Fin m) ℂ) (C bw : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (x : Matrix (Fin m) (Fin n) ℂ)
    (V : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  trace ((x * (bw.toCols₂)ᵀ)ᵀ * A * (V * (bw.toCols₁)ᵀ).map star * Cᵀ)
def T2 (fi : Matrix (Fin m) (Fin m) ℂ) (x V : Matrix (Fin m) (Fin n) ℂ) : ℂ := trace ((fi * x)ᴴ * (fi * V))
def Sw (A fi : Matrix (Fin m) (Fin m) ℂ) (C bw biw : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (x : Matrix (Fin m) (Fin n) ℂ)
    (U : Matrix (Fin m) (Fin n ⊕ Fin n) ℂ) : ℂ :=
  (4 * Real.pi * Complex.I) * ((T1 A C bw x (U * biwᵀ).toCols₁).re : ℂ) -
    (4 * Real.pi) * ((T2 fi x (U * biwᵀ).toCols₂).re : ℂ)
end Place
end PositivityTheory.SiegelWeilFormula.KK
end


