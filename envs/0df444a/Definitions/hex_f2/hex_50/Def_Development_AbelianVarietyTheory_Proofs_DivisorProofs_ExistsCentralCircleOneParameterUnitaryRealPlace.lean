-- Prove2me | Definitions.hex_f2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:46:17.997027+00:00
-- url     : https://prove2.me/theorems/f250d6c0-69a4-5930-ac93-e0ebbe59ce53
-- title:
--   Exists Central Circle One Parameter Unitary Real Place
-- statement:
--   Definitions and structural lemmas for Exists Central Circle One Parameter Unitary Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCentralCircleOneParameterUnitaryRealPlace.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
namespace GlobalTheory.CentralLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def mk (x : mixedEmbedding.mixedSpace F) (y : Af F) : AF F := ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, y)
variable (F) in

def aF (i₀ : {w : InfinitePlace F // w.IsReal}) (t : ℝ) : AF F := mk F (Function.update 1 i₀ (Real.cos t), 1) 1
variable (F) in

def bF (i₀ : {w : InfinitePlace F // w.IsReal}) (c t : ℝ) : AF F := mk F (Function.update 0 i₀ (Real.sin t / c), 0) 0
variable (E) in

def Z (i₀ : {w : InfinitePlace F // w.IsReal}) (c : ℝ) (θ : E) (t : ℝ) : AE F E :=
  aF F i₀ t ⊗ₜ[F] (1 : E) + bF F i₀ c t ⊗ₜ[F] θ
end GlobalTheory.CentralLine


