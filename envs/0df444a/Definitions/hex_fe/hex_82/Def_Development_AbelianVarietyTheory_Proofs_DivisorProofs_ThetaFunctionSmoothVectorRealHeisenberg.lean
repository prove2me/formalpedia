-- Prove2me | Definitions.hex_fe.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionSmoothVectorRealHeisenberg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionSmoothVectorRealHeisenberg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:14.484985+00:00
-- url     : https://prove2.me/theorems/fe829a44-acef-5be3-ab38-d73d8ba75d87
-- title:
--   Theta Function Smooth Vector Real Heisenberg
-- statement:
--   Definitions and structural lemmas for Theta Function Smooth Vector Real Heisenberg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionSmoothVectorRealHeisenberg.lean

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCMStatement
import Definitions.hex_f8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineThetaStatement
import Definitions.hex_97.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffDerivHeisenbergCMRealLineThetaStatement
import Definitions.hex_d0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefiniteStatement
import Definitions.hex_8b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivHeisenbergCMThetaQuasiInvariantRationalStatement
import Definitions.hex_e5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivHeisenbergCMRealLineFiniteInvariantStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharHalfSymplecticFormRealCoordinatesStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeisenbergOperatorBoundedThetaFunctionStatement
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedModelThetaFunctionBoundedStatement
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_RealWeilF_iotaVF_add
import Theorems.hex_5c.hex_5c.Thm_GlobalTheory_RealWeilF_iotaVF_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
namespace GlobalTheory.ThetaSmoothF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def iotaHom {nS nT : ℕ} (ι : (InfinitePlace F → ℂ) →+ AEF F E) : (IxF F nS nT → ℂ) →+ WOF F E nS nT where
  toFun := iotaVF ι
  map_zero' := iotaVF_zero ι
  map_add' := iotaVF_add ι
end GlobalTheory.ThetaSmoothF


