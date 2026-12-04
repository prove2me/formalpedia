-- Prove2me | Definitions.hex_54.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicLiftTypePrimeReductions
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicLiftTypePrimeReductions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:39.742077+00:00
-- url     : https://prove2.me/theorems/5465bc32-1346-5c74-96d9-da23f47d7d6b
-- title:
--   Exists Unitary Adelic Lift Type Prime Reductions
-- statement:
--   Definitions and structural lemmas for Exists Unitary Adelic Lift Type Prime Reductions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryAdelicLiftTypePrimeReductions.lean

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.UnitaryLift
open GlobalTheory.Mem.Col2.PtExist
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
def matE {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E)) : Matrix (Fin n) (Fin n) E := M.map (algebraMap (𝓞 E) E)
open Classical in

def frOf {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E)) : Sp E n ≃ₗ[E] Sp E n :=
  if h : IsUnit (matE M).det then (matE M).toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ h) else LinearEquiv.refl E _
end General
end GlobalTheory.Mem.Col2.TC.ChTw.Match.UnitaryLift
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.UnitaryLift
end GlobalTheory.Mem.Col2.TC.ChTw.Match.UnitaryLift
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
open UnitaryLift
end GlobalTheory.Mem.Col2.TC.ChTw.Match


