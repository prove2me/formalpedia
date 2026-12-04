-- Prove2me | Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T07:56:52.480482+00:00
-- url     : https://prove2.me/theorems/9032832d-3897-5b4c-ab18-e06713e9dbef
-- title:
--   Exists Is Weil On Of Coord
-- statement:
--   Definitions and structural lemmas for Exists Is Weil On Of Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsWeilOnOfCoord.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_d8.hex_f8.Thm_GlobalTheory_OrientedSmall_gramInv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
namespace GlobalTheory.Mem.WeilTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
structure IsCoord (S T V W : HSp D) (E : WO S T ≃+ WA V W) : Prop where
  cont : Continuous E
  cont' : Continuous E.symm
  sympl : ∀ x y, symplOH S T x y = symplH V W (E x) (E y)
  rat : ∀ x, x ∈ ratL T S ↔ E x ∈ ratL V W
  inf : ∀ x : WO S T, x.map (infPart D) = 0 ↔ (E x).map (infPart D) = 0
  fin : ∀ x : WO S T, x.map (finPart D) = 0 ↔ (E x).map (finPart D) = 0
  part : ∀ (a : AE D) (x : WO S T), (∀ i j, a * x i j = x i j) → ∀ i j, a * E x i j = E x i j
namespace IsCoord
variable {S T V W : HSp D} {E : WO S T ≃+ WA V W} (hE : IsCoord S T V W E) (ψ : AddChar (AF D.host.F) ℂ)
include hE
end IsCoord
theorem gram_mul_gramInv (V : HSp D) : V.gram.map (incA D) * (V.gram⁻¹).map (incA D) = 1 :=
  mul_eq_one_comm.1 (GlobalTheory.OrientedSmall.gramInv_mul V)
def mulGramInv (S T : HSp D) : WO S T ≃+ WA T S where
  toFun x := HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) ((S.gram⁻¹).map (incA D))
  invFun x := HMul.hMul (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)) (S.gram.map (incA D))
  left_inv x := by
    show x * _ * _ = x
    rw [Matrix.mul_assoc, GlobalTheory.OrientedSmall.gramInv_mul, Matrix.mul_one]
  right_inv x := by
    show x * _ * _ = x
    rw [Matrix.mul_assoc, gram_mul_gramInv, Matrix.mul_one]
  map_add' x y := Matrix.add_mul _ _ _
end GlobalTheory.Mem.WeilTransport
end


