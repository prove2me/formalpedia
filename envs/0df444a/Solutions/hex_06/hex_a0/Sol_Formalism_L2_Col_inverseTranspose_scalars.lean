-- Prove2me | solution 1 for Formalism.L2.Col.inverseTranspose_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:19.854707+00:00
-- url     : https://prove2.me/submissions/ff82c209-68f9-4fe9-9470-040f5aaf2341

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_e7.hex_24.Thm_Formalism_L2_Col_brpSc_coe
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E] {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
omit [NeZero n]
namespace Formalism.L2.Col
theorem _root_.solution (t : ι → Kˣ) :
    invTrK (fun τ => (brpSc K (t τ) : GL (Fin n) K)) = fun τ => (brpSc K (t τ)⁻¹ : GL (Fin n) K) := by
  funext τ
  apply Units.ext
  show ((((brpSc K (t τ))⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).transpose = _
  have e : (brpSc K (t τ))⁻¹ = (brpSc K (t τ)⁻¹ : GL (Fin n) K) := by
    unfold brpSc
    rw [map_inv]
  rw [e, brpSc_coe, Matrix.transpose_smul, Matrix.transpose_one]
end Formalism.L2.Col
