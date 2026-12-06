-- Prove2me | solution 1 for GlobalTheory.FinLatSplitF.off_smul_mtF_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:09.652823+00:00
-- url     : https://prove2.me/submissions/25ae8c47-53f3-4d54-85b6-9f37d1cdab9d

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormNormalizedHeisenbergIntertwinerEqStatement
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepSplitPlacePositiveScalar
import Theorems.hex_c4.hex_d6.Thm_GlobalTheory_FinLatSplitF_off_smul_mtF
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatSplitF
open GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
namespace GlobalTheory.FinLatSplitF
theorem _root_.solution {e : AEF F E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g : GAF σ J}
    (hg : SuppAtF σ e J g) :
    (1 - (e + cAF σ e)) • mtF σ J g⁻¹ = (1 - (e + cAF σ e)) • (1 : Matrix (Fin n) (Fin n) (AEF F E)) := by
  have h : mtF σ J g * mtF σ J g⁻¹ = 1 := by
    unfold mtF
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [← h, ← Matrix.smul_mul, off_smul_mtF hg, Matrix.smul_mul, Matrix.one_mul]
end GlobalTheory.FinLatSplitF
