-- Prove2me | solution 1 for GlobalTheory.ArchLineModulus.compArch_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:57:23.256335+00:00
-- url     : https://prove2.me/submissions/f10e2b39-4903-4943-95b0-59c75bcedd75

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerModulusHaar
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_55.hex_b2.Thm_GlobalTheory_ThK_ConeEuler_mat_compArch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
noncomputable section
open GlobalTheory GlobalTheory.ArchLineModulus
open GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.ArchLineModulus
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {x : Fin n → E} {q : UA σ J} {a : (AE F E)ˣ}
    (h : mat q *ᵥ incV F x = (a : AE F E) • incV F x) :
    mat (compArch σ J q) *ᵥ incV F x = (unitArch F E a : AE F E) • incV F x := by
  rw [mat_compArch, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h]
  show _ = (eInf F • (a : AE F E) + (1 - eInf F) • (1 : AE F E)) • incV F x
  rw [add_smul, smul_assoc, smul_assoc, one_smul]
end GlobalTheory.ArchLineModulus
