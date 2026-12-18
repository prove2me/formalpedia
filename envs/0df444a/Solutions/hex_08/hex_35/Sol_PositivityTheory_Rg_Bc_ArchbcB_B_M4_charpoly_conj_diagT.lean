-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.charpoly_conj_diagT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:47:50.610469+00:00
-- url     : https://prove2.me/submissions/e746f80a-6355-48c7-a9ee-0f0884559370

import Definitions.hex_d1.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_ContrId
import Definitions.hex_cc.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacyStatement
import Definitions.hex_5c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_CharpolyConjDiagT
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_54.hex_45.Thm_GlobalTheory_UnitLemma_ProdId_val_mul
import Theorems.hex_52.hex_46.Thm_GlobalTheory_UnitLemma_SgnProd_val_mul
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_UnitLemma_Swap_val_mul
import Theorems.hex_e8.hex_05.Thm_GlobalTheory_UnitLemma_Unr_Dual_val_mul
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution {L : Type} [Field L] {n : ℕ} (g p : GL (Fin n) L) (u : Fin n → Lˣ)
    (h : g = p * GlobalTheory.SmGL.diagT L (Fin n) u * p⁻¹) : g.val.charpoly = ∏ i, (X - C (u i : L)) := by
  rw [h, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj, GlobalTheory.SmGL.val_diagT, Matrix.charpoly_diagonal]
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
