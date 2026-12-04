-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.rat_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:38:44.760499+00:00
-- url     : https://prove2.me/submissions/487d1c51-ad33-4452-8b1f-ca8a6e3317d8

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_3c.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_QR_map
import Theorems.hex_06.hex_8b.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_inU_iff
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →+* ℂ) (ε : ℤˣ) (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E)
    (hX : InU (Qc n ε)ᵀ (X.map τ)) : Xᵀ * QR E n ε * X.map σ = QR E n ε := by
  rw [inU_iff] at hX
  have e : (X.map σ).map τ = (X.map τ).map star := by ext i j; exact h.2.2.2 τ (X i j)
  apply Matrix.map_injective τ.injective
  show (Xᵀ * QR E n ε * X.map σ).map τ = (QR E n ε).map τ
  rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.transpose_map, QR_map]
  exact hX
end PositivityTheory.SiegelWeilFormula.Krd.DM
