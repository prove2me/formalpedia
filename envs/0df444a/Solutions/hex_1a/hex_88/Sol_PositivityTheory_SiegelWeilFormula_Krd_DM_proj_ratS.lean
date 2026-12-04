-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.proj_ratS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:56:38.007564+00:00
-- url     : https://prove2.me/submissions/984bd6f0-980b-4b4c-bec8-1fbac24cd2d1

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_3e.hex_46.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_map_conjT
import Theorems.hex_d9.hex_a7.Thm_P2M_PositivityTheory_SiegelWeilFormula_Krd_DM_map_smul___2ef7e3484f4e
import Theorems.hex_c9.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_QT_map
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
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →+* ℂ) (ε : ℤˣ) :
    ∀ X ∈ ratS (n := n) τ, proj (Qc n ε)ᵀ ((ε : ℤ) : ℂ) X ∈ ratS τ := by
  rintro _ ⟨X, rfl⟩
  refine ⟨X - ((ε : ℤ) : E)⁻¹ • ((QR E n ε)ᵀ * (X.map σ)ᵀ * (QR E n ε)ᵀ), ?_⟩
  show (X - ((ε : ℤ) : E)⁻¹ • ((QR E n ε)ᵀ * (X.map σ)ᵀ * (QR E n ε)ᵀ)).map τ = X.map τ - ((ε : ℤ) : ℂ)⁻¹ • ((Qc n ε)ᵀ * (X.map τ)ᴴ * (Qc n ε)ᵀ)
  rw [map_conjT h τ X, Matrix.map_sub _ (map_sub τ), map_smul_τ, Matrix.map_mul, Matrix.map_mul, QT_map, map_inv₀, map_intCast]
end PositivityTheory.SiegelWeilFormula.Krd.DM
