-- Prove2me | Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:59:27.348205+00:00
-- url     : https://prove2.me/theorems/80820e9d-3bbe-5731-9f01-286ce1a3e4ff
-- title:
--   Der End Mem Left Inv
-- statement:
--   Definitions and structural lemmas for Der End Mem Left Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerEndMemLeftInv.lean

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreservedStatement
import Definitions.hex_8b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GelfandEigenvalueCasimirScalarStatement
import Definitions.hex_96.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlockStatement
import Definitions.hex_15.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
import Definitions.hex_fe.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisBlockEntriesStatement
import Definitions.hex_ab.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntriesStatement
import Definitions.hex_9d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntriesStatement
import Definitions.hex_88.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtensionStatement
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_0a.hex_11.Thm_GlobalTheory_Eis_EisCoeffAt_leftInv
import Theorems.hex_35.hex_72.Thm_GlobalTheory_Eis_EisValueAt_leftInv
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_UAut_IsConstTermOn_leftInv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
section Res
variable {D : D7} [IsTotallyComplex D.host.E] {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {hθ : IsInfFam θ}
  {V : HSp D} {m : ℕ} {X Y : Matrix (Fin V.rank) (Fin m) D.host.E}
end Res
section Van
open GlobalTheory.Mem.RealTranslate
variable {D : D7} [IsTotallyComplex D.host.E] {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {V : HSp D} {m : ℕ} {X Y : Matrix (Fin V.rank) (Fin m) D.host.E}
end Van
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
section Alg
variable {W Q : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Q] [Module ℂ Q]
def pairAlg (L : W →ₗ[ℂ] Q) : Subalgebra ℂ (Module.End ℂ W × Module.End ℂ Q) where
  carrier := {p | ∀ F, L (p.1 F) = p.2 (L F)}
  mul_mem' {a b} ha hb F := by
    change L (a.1 (b.1 F)) = a.2 (b.2 (L F))
    rw [ha, hb]
  add_mem' {a b} ha hb F := by
    change L (a.1 F + b.1 F) = a.2 (L F) + b.2 (L F)
    rw [map_add, ha, hb]
  algebraMap_mem' c F := by
    change L (c • F) = c • L F
    rw [map_smul]
def sizes (l d N : ℕ) : Fin 5 → ℕ := ![l, d, N - 2 * (l + d), d, l]
def starts (l d N : ℕ) : Fin 5 → ℕ := ![0, l, l + d, N - (l + d), N - l]
end Alg
section Core
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
def leftInv (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (U : Subgroup (GA D V)) : Submodule ℂ (GlobalTheory.Mem.AutSpace.SmFun θ V) where
  carrier := {F | ∀ u ∈ U, ∀ g, F.1 (u * g) = F.1 g}
  add_mem' {a b} ha hb u hu g := by
    change a.1 (u * g) + b.1 (u * g) = a.1 g + b.1 g
    rw [ha u hu, hb u hu]
  zero_mem' _ _ _ := rfl
  smul_mem' c a ha u hu g := by
    change c • a.1 (u * g) = c • a.1 g
    rw [ha u hu]
end Core
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
section Units
variable {n : ℕ}
end Units
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
end


