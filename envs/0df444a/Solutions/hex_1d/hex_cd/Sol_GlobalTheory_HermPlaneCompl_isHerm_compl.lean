-- Prove2me | solution 1 for GlobalTheory.HermPlaneCompl.isHerm_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:20:56.861832+00:00
-- url     : https://prove2.me/submissions/05f5b02f-2d4e-423c-ad87-e30c27a952c6

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_04.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrix
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolution
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Theorems.hex_c3.hex_1a.Thm_GlobalTheory_HermPlaneCompl_herm_compl
import Theorems.hex_29.hex_bb.Thm_GlobalTheory_HermPlaneCompl_leftInverse
import Theorems.hex_61.hex_d7.Thm_GlobalTheory_HermPlaneCompl_hasSig_compl
import Theorems.hex_c3.hex_18.Thm_GlobalTheory_HermPlaneCompl_isLattice_compl
import Theorems.hex_38.hex_ff.Thm_GlobalTheory_HermPlaneCompl_dual_compl
import Theorems.hex_d4.hex_2c.Thm_GlobalTheory_HermPlaneCompl_cartan_compl
import Theorems.hex_b5.hex_77.Thm_GlobalTheory_HermPlaneCompl_isSplitBasis_compl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.HermPlaneCompl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace GlobalTheory.HermPlaneCompl
theorem _root_.solution (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁) :
    X₁.IsHerm σ B (r - 1) (s - 1) := by
  obtain ⟨P, hP⟩ := leftInverse hX hH
  exact ⟨herm_compl hB hX hH, hasSig_compl hB hX hH P hP, isLattice_compl hX hH P hP, dual_compl hX hH,
    cartan_compl hB hX hH P hP, isSplitBasis_compl hB hX hH⟩
end GlobalTheory.HermPlaneCompl
