-- Prove2me | Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:32:05.007495+00:00
-- url     : https://prove2.me/theorems/b0833661-fb97-5520-afd3-baa00360831f
-- title:
--   Ring Chain Exists
-- statement:
--   Definitions and structural lemmas for Ring Chain Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainExists.lean

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSemilinearCompatibleStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReductionStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
namespace GlobalTheory.RingChain.Exist
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
section Generic
variable {A R : Type} [CommRing A] [CommRing R] {σ : A →+* R} {M N M' N' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
def res (f : M →ₛₗ[σ] M') (H : Submodule R M') : H.comap f →ₛₗ[σ] H where
  toFun x := ⟨f x.1, x.2⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smulₛₗ f _ _)
variable [Algebra A R]
def unitMap (e : R ⊗[A] M ≃ₗ[R] M') : M →ₛₗ[algebraMap A R] M' where
  toFun y := e (1 ⊗ₜ y)
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' a y := by
    rw [← map_smul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Algebra.smul_def, smul_eq_mul]
end Generic
section Group
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
  {A : Type} [CommRing A] [Algebra A S.R]
variable (A) in

abbrev lat (n : ℕ) : Submodule A (Fin G.height → A) := (H D c n).comap (piMap (algebraMap A S.R) _)
variable (A) in

abbrev up (n : ℕ) : lat D c A n →ₛₗ[algebraMap A S.R] H D c n := res _ _
variable {π : A} (hπ : algebraMap A S.R π = zeta S.ε 1 - 1) (mπ : ModIso S.R π)
include hπ mπ
variable {Lie : Type} [AddCommGroup Lie] [Module A Lie] (eL : S.R ⊗[A] Lie ≃ₗ[S.R] G.Lie)
end Group
end GlobalTheory.RingChain.Exist
end


