-- Prove2me | Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvertibleDPstPotSemistableCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvertibleDPstPotSemistableCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:10:51.069533+00:00
-- url     : https://prove2.me/theorems/ae7361bd-a4fa-567a-9edb-0c8a773b79c4
-- title:
--   Exists Invertible DPst Pot Semistable Character
-- statement:
--   Definitions and structural lemmas for Exists Invertible DPst Pot Semistable Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInvertibleDPstPotSemistableCharacter.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_79.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFrobSSWdRep
import Definitions.hex_bf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitOfStableLine
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_34.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DmulMulDRight
import Definitions.hex_94.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamCharacterTwistIffLocalEmbedding
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_1d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToAStRep
import Definitions.hex_76.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentation
import Definitions.hex_89.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTensorProductMapLeftStatement
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCombinationNormNeZeroOfLinearIndependentAlStatement
import Definitions.hex_96.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldCombinationNormNeZeroStatement
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory.Pst.TwistLetters
noncomputable section
open Module
namespace GlobalTheory.NormBC
end GlobalTheory.NormBC
namespace GlobalTheory.Pst.UnitLetter
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def toAlg (L : FinExt l) : Bst P ⊗[ℚ_[l]] (Fin 1 → ↥L.1) ≃ₗ[Bst P] Bst P ⊗[ℚ_[l]] ↥L.1 :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Bst P) (Bst P))
    (LinearEquiv.funUnique (Fin 1) ℚ_[l] ↥L.1)
end GlobalTheory.Pst.UnitLetter
namespace GlobalTheory.Pst.UnitLetter
open GlobalTheory.NormBC
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
end GlobalTheory.Pst.UnitLetter


