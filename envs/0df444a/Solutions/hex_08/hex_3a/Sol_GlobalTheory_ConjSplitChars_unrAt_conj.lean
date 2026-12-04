-- Prove2me | solution 1 for GlobalTheory.ConjSplitChars.unrAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:38:51.777303+00:00
-- url     : https://prove2.me/submissions/93b492ad-b02d-4d58-a360-987ce9337a72

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueCharStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifiStatement
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlacesStatement
import Definitions.hex_b1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResEtaHasInfExpOfIsEtaConj
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_1b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatedThetaCharactersRestrictionRamification
import Theorems.hex_a1.hex_32.Thm_GlobalTheory_ConjSplitChars_locK_conj
import Theorems.hex_11.hex_10.Thm_GlobalTheory_EtaConjType_unrAt_of_locK
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_Mem_Chr_CharModel_locK_unr
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjSplitChars
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ConjSplitChars
theorem _root_.solution {s : ℂ ≃+* ℂ} {w : ℝ} {χ χ' : HChar E} (h : IsGalConj s w χ χ') {P : HeightOneSpectrum (𝓞 E)}
    (hu : χ.UnrAt P) : χ'.UnrAt P :=
  GlobalTheory.EtaConjType.unrAt_of_locK χ' P fun u hu' => Units.ext (by
    rw [locK_conj h P u hu', GlobalTheory.NormOneUnit.locK_unr hu hu', Units.val_one, map_one])
end GlobalTheory.ConjSplitChars
