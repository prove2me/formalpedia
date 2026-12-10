-- Prove2me | Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T04:58:18.982646+00:00
-- url     : https://prove2.me/theorems/3e38c7c9-184a-52cc-8f5a-95aa2369deb8
-- title:
--   Theta Square Product Route BEq External Product
-- statement:
--   Definitions and structural lemmas for Theta Square Product Route BEq External Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSquareProductRouteBEqExternalProduct.lean

import Mathlib
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_ChiGrid_negSp_gram
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.RouteSeesaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel
variable {D : D7}
def decNN (A B : HSp D) : OrthDec (GlobalTheory.Doubling.hsum A B) A (negSp (negSp B)) where
  iA := (GlobalTheory.BiTransfer.sumDec A B).iA
  iB := (GlobalTheory.BiTransfer.sumDec A B).iB
  isoA := (GlobalTheory.BiTransfer.sumDec A B).isoA
  isoB := by
    rw [negSp_gram, negSp_gram, neg_neg]
    exact (GlobalTheory.BiTransfer.sumDec A B).isoB
  orth := (GlobalTheory.BiTransfer.sumDec A B).orth
  rank_add := (GlobalTheory.BiTransfer.sumDec A B).rank_add
section Chars
variable {C : Type*} [CommGroup C]
end Chars
end GlobalTheory.SeesawSmall
namespace GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
variable {D : D7}
def adjFn (S B : HSp D) (f : WO (negSp B) S → ℂ) : WO S B → ℂ := fun y => f (dagger S (negSp B) y)
end GlobalTheory.SeesawSmall
namespace GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
variable {D : D7}
end GlobalTheory.SeesawSmall
namespace GlobalTheory.SeesawSmall
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}
def toOr (e : Num G i j) (x : Matrix (Fin (spW₁ G i j).rank) (Fin ((spW G i j).rank + (spW₁ G i j).rank)) (AE D)) :
    WO (spW₁ G i j) (GlobalTheory.Doubling.hsum (spV G i j) (spV₁ G i j)) :=
  HMul.hMul (x.submatrix id fun k => e (finSumFinEquiv.symm k))ᵀ ((spW₁ G i j).gram.map (incA D))
end GlobalTheory.SeesawSmall


