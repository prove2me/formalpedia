-- Prove2me | Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarFiniteTensorEqDatumSmallModel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarFiniteTensorEqDatumSmallModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:38.04961+00:00
-- url     : https://prove2.me/theorems/0f4db44e-4f9b-5c37-b1ca-87631fad3d4e
-- title:
--   Exists Scalar Finite Tensor Eq Datum Small Model
-- statement:
--   Definitions and structural lemmas for Exists Scalar Finite Tensor Eq Datum Small Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarFiniteTensorEqDatumSmallModel.lean

import Mathlib
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPtSSubset
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulOfMapsInlMemS
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HTensMixHalfS
import Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtWAtPlSelf
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_c5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdeleSupportedAtFinitePlaceOfSupportedAt
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSumStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5c.hex_a7.Thm_GlobalTheory_BigDat_atPl_one_mul
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_BigDat_atW_atPl_ne
import Theorems.hex_34.hex_51.Thm_GlobalTheory_BigDat_atW_atPl_self
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_BigDat_isHalf_smul_self
import Theorems.hex_89.hex_16.Thm_GlobalTheory_BigDat_map_atW_smul
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_BigDat_map_infPart_of_isHalf
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_BigDat_smul_eq_zero_of_isHalf
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_BigDat_smul_of_isHalf
import Theorems.hex_1d.hex_c2.Thm_GlobalTheory_BigDat_symplO_cA_smul
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d8.hex_e6.Thm_P2M_GlobalTheory_BigDat_symplO_zero_right__50f92a2cf7ed
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
open GlobalTheory.SmallDat
open GlobalTheory.BigDat (atW atW_atPl_self atW_atPl_ne atPl_one_mul map_atW_smul symplO_cA_smul symplO_zero_right' isHalf_smul_self
  smul_of_isHalf smul_eq_zero_of_isHalf map_infPart_of_isHalf)
open GlobalTheory.BigDat.GraphHeis
noncomputable section
namespace GlobalTheory.SmallPlaces
section Coord
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end Coord
section Halves
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ} {t : T}
def boxGraph (t : T) (e : Num G i j) (ε : AE D) (T₁ : (HomA G t i j → ℂ) →ₗ[ℂ] (HomA G t i j → ℂ))
    (T₂ : (HomB G i j → ℂ) →ₗ[ℂ] (HomB G i j → ℂ)) : Submodule ℂ ((PtS G i j → ℂ) × (PtS G i j → ℂ)) :=
  Submodule.span ℂ {p | ∃ φ₁ φ₂, IsSBHalf ε (latA G t i j) φ₁ ∧ IsSBHalf ε (latB G i j) φ₂ ∧
    p = (boxS t e φ₁ φ₂, boxS t e (T₁ φ₁) (T₂ φ₂))}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
def graphMap (t : T) (e : Num G i j) (T₁ : (HomA G t i j → ℂ) →ₗ[ℂ] (HomA G t i j → ℂ))
    (T₂ : (HomB G i j → ℂ) →ₗ[ℂ] (HomB G i j → ℂ)) : (PtS G i j → ℂ) →ₗ[ℂ] (PtS G i j → ℂ) where
  toFun g u := T₁ (fun x => T₂ (fun y => g (ofMaps t e (x, y))) (mapB e u)) (mapA t e u)
  map_add' g g' := funext fun u => by
    have h : (fun x => T₂ (fun y => (g + g') (ofMaps t e (x, y))) (mapB e u)) =
        (fun x => T₂ (fun y => g (ofMaps t e (x, y))) (mapB e u)) + fun x => T₂ (fun y => g' (ofMaps t e (x, y))) (mapB e u) :=
      funext fun x => by
        show T₂ ((fun y => g (ofMaps t e (x, y))) + fun y => g' (ofMaps t e (x, y))) (mapB e u) = _
        rw [map_add]; rfl
    show T₁ (fun x => T₂ (fun y => (g + g') (ofMaps t e (x, y))) (mapB e u)) (mapA t e u) = _
    rw [h, map_add]; rfl
  map_smul' c g := funext fun u => by
    have h : (fun x => T₂ (fun y => (c • g) (ofMaps t e (x, y))) (mapB e u)) =
        c • fun x => T₂ (fun y => g (ofMaps t e (x, y))) (mapB e u) :=
      funext fun x => by
        show T₂ (c • fun y => g (ofMaps t e (x, y))) (mapB e u) = _
        rw [map_smul]; rfl
    show T₁ (fun x => T₂ (fun y => (c • g) (ofMaps t e (x, y))) (mapB e u)) (mapA t e u) = _
    rw [h, map_smul]; rfl
def transPair (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (ψ : AddChar (AF D.host.F) ℂ) (x : PtS G i j) :
    ((PtS G i j → ℂ) × (PtS G i j → ℂ)) →ₗ[ℂ] ((PtS G i j → ℂ) × (PtS G i j → ℂ)) where
  toFun p := (fun u => p.1 (u + x), heisS Γ ψ x p.2)
  map_add' p q := Prod.ext rfl (funext fun u => mul_add _ _ _)
  map_smul' c p := Prod.ext rfl (funext fun u => mul_left_comm _ _ _)
def modulPair (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (ψ : AddChar (AF D.host.F) ℂ) (y : PtS G i j) :
    ((PtS G i j → ℂ) × (PtS G i j → ℂ)) →ₗ[ℂ] ((PtS G i j → ℂ) × (PtS G i j → ℂ)) where
  toFun p := (fun u => ψ (sympS Γ u y) * p.1 u, heisS Γ ψ y p.2)
  map_add' p q := Prod.ext (funext fun u => mul_add _ _ _) (funext fun u => mul_add _ _ _)
  map_smul' c p := Prod.ext (funext fun u => mul_left_comm _ _ _) (funext fun u => mul_left_comm _ _ _)
end Halves
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
def halfPt {i j : ℕ} (t : T) (e : Num G i j) (ε : AE D) : AddSubgroup (PtS G i j) :=
  ((GlobalTheory.PlaceModel.half _ _ ε).prod (GlobalTheory.PlaceModel.half _ _ ε)).comap (maps t e).toLinearMap.toAddMonoidHom
end GlobalTheory.SmallPlaces
end


