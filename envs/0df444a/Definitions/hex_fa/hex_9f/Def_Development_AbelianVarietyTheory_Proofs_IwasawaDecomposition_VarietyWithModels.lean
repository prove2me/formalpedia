-- Prove2me | Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:08:11.078965+00:00
-- url     : https://prove2.me/theorems/fa9f8658-07bb-5ba4-b48a-a796ef4ac675
-- title:
--   Variety With Models
-- statement:
--   Definitions and structural lemmas for Variety With Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VarietyWithModels.lean

import Mathlib
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N
import Theorems.hex_df.hex_07.Thm_Formalism_L2_Geo_dat_ext
import Theorems.hex_90.hex_f8.Thm_Formalism_L2_Geo_plL_ne
import Theorems.hex_f1.hex_91.Thm_Formalism_L2_Geo_wtL_nonneg
import Theorems.hex_0d.hex_e0.Thm_Formalism_L2_Geo_wtL_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism.L2.Geo.PadPkg (md)
namespace GlobalTheory.VarietyModelRecord
structure VarietyWithModels (D : D7)
    (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) : Type 1 where

  shv : DV.ShimX D.what₂.Tau
  phiFr_unram : ∀ p y x, DV.UnramE D p → shv.phiFr p y x = shv.phiDR p y x

  Mp : ∀ (p : ℕ) [Fact p.Prime], PlL D p → Type

  model : ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p), Mp p la →
    DV.Mdl D p shv.N (DV.rkOf (DV.PsiOf D (jC p la)) shv.N shv.j)

  CurveM : ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p), Mp p la → Type

  degM : ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p) (z : Mp p la), CurveM p la z →
    DV.Rt D.what₂.Tau shv.N → ℝ

  htMdl : ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p), Mp p la

  htCurve : ∀ (p : ℕ) [Fact p.Prime], shv.CurveHT p ≃ Σ la : PlL D p, CurveM p la (htMdl p la)
  htCurve_deg : ∀ (p : ℕ) [Fact p.Prime] (c : shv.CurveHT p),
    degM p (htCurve p c).1 (htMdl p (htCurve p c).1) (htCurve p c).2 = shv.degHT p c
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
def ofDatum (F : ShimFam D G Lev) (w : Dat D Lev) (h : w.Indef) : VarietyWithModels D F.jC where
  shv := toShimX (F.U w) h (F.levPr w.κ) (F.levPr_prime w.κ)
  phiFr_unram := (F.U w).pad.phiFr_unram
  Mp := fun p _ la => (F.U w).pad.Mp p la
  model := fun p _ la => md (F.U w).pad p la
  CurveM := fun p _ la => (F.U w).pad.CurveM p la
  degM := fun p _ la => (F.U w).pad.degM p la
  htMdl := fun p _ la => (F.U w).pad.htMdl p la
  htCurve := fun _ _ => Equiv.refl _
  htCurve_deg := fun _ _ _ => rfl
def filler (D : D7) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (r : ℕ)
    (lev : Finset ℕ) (hlev : ∀ p ∈ lev, p.Prime) : VarietyWithModels D jC where
  shv := provisionalShimX D.what₂.Tau (max r 2) 1 lev le_rfl (by omega) hlev
  phiFr_unram := fun _ _ _ _ => rfl
  Mp := fun _ _ _ => Unit
  model := fun p _ la _ => trivialAdmissibleModel D p (jC p la) (max r 2) 1 (by omega)
  CurveM := fun _ _ _ _ => Empty
  degM := fun _ _ _ _ _ _ => 0
  htMdl := fun _ _ _ => ()
  htCurve := fun _ _ =>
    { toFun := fun c => Empty.elim c
      invFun := fun c => c.2
      left_inv := fun c => Empty.elim c
      right_inv := fun c => Empty.elim c.2 }
  htCurve_deg := fun _ _ c => Empty.elim c
open Classical in

def atSpace (F : ShimFam D G Lev) (S : letI := D.host.cmStar; HSpace D.host.E) (κ : Lev) :
    VarietyWithModels D F.jC :=
  letI := D.host.cmStar
  if h : ∃ w : Dat D Lev, w.S = S ∧ w.κ = κ ∧ w.Indef then ofDatum F h.choose h.choose_spec.2.2
  else filler D F.jC S.rank (F.levPr κ) (F.levPr_prime κ)
theorem atSpace_datum (F : ShimFam D G Lev) (w : Dat D Lev) (h : w.Indef) :
    atSpace F w.S w.κ = ofDatum F w h := by
  have hex : ∃ w' : Dat D Lev, w'.S = w.S ∧ w'.κ = w.κ ∧ w'.Indef := ⟨w, rfl, rfl, h⟩
  have key : ∀ (w' : Dat D Lev) (h' : w'.Indef), w' = w → ofDatum F w' h' = ofDatum F w h := by
    rintro w' h' rfl
    rfl
  unfold atSpace
  rw [dif_pos hex]
  exact key _ _ (dat_ext D _ _ hex.choose_spec.1 hex.choose_spec.2.1)
theorem atSpace_cases (F : ShimFam D G Lev) (S : letI := D.host.cmStar; HSpace D.host.E)
    (κ : Lev) : (∃ (w : Dat D Lev) (h : w.Indef), w.S = S ∧ w.κ = κ ∧
      atSpace F S κ = ofDatum F w h) ∨
      atSpace F S κ = filler D F.jC (letI := D.host.cmStar; S.rank) (F.levPr κ)
        (F.levPr_prime κ) := by
  by_cases hex : ∃ w : Dat D Lev, w.S = S ∧ w.κ = κ ∧ w.Indef
  · obtain ⟨w, rfl, rfl, h⟩ := hex
    exact Or.inl ⟨w, h, rfl, rfl, atSpace_datum F w h⟩
  · right
    unfold atSpace
    rw [dif_neg hex]
theorem atSpace_N (F : ShimFam D G Lev) (S : letI := D.host.cmStar; HSpace D.host.E) (κ : Lev)
    (h2 : letI := D.host.cmStar; 2 ≤ S.rank) :
    (atSpace F S κ).shv.N = (letI := D.host.cmStar; S.rank) := by
  rcases atSpace_cases F S κ with ⟨w, h, rfl, rfl, e⟩ | e
  · rw [e]; rfl
  · rw [e]; exact max_eq_left h2
theorem atSpace_lev (F : ShimFam D G Lev) (S : letI := D.host.cmStar; HSpace D.host.E) (κ : Lev) :
    (atSpace F S κ).shv.lev = F.levPr κ := by
  rcases atSpace_cases F S κ with ⟨w, h, rfl, rfl, e⟩ | e
  · rw [e]; rfl
  · rw [e]; rfl
def reindexWeight (Tau : Type) {m n : ℕ} (e : m = n) :
    (Tau → Fin n → ℤ) →+ (Tau → Fin m → ℤ) where
  toFun := fun la τ i => la τ (Fin.cast e i)
  map_zero' := rfl
  map_add' := fun _ _ => rfl
def record (X₀ : DivX D) (F : ShimFam D G Lev)
    (iM : ∀ j (c : (F.Uw j).Comp), (X₀.MjH j).V →ₗ[D.what₂.LL] G.Fn ((F.Uw j).alg.Yv c))
    (hiM : ∀ j c x, iM j c x ∈ G.H0 ((F.Uw j).alg.Yv c) ((F.Uw j).alg.Lw c
      (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D F.κg j) i))))
    (dH : ∀ j, (F.Uw j).Comp → D.what₂.Tau → ℝ) : DivX D :=
  letI := D.host.cmStar
  { X₀ with
    geo := G
    Lev := Lev
    levPr := F.levPr
    shv := fun S κ => (atSpace F S κ).shv
    shv_N := atSpace_N F
    shv_lev := atSpace_lev F
    PlP := fun p _ => PlL D p
    plpFin := fun p _ => finPl D p
    plpNe := fun p _ => plL_ne D p
    wtP := fun p _ => wtL D p
    divisorWeight_nonneg := fun p _ => wtL_nonneg D p
    divisorWeight_sum := fun p _ => wtL_sum D p
    plP := fun p _ => ProvisionalDivX.placeEquiv D p
    divisorWeight_def := fun p _ => ProvisionalDivX.wtL_eq_ramIdx_mul D p
    jC := F.jC
    Mp := fun S κ p _ => (atSpace F S κ).Mp p
    md := fun S κ p _ => (atSpace F S κ).model p
    phiFr_unram := fun S κ => (atSpace F S κ).phiFr_unram
    CurveM := fun S κ p _ => (atSpace F S κ).CurveM p
    degM := fun S κ p _ => (atSpace F S κ).degM p
    htMdl := fun S κ p _ => (atSpace F S κ).htMdl p
    htCurve := fun S κ p _ => (atSpace F S κ).htCurve p
    htCurve_deg := fun S κ p _ => (atSpace F S κ).htCurve_deg p
    Comp := fun j => (F.Uw j).Comp
    compFin := fun j => (F.Uw j).compFin
    degHH := dH
    Yv := fun j => (F.Uw j).alg.Yv
    Ybd := fun j => (F.Uw j).alg.Ybd
    Lw := fun j c => ((F.Uw j).alg.Lw c).comp (reindexWeight D.what₂.Tau (datW_N D F.κg j))
    iMj := iM
    iMj_mem := hiM }
end GlobalTheory.VarietyModelRecord
namespace GlobalTheory
end GlobalTheory
end


