-- Prove2me | Definitions.hex_c3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelNormalSchemeExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelNormalSchemeExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:07.348811+00:00
-- url     : https://prove2.me/theorems/c358ccfd-516d-55b0-bc58-6a91d8febe3f
-- title:
--   Toroidal Model Normal Scheme Extension
-- statement:
--   Definitions and structural lemmas for Toroidal Model Normal Scheme Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelNormalSchemeExtension.lean

import Mathlib
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrBasis
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_d8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Definitions.hex_bd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliTangentFrameBaseChange
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegerAction
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectorEigenDecomposition
import Definitions.hex_b7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisActionOnModel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_41.hex_55.Thm_GlobalTheory_ShFam_Hor_PolyBd_PB_det
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwoLat.GrMinor
open Matrix GlobalTheory.ArLieBase.MaxMinor
def mnr {R : Type} [CommRing R] {g M s : ℕ} (H : Matrix (Fin M) (Fin g) R) (Q : Matrix (Fin g) (Fin g) R)
    (p : (Fin s → Fin M) × (Fin s → Fin g)) : R := ((H * Q).submatrix p.1 p.2).det
def red {R : Type} [CommRing R] {g M s : ℕ} (H : Matrix (Fin M) (Fin g) R) (Q : Matrix (Fin g) (Fin g) R)
    (p : (Fin s → Fin M) × (Fin s → Fin g)) : Matrix (Fin M) (Fin g) R :=
  mnr H Q p • H - (H * Q).submatrix id p.2 * ((H * Q).submatrix p.1 p.2).adjugate * H.submatrix p.1 id
def fam {R : Type} [CommRing R] {g M : ℕ} (s r : ℕ) (H : Matrix (Fin M) (Fin g) R) (P Q : Matrix (Fin g) (Fin g) R)
    (k : ((Fin s → Fin M) × (Fin s → Fin g)) × ((Fin s → Fin M) × (Fin s → Fin g)) ×
      ((Fin r → Fin M) × (Fin r → Fin g))) : R :=
  mnr H Q k.1 * mnr H Q k.2.1 * mnr (red H Q k.1) P k.2.2
section Map
variable {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') {g M s r : ℕ}
end Map
section Domain
variable {R : Type} [CommRing R] [IsDomain R] {g M s r : ℕ} {D n : R} {H : Matrix (Fin M) (Fin g) R}
  {P Q : Matrix (Fin g) (Fin g) R} {Cm : Matrix (Fin g) (Fin M) R}
end Domain
end GlobalTheory.TwoLat.GrMinor
namespace GlobalTheory.TwoLat
end GlobalTheory.TwoLat
namespace GlobalTheory.TwoLat
open GlobalTheory.ShFam.Pad.Guard Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l}
def before (τ : E →+* ℂ) : Finset (E →+* ℂ) :=
  Finset.univ.filter fun σ => Fintype.equivFin (E →+* ℂ) σ < Fintype.equivFin (E →+* ℂ) τ
variable {Oz : Type} [CommRing Oz] {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
end GlobalTheory.TwoLat
end


