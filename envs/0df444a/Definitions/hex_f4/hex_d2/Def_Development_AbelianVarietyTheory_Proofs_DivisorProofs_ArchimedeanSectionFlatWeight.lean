-- Prove2me | Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionFlatWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionFlatWeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T06:35:18.717817+00:00
-- url     : https://prove2.me/theorems/f4d2323e-e752-582e-aaf7-130f140cbac0
-- title:
--   Archimedean Section Flat Weight
-- statement:
--   Definitions and structural lemmas for Archimedean Section Flat Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionFlatWeight.lean

import Mathlib
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPointStatement
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropZStatementStatement
import Definitions.hex_60.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverStatementHoldsStatement
import Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHoldsStatement
import Definitions.hex_53.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionStatementHoldsStatement
import Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStatementHoldsStatement
import Definitions.hex_2c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPointStatement
import Definitions.hex_5b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericStatementOfCanonicalExtensionStatement
import Definitions.hex_11.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHoldsStatement
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparisonStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparisonStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHoldsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHoldsStatement
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundStatementHoldsStatement
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBoundStatement
import Definitions.hex_2b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHoldsStatement
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectednessStatement
import Definitions.hex_1d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHoldsStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.FlatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
section Local
variable {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
  {Y : Model Xo' c' (c'.V W).subtype} {r : Xo'.XF c' ⟶ Xo.XF c} {ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _)}
  {hle : c.F ≤ c'.F} {r₀ : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r₀} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
  {la : HeightOneSpectrum (𝓞 c.F)} {p : ℕ} [Fact p.Prime] {Xw : Y.X.Opens}
end Local
section Charts
variable {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
  {Y : Model Xo' c' (c'.V W).subtype} {r : Xo'.XF c' ⟶ Xo.XF c} {ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _)}
  {hle : c.F ≤ c'.F} {r₀ : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r₀} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
  {la : HeightOneSpectrum (𝓞 c.F)} {p : ℕ} [Fact p.Prime] {Xw : Y.X.Opens} [StarRing (𝓞 E)]
variable (Y r ν) in

def kapSet (τ : E →+* ℂ) (f : Rul Xo c) (n : ℕ) {N : ℕ} (a : Fin N → Dw.La) (T S : Ind Dw τ → Fin N → c'.V W)
    (yb : Sp 𝓞_ℂ_[p] ⟶ Y.X) : Set ℂ_[p] :=
  {κ | ∃ (_ : Algebra c.F ℂ_[p]) (yy : Sp ℂ_[p] ⟶ Xo'.XF c') (P : PtP E p) (π : P.G.left ⟶ Y.t.G.left)
    (ψ : P.A.A.left ⟶ Y.oF.t.G.left), PtOn Y yb yy P π ψ ∧ KapSpec Y r ν τ f n a T S yb yy P π ψ κ}
end Charts
section Top
variable {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
  {Y : Model Xo' c' (c'.V W).subtype} {r : Xo'.XF c' ⟶ Xo.XF c} {ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _)}
  {hle : c.F ≤ c'.F} {r₀ : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r₀} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
  {la : HeightOneSpectrum (𝓞 c.F)} {p : ℕ} [Fact p.Prime] {Xw : Y.X.Opens}
end Top
end GlobalTheory.FlatModel
end


