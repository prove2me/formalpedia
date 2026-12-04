-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.change_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:48.129969+00:00
-- url     : https://prove2.me/submissions/08b7908d-7790-4d55-9470-00b014556bdb

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_ca.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixConjugationStatement
import Definitions.hex_e8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentreStatement
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_RefNorm
import Definitions.hex_6c.hex_20.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBlockpos
import Definitions.hex_dc.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsGram
import Definitions.hex_b0.hex_ba.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsHom
import Theorems.hex_83.hex_3f.Thm_PositivityTheory_Xgp_c_bm_exists_hom_frame_coeff
import Theorems.hex_c8.hex_7c.Thm_PositivityTheory_Xgp_c_bm_exists_hom_frames_rel
import Theorems.hex_27.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagTie_frames_centre
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_eq_fromBlocks
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution (tie : FlagTie M 𝔐) {F F' : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk} (hF : M.IsFrame F)
    (hF' : M.IsFrame F') (τ : CMType H) {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} {w : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hw : CoordsAt 𝔐.ξ M.x z w) (gd : M.GoodAt F (mCoordIdeal w)) (gd' : M.GoodAt F' (mCoordIdeal w)) :
    ∃ Rz : Matrix (Fin (D.p + D.q)) (Fin (D.p + D.q)) ℂ, ∀ a b, GlobalTheory.CompanionTheory.Ar.ValAt 𝔐.ξ z (((F.T τ)⁻¹ * F'.T τ) a b) (Rz a b) := by
  obtain ⟨bR, ew, eo⟩ := frames_rel tie hF hF' τ
  obtain ⟨f1, f2⟩ := tie.frames_centre hw hF gd τ
  obtain ⟨f1', f2'⟩ := tie.frames_centre hw hF' gd' τ
  rw [ew] at f1'
  rw [eo] at f2'
  have key : ∀ a b, ((F.T τ)⁻¹ * F'.T τ) a b ∈ regAt 𝔐.ξ ⟨centre z, 𝔐.all _⟩ := by
    intro a b
    obtain ⟨a, rfl⟩ := (blockEquiv D.p D.q).surjective a
    obtain ⟨b, rfl⟩ := (blockEquiv D.p D.q).surjective b
    have e := congrFun (congrFun bR.eq_fromBlocks a) b
    rw [Matrix.submatrix_apply] at e
    rw [e]
    rcases a with a | a <;> rcases b with b | b
    exacts [frame_coeff f2 f2' a b, zero_mem _, zero_mem _, frame_coeff f1 f1' a b]
  choose s hs using key
  exact ⟨Matrix.of fun a b => (Scheme.stalkClosedPointTo z).hom (s a b), fun a b => ⟨𝔐.all _, s a b, hs a b, rfl⟩⟩
end PositivityTheory.Xgp.c_bm_exists_hom
