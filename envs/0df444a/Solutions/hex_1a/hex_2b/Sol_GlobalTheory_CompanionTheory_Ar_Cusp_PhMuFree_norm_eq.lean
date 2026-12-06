-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PhMuFree.norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:09.654034+00:00
-- url     : https://prove2.me/submissions/1cacd50a-f874-4bb2-99ff-f1da0606ce85

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_be.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeFirstStatement
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeSecondStatement
import Definitions.hex_81.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumLatticeWedgeComapStatement
import Definitions.hex_1f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitValueFrameDomainStatement
import Definitions.hex_84.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeThirdStatement
import Definitions.hex_00.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDataStatement
import Definitions.hex_ba.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeBoundStatement
import Definitions.hex_6d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegreeStatement
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Theorems.hex_d9.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_frames
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_T_component_data_hodge_third
import Theorems.hex_d6.hex_32.Thm_GlobalTheory_T_intersection_system_hodge_bound
import Theorems.hex_14.hex_38.Thm_GlobalTheory_T_intersection_system_hodge_data
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Main
end Main
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PhMuFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}
theorem solution (Or : CptOrigin Y S₀ Dc Hd) {z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X} {w : (Σ k, J k) → ℂ}
    (hw : CoordsAt Or.𝔐.ξ Dc.y z w) (hi : Or.𝔐.Interior z) (d : MuFrameAt Hd w)
    {s : CMType H → Fin (Dc.N - Dc.j) → Or.𝔐.Li} (hs : Or.IsSmallPart d s) :
    ∃ Γ : CMType H → Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) ℂ,
      (∀ τ, Or.𝔐.M.GramAt Or.𝔐.t.PP.L z (s τ) (Γ τ)) ∧ (∀ τ, (Γ τ).PosDef) ∧
      d.norm = ‖valAt Dc.y d.u w‖ * (∏ k, ‖w ⟨k, d.c k⟩‖ ^ Hd.aMu k) * ∏ τ, Real.sqrt (Γ τ).det.re := by
  have h : genPt Or.𝔐.ξ ⤳ centre z := Or.𝔐.all _
  have key : ∀ τ, ∃ Γ : Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) ℂ,
      Or.𝔐.M.GramAt Or.𝔐.t.PP.L z (s τ) Γ ∧ Γ.PosDef ∧
        quotNormSq Dc.j_le_N (gramAt (Dc.h τ) (d.b τ) w) = Γ.det.re := fun τ => by
    obtain ⟨h1, h2, h3⟩ := frames Or hw d hs τ h
    obtain ⟨G, hG, hGp⟩ := GlobalTheory.T.component_data_hodge_third E H D l Xo c Y II K J Ω W Dc Hd S₀ Or z τ (d.b τ) h hi h1
    rw [GlobalTheory.T.intersection_system_hodge_data E H D l Xo c Y II K J Ω W Dc Hd S₀ Or z w τ (d.b τ) h G hw hi h1 hG]
    exact GlobalTheory.T.intersection_system_hodge_bound E H D l Xo c Y II K J Ω W Dc Hd S₀ Or z τ (d.b τ) (s τ) h G hi h1
      ((d.adapted τ).2.2) (fun k => (hs τ k).1) h3 h2 hG hGp
  choose Γ h1 h2 h3 using key
  refine ⟨Γ, h1, h2, ?_⟩
  unfold MuFrameAt.norm
  simp_rw [h3]
