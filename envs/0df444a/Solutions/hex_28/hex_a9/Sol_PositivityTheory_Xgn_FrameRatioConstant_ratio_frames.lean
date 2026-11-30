-- Prove2me | solution 1 for PositivityTheory.Xgn.FrameRatioConstant.ratio_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:48.926105+00:00
-- url     : https://prove2.me/submissions/fcb52a40-0b1d-4788-b764-e6558fdfc783

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c5.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Definitions.hex_11.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfFixedByAutomorphisms
import Definitions.hex_b7.hex_e3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FrameRatioConstantRational
import Theorems.hex_28.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_FrameChange_eigFrame_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FrameRatioConstant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace PositivityTheory.Xgn.FrameRatioConstant
theorem _root_.solution {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ φ' : FrameFn Xo c} (h : IsLineFn U τ φ)
    (h' : IsLineFn U τ φ') {F : Type} [Field F] {β : c.F →+* F} {y : Sp F ⟶ Xo.XF c} {v v' : Vecs y D.p}
    {w w' : Vecs y D.q} (hf : IsFramed U τ β y v w) (hf' : IsFramed U τ β y v' w') {r : F}
    (hr : φ' F y v w = r * φ F y v w) : φ' F y v' w' = r * φ F y v' w' := by
  obtain ⟨-, A, hA, A', hA', -⟩ := GlobalTheory.CompanionTheory.Ar.LocFn.FrameChange.eigFrame_change _ F Xo.univ.t.G (under y) _
    Xo.univ.t.act _ _ _ v v' hf.2.2.1 hf'.2.2.1
  obtain ⟨-, B, hB, -⟩ := GlobalTheory.CompanionTheory.Ar.LocFn.FrameChange.eigFrame_change _ F Xo.univ.t.G (under y) _
    Xo.univ.t.act _ _ _ w w' hf.2.2.2 hf'.2.2.2
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hA'
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have e := h.chg F β y v w v' w' A B hf hf' hA hB
  have e' := h'.chg F β y v w v' w' A B hf hf' hA hB
  apply mul_right_cancel₀ hd
  rw [e', hr, _root_.mul_assoc, _root_.mul_assoc, e]
end PositivityTheory.Xgn.FrameRatioConstant
