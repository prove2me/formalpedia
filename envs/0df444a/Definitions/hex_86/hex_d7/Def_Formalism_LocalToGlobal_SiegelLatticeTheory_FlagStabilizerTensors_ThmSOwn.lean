-- Prove2me | Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:35:08.746393+00:00
-- url     : https://prove2.me/theorems/86d78bc8-2e36-5b85-b4eb-421d2d58dcd7
-- title:
--   Thm SOwn
-- statement:
--   Definitions and structural lemmas for Thm SOwn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmSOwn.lean

import Mathlib
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_dd.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfAll
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_68.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr2_cDiag
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ff.hex_4c.Thm_Formalism_L2_SG_SpectralTiesReal_STies_concTie
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
set_option linter.dupNamespace false
namespace Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Record
variable (D : D7) (large₂ : SizeData₂ D)
def ClKppOff : Prop := ∀ u u' : D.what₂.Word, u ≠ u' → AdmissibleBoundsFromSource.Kpp D u u' = 0
def ClKppDiag : Prop := ∀ u, hsNormSq (AdmissibleBoundsFromSource.Kpp D u u) ≤ AdmissibleBoundsFromSource.du D u * AdmissibleBoundsFromSource.xK D
def ClOff : Prop :=
  ∀ u u' : D.what₂.Word, u ≠ u' →
    hsNormSq (Kmat D.s u u' - AdmissibleBoundsFromSource.Kpp D u u') ≤ (1 + AdmissibleBoundsFromSource.eta0 D large₂) * AdmissibleBoundsFromSource.du D u * AdmissibleBoundsFromSource.du D u' / AdmissibleBoundsFromSource.Dst D
def ClDiag : Prop :=
  ∀ u, hsNormSq (Kmat D.s u u - AdmissibleBoundsFromSource.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) ≤
    AdmissibleBoundsFromSource.Gam D * AdmissibleBoundsFromSource.du D u ^ 2 / AdmissibleBoundsFromSource.Dst D
end Record
section Family
variable {eps : ℝ}
def HypOwn (Fm : FamP eps) (C0 : ℝ) (Q : ∀ D : D7, SizeData₂ D → Prop) : Prop :=
  OwnEv Fm fun C' Cl x i =>
    AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu → Q (Fm.D x i) (Fm.L x i)
end Family
section Closed
def caZero : AdmissibleBoundsFromSource.AdmC where
  A5 := 0
  cL := 0
  cN := 0
  CN := 0
  CE := 0
  CA := 0
  CA' := 0
  Ce := 0
  n7 := 0
  A7 := 0
  C7 := 0
  cb7 := 0
  c7 := 0
  ep0 := 0
  CV := 0
  C1 := 0
  C2 := 0
  c5 := 0
end Closed
section Iso
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} {hc : Word → Tau → HCParam R}
  {s s' : Formalism.MainNotions.S.Draft.SData R F E sig Word Tau hc}
def conjE (I : SIso s s') (u u' : Word) : (s.Cu u' →L[ℂ] s.Cu u) ≃L[ℂ] (s'.Cu u' →L[ℂ] s'.Cu u) :=
  ContinuousLinearEquiv.arrowCongr (I.eCu u').toContinuousLinearEquiv (I.eCu u).toContinuousLinearEquiv
end Iso
section SOf
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y) {u u' : D.what₂.Word}
abbrev aM (Y : Full X) (u u' : D.what₂.Word) (s : TT Y u u') : CM (Y.cs u') →L[ℂ] CM (Y.cs u) :=
  aTerm (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s
end SOf
section Clauses
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (hI : SIso D.s (sOf hF))
def PhiC (u u' : D.what₂.Word) : Set (RT Y u u') := {t | (sOf hF).Gterm t = 0 ∧ ¬ (sOf hF).isId t}
end Clauses
section Clauses2
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (hI : SIso D.s (sOf hF))
end Clauses2
section Family
open Formalism.L2.SG.Full
structure ConcK (D : D7) : Type 1 where
  X : HidaSetting D
  Y : Full X
  hF : FinX Y
  hI : SIso D.s (sOf hF)
  tie : Formalism.L2.SG.RowsConc.ConcTie X Y
def CSelF {eps : ℝ} (Fm : FamP eps) : Type 1 :=
  Σ' x0 : ℝ, ∀ x (_ : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, ConcK (Fm.D x i)
def CSel (𝒞 : FamClass) : Type 1 := ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → CSelF Fm
def KExpTied : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.L2.SG.RowsConc.ConcTie X Y →
    Formalism.L2.SG.TermOp.KExpansion (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK (Y.Dt u) (Y.Dt u')
def TheoremSDifferentWords {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) (c : CSelF Fm) : Prop :=
  OwnEv Fm fun C' Cl x i =>
    AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu →
    ∀ (hx : Fm.x1 < x) (h0 : c.1 ≤ x) (u u' : (Fm.D x i).what₂.Word), u ≠ u' →
      ‖((c.2 x hx h0 i).Y.tO u u').K0‖ ^ 2 ≤ (1 + ((Fm.L x i).sc.b ^ 6)⁻¹) *
        (((Fm.D x i).duS u : ℝ) * ((Fm.D x i).duS u') / (Fm.D x i).what₂.Dstar)
variable (C0 : ℝ)
def closedThreshold (hC : Formalism.L2.SG.RowsConc.KppOffC) (l : List ℝ) : ℝ :=
  max 3 (max (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0).choose
    (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0).choose_spec.choose)
def quadratic_base_change_GL3 (hC : Formalism.L2.SG.RowsConc.KppDiagC) (l : List ℝ) : ℝ :=
  max 3 (max (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0).choose
    (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0).choose_spec.choose)
end Family
def DiagCW : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ CB C4 : ℝ, 0 ≤ CB ∧ 0 ≤ C4 ∧ ∀ CG : ℝ, max CB C4 + 1 ≤ CG → ∃ C'₀ Cl₀ : ℝ,
    ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u : D.what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp D large₂ u u C' Cl Cg cb Cw cT CT C0 A → Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoParameterConditions D large₂ Cl Cg CT →
      Formalism.L2.SG.RowsConc.ConcTie X Y → (Y.tO u u).AbsConv → large₂.CGam = CG →
      Formalism.L2.SG.RowsOther.DiagRow (Y.tO u u) (Formalism.L2.SG.RowsConc.oneC X Y u) (D.mem u).A.GamP
        (Formalism.L2.SG.RowsConc.ddC X Y u u)
section Family2
open Formalism.L2.SG.Full
variable (C0 : ℝ)
def cDiag (hC : DiagCW) (l : List ℝ) :=
  hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0 1
def thmD (hC : DiagCW) (l : List ℝ) : ℝ :=
  max (cDiag C0 hC l).choose (cDiag C0 hC l).choose_spec.choose + 1
def thD (hC : DiagCW) (l : List ℝ) : ℝ :=
  if h : thmD C0 hC (l.take 16) ≤ l.getD 17 0 then
    max 3 (max ((cDiag C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose
      ((cDiag C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose_spec.choose)
  else 3
end Family2
section ClosedE
end ClosedE
section FamilyE
variable (C0 : ℝ)
end FamilyE
section Sel
def SSelF {eps : ℝ} (Fm : FamP eps) :=
  Σ' x0 : ℝ, ∀ x (_ : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Formalism.L2.SG.SpectralTiesReal.STies (Fm.D x i)
def SSel (𝒞 : FamClass) := ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → SSelF Fm
def STiesOK {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) : Prop :=
  FinX T.Y ∧ T.X.LevelSubgroupNormalized ∧ (∀ u, Formalism.L2.SG.PoincareInHH.Cut.NeatKu T.X u T.Y.hK) ∧ Formalism.L2.SG.WuDecay.WuDecay T.X ∧
    Integrable T.X.ph (Formalism.L2.SG.ProjRows.muInf T.X.B.I) ∧ Formalism.L2.SG.Pf.LocCP.LocTied D ∧ Formalism.L2.SG.RowsConc.TFrameAt D
def concKOf {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) (h : STiesOK T) : ConcK D :=
  ⟨T.X, T.Y, h.1, T.hI h.1, T.concTie h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
def cselOf {𝒞 : FamClass} (sel : SSel 𝒞)
    (hOK : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      STiesOK ((sel Fm hc).2 x hx h0 i)) : CSel 𝒞 :=
  fun Fm hc => ⟨(sel Fm hc).1, fun x hx h0 i => concKOf ((sel Fm hc).2 x hx h0 i) (hOK Fm hc x hx h0 i)⟩
def TheoremSSelected {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) (s : SSelF Fm) : Prop :=
  OwnEv Fm fun C' Cl x i =>
    AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu →
    ∀ (hx : Fm.x1 < x) (h0 : s.1 ≤ x) (u u' : (Fm.D x i).what₂.Word), u ≠ u' →
      ‖((s.2 x hx h0 i).Y.tO u u').K0‖ ^ 2 ≤ (1 + ((Fm.L x i).sc.b ^ 6)⁻¹) *
        (((Fm.D x i).duS u : ℝ) * ((Fm.D x i).duS u') / (Fm.D x i).what₂.Dstar)
variable (C0 : ℝ)
end Sel
section SelH
variable (C0 : ℝ)
def SelOK {eps : ℝ} (Fm : FamP eps) (s : SSelF Fm) : Prop :=
  OwnEv Fm fun C' Cl x i =>
    AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu →
    ∀ (hx : Fm.x1 < x) (h0 : s.1 ≤ x), STiesOK (s.2 x hx h0 i)
def ConcEv {eps : ℝ} (Fm : FamP eps) : Prop :=
  OwnEv Fm fun C' Cl x i =>
    AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu → Nonempty (ConcK (Fm.D x i))
end SelH
section OffLeaves
open Formalism.L2.SG.RowsConc
def TheoremSAtDataAlt (CA C0 CG CDel cT Cb Cn : ℝ) (k0 : ℕ) (C' Cl Cg cb Cw cTf CT C0f : ℝ) : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (T : Formalism.L2.SG.SpectralTiesReal.STies D) (u u' : D.what₂.Word), u ≠ u' → 0 ≤ L.sc.b →
    Formalism.L2.SG.PoincareAmplitudeLowerBounds.SizesAt CA C0 CG CDel cT Cb Cn k0 D L T u u' →
    Formalism.MainNotions.S.Cnt.Hyp0 D L C' Cl Cg cb Cw cTf CT C0f → Formalism.MainNotions.S.Cnt.Stand D u u' →
    Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D L C' Cl Cg cb Cw cTf CT C0f →
    Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.Pf.LocCP.LocTied D → TFrameAt D →
    (T.Y.tO u u').RowBig (epsL D) (ddC T.X T.Y u u') → (T.Y.tO u u').RowNotScalar (epsL D) (ddC T.X T.Y u u') →
    ‖(T.Y.tO u u').K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u') / D.what₂.Dstar)
def TheoremSSingle : Prop :=
  ∀ Cthr : ℝ, ∃ C₄ CA C : ℝ, 1 ≤ C₄ ∧ Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ Cg cb Cw cTf CT C0f : ℝ, ∃ Cn C'₀ Cl₀ : ℝ, 0 ≤ Cn ∧ ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
      TheoremSAtDataAlt CA C0 CG CDel cT Cb Cn k0 C' Cl Cg cb Cw cTf CT C0f
def TheoremSClosedHypotheses : Prop :=
  ∀ Cthr : ℝ, ∃ C₄ CA C : ℝ, 1 ≤ C₄ ∧ Cthr ≤ CA ∧ 1 ≤ CA ∧ 0 ≤ C ∧ C ≤ CA ∧
    ∀ (C0 CG CDel cT Cb : ℝ), 1 ≤ C0 → 0 ≤ CG → 4 < CDel → 0 < cT → 0 < Cb → 1 < cT * Cb →
    ∃ k0 : ℕ, ∀ Cg cb Cw cTf CT C0f : ℝ, ∃ Cn C'₀ Cl₀ : ℝ, 0 ≤ Cn ∧ ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (L : SizeData₂ D) (T : Formalism.L2.SG.SpectralTiesReal.STies D) (u u' : D.what₂.Word), u ≠ u' → 0 ≤ L.sc.b →
      Formalism.L2.SG.PoincareAmplitudeLowerBounds.SizesAt CA C0 CG CDel cT Cb Cn k0 D L T u u' →
      Formalism.MainNotions.S.Cnt.Hyp0 D L C' Cl Cg cb Cw cTf CT C0f → Formalism.MainNotions.S.Cnt.Stand D u u' →
      Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D L C' Cl Cg cb Cw cTf CT C0f →
      Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.Pf.LocCP.LocTied D → TFrameAt D →
      (T.Y.tO u u').RowBig (epsL D) (ddC T.X T.Y u u') → (T.Y.tO u u').RowNotScalar (epsL D) (ddC T.X T.Y u u') →
      ‖(T.Y.tO u u').K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * ((D.duS u : ℝ) * (D.duS u') / D.what₂.Dstar) ∧
      L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar
variable (C0 : ℝ)
def SizesRowS (𝒞 : FamClass) (sel : SSel 𝒞) : Prop :=
  ∀ CA : ℝ, 1 ≤ CA → ∀ (k0 : List ℝ → ℕ) (cn : List ℝ → ℝ), Closed 𝒞 fun Fm CH => ∀ hc : 𝒞 Fm,
    OwnEv Fm fun C' Cl x i => AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu →
      ∀ (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (u u' : (Fm.D x i).what₂.Word), u ≠ u' →
        Formalism.L2.SG.PoincareAmplitudeLowerBounds.SizesAt CA C0 Fm.CGam 5 (1 / 2) 3 (cn (Fm.cOut ++ Fm.cMid CH))
          (k0 (Fm.cOut ++ Fm.cMid CH)) (Fm.D x i) (Fm.L x i) ((sel Fm hc).2 x hx h0 i) u u'
def LoopRowS (𝒞 : FamClass) (sel : SSel 𝒞) : Prop :=
  ∀ aF : List ℝ → ℝ, Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, OwnEv Fm fun C' Cl x i =>
    ∀ (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (u u' : (Fm.D x i).what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 (aF Fm.cOut) →
      ConcTie ((sel Fm hc).2 x hx h0 i).X ((sel Fm hc).2 x hx h0 i).Y →
      (((sel Fm hc).2 x hx h0 i).Y.tO u u').AbsConv →
      (((sel Fm hc).2 x hx h0 i).Y.tO u u').RowBig (epsL (Fm.D x i))
          (ddC ((sel Fm hc).2 x hx h0 i).X ((sel Fm hc).2 x hx h0 i).Y u u') ∧
        (((sel Fm hc).2 x hx h0 i).Y.tO u u').RowNotScalar (epsL (Fm.D x i))
          (ddC ((sel Fm hc).2 x hx h0 i).X ((sel Fm hc).2 x hx h0 i).Y u u')
end OffLeaves
section RowsTieSel
end RowsTieSel
end Formalism.L2.SG.ThmSOwn


