-- Prove2me | Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
-- name    : Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:43:25.01149+00:00
-- url     : https://prove2.me/theorems/f7e75615-71bf-513b-9241-ebc6a7ef5ef7
-- title:
--   Runs Along
-- statement:
--   Definitions and structural lemmas for Runs Along, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/HeightFunctions/RunsAlong.lean

import Mathlib
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_ff.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DsigEq
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_02.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullXi
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
import Theorems.hex_53.hex_95.Thm_Formalism_CountingSumsFrames_ParamsIProof_half
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_EX_OB_Over_field
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_EX_Pt_From_field
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj Formalism.L2.Theta
open Formalism.L2.Host (CharFrame HChar)
open GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
namespace GlobalTheory.Plug
section Record
variable {D : D7}
structure Tied (EX : ErrX D) (J : CoreJ D) (C : CharFrame D) : Prop where
  lawsJ : LawsJ J
  core : CorePin J.toCore C.P.pb
  field : FieldTies D C
  half : HalfAt EX C
def FinOf (δ : HChar D.host.E) (de : (AfE D)ˣ →* ℂˣ) : Prop :=
  ∃ χ : (AE D)ˣ →* Circle, Formalism.IndefR.Links.ChrEq χ δ ∧
    ∀ (x : (AE D)ˣ) (y : (AfE D)ˣ), finPart D (x : AE D) = (y : AfE D) → ((de y : ℂˣ) : ℂ) = ((χ x : Circle) : ℂ)
def IndexAt {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (CK : ℝ) (p : ℕ) {T : Top D}
    (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) : Prop :=
  ∀ (j : ℕ) (hj : InR D j),
    HypC L (recPJ h j hj) ⟨CK, 20, Tp.CP, Tp.eP, Tp.CP, Tp.eP, 7⟩ Tp.CP Tp.eP 7 0 L.Ct
        (scalOfP (recB h.toLawsCore) hinj EX p (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO) (kaR Tp hK j) (lR Tp hK j)
        (fR Tp hK j) Tp.TO Tp.nP Tp.nWn (LevelStarExponents.h0 L - 4) (nusR h j (lR Tp hK j)) ∧
      Concl (recPJ h j hj) (scalOfP (recB h.toLawsCore) hinj EX p (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO)
        (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO (nusR h j (lR Tp hK j))
        ((recPJ h j hj).rk (kaR Tp hK j) ((recB h.toLawsCore).Mlat j (kaR Tp hK j)) * D.R.f * D.R.m * L.sc.b * L.de2)
def RunAt {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (CK : ℝ) (J : CoreJ D) (p : ℕ)
    (δ : HChar D.host.E) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 D.host.K), ((p : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal →
    ∃ (de : (AfE D)ˣ →* ℂˣ) (T : Full D) (h : LawsFull T) (hinj : Function.Injective D.what₂.OtoLL),
      FinOf δ de ∧ XiRec D p de ∧ T.J = J ∧ XiTilde T.xi de ∧
      T.half₂ = P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) ∧
      (∀ j, InR D j → GlobalTheory.FormTies.OneCover T.toTop j ∧ ∀ n, (T.dδ j n).pd = p) ∧ IndexAt Tp hK EX CK p h.p hinj
def BothRuns {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (CK : ℝ) (J : CoreJ D)
    (C : CharFrame D) : Prop :=
  RunAt Tp hK EX CK J D.host.pde C.del ∧ RunAt Tp hK EX CK J D.host.pde' C.del'
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure CF (D : D7) : Type 1 where
  J : CoreJ D
  C : CharFrame D
end Record
abbrev BdCF : BdT := fun D _ _ => CF D
def CompatibleBundle : BdP BdCF := fun _ O _ b => Tied O.ex.errX b.J b.C
def CoreSlot (𝒮 : Slots) : Prop :=
  ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (Wt : Set B.places.Pl) (p0 : BaseLevelRowSide (w.D Z))
    (t : RowsT K w Z Wt p0), 𝒮.Rx K B f T w Z Wt p0 t → CorePin t.r.z.core.toCore f.P.pb
def cfOf {𝒮 : Slots} {K : Ctx} (p : WPt 𝒮 K) : CF (p.w.D p.Z) := ⟨p.x.what₂.r.z.core, Fr.at (p.w.st p.Z) p.f⟩
def pinCF (𝒮 : Slots) : PinT 𝒮 BdCF := fun _ p _ b => b = cfOf p
def RunsAlong (CK : ℝ) (𝒜 : FamClass) (σ : RawSel BdCF 𝒜) : Prop :=
  Closed (W3 𝒜) fun Fm _ => ∀ hc : 𝒜 Fm, ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
    BothRuns (Fm.parT x hx i) (Fm.ex x hx i).kap_def (Fm.ex x hx i).errX CK (σ Fm hc x hx i).J (σ Fm hc x hx i).C
def NumAlong {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
    GlobalTheory.BigOn.PageNum (Fm.parT x hx i) x ∧ GlobalTheory.FieldSize.HostSz (Fm.D x i).host (Fm.L x i).sc.L ∧
      ∀ C, FieldTies (Fm.D x i) C → FieldSmall (Fm.D x i) (Fm.L x i)
end GlobalTheory.Plug
end


