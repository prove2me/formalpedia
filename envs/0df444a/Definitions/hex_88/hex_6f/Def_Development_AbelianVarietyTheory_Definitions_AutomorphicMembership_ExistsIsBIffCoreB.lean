-- Prove2me | Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T09:37:45.687416+00:00
-- url     : https://prove2.me/theorems/886f73b9-6da8-568f-ad38-85c5a5921237
-- title:
--   Exists Is BIff Core B
-- statement:
--   Definitions and structural lemmas for Exists Is BIff Core B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsBIffCoreB.lean

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersAdmissible
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_e8.hex_12.Thm_Formalism_L2_Forms_ColsExtraTiedS_piG_lev
import Theorems.hex_18.hex_30.Thm_Formalism_L2_Forms_ColsExtraTiedS_piT_lev
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_53.hex_56.Thm_Formalism_L2_Herm_JoinTiedS_piG_lev
import Theorems.hex_d3.hex_9d.Thm_Formalism_L2_Herm_JoinTiedS_piT_lev
import Theorems.hex_11.hex_dd.Thm_Formalism_L2_Herm_JoinTied_piG_lev
import Theorems.hex_42.hex_e8.Thm_Formalism_L2_Herm_JoinTied_piT_lev
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_ff.hex_12.Thm_GlobalTheory_Mem_Top_LayOfCore_isOver
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_68.hex_5d.Thm_GlobalTheory_Mem_Top_sizes_eq_count
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_Mem_Top_twCoverPair_of_tie
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Db
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure NStd {B : Base} {C : Cols B} {W : RowsRest B C} (N : NStage B C W) : Prop where
  loc : IsEmpty N.nd.Loc
  cover : N.ntw.TwCover
  chiT : ∀ (k : Fin 2) (v : N.nd.PlG k), ∃ w : (ZMod (B.host.g k))ˣ, orderOf w = B.host.g k - 1 ∧
    ∀ j : Fin B.R.m, N.nd.chiT k v j = w ^ (2 * (j.1 + 1))
structure SStd (K : Ctx) {B : Base} {C : Cols B} {W : RowsRest B C} (S : SStage B C W) (cd : CDHaar) : Prop where
  del : S.s.Del = (Delv K.s K.cD : ℚ)
  scale : S.s.cdScale = Vol.trueScale cd
  dsig : ∀ τ, S.dsig τ = Vol.trueDsig B.R (B.hc τ)
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
def GCols (K : Ctx) (w : ColW B f T) (G : GJStage B w.C) : Prop :=
  ∀ W V S N, GatNum K.s (w.D ⟨W, V, S, N, G⟩) ∧ Nonempty (ColumnDataSplitPrimes K w ⟨W, V, S, N, G⟩)
structure ZDef (K : Ctx) (w : ColW B f T) (Z : w.Lt) : Type 1 where
  hX : B.fields.Ok
  e : ∀ a : w.C.Tup, MtCx w.I a ≃ₗ[ℂ] Z.W.Amb a
  tru : DefTrue w.I w.l hX Z.W e
  std : StandIn Z.W
  etaF : Z.V.div.etaF = 6 * K.s.x ^ (-K.C.P.CF)
  s : SStd K Z.S Z.G.cd
  n : NStd Z.N
  g : GCols K w Z.G
structure Side (w : ColW B f T) (Z : w.Lt) : Type 1 where
  th : ThetaX (w.D Z)
  th_io : th.TieIo
  nch : NChoice (w.D Z)
  n : NchT w Z ∅ nch
  xd : ThData (w.D Z)
  X : DivX (w.D Z)
  qp : TC.QpIs w.I X.Qp
  p0 : BaseLevelRowSide (w.D Z)
  amb0 : AmbForm (w.D Z) p0.s
  row : V4.RowLay (w.D Z) p0 X
  gauge : GlobalTheoryTheory.GenusMassVolumes.GaugeFam (w.D Z).host.F (w.D Z).host.E (w.D Z).sp.cm.sig
  gauge_def : gauge.IsGauge
structure CoreB (K : Ctx) (w : ColW B f T) (Z : w.Lt) : Type 1 where
  isOver : K.Over B.toPre
  untw : T = TwDat.untw B T.pl
  forced : Forced K B T
  pin : ColPin w
  z : ZDef K w Z
  mu : V4.MuIsW (w.st Z) f T ∅ w.I.xi
  sd : Side w Z
  t : ColumnDataSplitPrimes K w Z
  Gy : G.LatInst (w.D Z)
  ker : KerFam (w.D Z) t.Gt t.cmp (w.tw Z) Gy
  gy : GyLay K (w.D Z) t.Gt t.cmp Gy
  kt : KerT t.toColT sd.X Gy ker
  entC : ∃ (Pl : Examples₂.EntPl (w.D Z)) (Bs : Formalism.L2.Ker.PlaceMatrixFamily (w.D Z)) (h : Formalism.L2.Ker.KerEntHyp Pl kt.O Bs sd.X (w.tw Z)),
    kt.E = Formalism.L2.Ker.kerEntC Pl kt.O Bs h
  col : ColLay (w.D Z) t.full.1.base.lev0 (Formalism.L2.Herm.toErrXS t.full.1)
  amb : AmbForm (w.D Z) (RowSide.sharp (w.D Z))
  ambTrue : AmbTrue w.I w.l z.hX Z z.e amb
  mtStable : DQ.MtStableAt (w.D Z)
  cd : cdScaleTie (w.D Z)
  dsT : dsigTie (w.D Z)
  ds : ∀ τ, Formalism.L2.Theta.IsDsig (w.D Z) τ ((w.D Z).dsig τ)
def CoreB.obj {K : Ctx} {w : ColW B f T} {Z : w.Lt} (b : CoreB K w Z) : Obj2 (w.D Z) where
  gatT := b.t.Gt
  th := b.sd.th
  cmp := b.t.cmp
  tw := w.tw Z
  Gy := b.Gy
  errX := Formalism.L2.Herm.toErrXS b.t.full.1
  nch := b.sd.nch
  xd := b.sd.xd
  lev := b.t.full.1.base.lev0
  X := b.sd.X
  p0 := b.sd.p0
  ker := b.ker
  amb := b.amb
  amb0 := b.sd.amb0
  gauge := b.sd.gauge
def setDivZ {C : Cols B} (Z : TC.Later B C) (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ) : TC.Later B C :=
  { Z with V := { Z.V with div := (setDiv (assemble B C Z.W Z.V Z.S Z.N Z.G) N h).div } }
def IsB (K : Ctx) (D : D7) (O : Obj2 D) : Prop :=
  ∃ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (b : CoreB K w Z),
    (⟨D, O⟩ : Σ D : D7, Obj2 D) = ⟨w.D Z, b.obj⟩
def PinU : WP := fun K B f T w => Pinned K B f T w ∧ T = TwDat.untw B T.pl
def ForVol (w : ColW B f T) (P : w.Lt → Prop) : Prop :=
  ∀ (vol : HSpace B.host.E → ℝ) (cd : CDHaar), (∀ W, 0 < vol W) →
    (∀ Z : w.Lt, Z.G.vol = vol → Z.G.cd = cd → Formalism.L2.Herm.VolumeCompatible (w.D Z)) → ∃ Z : w.Lt, Z.G.vol = vol ∧ Z.G.cd = cd ∧ P Z
def HasB : WP := fun K _ _ _ w => ForVol w fun Z => Nonempty (CoreB K w Z)
theorem IsB.ind {K : Ctx} {R : ∀ D : D7, Obj2 D → Prop}
    (h : ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (b : CoreB K w Z), R (w.D Z) b.obj)
    {D : D7} {O : Obj2 D} (hD : IsB K D O) : R D O := by
  obtain ⟨B, f, T, w, Z, b, e⟩ := hD
  cases e
  exact h B f T w Z b
theorem CoreB.muAt_eq {K : Ctx} {w : ColW B f T} {Z : w.Lt} (b : CoreB K w Z) (v : (w.D Z).what₂.places.Pl) :
    (w.D Z).what₂.muAt v = (w.D Z).what₂.mu0 := b.mu.off v (Set.notMem_empty v)
section Layers
variable {K : Ctx} {w : ColW B f T} {Z : w.Lt}
def CoreB.lay (b : CoreB K w Z) (hv : StandardLattice.VolumeEqMass₂ (w.D Z)) : Lay (w.D Z) :=
  { b.obj with
    ties := ⟨b.cd, b.dsT, b.sd.row.bu_def, twCoverPair_of_tie _ _ b.sd.n.tie, B.coeffGaloisSubfield_isGalois, b.sd.row.ft_occ⟩
    rrDef := b.sd.row.rrDef
    th_io := b.sd.th_io
    vram := b.gy.vram
    fills_all := b.gy.fills
    idx := b.sd.row.idx
    kap_def := b.sd.row.kap_def
    lam_def := b.sd.row.lam_def
    kapR_def := b.sd.row.kapR_def
    piG_lev := b.col.piG_lev
    piT_lev := b.col.piT_lev
    seen := b.col.seen
    tauOf := b.col.tauOf
    dgam := fun u μ => ⟨fun u' μ' i hi x => by
      rw [b.col.one u μ, ← b.col.one u' μ']
      exact ((w.D Z).chTw u' μ').dvd_DGam i hi x, b.col.one u μ⟩
    nch_tie := b.sd.n.tie
    rationalRoots_def := b.sd.row.rationalRoots_def
    duStar_def := (sizes_eq_count K (w.st Z) b.isOver hv b.z.s.dsig).1
    Dstar_def := (sizes_eq_count K (w.st Z) b.isOver hv b.z.s.dsig).2
    gauge_def := b.sd.gauge_def }
end Layers
example {K : Ctx} {D : D7} {O : Obj2 D} (h : IsB K D O) (v : D.what₂.places.Pl) : D.what₂.muAt v = D.what₂.mu0 :=
  IsB.ind (R := fun D _ => ∀ v, D.what₂.muAt v = D.what₂.mu0) (fun _ _ _ _ _ b => b.muAt_eq) h v
example {C : Cols B} (Z : TC.Later B C) (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ) :
    (setDivZ Z N h).G = Z.G ∧ (setDivZ Z N h).V.div.h = h := ⟨rfl, rfl⟩
example (w : ColW B f T) (vol : HSpace B.host.E → ℝ) (cd : CDHaar) (hp : ∀ W, 0 < vol W)
    (ht : ∀ Z : w.Lt, Z.G.vol = vol → Z.G.cd = cd → Formalism.L2.Herm.VolumeCompatible (w.D Z)) : ¬ ForVol w fun _ => False :=
  fun h => let ⟨_, _, _, p⟩ := h vol cd hp ht; p
end GlobalTheory.Mem.Db
end


