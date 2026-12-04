-- Prove2me | Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
-- name    : Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:27:46.554152+00:00
-- url     : https://prove2.me/theorems/9ef23a4b-c351-59cc-a617-e1f4a87b23d4
-- title:
--   Concrete Pkg Spec
-- statement:
--   Definitions and structural lemmas for Concrete Pkg Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConcretePkgSpec.lean

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd
import Theorems.hex_de.hex_43.Thm_Formalism_IndefR_Links_Tw_span_top
import Theorems.hex_2f.hex_66.Thm_Formalism_IndefR_Links_cj_ofReal
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable (R : RealDat D A Ks) (F : Face D A)
abbrev num (C CH : ℝ) : IndefNum A.fam.base := (F.fc (R.toCx F).zs).Z.num C CH
def LStable : Prop := (R.toCx F).zs.Stable
def LBlock : Prop := (R.toCx F).zs.InBlock
def LRatZ : Prop := (R.toCx F).RatZ
def LPos : Prop := ∀ b, (lv (F.fc (R.toCx F).zs) b).Pos
def LProviso : Prop := ∀ b, (lv (F.fc (R.toCx F).zs) b).Proviso
def LTypes : Prop := ∀ b, (lv (F.fc (R.toCx F).zs) b).Types
def LPartsOrth : Prop := ∀ b, (R.toCx F).PartsOrth b (fc := F.fc)
def LIota : Prop := ∀ b, (R.toCx F).H2 F.cr b
def LRatMu : Prop := ∀ b, (R.toCx F).RATmu F.cr b
def LPartsE : Prop := ∀ b, (R.toCx F).H3 F.cr b
def LPosScal : Prop := 0 < R.kap ∧ ∀ i t p v, 0 < R.lam i t p v
def LScalE : Prop := ∀ b, (R.toCx F).H4 F.cr b
def LUnif : Prop :=
  ∀ i σ, (∀ (n : ℕ) (b : Fin n → (Fin (R.nW i) → D.what₂.LL)), LinearIndependent D.what₂.LL b →
      LinearIndependent ℂ fun k => (R.FW i).j σ (b k)) ∧
    Submodule.span ℂ (Set.range ((R.FW i).j σ)) = ⊤ ∧
    ∀ g x, (R.HW i σ).e ((R.FW i).j σ ((R.FW i).ρ g x)) = σ (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) •
      postOn _ (actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g)) ((R.HW i σ).e ((R.FW i).j σ x))
def LLevelW : Prop := ∀ b i σ, R.WS F b i σ = (R.Wat i σ (R.levL F b σ)).comap (R.HW i σ).e
def LIntegral : Prop := ∀ i, (R.FW i).IsKsForm ∧ (R.FW i).MKFull ∧ (R.FW i).MKStable
def LMLat : Prop := ∀ b, (R.toCx F).MLat b
def LTheta : Prop := ∀ b, (R.toCx F).H5 F.cr b
def LRatTh : Prop := ∀ b, (R.toCx F).RATth F.cr b
def LPartsW : Prop := ∀ b, (R.toCx F).H3W F.cr b
def LScalW : Prop := ∀ b, (R.toCx F).ThmA F.cr b
def LScalConj : Prop := ∀ b, (R.toCx F).GalD F.cr b
def LDims : Prop := ∀ b, ((R.toCx F).data F.cr b).DimensionsOfPartsAgree
def LCovol (C CH : ℝ) : Prop := ((R.toCx F).data F.cr false).L3 (R.num F C CH)
def LOnto (C CH : ℝ) : Prop := ((R.toCx F).data F.cr false).ON (R.num F C CH)
def LLamLow (C CH : ℝ) : Prop := ((R.toCx F).data F.cr true).L6 (R.num F C CH)
def LPassage (C CH : ℝ) : Prop := Passage (R.num F C CH) ((R.toCx F).data F.cr false) ((R.toCx F).data F.cr true)
def LFun (C CH : ℝ) : Prop := ((R.toCx F).data F.cr false).FUN (R.num F C CH)
variable {R F}
def LPair (Y : RealCol R F) : Prop := ((R.toCx F).colOf F.cr Y.toCol).PairingFactorsThroughPeriods
def LPeriod (Y : RealCol R F) : Prop := ((R.toCx F).colOf F.cr Y.toCol).L1e
end RealDat
open RealDat in

structure ConcreteLinks (R : RealDat D A Ks) (F : Face D A) (Y : RealDat.RealCol R F) (C CH : ℝ) : Prop where
  stable : R.LStable F
  block : R.LBlock F
  ratZ : R.LRatZ F
  pos : R.LPos F
  proviso : R.LProviso F
  types : R.LTypes F
  partsOrth : R.LPartsOrth F
  iota : R.LIota F
  ratMu : R.LRatMu F
  partsE : R.LPartsE F
  posScal : R.LPosScal
  scalE : R.LScalE F
  unif : R.LUnif
  levelW : R.LLevelW F
  integral : R.LIntegral
  mLat : R.LMLat F
  theta : R.LTheta F
  ratTh : R.LRatTh F
  partsW : R.LPartsW F
  scalW : R.LScalW F
  scalConj : R.LScalConj F
  dims : R.LDims F
  covol : R.LCovol F C CH
  onto : R.LOnto F C CH
  lamLow : R.LLamLow F C CH
  pair : LPair Y
  period : LPeriod Y
  passage : R.LPassage F C CH
  fun0 : R.LFun F C CH
namespace RealDat
variable {R : RealDat D A Ks} {F : Face D A}
theorem nP_pos (b : Bool) : 0 < nP F b := by
  unfold nP
  exact_mod_cast Nat.card_pos
theorem h0 (h : R.IsTup F) : (R.toCx F).H0 := by
  refine ⟨h.mu_conj, fun w => ⟨fun hw => h.mu_ne w hw, fun hne => ?_⟩⟩
  by_contra hw
  exact hne (h.mu_off w hw)
theorem untw (h : R.IsTup F) (C CH : ℝ) : ((R.toCx F).data F.cr false).Untwisted (R.num F C CH) := by
  intro w hw j
  have hW : ¬ R.NonzeroIndexPlace F w := fun hh => hw (h.tw w hh)
  have hμ : ((R.toCx F).data F.cr false).μ w = A.μ0 := h.mu_off w hw
  have hn : ¬ (((R.toCx F).data F.cr false).Iw j A.μ0 w ≠ 0 ∨ ((R.toCx F).data F.cr false).Iw j A.μ0 (conjPl w) ≠ 0 ∨
    jw ((lv (F.fc (R.toCx F).zs) false).HT j A.μ0) w ((lv (F.fc (R.toCx F).zs) false).Tl j A.μ0) ≠ 0 ∨
    (F.Zsc (R.toCx F).zs).F0 w j ≠ 0 ∨ (F.Zsc (R.toCx F).zs).F0 (conjPl w) j ≠ 0) := fun hh => hW ⟨w, Or.inl rfl, j, hh⟩
  push Not at hn
  obtain ⟨h1, h2, h3, h4, -⟩ := hn
  refine ⟨?_, h4⟩
  unfold IndefData.Aw
  rw [hμ, h1, h2, h3]
  simp
theorem ewNorm (b : Bool) : (R.toCx F).EWnorm b := by
  intro j x y
  show cj _ (inner ℂ ((((Real.sqrt (nP F b) : ℝ) : ℂ)) • ((Tw.out x : R.WS F b j (sg0 D A)) : (R.HW j (sg0 D A)).H))
      ((((Real.sqrt (nP F b) : ℝ) : ℂ)) • ((Tw.out y : R.WS F b j (sg0 D A)) : (R.HW j (sg0 D A)).H))) =
    ((nP F b : ℝ) : ℂ) * cj _ (inner ℂ ((Tw.out x : R.WS F b j (sg0 D A)) : (R.HW j (sg0 D A)).H)
      ((Tw.out y : R.WS F b j (sg0 D A)) : (R.HW j (sg0 D A)).H))
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (nP_pos b).le, map_mul, cj_ofReal]
  rfl
theorem kForm (hU : R.LUnif) (b : Bool) : (R.toCx F).KForm b := by
  intro j v
  have hc : (((Real.sqrt (nP F b))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 (nP_pos (F := F) b)
    exact_mod_cast (inv_pos.2 this).ne'
  have hL : LinearIndependent D.what₂.LL (R.bL F b j) :=
    (Module.finBasis D.what₂.LL (R.WL F b j)).linearIndependent.map' (R.WL F b j).subtype (Submodule.ker_subtype _)
  have h1 : LinearIndependent ℂ (R.bC F b j (sgAt D.what₂.embLL v)) :=
    ((hU j _).1 _ _ hL).units_smul fun _ => Units.mk0 _ hc
  have h2 := linearIndependent_span h1
  have h3 : Submodule.span ℂ (Set.range fun k => (⟨R.bC F b j (sgAt D.what₂.embLL v) k, Submodule.subset_span ⟨k, rfl⟩⟩ :
      R.WS F b j (sgAt D.what₂.embLL v))) = ⊤ := Submodule.span_range_subtype_eq_top_iff _ _ |>.2 rfl
  exact ⟨Tw.linInd (E := R.WS F b j (sgAt D.what₂.embLL v)) _ h2, Tw.span_top (E := R.WS F b j (sgAt D.what₂.embLL v)) _ h3⟩
theorem cxLinks {Y : RealCol R F} {C CH : ℝ} (hC : R.Char F) (hL : ConcreteLinks R F Y C CH) :
    (R.toCx F).CxLinks F.cr Y.toCol C CH where
  stable := hL.stable
  inBlock := hL.block
  ratZ := hL.ratZ
  pos := hL.pos
  proviso := hL.proviso
  types := hL.types
  partsOrth := hL.partsOrth
  h0 := h0 hC.tup
  h2 := hL.iota
  ratMu := hL.ratMu
  h3 := hL.partsE
  h4pos := ⟨fun _ => hL.posScal.1, hL.posScal.2, nP_pos⟩
  h4 := hL.scalE
  kForm := kForm hL.unif
  mLat := hL.mLat
  ewNorm := ewNorm
  h5 := hL.theta
  ratTh := hL.ratTh
  h3W := hL.partsW
  thmA := hL.scalW
  galD := hL.scalConj
  l1d := hL.dims
  l3 := hL.covol
  on := hL.onto
  l6 := hL.lamLow
  l1b := hL.pair
  l1e := hL.period
  untw := untw hC.tup C CH
  passage := hL.passage
  fun0 := hL.fun0
end RealDat
def concretePkg {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) (R : RealDat D A Ks) (F : Face D A)
    (Y : RealDat.RealCol R F) (C CH : ℝ) (hC : R.Char F) (_hY : Y.Char) (hL : ConcreteLinks R F Y C CH) :
    IndefPkg A.fam.amb (faceOf A F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc) C CH :=
  cxPkgF A hOk hsep F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc (R.toCx F) Y.toCol C CH (RealDat.cxLinks hC hL)
end Links
end Formalism.IndefR.Links
end


