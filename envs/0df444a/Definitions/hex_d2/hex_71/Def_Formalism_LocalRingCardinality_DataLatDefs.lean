-- Prove2me | Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
-- name    : Formalism_LocalRingCardinality_DataLatDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:17:04.031608+00:00
-- url     : https://prove2.me/theorems/d2712806-e8f5-55c8-abea-77687bba8313
-- title:
--   Data Lat Defs
-- statement:
--   Definitions and structural lemmas for Data Lat Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataLatDefs.lean

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.BasicNotions
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
structure LatCmp (D : D7) where

  embW : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    D.what₂.LL →+* (D.gat u w hg).Kf

  embW_int : ∀ u w hg (x : D.what₂.LL), (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
    embW u w hg x ∈ Set.range (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf)

  cmp : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    ((D.fm u).lat 0).V →+ (D.gat u w hg).Fn
  cmp_smul : ∀ u w hg (a : D.what₂.LL) (x : ((D.fm u).lat 0).V),
    cmp u w hg (a • x) = embW u w hg a • cmp u w hg x

  cmp_li : ∀ u w hg, LinearIndependent (D.gat u w hg).Kf (fun a => cmp u w hg (((D.fm u).lat 0).b a))

  cmp_M : ∀ u w hg, Submodule.span (D.gat u w hg).O (cmp u w hg '' (((D.fm u).lat 0).L : Set ((D.fm u).lat 0).V)) =
    (D.gat u w hg).M
def InLoc {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : HeightOneSpectrum (𝓞 K)) (A : Submodule (𝓞 K) V) (x : V) : Prop :=
  ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ A
namespace LatCmp
variable {D : D7} (c : LatCmp D)
def VramDef (Y : LatInst D) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    (Y.Vram u w hg : Set (D.gat u w hg).Fn) =
      Submodule.span (D.gat u w hg).Kf (c.cmp u w hg '' ((D.fm u).ramSub : Set ((D.fm u).lat 0).V))
def NuServedDef {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ →
    ∀ x : (D.div.Nu u).V, InLoc (D.plEq w) (L.NuLat u) x ↔ c.cmp u w hg (D.nuIn u x) ∈ NP X Y K u w hg
end LatCmp
namespace LT
variable (D : D7) (u : D.what₂.Word)
abbrev Fn (i : ℕ) : Type := (D.mem u).C.cls i → (D.mem u).C.Y i → ℂ
abbrev Vl (i : ℕ) : Type := ((D.fm u).lat i).V
abbrev Ow (w : D.what₂.places.Pl) : Subring D.what₂.LL := intW D.what₂.places w
instance lvModFin (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Module.Finite ((D.mem u).A.Fv v) ((D.fm u).lv i v c) :=
  Module.finite_of_finrank_pos (by rw [(D.fm u).lv_rank]; exact D.R.N_pos i)
instance lvFintype (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) : Fintype ((D.fm u).lv i v c) :=
  haveI : Finite ((D.fm u).lv i v c) := Module.finite_of_finite ((D.mem u).A.Fv v)
  Fintype.ofFinite _
def Uop (i : ℕ) (v : (D.mem u).A.vT) : Fn D u i →ₗ[ℂ] Fn D u i :=
  LinearMap.pi fun c => ∑ x ∈ Finset.univ.filter (fun x : (D.fm u).lv i v c => (D.fm u).fv i v c x = 1),
    ((D.fm u).upT i v c x).toLinearMap ∘ₗ LinearMap.proj ((D.fm u).up i v c x)
def VVT (w : D.what₂.places.Pl) : Finset (D.mem u).A.vT :=
  if (D.fm u).seenP w then Finset.univ.filter (fun v => (D.fm u).tauOf w v ∈ topsOf D.host D.eTau) else ∅
def Uprod (i : ℕ) (w : D.what₂.places.Pl) : Fn D u i →ₗ[ℂ] Fn D u i :=
  (VVT D u w).toList.foldr (fun v g => (Uop D u i v).comp g) LinearMap.id
def imgL {i j : ℕ} (w : D.what₂.places.Pl) (f : Fn D u i →ₗ[ℂ] Fn D u j)
    (A : Submodule (Ow D w) (Vl D u i)) : Submodule (Ow D w) (Vl D u j) where
  carrier := {y | ∃ x ∈ A, (D.fm u).emb j y = f ((D.fm u).emb i x)}
  add_mem' := by
    rintro a b ⟨x, hx, h1⟩ ⟨y, hy, h2⟩
    exact ⟨x + y, A.add_mem hx hy, by rw [map_add, map_add, map_add, h1, h2]⟩
  zero_mem' := ⟨0, A.zero_mem, by simp⟩
  smul_mem' := by
    rintro r a ⟨x, hx, h1⟩
    refine ⟨r • x, A.smul_mem r hx, ?_⟩
    rw [Subring.smul_def, Subring.smul_def, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h1,
      LinearMap.map_smul]
def Sram (w : D.what₂.places.Pl) : Submodule (Ow D w) (Vl D u 0) :=
  (D.fm u).S 0 w ⊓ (D.fm u).ramSub.restrictScalars (Ow D w)
def expT (w : D.what₂.places.Pl) : ℤ :=
  (D.R.m : ℤ) * ∑ v ∈ VVT D u w, (D.fm u).bTop ((D.fm u).tauOf w v)
def Nlam (w : D.what₂.places.Pl) : Submodule (Ow D w) (Vl D u 0) :=
  imgL D u w ((((D.mem u).A.T : ℂ) ^ expT D u w) • (Uprod D u 0 w) ^ D.R.m) (Sram D u w)
def URat (i : ℕ) (v : (D.mem u).A.vT) : Prop :=
  ∀ x, ∃ y, (D.fm u).emb i y = Uop D u i v ((D.fm u).emb i x)
def UL (i : ℕ) (v : (D.mem u).A.vT) (h : URat D u i v) : Vl D u i →ₗ[D.what₂.LL] Vl D u i :=
  descend ((D.fm u).emb i) ((D.fm u).emb i) ((D.fm u).emb_inj i) (Uop D u i v) h
end LT
def NuAtTDef (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T →
    ∀ x : (D.div.Nu u).V, InLoc (D.plEq w) (L.NuLat u) x ↔ D.nuIn u x ∈ LT.Nlam D u w
structure LatDefs (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) : Prop where
  vram : c.VramDef Y
  served : c.NuServedDef X Y K
  atT : NuAtTDef D L
end Formalism.BasicNotions
end


