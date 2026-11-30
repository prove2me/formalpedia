-- Prove2me | Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:29:38.914405+00:00
-- url     : https://prove2.me/theorems/d274c0b9-e351-4fb3-ac1c-8ab1533a6abd
-- title:
--   Level Chain Sharp Column Valuation Own Chain Iff
-- statement:
--   Definitions and structural lemmas for Level Chain Sharp Column Valuation Own Chain Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelChainSharpColumnValuationOwnChainIff.lean

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
namespace GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
structure Ch (D : D7) (u : D.what₂.Word) where
  C : ColumnChain D.R D.what₂.Tau (D.hcW u)
  A : ColumnsAtT D.R C
  P : PeriodMap D.R C
  fm : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P
abbrev own (D : D7) (u : D.what₂.Word) : Ch D u := ⟨(D.mem u).C, (D.mem u).A, (D.mem u).P, D.fm u⟩
abbrev tw {D : D7} (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) : Ch D u :=
  ⟨D.chTw u μ, Tw.A u μ, D.PTw u μ, Tw.fm u μ⟩
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
def duX : ℕ := haveI := X.A.Mu0_fd; Module.finrank ℂ X.A.Mu0
def TauWeight (τ : D.what₂.Tau) : ℕ :=
  (Finset.range (D.R.m + 1)).sup fun i => Finset.univ.sup fun a : Fin (D.R.N i) =>
    if a.1 = 0 ∧ τ ∈ topsOf D.host D.eTau then 0
    else ((X.fm.lam i τ).w a - ((i * (D.R.t + 1) / 2 : ℕ) : ℤ)).natAbs
abbrev Fn (i : ℕ) : Type := X.C.cls i → X.C.Y i → ℂ
abbrev Vl (i : ℕ) : Type := (X.fm.lat i).V
instance lvModFin (i : ℕ) (v : X.A.vT) (c : X.C.cls i) :
    Module.Finite (X.A.Fv v) (X.fm.lv i v c) :=
  Module.finite_of_finrank_pos (by rw [X.fm.lv_rank]; exact D.R.N_pos i)
instance lvFintype (i : ℕ) (v : X.A.vT) (c : X.C.cls i) : Fintype (X.fm.lv i v c) :=
  haveI : Finite (X.fm.lv i v c) := Module.finite_of_finite (X.A.Fv v)
  Fintype.ofFinite _
def Uop (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  LinearMap.pi fun c => ∑ x ∈ Finset.univ.filter (fun x : X.fm.lv i v c => X.fm.fv i v c x = 1),
    (X.fm.upT i v c x).toLinearMap ∘ₗ LinearMap.proj (X.fm.up i v c x)
def VVT (w : D.what₂.places.Pl) : Finset X.A.vT :=
  if X.fm.seenP w then Finset.univ.filter (fun v => X.fm.tauOf w v ∈ topsOf D.host D.eTau) else ∅
def Uprod (i : ℕ) (w : D.what₂.places.Pl) : Fn X i →ₗ[ℂ] Fn X i :=
  (VVT X w).toList.foldr (fun v g => (Uop X i v).comp g) LinearMap.id
def imgL {i j : ℕ} (w : D.what₂.places.Pl) (f : Fn X i →ₗ[ℂ] Fn X j)
    (A : Submodule (Ow D w) (Vl X i)) : Submodule (Ow D w) (Vl X j) where
  carrier := {y | ∃ x ∈ A, X.fm.emb j y = f (X.fm.emb i x)}
  add_mem' := by
    rintro a b ⟨x, hx, h1⟩ ⟨y, hy, h2⟩
    exact ⟨x + y, A.add_mem hx hy, by rw [map_add, map_add, map_add, h1, h2]⟩
  zero_mem' := ⟨0, A.zero_mem, by simp⟩
  smul_mem' := by
    rintro r a ⟨x, hx, h1⟩
    refine ⟨r • x, A.smul_mem r hx, ?_⟩
    rw [Subring.smul_def, Subring.smul_def, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h1,
      LinearMap.map_smul]
def Sram (w : D.what₂.places.Pl) : Submodule (Ow D w) (Vl X 0) :=
  X.fm.S 0 w ⊓ X.fm.ramSub.restrictScalars (Ow D w)
def expT (w : D.what₂.places.Pl) : ℤ :=
  (D.R.m : ℤ) * ∑ v ∈ VVT X w, X.fm.bTop (X.fm.tauOf w v)
def Nlam (w : D.what₂.places.Pl) : Submodule (Ow D w) (Vl X 0) :=
  imgL X w (((X.A.T : ℂ) ^ expT X w) • (Uprod X 0 w) ^ D.R.m) (Sram X w)
abbrev VV (w : D.what₂.places.Pl) : Finset X.A.vT := VVT X w
def OverT (w : D.what₂.places.Pl) : Prop := D.what₂.places.resChar w = X.A.T
def tpow (n : ℕ) : ℂ := (X.A.T : ℂ) ^ n
instance lkModFin (i : ℕ) (v : X.A.vT) (c : X.C.cls i) : Module.Finite (X.A.Fv v) (X.fm.lk i v c) :=
  Module.finite_of_finrank_pos (by rw [X.fm.lk_rank]; exact D.R.N_pos i)
instance lkDualFintype (i : ℕ) (v : X.A.vT) (c : X.C.cls i) :
    Fintype (Module.Dual (X.A.Fv v) (X.fm.lk i v c)) :=
  haveI : Finite (Module.Dual (X.A.Fv v) (X.fm.lk i v c)) := Module.finite_of_finite (X.A.Fv v)
  Fintype.ofFinite _
def Dop (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  LinearMap.pi fun c => ∑ g ∈ Finset.univ.filter
      (fun g : Module.Dual (X.A.Fv v) (X.fm.lk i v c) => g (X.fm.te i v c) = 1),
    (X.fm.dnT i v c g).toLinearMap ∘ₗ LinearMap.proj (X.fm.dn i v c g)
def Eop (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  LinearMap.pi fun c => ∑ g ∈ Finset.univ.filter
      (fun g : Module.Dual (X.A.Fv v) (X.fm.lk i v c) => g ≠ 0),
    (X.fm.dnT i v c g).toLinearMap ∘ₗ LinearMap.proj (X.fm.dn i v c g)
def dia (i : ℕ) (v : X.A.vT) (a : (X.A.Fv v)ˣ) : Fn X i →ₗ[ℂ] Fn X i :=
  LinearMap.pi fun c => (X.fm.dilT i v a c).toLinearMap ∘ₗ LinearMap.proj (X.fm.dil i v a c)
def Nm (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i := ∑ a : (X.A.Fv v)ˣ, dia X i v a
def trp (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  ((X.A.T : ℂ) ^ (D.R.N i - 1))⁻¹ • (Eop X i v ∘ₗ Uop X i v)
def FFop (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  LinearMap.pi fun c => ∑ g ∈ Finset.univ.filter
      (fun g : Module.Dual (X.A.Fv v) (X.fm.lk i v c) => g ≠ 0),
    (X.A.psiT v (g (X.fm.te i v c))) • ((X.fm.dnT i v c g).toLinearMap ∘ₗ LinearMap.proj (X.fm.dn i v c g))
def Gs (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  ∑ a : (X.A.Fv v)ˣ, X.A.psiT v (a : X.A.Fv v) • dia X i v a
def GsD (i : ℕ) (v : X.A.vT) : Fn X i →ₗ[ℂ] Fn X i :=
  ∑ a : (X.A.Fv v)ˣ, X.A.psiT v (-(a : X.A.Fv v)) • dia X i v a⁻¹
def MramI (i : ℕ) : Submodule ℂ (Fn X i) := X.fm.Fi i ⊓ ⨅ v, LinearMap.ker (Nm X i v)
def KT (i : ℕ) : Fn X i →ₗ[ℂ] Fn X (i + 1) := X.C.Klin i
def colT : Fn X 0 → Fn X D.R.m := X.C.col
abbrev Wt (τ : D.what₂.Tau) : ℕ := TauWeight X τ
def amax : ℤ := (tops D).fold max 0 X.fm.aTop
def FFall (i : ℕ) : Fn X i →ₗ[ℂ] Fn X i :=
  (Finset.univ : Finset X.A.vT).toList.foldr (fun v g => (FFop X i v).comp g) LinearMap.id
def Into {i j : ℕ} (w : D.what₂.places.Pl) (f : Fn X i → Fn X j)
    (A : Submodule (Ow D w) (Vl X i)) (B : Submodule (Ow D w) (Vl X j)) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, X.fm.emb j y = f (X.fm.emb i x)
def len {i : ℕ} (w : D.what₂.places.Pl) (A B : Submodule (Ow D w) (Vl X i)) : ℕ∞ :=
  Module.length (Ow D w) (A ⧸ B.comap A.subtype)
def tL {i : ℕ} (w : D.what₂.places.Pl) (n : ℤ) (A : Submodule (Ow D w) (Vl X i)) :
    Submodule (Ow D w) (Vl X i) :=
  imgL X w (((X.A.T : ℂ) ^ n) • LinearMap.id) A
def Alcove : Prop :=
  ∀ j, j ≤ D.R.m → ∀ τ (a b : Fin (D.R.N j)),
    2 * ((X.fm.lam j τ).w a - (X.fm.lam j τ).w b + (D.R.N j : ℤ)) < (X.A.T : ℤ)
def HidaSetting : Prop :=
  2 * D.R.f * D.R.N D.R.m + 1 < X.A.T ∧ (4 * amax X < (X.A.T : ℤ) ∧ Alcove X) ∧
    ∀ τ ∈ tops D, 0 ≤ X.fm.bTop τ
def UpDownIncidenceInverse : Prop := X.fm.DnUp ∧ X.fm.DnFv
def admS : Prop := X.C.StabZero
def RoundUp : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v c (x : X.fm.lv i v c), X.fm.fv i v c x = 1 →
    ∃ e : X.fm.lk i v (X.fm.up i v c x) ≃ₗ[X.A.Fv v] X.fm.lv i v c,
      e (X.fm.te i v (X.fm.up i v c x)) = x ∧
      X.fm.dn i v (X.fm.up i v c x) ((X.fm.fv i v c).comp e.toLinearMap) = c ∧
      ∀ φ ∈ X.fm.Fi i,
        X.fm.upT i v c x (X.fm.dnT i v (X.fm.up i v c x) ((X.fm.fv i v c).comp e.toLinearMap)
          (φ (X.fm.dn i v (X.fm.up i v c x) ((X.fm.fv i v c).comp e.toLinearMap)))) = φ c
def RoundDn : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v c (g : Module.Dual (X.A.Fv v) (X.fm.lk i v c)), g (X.fm.te i v c) = 1 →
    ∃ e : X.fm.lv i v (X.fm.dn i v c g) ≃ₗ[X.A.Fv v] X.fm.lk i v c,
      X.fm.fv i v (X.fm.dn i v c g) = g.comp e.toLinearMap ∧
      X.fm.up i v (X.fm.dn i v c g) (e.symm (X.fm.te i v c)) = c ∧
      ∀ φ ∈ X.fm.Fi i,
        X.fm.dnT i v c g (X.fm.upT i v (X.fm.dn i v c g) (e.symm (X.fm.te i v c))
          (φ (X.fm.up i v (X.fm.dn i v c g) (e.symm (X.fm.te i v c))))) = φ c
def TrIso : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v c, ∀ φ ∈ X.fm.Fi i, ∀ ψ ∈ X.fm.Fi i,
    (∀ x : X.fm.lv i v c, X.fm.fv i v c x = 1 →
      X.fm.ipV i c (X.fm.upT i v c x (φ (X.fm.up i v c x))) (X.fm.upT i v c x (ψ (X.fm.up i v c x))) =
        X.fm.ipV i (X.fm.up i v c x) (φ (X.fm.up i v c x)) (ψ (X.fm.up i v c x))) ∧
    (∀ g : Module.Dual (X.A.Fv v) (X.fm.lk i v c), g ≠ 0 →
      X.fm.ipV i c (X.fm.dnT i v c g (φ (X.fm.dn i v c g))) (X.fm.dnT i v c g (ψ (X.fm.dn i v c g))) =
        X.fm.ipV i (X.fm.dn i v c g) (φ (X.fm.dn i v c g)) (ψ (X.fm.dn i v c g))) ∧
    ∀ a : (X.A.Fv v)ˣ,
      X.fm.ipV i c (X.fm.dilT i v a c (φ (X.fm.dil i v a c))) (X.fm.dilT i v a c (ψ (X.fm.dil i v a c))) =
        X.fm.ipV i (X.fm.dil i v a c) (φ (X.fm.dil i v a c)) (ψ (X.fm.dil i v a c))
def DiaMul : Prop :=
  ∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ X.fm.Fi i,
    dia X i v 1 φ = φ ∧ ∀ a b, dia X i v (a * b) φ = dia X i v a (dia X i v b φ)
def admT : Prop := RoundUp X ∧ RoundDn X ∧ TrIso X ∧ DiaMul X
def Conclusion1 : Prop :=
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ X.fm.Fi i,
    Uop X i v φ ∈ X.fm.Fi i ∧ Dop X i v φ ∈ X.fm.Fi i ∧ ∀ a, dia X i v a φ ∈ X.fm.Fi i) ∧
  (∀ i, i ≤ D.R.m → ∀ v v', v ≠ v' → ∀ φ ∈ X.fm.Fi i,
    Uop X i v (Uop X i v' φ) = Uop X i v' (Uop X i v φ)) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ X.fm.Fi i, ∀ ψ ∈ X.fm.Fi i,
    X.fm.ipC i (Uop X i v φ) ψ = X.fm.ipC i φ (Dop X i v ψ)) ∧
  (∀ i, i ≤ D.R.m → ∀ w, OverT X w → X.fm.seenP w = true → ∀ v,
    Into X w (Uop X i v) (X.fm.Bw i w v) (X.fm.S i w) ∧
    Into X w (Dop X i v) (X.fm.S i w) (X.fm.Bw i w v)) ∧
  (∀ i, i ≤ D.R.m → ∀ w, ¬ OverT X w → ∀ v,
    Into X w (Uop X i v) (X.fm.S i w) (X.fm.S i w) ∧ Into X w (Dop X i v) (X.fm.S i w) (X.fm.S i w)) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ X.fm.Fi i, Dop X i v (Uop X i v φ) =
    (X.A.T : ℂ) ^ (D.R.N i - 1) • φ - (X.A.T : ℂ) ^ (D.R.N i - 2) • Nm X i v φ
      + (X.A.T : ℂ) ^ (D.R.N i - 2) • trp X i v φ) ∧
  (∀ v, ∀ x ∈ X.fm.ramSub,
    (∃ y ∈ X.fm.ramSub, X.fm.emb 0 y = Uop X 0 v (X.fm.emb 0 x)) ∧
    (∃ y ∈ X.fm.ramSub, X.fm.emb 0 y = Dop X 0 v (X.fm.emb 0 x)) ∧
    ∀ a, ∃ y ∈ X.fm.ramSub, X.fm.emb 0 y = dia X 0 v a (X.fm.emb 0 x)) ∧
  (∀ w, ¬ OverT X w → ∀ v,
    Into X w (Uop X 0 v) (Sram X w) (Sram X w) ∧
    Into X w (Dop X 0 v) (Sram X w) (Sram X w) ∧
    ∀ a, Into X w (dia X 0 v a) (Sram X w) (Sram X w)) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ MramI X i,
    Uop X i v φ ∈ MramI X i ∧ Dop X i v φ ∈ MramI X i ∧
    (∀ a, dia X i v a φ ∈ MramI X i) ∧ trp X i v φ = 0 ∧
    Dop X i v (Uop X i v φ) = (X.A.T : ℂ) ^ (D.R.N i - 1) • φ ∧
    Uop X i v (Dop X i v φ) = (X.A.T : ℂ) ^ (D.R.N i - 1) • φ)
def Conclusion2 : Prop :=
  (X.A.du : ℚ) = (duX X : ℚ) * (1 - 1 / ((X.A.T : ℚ) - 1)) ^ D.R.f ∧
  X.fm.ramLat.mu = (X.fm.lat 0).mu -
    (D.R.f : ℝ) * Real.log ((X.A.T : ℝ) - 1) / ((X.A.T : ℝ) - 2) ∧
  X.fm.ramLat.muMax ≤ (X.fm.lat 0).muMax ∧
  (∀ w, OverT X w → X.fm.seenP w = true → ∀ v,
    (0 ≤ (X.fm.lam 0 (X.fm.tauOf w v)).detShift →
      X.fm.S 0 w ≤ X.fm.Bw 0 w v ∧
      (∃ n : ℕ, len X w (X.fm.Bw 0 w v) (X.fm.S 0 w) = n ∧
        (n : ℚ) = (D.what₂.places.ramIdx w : ℚ) *
          ((duX X : ℚ) * (wsum (X.fm.lam 0 (X.fm.tauOf w v)) : ℚ) / (D.R.k : ℚ))) ∧
      len X w (Sram X w) (imgL X w (Uop X 0 v) (Sram X w)) ≤
        len X w (X.fm.Bw 0 w v) (X.fm.S 0 w) +
          ((D.what₂.places.ramIdx w * ((D.R.k - 1) * duX X) : ℕ) : ℕ∞) +
          len X w (imgL X w (Uop X 0 v) (Sram X w)) (Sram X w)) ∧
    (0 ≤ X.fm.bTop (X.fm.tauOf w v) →
      tL X w (X.fm.bTop (X.fm.tauOf w v)) (X.fm.S 0 w) ≤ X.fm.Bw 0 w v ∧
      (∃ n : ℕ, len X w (X.fm.Bw 0 w v) (tL X w (X.fm.bTop (X.fm.tauOf w v)) (X.fm.S 0 w)) = n ∧
        (n : ℚ) = (D.what₂.places.ramIdx w : ℚ) * ((duX X : ℚ) *
          ((wsum (X.fm.lam 0 (X.fm.tauOf w v)) : ℚ) + (D.R.k : ℚ) * (X.fm.bTop (X.fm.tauOf w v) : ℚ)) /
            (D.R.k : ℚ))) ∧
      len X w (Sram X w)
          (imgL X w (((X.A.T : ℂ) ^ X.fm.bTop (X.fm.tauOf w v)) • Uop X 0 v) (Sram X w)) ≤
        len X w (X.fm.Bw 0 w v) (tL X w (X.fm.bTop (X.fm.tauOf w v)) (X.fm.S 0 w)) +
          ((D.what₂.places.ramIdx w * ((D.R.k - 1) * duX X) : ℕ) : ℕ∞) +
          len X w (imgL X w (((X.A.T : ℂ) ^ X.fm.bTop (X.fm.tauOf w v)) • Uop X 0 v) (Sram X w))
            (Sram X w)))
def IsBfam (i : ℕ) (w : D.what₂.places.Pl)
    (BV : Finset X.A.vT → Submodule (Ow D w) (Vl X i)) : Prop :=
  BV ∅ = X.fm.S i w ∧ (∀ v, BV {v} = X.fm.Bw i w v) ∧
  (∀ V v, v ∈ V → Into X w (Uop X i v) (BV V) (BV (V.erase v)) ∧
    Into X w (Dop X i v) (BV (V.erase v)) (BV V)) ∧
  (∀ V v, v ∈ V → X.fm.tauOf w v ∉ tops D →
    Into X w (fun φ => tpow X (2 * Wt X (X.fm.tauOf w v) + D.R.t) • φ) (BV V) (BV (V.erase v)))
def lossK (C : ℝ) : ℕ := ⌊∑ τ, (2 * (Wt X τ : ℝ) + C * D.R.N D.R.m)⌋₊
def PointsLemma (C : ℝ) : Prop :=
  ∀ w, OverT X w →
    (∀ i, i < D.R.m →
      (X.fm.seenP w = false →
        Into X w (fun φ => tpow X (lossK X C) • KT X i φ) (X.fm.S i w) (X.fm.S (i + 1) w)) ∧
      (X.fm.seenP w = true → ∃ BV, IsBfam X (i + 1) w BV ∧
        Into X w (fun φ => tpow X (lossK X C) • KT X i φ) (X.fm.S i w) (BV Finset.univ)) ∧
      (∃ e1 : ℕ, (e1 : ℝ) ≤ 4 * ∑ τ, (Wt X τ : ℝ) + C * D.R.f * D.R.N D.R.m ∧
        Into X w (fun φ => tpow X e1 • Uprod X (i + 1) w (KT X i φ))
          (X.fm.S i w) (X.fm.S (i + 1) w))) ∧
    (∀ i, i ≤ D.R.m → X.fm.seenP w = true → ∀ v, X.fm.tauOf w v ∉ tops D →
      Into X w (fun φ => tpow X (2 * Wt X (X.fm.tauOf w v) + D.R.t) • φ) (X.fm.Bw i w v) (X.fm.S i w))
def T4with (bd : D.what₂.places.Pl → X.A.vT → ℝ) : Prop :=
  ∀ i, i < D.R.m → ∀ v : X.A.vT,
    (∃ c : D.what₂.LL,
      (∀ φ ∈ X.fm.Fi i, Uop X (i + 1) v (KT X i φ) =
        D.what₂.embLL c • KT X i (Uop X i v φ)) ∧
      (∀ σ : D.what₂.LL →+* ℂ, ‖σ c‖ = (X.A.T : ℝ) ^ (((D.R.t : ℝ) + 1) / 2)) ∧
      (∀ w, OverT X w → ∃ n : ℤ, D.what₂.places.val w c = ((n : ℤ) : WithTop ℤ) ∧
        |(n : ℝ)| ≤ (D.what₂.places.ramIdx w : ℝ) * bd w v)) ∧
    (∀ a, ∀ φ ∈ X.fm.Fi i, KT X i (dia X i v a φ) = dia X (i + 1) v a (KT X i φ)) ∧
    ∀ φ ∈ MramI X i, KT X i φ ∈ MramI X (i + 1)
def Conclusion4 (C : ℝ) : Prop :=
  T4with X (fun w v => (D.R.t : ℝ) + 1 + 2 * Wt X (X.fm.tauOf w v) + C * D.R.N D.R.m)
def LevelChainUOperatorCommutation : Prop :=
  ∀ i, i < D.R.m → ∀ v : X.A.vT, ∀ φ ∈ X.fm.Fi i,
    Uop X (i + 1) v (KT X i φ) =
      ((((X.A.T : ℝ) ^ (((D.R.t : ℝ) + 1) / 2) : ℝ)) : ℂ) • KT X i (Uop X i v φ)
def Conclusion5 (C : ℝ) : Prop :=
  ∀ w, OverT X w →
    Nlam X w ≤ Sram X w ∧
    (∃ e : ℕ, (e : ℝ) ≤ D.R.m * (4 * ∑ τ, (Wt X τ : ℝ) + C * D.R.f * D.R.N D.R.m) +
        ∑ v ∈ VV X w, ((D.R.t : ℝ) + 1 + 2 * Wt X (X.fm.tauOf w v) + C * D.R.N D.R.m) *
          ((D.R.m : ℝ) * (D.R.m + 1) / 2) ∧
      Into X w (fun φ => tpow X e • colT X φ) (Nlam X w) (X.fm.S D.R.m w)) ∧
    (∃ n : ℕ, len X w (Sram X w) (Nlam X w) = n ∧
      (n : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * (D.R.m * duX X * ∑ v ∈ VV X w,
        ((amax X : ℝ) / D.R.k + 2 * Wt X (X.fm.tauOf w v) + D.R.k + X.fm.bTop (X.fm.tauOf w v))))
def ETpi : ℝ :=
  2 * ∑ τ, (Wt X τ : ℝ) + (D.R.f : ℝ) * D.R.N D.R.m +
    ((tops D).card : ℝ) * ((D.R.t : ℝ) + 1) * ((D.R.m : ℝ) + 1) / 4
def ET (w : D.what₂.places.Pl) : ℝ := if X.fm.seenP w then ETpi X else 0
def Conclusion5Sharp : Prop :=
  ∀ w, OverT X w → ∀ (c : D.what₂.LL) (n : ℤ), D.what₂.places.val w c = ((n : ℤ) : WithTop ℤ) →
    (D.what₂.places.ramIdx w : ℝ) * ((D.R.m : ℝ) * ET X w) ≤ (n : ℝ) →
    Into X w (fun φ => D.what₂.embLL c • colT X φ) (Nlam X w) (X.fm.S D.R.m w)
def WeightBudgetBound (L : SizeData₂ D) (C : ℝ) : Prop :=
  (∀ S : Finset D.what₂.places.Pl, (∀ w ∈ S, OverT X w) →
    0 ≤ ∑ w ∈ S, SizeData₂.sz w (ET X w) ∧
    ∑ w ∈ S, SizeData₂.sz w (ET X w) ≤ ETpi X * Real.log (X.A.T : ℝ)) ∧
  ETpi X * Real.log (X.A.T : ℝ) ≤ C * L.B0
def Pt : Fn X D.R.m →ₗ[ℂ] X.P.Wrow := X.P.lowerMap ∘ₗ X.P.evz
def ptB : ℝ := ∏ τ, (X.A.T : ℝ) ^ (-(X.fm.deg τ)) * X.fm.beOn τ ^ 2
def Conclusion6 : Prop :=
  Function.Injective X.fm.til ∧
  (∀ c, Function.Bijective (X.fm.stabMap c)) ∧
  (∀ φ ∈ X.fm.Fi D.R.m, Pt X φ ∈ X.fm.ptC) ∧
  (∃ h : X.fm.PRat, X.fm.PtilIntegral h ∧
    ∀ (v : InfinitePlace D.what₂.LL) (x : Vl X D.R.m),
      (Formalism.HermitianLatticesTheory.majAt X.fm.ptLat.b X.fm.ptLat.X v (X.fm.PtL h x) (X.fm.PtL h x)).re ≤
        ptB X * (Formalism.HermitianLatticesTheory.majAt (X.fm.lat D.R.m).b (X.fm.lat D.R.m).X v x x).re) ∧
  ∀ φ ∈ X.fm.Fi D.R.m, (X.fm.ipP (Pt X φ) (Pt X φ)).re ≤ ptB X * (X.fm.ipC D.R.m φ φ).re
def division_rows_rational_lattice : Prop :=
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ MramI X i, FFop X i v φ = Dop X i v (Gs X i v φ)) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ X.fm.Fi i,
    Gs X i v (GsD X i v φ) = (X.A.T : ℂ) • φ - Nm X i v φ) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ MramI X i, FFop X i v φ ∈ MramI X i) ∧
  (∀ i, i ≤ D.R.m → ∀ v, ∀ φ ∈ MramI X i, ∀ ψ ∈ MramI X i,
    X.fm.ipC i (FFop X i v φ) (FFop X i v ψ) = (X.A.T : ℂ) ^ D.R.N i * X.fm.ipC i φ ψ) ∧
  (∀ i, i ≤ D.R.m → ∀ φ ∈ MramI X i, ∀ ψ ∈ MramI X i,
    X.fm.ipC i (FFall X i φ) (FFall X i ψ) = (X.A.T : ℂ) ^ (D.R.f * D.R.N i) * X.fm.ipC i φ ψ) ∧
  (∀ i, i < D.R.m → ∀ v, ∃ c : ℂ, c ≠ 0 ∧ ∀ φ ∈ MramI X i,
    FFop X (i + 1) v (KT X i φ) = c • KT X i (FFop X i v φ))
def lamTr (τ : D.what₂.Tau) : DomWeight (D.R.N D.R.m) := wSh (X.fm.lam D.R.m τ) (cTw D.R)
def sgTr (τ : D.what₂.Tau) : DomWeight (D.R.N D.R.m - 1) := wSh (X.fm.sg τ) (cTw D.R)
def sqrtT : ℂˣ := Units.mk0 ((Real.sqrt (X.A.T : ℝ) : ℝ) : ℂ) (by
  have h : 0 < (X.A.T : ℝ) := by exact_mod_cast X.A.T_prime.pos
  exact_mod_cast (Real.sqrt_pos.mpr h).ne')
def gFull (g : GL (Fin (D.R.N D.R.m - 1)) ℂ) : GL (Fin (D.R.N D.R.m)) ℂ :=
  Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ _ _ (Nm_succ D.R) g * Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ _ (sqrtT X)
def opNorm (τ : D.what₂.Tau) (b : MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ) : ℝ :=
  sSup ((fun f => Real.sqrt ((normFock (X.fm.sg τ) (b f) (b f)).re /
      (normFock (X.fm.lam D.R.m τ) f f).re)) '' {f | f ∈ delSq ℂ _ (X.fm.lam D.R.m τ) ∧ f ≠ 0})
def TupleChainSharpColumnValuation (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  ∀ w, Formalism.MainNotions.product_first_zeroth_parts.OverT D u w → ∀ (c : D.what₂.LL) (n : ℤ), D.what₂.places.val w c = ((n : ℤ) : WithTop ℤ) →
    (D.what₂.places.ramIdx w : ℝ) * ((D.R.m : ℝ) * EatT D u w) ≤ (n : ℝ) →
    ∀ x ∈ LT.Nlam D u w, ∃ y ∈ (Tw.fm u μ).S D.R.m w,
      (Tw.fm u μ).emb D.R.m y = D.what₂.embLL c • (D.chTw u μ).col (D.e0Tw u μ ((D.fm u).emb 0 x))
def EveryLevelLiftProperties : Prop :=
  Function.Injective X.fm.til ∧
  (∀ c, Function.Bijective (X.fm.stabMap c)) ∧
  (∀ φ ∈ X.fm.Fi D.R.m, Pt X φ ∈ X.fm.ptC) ∧
  ∃ h : X.fm.PRat, X.fm.PtilIntegral h
def BaseDet (cl : letI := D.host.cmStar; ∀ i, X.C.cls i → Submodule (𝓞 D.host.E) (D.sp.X i).V)
    (dt : ∀ i, X.C.cls i → D.Dt) : Prop :=
  letI := D.host.cmStar
  ∃ π : 𝓞 D.host.E, (π : D.host.E) ∈ D.host.K ∧
    (π : D.host.E) * D.host.conj (π : D.host.E) = (X.A.T : D.host.E) ∧
    (∀ w, OverT X w → (X.fm.seenP w = true ↔ 0 < D.what₂.places.val w (D.embE (π : D.host.E)))) ∧
    ∀ i, i ≤ D.R.m →
      ∃ (co : (D.sp.X i).V ≃ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)) (L0 : SDLat D.host.E (D.R.N i)),
        (∀ x y, stdH D.host.E (D.R.N i) (co x) (co y) = (D.sp.X i).hT x y) ∧
        (∀ y, co y ∈ L0.1 ↔ y ∈ (D.sp.X i).L0) ∧
        ∀ c : X.C.cls i, ∃ Ln : SDLat D.host.E (D.R.N i),
          (∀ y, co y ∈ Ln.1 ↔ ∃ a ∈ cl i c, ∃ b ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X i).hT (cl i c),
            y = a + D.host.conj (π : D.host.E) • b) ∧
          (QuotientGroup.mk (dt i c) : D.Dt ⧸ D.UO) = D.relDet (D.R.N i) L0 Ln
def admB (cl : letI := D.host.cmStar; ∀ i, X.C.cls i → Submodule (𝓞 D.host.E) (D.sp.X i).V)
    (mt : ℕ → D.Dt →* ℂˣ) (dt : ∀ i, X.C.cls i → D.Dt) : Prop :=
  (letI := D.host.cmStar; ∀ i c, Submodule.IsLattice D.host.E (cl i c)) ∧
    Formalism.MainNotions.GL3Theta.CarriesTupleCharacters D X.C mt dt ∧ BaseDet X cl dt
def NatComp (cl : letI := D.host.cmStar; ∀ i, X.C.cls i → Submodule (𝓞 D.host.E) (D.sp.X i).V)
    (O : Formalism.MainNotions.GL3Theta.LiftObj D X.C) : Prop :=
  letI := D.host.cmStar
  ∃ π : 𝓞 D.host.E, (π : D.host.E) ∈ D.host.K ∧
    (π : D.host.E) * D.host.conj (π : D.host.E) = (X.A.T : D.host.E) ∧
    (∀ w, OverT X w → (X.fm.seenP w = true ↔ 0 < D.what₂.places.val w (D.embE (π : D.host.E)))) ∧
    ∀ i, i ≤ D.R.m → ∃ co : (D.sp.X i).V ≃ₗ[D.host.E] (Fin (D.R.N i) → D.host.E),
      (∀ x y, stdH D.host.E (D.R.N i) (co x) (co y) = (D.sp.X i).hT x y) ∧
      (∀ y, co y ∈ (O.L0 i).1 ↔ y ∈ (D.sp.X i).L0) ∧
      ∀ (c : X.C.cls i) y, co y ∈ (O.lat i c).1 ↔
        ∃ a ∈ cl i c, ∃ b ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X i).hT (cl i c), y = a + D.host.conj (π : D.host.E) • b
section Indep
variable (Y : Ch D u)
end Indep
def UComm : Prop :=
  (∀ v, ∀ φ ∈ X.fm.Fi 0, Uop X 0 v φ ∈ X.fm.Fi 0) ∧
  ∀ v v', v ≠ v' → ∀ φ ∈ X.fm.Fi 0, Uop X 0 v (Uop X 0 v' φ) = Uop X 0 v' (Uop X 0 v φ)
def Ulist (l : List X.A.vT) : Fn X 0 →ₗ[ℂ] Fn X 0 := l.foldr (fun v g => (Uop X 0 v).comp g) LinearMap.id
variable {X}
structure SharedBy (X Y : Ch D u) (e : Fn X 0 ≃ₗ[ℂ] Fn Y 0) (eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0)
    (ev : X.A.vT ≃ Y.A.vT) (eF : ∀ v, X.A.Fv v ≃+* Y.A.Fv (ev v)) : Prop where
  T_eq : Y.A.T = X.A.T
  emb_eq : ∀ x, Y.fm.emb 0 (eL x) = e (X.fm.emb 0 x)
  lat_iff : ∀ x, x ∈ (X.fm.lat 0).L ↔ eL x ∈ (Y.fm.lat 0).L
  ip_eq : ∀ φ ∈ X.fm.Fi 0, ∀ ψ ∈ X.fm.Fi 0, Y.fm.ipC 0 (e φ) (e ψ) = X.fm.ipC 0 φ ψ
  psi_eq : ∀ v a, Y.A.psiT (ev v) (eF v a) = X.A.psiT v a
  seen_eq : ∀ w, OverT X w → Y.fm.seenP w = X.fm.seenP w
  tau_eq : ∀ w, OverT X w → ∀ v, Y.fm.tauOf w (ev v) = X.fm.tauOf w v
  B_iff : ∀ w, OverT X w → X.fm.seenP w = true → ∀ v x, x ∈ X.fm.Bw 0 w v ↔ eL x ∈ Y.fm.Bw 0 w (ev v)
  U_eq : ∀ v, ∀ φ ∈ X.fm.Fi 0, e (Uop X 0 v φ) = Uop Y 0 (ev v) (e φ)
  D_eq : ∀ v, ∀ φ ∈ X.fm.Fi 0, e (Dop X 0 v φ) = Dop Y 0 (ev v) (e φ)
  dia_eq : ∀ v (a : (X.A.Fv v)ˣ), ∀ φ ∈ X.fm.Fi 0,
    e (dia X 0 v a φ) = dia Y 0 (ev v) (Units.map (eF v : X.A.Fv v →* Y.A.Fv (ev v)) a) (e φ)
def Shared (X Y : Ch D u) (e : Fn X 0 ≃ₗ[ℂ] Fn Y 0) (eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0) : Prop :=
  ∃ (ev : X.A.vT ≃ Y.A.vT) (eF : ∀ v, X.A.Fv v ≃+* Y.A.Fv (ev v)), SharedBy X Y e eL ev eF
theorem SharedBy.refl (X : Ch D u) : SharedBy X X (LinearEquiv.refl ℂ _) (LinearEquiv.refl _ _) (Equiv.refl _)
    (fun _ => RingEquiv.refl _) :=
  ⟨rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
namespace SharedBy
variable {Y : Ch D u} {e : Fn X 0 ≃ₗ[ℂ] Fn Y 0} {eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0}
  {ev : X.A.vT ≃ Y.A.vT} {eF : ∀ v, X.A.Fv v ≃+* Y.A.Fv (ev v)} (h : SharedBy X Y e eL ev eF)
include h
end SharedBy
def TwTie (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  Shared (own D u) (tw Tw u μ) (D.e0Tw u μ) (Tw.e0 u μ)
section Reformulated
variable (D u)
end Reformulated
example (w : D.what₂.places.Pl) (h : X.fm.seenP w = false) : ET X w = 0 := by simp [ET, h]
example (w : D.what₂.places.Pl) (h : X.fm.seenP w = false) (i : ℕ) : Uprod X i w = LinearMap.id := by
  simp [Uprod, VVT, h]
example (w : D.what₂.places.Pl) (hw : OverT X w) (e) (eL) :
    ¬ Shared X ⟨X.C, X.A, X.P, { X.fm with seenP := fun w => !X.fm.seenP w }⟩ e eL := by
  rintro ⟨_, _, h⟩
  have := h.seen_eq w hw
  simp at this
end GlobalTheory.LvT


