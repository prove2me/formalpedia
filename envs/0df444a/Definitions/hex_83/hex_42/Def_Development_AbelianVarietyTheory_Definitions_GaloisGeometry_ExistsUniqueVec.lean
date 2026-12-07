-- Prove2me | Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:26:01.155487+00:00
-- url     : https://prove2.me/theorems/834246d2-96e6-5d3d-aa11-248321fd58f6
-- title:
--   Exists Unique Vec
-- statement:
--   Definitions and structural lemmas for Exists Unique Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUniqueVec.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_ef.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_TensCastR
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_36.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjLToLiftReal
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestriction
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.MainNotions.N IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.RecTie Formalism.IndefR.principalLevelFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.NJoin
abbrev tensCast {E : Type} [Field E] [NumberField E] {F1 F2 : Subfield E} (h : F1 = F2) :
    FiniteAdeleRing (𝓞 F1) F1 ⊗[F1] E ≃+* E ⊗[F2] FiniteAdeleRing (𝓞 F2) F2 := Formalism.IndefR.principalLevelFrame.tensCastR h
abbrev StdFrame {D : D7} {V : HSp D} {n : ℕ} (hF : D.host.F = maximalRealSubfield D.host.E) (P : RowPsi V n) : Prop :=
  Formalism.IndefR.principalLevelFrame.StdPsi hF P
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure RealAt (D : D7) (cf : CharFrame D) (nch : NChoice D) (tp : TupTied D cf nch) : Type 1 where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  Pl0 : Type
  T : Type
  A : FamIn D.what₂.LL G Pl0 T D.R.m
  Ks : Type
  [fKs : Field Ks]
  [nKs : NumberField Ks]
  [aKs : Algebra Ks D.what₂.LL]
  R : RealDat D A Ks
  F : Face D A
  tupT : D.what₂.Tup → T
  hm : 0 < D.R.m
  hTop : TopMultH R
  hinj : ∀ i t, Function.Injective (R.extV i t)
  X0 : BaseLevelRowSide D
  Ish : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true
  I0 : RowIds X0.s (toChainReal R F tupT hm hTop) false
  IL : LiftIds (toLiftReal R F tupT hm hTop hinj)
  K : ColReal D
  Xd : DivX D
  E : EigIdx D Xd
  labPi : E.Pi → A.fam.base.Ix
  PY : RowPsi (Yc D 0) D.R.r
  PW : ∀ i, RowPsi (Wc D i) D.R.r
  eFT : D.what₂.FT ≃ FTR R.θ PY (R.MY 0) (fun b => levS _ (R.βY 0) (R.dat0 (R.levR F b)))
    (fun b => levChi _ (R.βY 0) (R.dat0 (R.levR F b))) (fun _ => R.e0)
  piOf : E.Pi → HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ
  ι : ∀ i, ↥(GfC (Yc D 0)) →* ↥(GfC (Wc D i))
  Tp : TupTied D R.C nch
  cfEq : R.C = cf
  tpEq : HEq Tp tp
  recR : RecReal R F tupT hm hTop hinj X0 Ish I0 IL K E labPi PY PW eFT piOf ι nch Tp
  given : GlobalTheory.LiftRows.Given R F
  full : R.FullP
attribute [instance] RealAt.grp RealAt.fin RealAt.fKs RealAt.nKs RealAt.aKs
variable {D : D7} {cf : CharFrame D} {nch : NChoice D} {tp : TupTied D cf nch} (X : RealAt D cf nch tp)
def RealAt.fn {μ : D.what₂.Tup} (hμ : Used0 D μ) (j : Fin D.R.m) (x : D.what₂.Mt μ (j.1 + 1)) :
    GA D (Vc D j) → (X.R.cV j).W := (X.IL.jMt μ hμ j x).1
def RealAt.rep (σ : D.what₂.FT) : NG.FinTyp D.host.E D.R.r := rowRepR X.R.θ (X.eFT σ)
structure Agree (M : MtFam D) (rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r) where
  hF : D.host.F = maximalRealSubfield D.host.E
  PV : ∀ j, RowPsi (Vc D j) D.R.nV
  stdV : ∀ j, StdFrame hF (PV j)
  stdW : ∀ j, StdFrame hF (X.PW j)
  a : Fin D.R.m → Formalism.AUTREP.GAf D.host.E D.R.nV
  rat : ∀ j h, h ∈ ReciprocityTheory.Aut.GQ D.host.E D.R.nV ↔
    ∃ γ ∈ Formalism.L2.Theta.GQ (Vc D j), finHom (Vc D j) γ = finHom (Vc D j) ((PV j).ψ ((a j)⁻¹ * h * a j))
  eW : ∀ μ, Used0 D μ → ∀ j : Fin D.R.m, (X.R.cV j).W ≃ₗ[ℂ] (M μ (j.1 + 1) (by omega) (by omega)).wt.W
  wt : ∀ μ hμ (j : Fin D.R.m) (h : ReciprocityTheory.Aut.GQ D.host.E D.R.nV), ∀ γ ∈ Formalism.L2.Theta.GQ (Vc D j),
    finHom (Vc D j) γ = finHom (Vc D j) ((PV j).ψ ((a j)⁻¹ * h * a j)) → ∀ v,
      eW μ hμ j ((X.R.cV j).ρ γ v) = (M μ (j.1 + 1) (by omega) (by omega)).wt.ρ h (eW μ hμ j v)
  real : ∀ μ hμ (j : Fin D.R.m) x h,
    (M μ (j.1 + 1) (by omega) (by omega)).real x h = eW μ hμ j (X.fn hμ j x ((PV j).ψ ((a j)⁻¹ * h)))
  rep_iso : RowRepTie rep X.R.θ X.PY (X.R.MY 0) (fun b => levS _ (X.R.βY 0) (X.R.dat0 (X.R.levR X.F b)))
    (fun b => levChi _ (X.R.βY 0) (X.R.dat0 (X.R.levR X.F b))) (fun _ => X.R.e0) X.eFT
def IsCanon {rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r} (j : Fin D.R.m) {j' : ℕ} (hj : j.1 + 1 = j')
    (Y : GlobalTheory.NPin.RowMod D rep j') : Prop :=
  ∃ (e : Y.A →ₗ[ℂ] Mult.MMap (X.R.MW j (sg0 D X.A))) (c : ℝ), Function.Injective e ∧ 0 < c ∧
    Y.C.map e = Minf X.R.θ (X.PW j) (X.R.MW j (sg0 D X.A)) ∧
    (∀ h x, e (Y.ρ h x) = actM (X.PW j) (X.R.MW j (sg0 D X.A)) h (e x)) ∧
    (∀ x ∈ Y.C, ∀ y ∈ Y.C, Y.B x y = (c : ℂ) * Mult.ipM (X.R.MW j (sg0 D X.A)) (X.R.νW j) (X.R.fdW j) (e x) (e y)) ∧
    ∀ y : D.what₂.Mj (j.1 + 1), PiTensorProduct.lift (e (Y.φ (hj ▸ y))) = (X.IL.jMj j y).1
def OnGood (i : D.nd.Loc) (p : ∀ (j : Fin D.R.m) (t : X.T), (X.R.HV j t).H → Prop) : Prop :=
  ∀ (hμ : Used0 D (D.nd.mu i)) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i), ∀ x ∈ ZgoodN D.nd D.naut i,
    ∀ f : D.what₂.Mt (D.nd.mu i) (j.1 + 1), (hj ▸ f : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) ∈ eigC D.nd D.naut i x →
      ∀ y, X.R.extV j (X.tupT (D.nd.mu i)) y = X.fn hμ j f → p j (X.tupT (D.nd.mu i)) y
def EigString (i : D.nd.Loc) : Prop :=
  OnGood X i fun j t y => y ≠ 0 → ∀ h, GlobalTheory.Hk3.IsOpsV X.R j t h →
    ∃ s, GlobalTheory.DownLift.HasString X.R j t s ∧ GlobalTheory.DownLift.IsEigV X.R j t h s y
def EigGood (i : D.nd.Loc) : Prop := OnGood X i fun j t y => GlobalTheory.DownLift.GoodVt X.R j t y
theorem used_mu (i : D.nd.Loc) : Used0 D (D.nd.mu i) :=
  Or.inr ⟨D.nd.w i, (D.nd.mu_w i).trans ((D.what₂.muAt_or _).resolve_left (D.nd.w_tw i)).symm⟩
theorem RealAt.existsUnique_vec {μ} (hμ : Used0 D μ) (j : Fin D.R.m) (f : D.what₂.Mt μ (j.1 + 1)) :
    ∃! y, X.R.extV j (X.tupT μ) y = X.fn hμ j f := by
  have h : ∃ y, X.R.extV j (X.tupT μ) y = X.fn hμ j f := (X.IL.jMt μ hμ j f).2.1
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy, fun z hz => X.hinj _ _ (hz.trans hy.symm)⟩
example {μ} (hμ : Used0 D μ) (j : Fin D.R.m) : X.fn hμ j 0 = 0 :=
  congrArg Subtype.val (map_zero (X.IL.jMt μ hμ j))
example (i : D.nd.Loc) (x) (hx : x ∈ ZgoodN D.nd D.naut i) : ¬ OnGood X i fun _ _ _ => False := fun h => by
  have hj := D.nd.j_range i
  let j : Fin D.R.m := ⟨D.nd.j i - 1, by omega⟩
  have e : j.1 + 1 = D.nd.j i := by show D.nd.j i - 1 + 1 = _; omega
  obtain ⟨y, hy, -⟩ := X.existsUnique_vec (used_mu i) j 0
  refine h (used_mu i) j e x hx 0 ?_ y hy
  have z : ∀ (k : ℕ) (e : j.1 + 1 = k), (e ▸ (0 : D.what₂.Mt (D.nd.mu i) (j.1 + 1)) : D.what₂.Mt (D.nd.mu i) k) = 0 := by
    intro k e
    subst e
    rfl
  rw [z]
  exact zero_mem _
example {M : MtFam D} {rep} (A : Agree X M rep) {μ} (hμ : Used0 D μ) (j : Fin D.R.m) (x) (h k) :
    (M μ (j.1 + 1) (by omega) (by omega)).real x (h * k) =
      A.eW μ hμ j (X.fn hμ j x ((A.PV j).ψ ((A.a j)⁻¹ * h) * (A.PV j).ψ k)) := by
  rw [A.real μ hμ, ← mul_assoc, map_mul]
end GlobalTheory.NJoin
end


