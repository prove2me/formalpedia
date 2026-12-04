-- Prove2me | Definitions.hex_14.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TrJetOfTrFlip
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TrJetOfTrFlip
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:15:01.711547+00:00
-- url     : https://prove2.me/theorems/142835cf-529c-5079-845b-0e5e6e57d4c5
-- title:
--   Tr Jet Of Tr Flip
-- statement:
--   Definitions and structural lemmas for Tr Jet Of Tr Flip, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TrJetOfTrFlip.lean

import Mathlib
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.SignedHC Formalism.L2.Ker Matrix MvPolynomial
namespace GlobalTheory.RowEx.Jet
section One
variable {D : D7}
variable (D) in

abbrev Raw (S T : HSp D) : Type := Finset (Pl D.host.E) × AE D × (WO S T → ℂ) × GA D S
abbrev Lat (V : HSp D) : Type := Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)
abbrev homO (S T : HSp D) (LS : Lat S) (LT : Lat T) : AddSubgroup (WO S T) := latO S T (LS : Set _) (LT : Set _) fun _ => True
def Ok (ov : Pl D.host.E → Prop) (S T : HSp D) (LS : Lat S) (LT : Lat T) (r : Raw D S T) : Prop :=
  (∀ w ∈ r.1, ov w) ∧ IsIdemSum r.2.1 r.1 ∧ IsSBHalf r.2.1 (homO S T LS LT) r.2.2.1 ∧
    (∃ c : AE D, mt _ r.2.2.2 = c • (1 : Matrix _ _ (AE D))) ∧
    ∃ (P' : Finset (Pl D.host.E)) (e' : AE D), IsIdemSum e' P' ∧ SuppAt e' _ r.2.2.2 ∧ ∀ w ∈ P',
      FractionalIdeal.count D.host.E w D.host.AA ≠ 0 ∨ FractionalIdeal.count D.host.E w D.host.AAbar ≠ 0
def raw {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {t : T} {p : Pair T} (d : FinDatum G t p) :
    Raw D (G.pS p) (G.pT p) := (d.P, d.e, d.fn, d.z)
def overPl (S0 : Finset (Pl D.host.F)) (Q : Finset (Pl D.host.E)) (w : Pl D.host.E) : Prop :=
  w.under (𝓞 D.host.F) ∈ S0 ∨ ∃ w' ∈ Q, w.under (𝓞 D.host.F) = w'.under (𝓞 D.host.F)
def datEquiv {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData L sc) (t : T) (p : Pair T) :
    FinDatum G t p ≃ Subtype (Ok (overPl G.pl.S0 (L.Q t)) (G.pS p) (G.pT p) (G.latS p) (G.latT p)) where
  toFun d := ⟨raw d, d.P_over, d.e_is, d.sb, d.z_cen, d.z_supp⟩
  invFun r := ⟨r.1.1, r.2.1, r.1.2.1, r.2.2.1, r.1.2.2.1, r.2.2.2.1, r.1.2.2.2, r.2.2.2.2.1, r.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable (D) in

structure Env where

  P : Finset (Pl D.host.E)

  ov : Pl D.host.E → Prop

  Vt : ℕ → HSp D

  Vr : ℕ → HSp D

  Λt : ∀ j, Lat (Vt j)

  Λr : ∀ i, Lat (Vr i)

  βt : ∀ j, GL (Fin (Vt j).rank) (Lev.EAf D)

  βr : ∀ i, GL (Fin (Vr i).rank) (Lev.EAf D)

  ht : ∀ (w : Pl D.host.E) j, j ≤ D.R.m → topRank (bareGrid w) j = (Vt j).rank

  hr : ∀ (w : Pl D.host.E) i, i ≤ D.R.m → (bareGrid w).rank (i, D.R.m) = (Vr i).rank

  dat : ∀ w : P, ColArgs (bareGrid w.1) → RowArgs (bareGrid w.1) → ℂ

  pr : ∀ w : P, ∀ j, 0 < j → j < D.R.m → Subgroup (GL (Fin (topRank (bareGrid w.1) j)) (Kw w.1))

  J : ∀ w : P, (bareGrid w.1).Level

  modulus : Ideal (𝓞 D.host.E)

  emb : GfC (Vr D.R.m) → GfC (Vt D.R.m)
namespace Env
variable (E : Env D)
abbrev Pure : Type := (∀ j : Fin D.R.m, Subtype (Ok E.ov (E.Vt j) (E.Vt (j + 1)) (E.Λt j) (E.Λt (j + 1)))) ×
  ∀ i : Fin D.R.m, Subtype (Ok E.ov (negSp (E.Vr (i + 1))) (E.Vr i) (E.Λr (i + 1)) (E.Λr i))
def colAt (w : Pl D.host.E) (x : ∀ j : Fin D.R.m, WO (E.Vt j) (E.Vt (j + 1))) : ColArgs (bareGrid w) := fun j =>
  if h : j < D.R.m then (((loc w (E.βt (j + 1)))⁻¹).val * Matrix.map (x ⟨j, h⟩) ((cpt w).comp (toEAf D)) *
    (loc w (E.βt j)).val).submatrix (Fin.cast (E.ht w _ h)) (Fin.cast (E.ht w _ h.le)) else 0
def rowAt (w : Pl D.host.E) (y : ∀ i : Fin D.R.m, WO (negSp (E.Vr (i + 1))) (E.Vr i)) : RowArgs (bareGrid w) := fun i =>
  if h : i < D.R.m then (((((loc w (E.βr i))⁻¹).val * Matrix.map (y ⟨i, h⟩) ((cpt w).comp (toEAf D)) *
    (loc w (E.βr (i + 1))).val).submatrix (Fin.cast (E.hr w _ h.le)) (Fin.cast (E.hr w _ h)))ᵀ)ᵀ else 0
def IsCos {m n : ℕ} (k : ℕ) (Λ : AddSubgroup (Mx D m n)) (e : AE D) (f : Mx D m n → ℂ) : Prop :=
  ∃ x₀, IsHalf e x₀ ∧ k • x₀ ∈ Λ ∧ f = (halfCoset e Λ k x₀).indicator 1
def CosExp (k : ℕ) (τ : E.Pure →₀ ℂ) : Prop :=
  0 < k ∧ (∃ e : AE D, IsIdemSum e E.P ∧
    (∀ d ∈ τ.support, (∀ j, (d.1 j).1.1 = E.P ∧ (d.1 j).1.2.1 = e ∧ (d.1 j).1.2.2.2 = 1) ∧
      ∀ i, (d.2 i).1.1 = E.P ∧ (d.2 i).1.2.1 = e ∧ (d.2 i).1.2.2.2 = 1) ∧
    ∀ (x : ∀ j : Fin D.R.m, WO (E.Vt j) (E.Vt (j + 1))) (y : ∀ i : Fin D.R.m, WO (negSp (E.Vr (i + 1))) (E.Vr i)),
      (∀ j, IsHalf e (x j)) → (∀ i, IsHalf e (y i)) →
      (τ.sum fun d c => c * (∏ j, (d.1 j).1.2.2.1 (x j)) * ∏ i, (d.2 i).1.2.2.1 (y i)) =
        ∏ w, E.dat w (E.colAt w x) (E.rowAt w y)) ∧
    ∀ d ∈ τ.support, (∀ j, IsCos k (homO _ _ (E.Λt _) (E.Λt _)) (d.1 j).1.2.1 (d.1 j).1.2.2.1) ∧
      ∀ i : Fin D.R.m, IsCos k (homO (negSp (E.Vr (i + 1))) (E.Vr i) (E.Λr _) (E.Λr _)) (d.2 i).1.2.1 (d.2 i).1.2.2.1
def levTop : ∀ j, j < D.R.m → Subgroup (GL (Fin (E.Vt j).rank) (Lev.EAf D))
  | 0, _ => congLev D.sp.cm (E.Vt 0).gram (E.Λt 0) E.modulus
  | j + 1, h => prodLev (E.βt (j + 1)) E.P (fun w => E.ht w _ h.le) fun w => E.pr w _ j.succ_pos h
def levRow (i : ℕ) (h : i ≤ D.R.m) : Subgroup (GL (Fin (E.Vr i).rank) (Lev.EAf D)) :=
  prodLev (E.βr i) E.P (fun w => E.hr w _ h) fun w => E.J w (i, D.R.m)
abbrev Classes : Type :=
  (∀ j : Fin D.R.m, FinCl _ (E.levTop j j.2)) × ∀ i : Fin (D.R.m + 1), FinCl _ (E.levRow i (Nat.le_of_lt_succ i.2))
def ptRow (c : E.Classes) (i : ℕ) : GfC (E.Vr i) := if h : i < D.R.m + 1 then (c.2 ⟨i, h⟩).out else 1
def ptTop (c : E.Classes) : ∀ j, GfC (E.Vt j) :=
  Function.update (fun j => if h : j < D.R.m then (c.1 ⟨j, h⟩).out else 1) D.R.m (E.emb (E.ptRow c D.R.m))
abbrev KT : Type := ∀ j, Raw D (E.Vt j) (E.Vt (j + 1)) → GfC (E.Vt j) → GfC (E.Vt (j + 1)) → Prop
abbrev KR : Type := ∀ i, Raw D (negSp (E.Vr (i + 1))) (E.Vr i) → GfC (E.Vr i) → GfC (E.Vr (i + 1)) → Prop
def Jets (a : E.KT) (b : E.KR) : Prop :=
  ∀ τ, E.CosExp (sInf {k | ∃ τ, E.CosExp k τ}) τ → ∀ d ∈ τ.support, ∀ c : E.Classes,
    (∀ j : Fin D.R.m, a j (d.1 j).1 (E.ptTop c j) (E.ptTop c (j + 1))) ∧
      ∀ i : Fin D.R.m, b i (d.2 i).1 (E.ptRow c i) (E.ptRow c (i + 1))
end Env
variable {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
  (S : GridChoice W U) (t : T) (Φ : G.Datum) (β : CosFam G t)
def envOf : Env D where
  P := locPl G t
  ov := overPl G.pl.S0 (L.Q t)
  Vt j := G.V (.top j)
  Vr i := G.V (.grid i D.R.m)
  Λt j := G.Λ (.top j)
  Λr i := G.Λ (.grid i D.R.m)
  βt := S.βp
  βr i := S.B.β i D.R.m
  ht w _ h := topRank_eq G t w h
  hr w i h := rank_vertex G t w (X := (i, D.R.m)) ⟨h, le_rfl⟩
  dat w := (S.term t Φ β w).datum
  pr w := (S.term t Φ β w).pr
  J w := givenLevel G t w
  modulus := G.modul
  emb := finEmb G.sp.topDec
def pureEquiv : PureDat G t ≃ (envOf S t Φ β).Pure :=
  (Equiv.piCongrRight fun j : Fin D.R.m => datEquiv G t (.top t j)).prodCongr
    (Equiv.piCongrRight fun i : Fin D.R.m => datEquiv G t (.chi i D.R.m))
end One
section Ker
variable {D : D7}
def IsTh (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (LS : Lat S) (LT : Lat T) (f₀ : WO S T → ℂ) (r : Raw D S T)
    (f : WO S T → ℂ) : Prop :=
  AllSome (fun M : (WO S T → ℂ) →ₗ[ℂ] WO S T → ℂ =>
    (∀ Φ, IsSBHalf r.2.1 (homO S T LS LT) Φ → ∀ x, IsHalf r.2.1 x → (M fun t => Φ (t + x)) = heisO ψ S T x (M Φ)) ∧
    (∀ Φ, IsSBHalf r.2.1 (homO S T LS LT) Φ → ∀ y, IsHalf (cA D r.2.1) y →
      (M fun t => ψ (symplO S T t y) * Φ t) = heisO ψ S T y (M Φ)) ∧
    M ((1 : ℂ) • halfInd r.2.1 (homO S T LS LT)) = f₀) fun M => f = M r.2.2.1
def KerIn {K : Type} [Field K] (σ : K →+* ℂ) (S T : HSp D) {a b : ℕ} (lam : D.what₂.Tau → DomWeight a)
    (lam' : D.what₂.Tau → DomWeight b) (fv : DVar D.what₂.Tau a b → FVar D T.rank S.rank) (op : ℂ →+* ℂ)
    (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (fS : GL (Fin S.rank) D.host.E) (fT : GL (Fin T.rank) D.host.E) (vac : WO S T → ℂ) (c0 : ℂˣ) (δ : ℂ) (r : Raw D S T)
    (g : GA D S) (h : GA D T) : Prop :=
  ∀ x y, LinearMap.toMatrix (bVV ℂ lam) (bVV ℂ lam')
    ((((c0⁻¹ : ℂˣ) : ℂ) * ∏ τ, op ((1 : D.what₂.Tau → ℂ) τ / period δ τ) ^ ∑ i, (lam' τ).natW i) •
      jetOp lam lam' (fun k => thetaKO om g h (pureTensorO ψ θ S T sS sT (fun τ => fS.1.map (tauE D τ))
        (fun τ => fT.1.map (tauE D τ)) (om (r.2.2.2, 1) (Classical.epsilon (IsTh ψ S T (colLat fS) (colLat fT) vac r)))
        (monomial (k.mapDomain fv) 1))) fun τ => if h : a - 1 < b then (lam' τ).natW ⟨_, h⟩ else 0) x y ∈ Set.range σ
def KerTop {K : Type} [Field K] (σ : K →+* ℂ) (c : ℝ) (j : ℕ) (A B : HSp D)
    (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (sA : D.what₂.Tau → Matrix (Fin A.rank) (Fin A.rank) ℂ)
    (sB : D.what₂.Tau → Matrix (Fin B.rank) (Fin B.rank) ℂ) (om : GA D A × GA D B →* Module.End ℂ (WO A B → ℂ))
    (fA : GL (Fin A.rank) D.host.E) (fB : GL (Fin B.rank) D.host.E) (uA : GA D A) (uB : GA D B)
    (vac : WO A B → ℂ) (c0 : ℂˣ) (δ : ℂ) (r : Raw D A B) (x : GfC A) (y : GfC B) : Prop :=
  KerIn σ A B (fun τ => wtOf A.rank (entries (Node.par D c (.top j) τ)))
    (fun τ => wtOf B.rank (entries (Node.par D c (.top (j + 1)) τ))) id (RingHom.id ℂ) ψ θ sA sB om fA fB vac c0 δ r
    (x.1 * uA) (y.1 * uB)
def KerRow {K : Type} [Field K] (σ : K →+* ℂ) (c : ℝ) (i : ℕ) (A B : HSp D)
    (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (sA : D.what₂.Tau → Matrix (Fin A.rank) (Fin A.rank) ℂ)
    (sB : D.what₂.Tau → Matrix (Fin B.rank) (Fin B.rank) ℂ)
    (om : GA D (negSp B) × GA D A →* Module.End ℂ (WO (negSp B) A → ℂ))
    (fA : GL (Fin A.rank) D.host.E) (fB : GL (Fin B.rank) D.host.E) (uA : GA D A) (uB : GA D B)
    (vac : WO (negSp B) A → ℂ) (c0 : ℂˣ) (δ : ℂ) (r : Raw D (negSp B) A) (x : GfC A) (y : GfC B) : Prop :=
  KerIn σ (negSp B) A (fun τ => (wtOf A.rank (entries (Node.par D c (.grid i D.R.m) τ))).dual)
    (fun τ => (wtOf B.rank (entries (Node.par D c (.grid (i + 1) D.R.m) τ))).dual) (fun k => (k.1, k.2.2, k.2.1))
    (starRingEnd ℂ) ψ θ (fun τ => -sB τ) sA om fB fA vac c0 δ r (negGA B (y.1 * uB)) (x.1 * uA)
variable {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
  {K : Type} [Field K] (σ : K →+* ℂ) (S : GridChoice W U) (t : T)
def topOf (j : ℕ) : Raw D (G.V (.top j)) (G.V (.top (j + 1))) → GfC (G.V (.top j)) → GfC (G.V (.top (j + 1))) → Prop :=
  KerTop σ sc.cGap j _ _ W.ψ W.θ (W.cart (.top j)) (W.cart (.top (j + 1))) (W.om (.top t j)) (S.N.fr (.top j))
    (S.N.fr (.top (j + 1))) (S.N.u (.top j)).1 (S.N.u (.top (j + 1))).1 (S.Z.vac (.top t j)) (S.Z.c0 (.top t j)) S.Z.δ
def rowOf (i : ℕ) : Raw D (negSp (G.V (.grid (i + 1) D.R.m))) (G.V (.grid i D.R.m)) → GfC (G.V (.grid i D.R.m)) →
    GfC (G.V (.grid (i + 1) D.R.m)) → Prop :=
  KerRow σ sc.cGap i _ _ W.ψ W.θ (W.cart (.grid i D.R.m)) (W.cart (.grid (i + 1) D.R.m)) (W.om (.chi i D.R.m))
    (S.N.fr (.grid i D.R.m)) (S.N.fr (.grid (i + 1) D.R.m)) (S.N.u (.grid i D.R.m)).1 (S.N.u (.grid (i + 1) D.R.m)).1
    (S.Z.vac (.chi i D.R.m)) (S.Z.c0 (.chi i D.R.m)) S.Z.δ
end Ker
section Two
variable {X X' : Stages}
variable {T T' : Type} {L : LevCh X.toD7 T} {L' : LevCh X'.toD7 T'} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc}
  {G' : GridData L' sc} {W : G.Weil} {W' : G'.Weil}
end Two
end GlobalTheory.RowEx.Jet
end


