-- Prove2me | Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:29:59.282932+00:00
-- url     : https://prove2.me/theorems/ba65f0cb-540e-5823-98dd-69426a0d99bb
-- title:
--   Adelic Data Row Measure Scale Trivial Tuple
-- statement:
--   Definitions and structural lemmas for Adelic Data Row Measure Scale Trivial Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AdelicDataRowMeasureScaleTrivialTuple.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_4a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctions
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev InfF (D : D7) : Type := D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)
abbrev IdC (D : D7) : Type := (AE D)ˣ →* Circle
def IsHC (D : D7) (χ : IdC D) : Prop := IsHeckeChar D χ ∧ ∀ τ, ∃ a, HasInfExp D χ τ a
def AFs (θ : InfF D) (V : HSp D) : Submodule ℂ (GA D V → ℂ) := Submodule.span ℂ {φ | IsAutFunSm θ V φ}
def IsCuspForm (θ : InfF D) (V : HSp D) (φ : GA D V → ℂ) : Prop := IsAutFunSm θ V φ ∧ IsCuspFun V φ
def CuspS (θ : InfF D) (V : HSp D) : Submodule ℂ (GA D V → ℂ) := Submodule.span ℂ {φ | IsCuspForm θ V φ}
def TypS (θ : InfF D) (V : HSp D) (P : D.what₂.Tau → SPar) : Submodule ℂ (GA D V → ℂ) :=
  Submodule.span ℂ {φ | IsAutFunSm θ V φ ∧ ∀ τ, IsTypeAt θ V τ (P τ) φ}
def ThS (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) : Submodule ℂ (WA V W → ℂ) :=
  Submodule.span ℂ {f | IsThetaFun ψ V W f}
def thCoef (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (μ : Measure (WA V W)) (𝓕 : Set (WA V W)) (f : WA V W → ℂ)
    (u : WA V W) : ℂ := ∫ w in 𝓕, Heisenberg₂ ψ V W u f w * star (f w) ∂μ
def IsPureAt (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (e : AE D) (f : WA V W → ℂ) : Prop :=
  AllSome (fun m : Measure (WA V W) × Set (WA V W) => m.1.IsAddHaarMeasure ∧ IsAddFundamentalDomain (ratL V W) m.2 m.1)
    fun m => (∀ u, IntegrableOn (fun w => Heisenberg₂ ψ V W u f w * star (f w)) m.2 m.1) ∧
      ∀ x y : WA V W, (∀ i j, e * x i j = x i j) → (∀ i j, e * y i j = 0) →
        thCoef ψ V W m.1 m.2 f (x + y) * thCoef ψ V W m.1 m.2 f 0 = thCoef ψ V W m.1 m.2 f x * thCoef ψ V W m.1 m.2 f y
def IsPureFun (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (f : WA V W → ℂ) : Prop :=
  (∀ v, IsPureAt ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.idemFin D v) f) ∧ ∀ v, IsPureAt ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.idemInf D v) f
abbrev CptF (V : HSp D) : Type :=
  ∀ τ : D.what₂.Tau, Matrix (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) (Fin V.rank) ℂ
structure OrthDec (D : D7) where

  cpt : ∀ V : HSp D, CptF V
  cpt_gram : ∀ V : HSp D, V.SigOK → ∀ τ,
    (cpt V τ)ᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * cpt V τ = gramAt D V τ

  bas : ∀ V : HSp D, Matrix (Fin V.rank) (Fin V.rank) D.host.E
  bas_unit : ∀ V : HSp D, V.SigOK → IsUnit (bas V).det
  bas_orth : ∀ V : HSp D, V.SigOK → ∀ i j, i ≠ j →
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (bas V) * V.gram * bas V) i j = 0
  cpt_bas : ∀ V : HSp D, V.SigOK → ∀ τ a i j,
    (cpt V τ * (bas V).map (tauE D τ)) a i ≠ 0 → (cpt V τ * (bas V).map (tauE D τ)) a j ≠ 0 → i = j
def OrthEx (D : D7) : Prop := ∀ V : HSp D, V.SigOK → ∃ (A : CptF V) (Q : Matrix (Fin V.rank) (Fin V.rank) D.host.E),
  (∀ τ, (A τ)ᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A τ = gramAt D V τ) ∧ IsUnit Q.det ∧
  (∀ i j, i ≠ j → (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) Q * V.gram * Q) i j = 0) ∧
  ∀ τ a i j, (A τ * Q.map (tauE D τ)) a i ≠ 0 → (A τ * Q.map (tauE D τ)) a j ≠ 0 → i = j
def KfinS (ψ : AddChar (AF D.host.F) ℂ) (θ : InfF D) (Dc : OrthDec D) (V W : HSp D) : Submodule ℂ (ThS ψ V W) :=
  Submodule.span ℂ {Φ | IsPolFock ψ θ V W (Dc.cpt V) (Dc.cpt W) Φ.1}
def admitted (V W : HSp D) (χ χ' : IdC D) : Prop :=
  V.rank ≠ W.rank ∧ IsHC D χ ∧ IsHC D χ' ∧ ResEta D χ V.rank ∧ ResEta D χ' W.rank
structure IsWeilOn (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χ χ' : IdC D)
    (om : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)) : Prop where
  Heisenberg₂ : ∀ g h w₀ (Φ Φ' : ThS ψ V W), Φ'.1 = Heisenberg₂ ψ V W w₀ Φ.1 →
    (om (g, h) Φ').1 = Formalism.L2.Theta.Heisenberg₂ ψ V W (actHom V W g h w₀) (om (g, h) Φ).1
  aut : ∀ γ ∈ GQ V, ∀ γ' ∈ GQ W, ∀ Φ : ThS ψ V W, (om (γ, γ') Φ).1 0 = Φ.1 0
  cont : ∀ (Φ : ThS ψ V W) w, Continuous fun p : GA D V × GA D W => (om p Φ).1 w
  unit : ∀ (μ : Measure (WA V W)) (𝓕 : Set (WA V W)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL V W) 𝓕 μ →
    ∀ p (Φ : ThS ψ V W), ∫ w in 𝓕, ‖(om p Φ).1 w‖ ^ 2 ∂μ = ∫ w in 𝓕, ‖Φ.1 w‖ ^ 2 ∂μ
  split : ∀ e, IsSplitIdem D e → ∀ g h, SuppAt e V g → SuppAt e W h → ∀ x y, IsDetAt e V g x → IsDetAt e W h y →
    ∃ r : ℝ, 0 < r ∧ ∀ ℓ : ThS ψ V W →ₗ[ℂ] ℂ,
      (∀ u : WA V W, (∀ i j, cA D e * u i j = u i j) → ∀ Φ Φ' : ThS ψ V W,
        Φ'.1 = Formalism.L2.Theta.Heisenberg₂ ψ V W u Φ.1 → ℓ Φ' = ℓ Φ) →
      ∀ Φ, ℓ (om (g, h) Φ) = (r : ℂ) * (splitFac V W χ χ' x y : ℂ) * ℓ Φ
structure WeilCore (D : D7) (ψ : AddChar (AF D.host.F) ℂ) where
  om : ∀ V W : HSp D, IdC D → IdC D → (GA D V × GA D W →* Module.End ℂ (ThS ψ V W))
  weil : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → IsWeilOn ψ V W χ χ' (om V W χ χ')
structure WeilCore.Rules {ψ : AddChar (AF D.host.F) ℂ} (Wc : WeilCore D ψ) : Prop where

  twW : ∀ (V W : HSp D) χ χ' ν, admitted V W χ χ' → IsHC D ν → ResEta D ν 0 → ∀ g h x, IsDetRoot V g x →
    Wc.om V W χ (χ' * ν) (g, h) =
      (((if V.rank < W.rank then (ν x)⁻¹ else ν x : Circle)) : ℂ) • Wc.om V W χ χ' (g, h)

  twV : ∀ (V W : HSp D) χ χ' ν, admitted V W χ χ' → IsHC D ν → ResEta D ν 0 → ∀ g h x, IsDetRoot W h x →
    Wc.om V W (χ * ν) χ' (g, h) =
      (((if V.rank < W.rank then ν x else (ν x)⁻¹ : Circle)) : ℂ) • Wc.om V W χ χ' (g, h)

  om_swap : ∀ (V W : HSp D) χ χ', admitted V W χ χ' →
    ∀ g h (Φ : ThS ψ V W) (Φ' : ThS ψ W V), (∀ x : WA V W, Φ'.1 x.transpose = Φ.1 x) →
      ∀ x : WA V W, (Wc.om W V χ' χ (h, g) Φ').1 x.transpose = (Wc.om V W χ χ' (g, h) Φ).1 x

  om_unr : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → ∀ S, UnramOutside D χ S → UnramOutside D χ' S →
    ∀ k ∈ KsphC V S, ∀ k' ∈ KsphC W S, ∀ Φ : ThS ψ V W,
      (∀ u ∈ latVWS V W S, Heisenberg₂ ψ V W u Φ.1 = Φ.1) → Wc.om V W χ χ' (k, k') Φ = Φ
structure WeilFun (D : D7) (ψ : AddChar (AF D.host.F) ℂ) where
  om : ∀ V W : HSp D, IdC D → IdC D → (GA D V × GA D W →* Module.End ℂ (ThS ψ V W))
  om_heis : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → ∀ g h w₀ (Φ Φ' : ThS ψ V W), Φ'.1 = Heisenberg₂ ψ V W w₀ Φ.1 →
    (om V W χ χ' (g, h) Φ').1 = Heisenberg₂ ψ V W (actHom V W g h w₀) (om V W χ χ' (g, h) Φ).1
  om_aut : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → ∀ γ ∈ GQ V, ∀ γ' ∈ GQ W, ∀ Φ : ThS ψ V W,
    (om V W χ χ' (γ, γ') Φ).1 0 = Φ.1 0
  om_cont : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → ∀ (Φ : ThS ψ V W) w,
    Continuous fun p : GA D V × GA D W => (om V W χ χ' p Φ).1 w
  om_unit : ∀ (V W : HSp D) χ χ', admitted V W χ χ' →
    ∀ (μ : Measure (WA V W)) (𝓕 : Set (WA V W)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL V W) 𝓕 μ →
    ∀ p (Φ : ThS ψ V W), ∫ w in 𝓕, ‖(om V W χ χ' p Φ).1 w‖ ^ 2 ∂μ = ∫ w in 𝓕, ‖Φ.1 w‖ ^ 2 ∂μ
  om_split : ∀ (V W : HSp D) χ χ', admitted V W χ χ' →
    ∀ e, IsSplitIdem D e → ∀ g h, SuppAt e V g → SuppAt e W h → ∀ x y, IsDetAt e V g x → IsDetAt e W h y →
    ∃ r : ℝ, 0 < r ∧ ∀ ℓ : ThS ψ V W →ₗ[ℂ] ℂ,
      (∀ u : WA V W, (∀ i j, cA D e * u i j = u i j) → ∀ Φ Φ' : ThS ψ V W, Φ'.1 = Heisenberg₂ ψ V W u Φ.1 → ℓ Φ' = ℓ Φ) →
      ∀ Φ, ℓ (om V W χ χ' (g, h) Φ) = (r : ℂ) * (splitFac V W χ χ' x y : ℂ) * ℓ Φ
  twW : ∀ (V W : HSp D) χ χ' ν, admitted V W χ χ' → IsHC D ν → ResEta D ν 0 → ∀ g h x, IsDetRoot V g x →
    om V W χ (χ' * ν) (g, h) =
      (((if V.rank < W.rank then (ν x)⁻¹ else ν x : Circle)) : ℂ) • om V W χ χ' (g, h)
  twV : ∀ (V W : HSp D) χ χ' ν, admitted V W χ χ' → IsHC D ν → ResEta D ν 0 → ∀ g h x, IsDetRoot W h x →
    om V W (χ * ν) χ' (g, h) =
      (((if V.rank < W.rank then ν x else (ν x)⁻¹ : Circle)) : ℂ) • om V W χ χ' (g, h)
  om_swap : ∀ (V W : HSp D) χ χ', admitted V W χ χ' →
    ∀ g h (Φ : ThS ψ V W) (Φ' : ThS ψ W V), (∀ x : WA V W, Φ'.1 x.transpose = Φ.1 x) →
      ∀ x : WA V W, (om W V χ' χ (h, g) Φ').1 x.transpose = (om V W χ χ' (g, h) Φ).1 x
  om_unr : ∀ (V W : HSp D) χ χ', admitted V W χ χ' → ∀ S, UnramOutside D χ S → UnramOutside D χ' S →
    ∀ k ∈ KsphC V S, ∀ k' ∈ KsphC W S, ∀ Φ : ThS ψ V W,
      (∀ u ∈ latVWS V W S, Heisenberg₂ ψ V W u Φ.1 = Φ.1) → om V W χ χ' (k, k') Φ = Φ
def WeilCore.toFun {ψ : AddChar (AF D.host.F) ℂ} (Wc : WeilCore D ψ) (h : Wc.Rules) : WeilFun D ψ where
  om := Wc.om
  om_heis V W χ χ' ha := (Wc.weil V W χ χ' ha).Heisenberg₂
  om_aut V W χ χ' ha := (Wc.weil V W χ χ' ha).aut
  om_cont V W χ χ' ha := (Wc.weil V W χ χ' ha).cont
  om_unit V W χ χ' ha := (Wc.weil V W χ χ' ha).unit
  om_split V W χ χ' ha := (Wc.weil V W χ χ' ha).split
  twW := h.twW
  twV := h.twV
  om_swap := h.om_swap
  om_unr := h.om_unr
namespace WeilFun
variable {ψ : AddChar (AF D.host.F) ℂ} (Wf : WeilFun D ψ)
def core : WeilCore D ψ :=
  ⟨Wf.om, fun V W χ χ' ha => ⟨Wf.om_heis V W χ χ' ha, Wf.om_aut V W χ χ' ha, Wf.om_cont V W χ χ' ha,
    Wf.om_unit V W χ χ' ha, Wf.om_split V W χ χ' ha⟩⟩
def ker (V W : HSp D) (χ χ' : IdC D) (Φ : ThS ψ V W) (g : GA D V) (h : GA D W) : ℂ := (Wf.om V W χ χ' (g, h) Φ).1 0
end WeilFun
structure Tow (D : D7) where
  Xs : ℕ → ℕ → HSp D
  Xs_rank : ∀ t j, j ≤ D.R.m → (Xs t j).rank = D.R.k + j * (t + 1)
  Xs_sig : ∀ t j, j ≤ D.R.m → (Xs t j).SigOK ∧ (Xs t j).IsPosDef
  Ys : ℕ → ℕ → HSp D
  Ys_rank : ∀ t j, j ≤ D.R.m → (Ys t j).rank = D.R.r + j * t
  Ys_sig : ∀ t j, j ≤ D.R.m → (Ys t j).SigOK ∧
    ∀ τ, (Ys t j).sig τ = (D.R.r + j * t - (D.R.m - j) / 2, (D.R.m - j) / 2)
  iXYs : ∀ t j, (Xs t j).V →ₗ[D.host.E] (Ys t j).V
  iXYs_isom : ∀ t j, j < D.R.m → HSpace.IsIsomEmb (Xs t j) (Ys t j) (iXYs t j)
  iYXm : ∀ t, (Ys t D.R.m).V →ₗ[D.host.E] (Xs t D.R.m).V
  iYXm_isom : ∀ t, HSpace.IsIsomEmb (Ys t D.R.m) (Xs t D.R.m) (iYXm t)
  YsLow : ℕ → ℕ → ℕ → HSp D
  YsLow_zero : ∀ t j, YsLow t j 0 = Ys t j
  YsLow_witt : ∀ t j i, (∃ C : Matrix (Fin (Ys t j).rank) (Fin i) D.host.E, IsIsoSub (Ys t j) C) →
    IsWittLower (Ys t j) (YsLow t j i) i ∧ (YsLow t j i).SigOK
  Xs_rec : ∀ j, j ≤ D.R.m → Xs D.R.t j = D.sp.X j
  Ys_rec : ∀ j, j ≤ D.R.m → Ys D.R.t j = D.sp.Y j
  iXYs_rec : ∀ j, j < D.R.m → HEq (iXYs D.R.t j) (D.sp.iXY j)
  iYXm_rec : HEq (iYXm D.R.t) (D.sp.iX'.comp D.sp.eYm.symm.toLinearMap)
def WittLowEx (D : D7) : Prop := ∀ (V : HSp D) (i : ℕ), (∃ C : Matrix (Fin V.rank) (Fin i) D.host.E, IsIsoSub V C) →
  ∃ V' : HSp D, IsWittLower V V' i ∧ V'.SigOK
structure RealMeas (D : D7) where
  petR : ℕ → ℕ → ℝ
  petR_pos : ∀ p q, 0 < petR p q
  petR_def : ∀ N, petR N 0 = 1 ∧ petR 0 N = 1
  petR_minf : ∀ p q, 0 < p → 0 < q → OmegaDensity (ENNReal.ofReal (petR p q) • D.cd.cd p q) (minfDensity (p + q))
def memberBes (D : D7) (u : D.what₂.Word) : BesDat (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) :=
  GlobalTheory.BesselCompare.toBes (GlobalTheory.IndefiniteRowSideFullHecke.BesselData.memberDatum D u)
def PlaceOver (D : D7) (ε : AE D) (𝔭 : Ideal (𝓞 D.host.K)) : Prop :=
  ∀ π ∈ 𝔭, π ≠ 0 → GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PlaceDivides D ε (algebraMap (𝓞 D.host.K) (𝓞 D.host.E) π)
structure Pos1 (D : D7) where
  piT : D.what₂.Word → 𝓞 D.host.E
  piT_norm : ∀ u, GlobalTheory.IndefiniteRowSideFullHecke.BesselData.IsNormGen D (piT u) (D.mem u).A.T
  gP : Fin 2 → Ideal (𝓞 D.host.K)
  gP_prime : ∀ i, (gP i).IsPrime
  gP_over : ∀ i, (D.host.g i : 𝓞 D.host.K) ∈ gP i
  dat : D.what₂.Word → GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0)
  dat_bes : ∀ u, (dat u).bes = GlobalTheory.IndefiniteRowSideFullHecke.BesselData.memberDatum D u
  dat_p : ∀ u a, (dat u).p a = 1
  dat_places : ∀ u ε, IsSplitIdem D ε →
    ((∃ a, (dat u).ε a = ε) ↔ (GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PlaceDivides D ε (piT u) ∨ ∃ i, PlaceOver D ε (gP i)))
structure RecFun (D : D7) (θ : InfF D) (ψ : AddChar (AF D.host.F) ℂ) where
  chr : D.what₂.Tup → ℕ → IdC D
  chr_hc : ∀ μ j, IsHC D (chr μ j)
  chr_inf : ∀ μ (j : Fin D.R.m) τ, HasInfExp D (chr μ (j.1 + 1)) τ (-(D.hc τ).e j)
  chr_res : ∀ μ j, 1 ≤ j → j ≤ D.R.m → ResEta D (chr μ j) 0
  eta : IdC D
  eta_hc : IsHeckeChar D eta
  eta_inf : ∀ τ, HasInfExp D eta τ (1 / 2)
  eta_res : ResEta D eta 1
  eta_unr : UnramEverywhere D eta
  col : ∀ (u : D.what₂.Word) (_μ : D.what₂.Tup) (j : ℕ), D.what₂.Mu u →ₗ[ℂ] CuspS θ (D.sp.X j)
  row : ∀ (μ : D.what₂.Tup) (j : ℕ), D.what₂.Mult μ j →ₗ[ℂ] CuspS θ (D.sp.Y j)
  Phi : ∀ (_μ : D.what₂.Tup) (j : ℕ), ThS ψ (D.sp.Y (j + 1)) (D.sp.Y j)
  Phi_ne : IsStdChar D ψ (-1) → ∀ μ j, j < D.R.m → Phi μ j ≠ 0
  mY : D.what₂.Tup → ℕ → ℝ
  mY_pos : ∀ μ j, 0 < mY μ j
  adelicDataRowMeasureScale_trivialTuple : ∀ j, mY D.what₂.mu0 j = 1
  mY_zero : ∀ μ, mY μ 0 = 1
  petF : HSp D → ℝ
  petF_pos : ∀ V, 0 < petF V
  meas : RealMeas D
  dec : OrthDec D
  per1 : Pos1 D
namespace RecFun
variable {θ : InfF D} {ψ : AddChar (AF D.host.F) ℂ} (Rc : RecFun D θ ψ)
def posSym (_ : RecFun D θ ψ) (u : D.what₂.Word) : BesDat (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) := memberBes D u
def pos1 (_ : RecFun D θ ψ) (u : D.what₂.Word) : BesDat (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) := memberBes D u
def petC (V : HSp D) : ℝ := petCOf D Rc.petF Rc.meas.petR V
def carY (μ : D.what₂.Tup) (s i : ℕ) : IdC D := if Even i then Rc.chr μ s * Rc.eta⁻¹ else Rc.chr μ s
def RowIsom : Prop := ∀ μ j, j ≤ D.R.m → ∀ x y : D.what₂.Mult μ j,
  GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y j) (Rc.mY μ j * Rc.petC (D.sp.Y j))
    (fun h => star ((Rc.row μ j x).1 h) * (Rc.row μ j y).1 h) (inner ℂ x y)
def IoTie (Wf : WeilFun D ψ) : Prop := ∀ μ j, j < D.R.m → ∀ y : D.what₂.Mult μ (j + 1), ∃ L : GA D (D.sp.Y j) → ℂ,
  (∀ g, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y (j + 1)) (Rc.mY μ (j + 1) * Rc.petC (D.sp.Y (j + 1)))
    (fun h => Wf.ker _ _ (Rc.carY μ (j + 1) (j + 1)) (Rc.carY μ (j + 1) j) (Rc.Phi μ j) h g * (Rc.row μ (j + 1) y).1 h)
    (L g)) ∧
  ∀ x : D.what₂.Mult μ j, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y j) (Rc.mY μ j * Rc.petC (D.sp.Y j))
    (fun g => star (L g) * (Rc.row μ j x).1 g) (inner ℂ (D.what₂.io μ j y) x)
def TopTie : Prop := ∀ u μ (φ : D.what₂.Mu u) (F : D.what₂.Amb μ) (s : GA D (D.sp.Y D.R.m) → GA D (D.sp.X D.R.m)),
  (∀ h, EmbRel (D.sp.X D.R.m) (D.sp.Y D.R.m) (D.sp.iX'.comp D.sp.eYm.symm.toLinearMap) (s h) h) →
  GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y D.R.m) (Rc.mY μ D.R.m * Rc.petC (D.sp.Y D.R.m))
    (fun h => (Rc.col u μ D.R.m φ).1 (s h) * (Rc.row μ D.R.m ((D.what₂.multTop μ).symm F)).1 h) (D.what₂.perCol u μ φ F)
structure OfRecord (Wf : WeilFun D ψ) : Prop where
  rowIsom : Rc.RowIsom
  io : Rc.IoTie Wf
  top : Rc.TopTie
  col_inj : ∀ u μ, Function.Injective (Rc.col u μ 0)
  phi_pure : ∀ μ j, j < D.R.m → IsPureFun ψ _ _ (Rc.Phi μ j).1
  phi_pol : ∀ μ j, j < D.R.m → IsPolFock ψ θ _ _ (Rc.dec.cpt _) (Rc.dec.cpt _) (Rc.Phi μ j).1
end RecFun
def EtaEx (D : D7) : Prop :=
  ∃ η : IdC D, IsHeckeChar D η ∧ (∀ τ, HasInfExp D η τ (1 / 2)) ∧ ResEta D η 1 ∧ UnramEverywhere D η
def VacEx (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) → ∀ (Dc : OrthDec D) (V W : HSp D),
  V.rank ≠ W.rank → V.SigOK → W.SigOK →
    ∃ Φ : ThS ψ V W, Φ ≠ 0 ∧ IsPureFun ψ V W Φ.1 ∧ IsPolFock ψ θ V W (Dc.cpt V) (Dc.cpt W) Φ.1
def ChrEx (D : D7) : Prop :=
  ∀ j : Fin D.R.m, ∃ χ : IdC D, IsHeckeChar D χ ∧ (∀ τ, HasInfExp D χ τ (-(D.hc τ).e j)) ∧ ResEta D χ 0
def BesGlob {X : ThetaX D} (T : ThetaTied D X) (ψ : AddChar (AF D.host.F) ℂ) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
    (d : BesDat A B ι) (p : X.Pos A B ι) : Prop :=
  ∀ σ μ 𝓕, IsVolPair D A μ 𝓕 → ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) →
    ∀ (φ : X.AF A) (F : X.cusp B), IsAniso A ∨ φ ∈ X.cusp A →
      GlobalTheory.BesselCompare.ClauseFlag ψ d μ 𝓕 s (T.ev A φ) (T.ev B (F : X.AF B)) (T.petC A) (X.Bper A B ι p σ φ F)
structure Realises {θ : InfF D} {X : ThetaX D} {T : ThetaTied D X} {W : WeilTied D X T} (B : BesselTied D X T W)
    (Wf : WeilFun D W.ψ) (Tw : Tow D) (Rc : RecFun D θ W.ψ) : Prop where
  inf : IsInfFam θ

  forms : ∀ V, Set.range (T.ev V) = {φ | IsAutFunSm θ V φ}
  typ : ∀ V P F, F ∈ X.typ V P ↔ T.ev V F ∈ TypS θ V P

  sch : ∀ V V', Set.range (W.evS V V') = {f | IsThetaFun W.ψ V V' f}
  chr : ∀ μ j, T.eChr (X.chrOf μ j) = Rc.chr μ j
  eta : T.eChr X.etaT = Rc.eta
  col : ∀ u μ j φ, T.ev _ (X.colAF u μ j φ).1 = (Rc.col u μ j φ).1
  row : ∀ μ j F, T.ev _ (X.rowAF μ j F).1 = (Rc.row μ j F).1
  phi : ∀ μ j, W.evS _ _ (X.PhiY μ j) = (Rc.Phi μ j).1
  phiUp : PhiYupTied W
  mY : X.mY = Rc.mY
  petF : T.petF = Rc.petF
  petR : T.petR = Rc.meas.petR
  xs : X.Xs = Tw.Xs
  ys : X.Ys = Tw.Ys
  ysLow : X.YsLow = Tw.YsLow
  iXYs : ∀ t j, HEq (X.iXYs t j) (Tw.iXYs t j)
  iYXm : ∀ t, HEq (X.iYXm t) (Tw.iYXm t)
  om : ∀ V V' χ χ' p (Φ : X.Sch V V') (f : ThS W.ψ V V'), W.evS V V' Φ = f.1 →
    W.evS V V' (W.om V V' χ χ' p Φ) = (Wf.om V V' (T.eChr χ) (T.eChr χ') p f).1

  thOff : ∀ (V V' : HSp D) χ χ', ¬ (admitted V V' (T.eChr χ) (T.eChr χ') ∧ V.SigOK) → X.th V V' χ χ' = 0

  fact : ∀ V V' Φ, Φ ∈ X.fact V V' ↔ IsPureFun W.ψ V V' (W.evS V V' Φ)

  kfin : ∃ K : KfinTied W, K.cpt = Rc.dec.cpt ∧ K.bas = Rc.dec.bas

  posDat : ∀ u ho, B.dat _ _ _ ho (X.posSym u) = Rc.posSym u ∧ B.dat _ _ _ ho (X.pos1 u) = Rc.pos1 u

  pos1Val : ∀ u σ μ 𝓕, IsVolPair D (D.sp.X 0) μ 𝓕 → ∀ ν 𝓝, (Rc.per1.dat u).bes.IsUnitPair ν 𝓝 →
    ∀ s : GA D (D.sp.X 0) → GA D (D.sp.Y 0), (∀ h, EmbRel (D.sp.Y 0) (D.sp.X 0) (D.sp.iXY 0) (s h) h) →
    ∀ (φ : X.AF (D.sp.X 0)) (F : X.cusp (D.sp.Y 0)), X.Bper _ _ _ (X.pos1 u) σ φ F = (T.petC (D.sp.X 0) : ℂ) *
      (Rc.per1.dat u).period W.ψ μ 𝓕 ν 𝓝 s (fun g => star (T.ev _ φ g)) (T.ev _ (F : X.AF (D.sp.Y 0)))

  besAll : ∀ (A A' : HSp D) (ι : A.V →ₗ[D.host.E] A'.V) ho, A.SigOK → HSpace.IsIsomEmb A A' ι →
    ∀ d : BesDat A A' ι, (d.y : GA D A') = 1 → ∃ p, B.dat A A' ι ho p = d ∧ BesGlob T W.ψ d p

  besOnly : ∀ (A A' : HSp D) (ι : A.V →ₗ[D.host.E] A'.V) ho, A.SigOK → HSpace.IsIsomEmb A A' ι →
    ∀ p, BesGlob T W.ψ (B.dat A A' ι ho p) p ∨ ∃ u,
      (⟨A, A', ι, p⟩ : Σ (A A' : HSp D) (ι : A.V →ₗ[D.host.E] A'.V), X.Pos A A' ι) = ⟨_, _, _, X.pos1 u⟩
def IsQuot (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  μ.IsHaarMeasure ∧ IsFundamentalDomain (GQ V) 𝓕 μ
def FormSub (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ (V : HSp D) (φ : GA D V → ℂ), φ ∈ AFs θ V ↔ IsAutFunSm θ V φ
def PetInt (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ (V : HSp D) μ 𝓕, IsQuot V μ 𝓕 →
  ∀ φ φ', IsAutFunSm θ V φ → IsCuspForm θ V φ' → IntegrableOn (fun h => star (φ h) * φ' h) 𝓕 μ
def TopInt (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V),
  HSpace.IsIsomEmb B A ι → ∀ μ 𝓕, IsQuot B μ 𝓕 → ∀ s : GA D B → GA D A, (∀ h, EmbRel A B ι (s h) h) →
  ∀ φ φ', IsAutFunSm θ A φ → IsCuspForm θ B φ' → IntegrableOn (fun h => star (φ (s h)) * φ' h) 𝓕 μ
def BesInt (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) →
  ∀ (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V), HSpace.IsIsomEmb A B ι → ∀ d : BesDat A B ι, ∀ μ 𝓕, IsQuot A μ 𝓕 →
  ∀ (μN : Measure (NFlag B d.e)) (𝓕N : Set (NFlag B d.e)), μN.IsHaarMeasure → IsFundamentalDomain (NFlagQ B d.e) 𝓕N μN →
  ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) →
  ∀ φ F, IsAutFunSm θ A φ → IsCuspForm θ B F → IsAniso A ∨ IsCuspFun A φ →
    (∀ h, IntegrableOn (fun n : NFlag B d.e => star (φ h) * F ((n : GA D B) * s h * (d.y : GA D B)) *
      star (besChar ψ d (n : GA D B))) 𝓕N μN) ∧
    IntegrableOn (fun h => ∫ n in 𝓕N, star (φ h) * F ((n : GA D B) * s h * (d.y : GA D B)) *
      star (besChar ψ d (n : GA D B)) ∂μN) 𝓕 μ
def PosLin (D : D7) : Prop := GlobalTheory.IndefiniteRowSideFullHecke.BesselData.ConvergesDef D ∧ GlobalTheory.IndefiniteRowSideFullHecke.BesselData.ExchangeFinite D ∧
  ∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) →
  ∀ (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (P : GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum A B ι), A.SigOK → A.IsDefinite →
    ∃ b : AFs θ A →ₗ⋆[ℂ] CuspS θ B →ₗ[ℂ] ℂ, ∀ μ 𝓕, IsVolPair D A μ 𝓕 → ∀ ν 𝓝, P.bes.IsUnitPair ν 𝓝 →
      ∀ s : GA D A → GA D B, (∀ h, EmbRel B A ι (s h) h) → ∀ φ F,
        P.period ψ μ 𝓕 ν 𝓝 s (fun g => star (φ.1 g)) F.1 = b φ F
def LiftAut (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) → ∀ (Wf : WeilFun D ψ)
  (V W : HSp D) χ χ', admitted V W χ χ' → ∀ μ 𝓕, IsQuot V μ 𝓕 → ∀ (Φ : ThS ψ V W) F, IsCuspForm θ V F →
    (∀ h, IntegrableOn (fun g => Wf.ker V W χ χ' Φ g h * F g) 𝓕 μ) ∧
    IsAutFunSm θ W fun h => ∫ g in 𝓕, Wf.ker V W χ χ' Φ g h * F g ∂μ
def TypAdd (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ V : HSp D, V.SigOK → ∀ τ S,
  GoodPar V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 S →
    IsTypeAt θ V τ S 0 ∧ ∀ φ φ', IsAutFunSm θ V φ → IsAutFunSm θ V φ' →
      IsTypeAt θ V τ S φ → IsTypeAt θ V τ S φ' → IsTypeAt θ V τ S (φ + φ')
def WeilCoreEx (D : D7) : Prop := ∀ ψ, IsStdChar D ψ (-1) → Nonempty (WeilCore D ψ)
def WeilRules (D : D7) : Prop := ∀ ψ, IsStdChar D ψ (-1) → ∀ Wc : WeilCore D ψ, Wc.Rules
def WeilEx (D : D7) : Prop := ∀ ψ, IsStdChar D ψ (-1) → Nonempty (WeilFun D ψ)
def RealisedEx (D : D7) : Prop := ∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) →
  ∀ (Wf : WeilFun D ψ) (Tw : Tow D) (Rc : RecFun D θ ψ),
    ∃ (X : ThetaX D) (T : ThetaTied D X) (W : WeilTied D X T) (B : BesselTied D X T W) (h : W.ψ = ψ),
      Realises (θ := θ) B (h ▸ Wf) Tw (h ▸ Rc)
namespace Realises
variable {θ : InfF D} {X : ThetaX D} {T : ThetaTied D X} {W : WeilTied D X T} {B : BesselTied D X T W}
  {Wf : WeilFun D W.ψ} {Tw : Tow D} {Rc : RecFun D θ W.ψ} (h : Realises B Wf Tw Rc)
include h
end Realises
end GlobalTheory.Mem.Th
end


