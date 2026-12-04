-- Prove2me | Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:18:04.771243+00:00
-- url     : https://prove2.me/theorems/2ad021cc-18fc-5daa-b920-8e170fd449eb
-- title:
--   Rank Weight Component Eq
-- statement:
--   Definitions and structural lemmas for Rank Weight Component Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankWeightComponentEq.lean

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_8b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlaceProperties
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
noncomputable section
namespace GlobalTheory.DownLift.GenSplit
variable {D : D7}
abbrev OI (v : FinPl D) : Type := v.adicCompletionIntegers D.host.F
def InvForm (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ u, IsHalf e u → ∀ f, IsThetaFunO ψ S T f → ℓ (heisO ψ S T u f) = ℓ f
def InPow {v : FinPl D} (ϖ : OI v) (N : ℕ) {m n : Type} (x : Matrix m n (Fv D.host.F v)) : Prop :=
  ∀ i j, ∃ o : OI v, x i j = algebraMap (OI v) (Fv D.host.F v) (ϖ ^ N * o)
def Bdd {v : FinPl D} (ϖ : OI v) (N : ℕ) {m n : Type} (x : Matrix m n (Fv D.host.F v)) : Prop :=
  ∀ i j, ∃ o : OI v, algebraMap (OI v) (Fv D.host.F v) (ϖ ^ N) * x i j = algebraMap (OI v) (Fv D.host.F v) o
def comb (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (c : WO S T →₀ ℂ) (f : WO S T → ℂ) : WO S T → ℂ :=
  c.sum fun u z => z • heisO ψ S T u f
def RelOff (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Sb : Finset (FinPl D)) (p f : WO S T → ℂ) : Prop :=
  ∀ c : WO S T →₀ ℂ, (∀ u ∈ c.support, OffPl Sb u) → comb ψ S T c p = 0 → comb ψ S T c f = 0
def CoEig (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (p f : WO S T → ℂ) (u : WO S T) : Prop :=
  ∃ c : ℂ, heisO ψ S T u p = c • p ∧ heisO ψ S T u f = c • f
def Shape (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (A : Set (WO S T)) (x₀ : WO S T) (f : WO S T → ℂ) : Prop :=
  (∀ z ∈ A, heisO ψ S T z f = f) ∧
    ∀ y, IsHalf e y → (∀ z ∈ A, ψ (symplO S T z y) = 1) → heisO ψ S T y f = ψ (symplO S T x₀ y) • f
def halfPow {v : FinPl D} (φ : SplitProj D v) (S T : HSp D) (BS : GL (Fin S.rank) (Fv D.host.F v))
    (BT : GL (Fin T.rank) (Fv D.host.F v)) (e : AE D) (ϖ : OI v) (N : ℕ) : Set (WO S T) :=
  {z | IsHalf (cA D e) z ∧ InPow ϖ N (adjCo φ S T BS BT z)}
def rowIx {n r t : ℕ} (h : r + t = n) : Fin r ⊕ Fin t ≃ Fin n := finSumFinEquiv.trans (finCongr h)
def co {v : FinPl D} (φ : SplitProj D v) (S T : HSp D) (BS : GL (Fin S.rank) (Fv D.host.F v))
    (BT : GL (Fin T.rank) (Fv D.host.F v)) {r t : ℕ} (hS : r + t = S.rank) (hT : r = T.rank) (x : WO S T) :
    Matrix (Fin r ⊕ Fin t) (Fin r) (Fv D.host.F v) :=
  (adjCo φ S T BS BT x).submatrix (rowIx hS) (finCongr hT)
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem rank_V (i : Fin D.R.m) : D.R.r + D.R.t = (Vc D i).rank := (D.sp.V_rank _ (Nat.le_add_left _ _) i.2).symm
theorem rank_weight_component_eq (i : Fin D.R.m) : D.R.r = (Wc D i).rank := (D.sp.W_rank _ (Nat.le_add_left _ _) i.2).symm
def coR (R : RealDat D A Ks) (i : Fin D.R.m) {v : FinPl D} (φ : SplitProj D v) (x : WO (Vc D i) (Wc D i)) :
    Matrix (Fin D.R.r ⊕ Fin D.R.t) (Fin D.R.r) (Fv D.host.F v) :=
  co φ (Vc D i) (Wc D i) (frCo φ (R.βV i)) (frCo φ (R.βW i)) (rank_V i) (rank_weight_component_eq i) x
def ActAt (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (PP : Pl D.host.E) {v : FinPl D} (φ : SplitProj D v) (e : AE D)
    (red : OI v →+* kP PP) : Prop :=
  ∀ h : GL (Fin (Vc D i).rank) (OI v), ∃ κ : GA D (Vc D i), Formalism.L2.Theta.SuppAt e (Vc D i) κ ∧ κ ∈ GfC (Vc D i) ∧
    finE (Vc D i) κ ∈ Formalism.L2.DIV.St (R.βV i) ∧
    grpCo φ (Vc D i) (frCo φ (R.βV i)) κ = Matrix.GeneralLinearGroup.map (algebraMap (OI v) (Fv D.host.F v)) h ∧
    redFn (R.βV i) PP (finE (Vc D i) κ) = Matrix.GeneralLinearGroup.map red h ∧
    (∀ PP', PP' ∈ R.Pg ∨ PP' ∈ R.Q t → PP' ≠ PP → redFn (R.βV i) PP' (finE (Vc D i) κ) = 1) ∧
    ∀ ℓ, InvForm R.ψ (Vc D i) (Wc D i) e ℓ → ∀ f, IsThetaFunO R.ψ (Vc D i) (Wc D i) f →
      ℓ (R.ωP i t (κ, 1) f) = ((R.chi ((i : ℕ) + 1) PP (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.map red h)) : ℂˣ) : ℂ) * ℓ f
end GlobalTheory.DownLift.GenSplit
end


