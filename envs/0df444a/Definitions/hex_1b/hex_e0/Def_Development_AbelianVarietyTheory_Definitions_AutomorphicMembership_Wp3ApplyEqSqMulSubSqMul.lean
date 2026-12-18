-- Prove2me | Definitions.hex_1b.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T06:22:17.697489+00:00
-- url     : https://prove2.me/theorems/1be06aac-0d0e-5d55-959e-765bb846ba35
-- title:
--   Wp3 Apply Eq Sq Mul Sub Sq Mul
-- statement:
--   Definitions and structural lemmas for Wp3 Apply Eq Sq Mul Sub Sq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/Wp3ApplyEqSqMulSubSqMul.lean

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_JetConj_JetRel_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
namespace GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
section General
variable {D : D7} {A : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev Parts (R : RealDat3 D A Ks) : Type :=
  (A.fam3.base3.Ix → Submodule ℂ R.HE.H) × (LevelP R.Pg D.R.r ℂ → Submodule ℂ (MMap (R.MY 0))) ×
    ∀ i : Fin D.R.m, A.fam3.base3.Ix → Submodule ℂ (R.HW i (sg0 D A.A)).H
def cxW (R : RealDat3 D A Ks) (F : Face3 D A) (u : Parts R) : Cx.CxData A.fam3.amb3 :=
  { R.toCx3 F with
    EEp := fun p => (by with_unfolding_all exact ((Tw.sub (twAt D.what₂.embLL A.A.v0) (u.1 p)) :))
    EEl := fun c => (by with_unfolding_all exact ((Tw.sub (twAt D.what₂.embLL A.A.v0) ((u.2.1 (R.toRealDat.levR F.lv2 c)).comap R.HE.e)) :))
    Wp := fun i p => (by with_unfolding_all exact ((Tw.sub (twAt D.what₂.embLL A.A.v0) (u.2.2 i p)) :)) }
def carriesW (R : RealDat3 D A Ks) (E : type_of% R.EEc) (p : A.fam3.base3.Ix) (c : Pl D.host.E → List ℤ → ℂ) : Prop :=
  E c ≠ ⊥ ∧ (E c).map (LinearMap.adjoint (R.Th A.A.μ0)) ≤
    Submodule.span ℂ (R.jX A.A.μ0 '' ((A.rowI A.A.μ0).inertTypeEigenspaceSum p.1 : Set (A.A.fam.R A.A.μ0).S.Forms))
def trSemW (R : RealDat3 D A Ks) (F : Face3 D A) (u : type_of% R.Carries × type_of% R.Wc')
    (tr : Fin D.R.m → (I0 × List ℕ → D.what₂.LL) → I0 × List ℕ → D.what₂.LL) : Prop :=
  ∀ j p c, u.1 p c → ∀ s : (A.liftI j A.A.μ0).OpIx → D.what₂.LL,
    (∃ x : (A.A.fam.L j A.A.μ0).S.Forms, x ∈ Cx.BlockGood.goodR (A.A.fam.L j A.A.μ0) (A.A.fam.lvlA F.P0 F.ψ0) ∧
      (∀ i, (A.liftI j A.A.μ0).opAll i x = s i • x) ∧ R.thG j A.A.μ0 (R.jV j A.A.μ0 x) ∈ u.2 j c ∧
      R.thG j A.A.μ0 (R.jV j A.A.μ0 x) ≠ 0) →
    ∀ k : (A.liftI j A.A.μ0).PlI × List ℕ, s (Sum.inr k) = tr j p.1.2 ((A.liftI j A.A.μ0).plI k.1, k.2)
def partAtW (F : Face3 D A) (X : Cx.CxData A.fam3.amb3) (i : Fin D.R.m) (p : A.fam3.base3.Ix) (v : InfinitePlace D.what₂.LL) : Prop :=
  ∃ x, X.tC F.cr false i A.A.μ0 (Cx.cpt A.A.v0.embedding x) ∈ X.Wp i p ∧
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun D.what₂.LL _) ((Cx.lv (F.fc X.zs) false).XT i A.A.μ0) v x x ≠ 0
end General
section Three
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (R : RealDat3 a.D A Ks) (F : Face3 a.D A)
variable {R F}
end Three
end GlobalTheory.Mem.R3.Tr
end


