-- Prove2me | Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
-- name    : Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:55:00.11956+00:00
-- url     : https://prove2.me/theorems/fc690e65-9b4c-5bac-bcfa-8f2374920a49
-- title:
--   Period Point Conditions
-- statement:
--   Definitions and structural lemmas for Period Point Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
def resC {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (z : (D.mem u).P.Wrow) :
    (D.mem u).P.Wrow :=
  open Classical in T.valP.eW.symm (fun c' => if c' = c then T.valP.eW z c' else 0)
def pcL {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (z : (D.mem u).P.Wrow)
    (F : (D.mem u).P.Mt) : ℂ :=
  ((Nat.card ((D.fm u).stabilizer₂ c) : ℕ) : ℂ) * (D.fm u).ipP (resC T c (T.jM F)) (resC T c z)
def PerDec0At {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf) : Prop :=
    ∀ x ∈ (D.fm u).ptLat.L, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, ∀ c,
      ∃ y : D.what₂.LL, D.what₂.embLL y = pcL T c ((D.fm u).ptEmb x) ((D.eMt u).symm F) ∧
        ∀ w : D.what₂.places.Pl, y = 0 ∨ 0 ≤ vAdd (D.plEq w) y
def PerDec0 (D : D7) (u : D.what₂.Word) : Prop :=
  ∃ (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i) (T : Formalism.L2.Forms.FormsTiedSym D u Ch chOf), PerDec0At T
def PerDecTw (D : D7) (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  ∃ pc : (T.fm u μ).clsP → (D.PTw u μ).Wrow → (D.PTw u μ).Mt → ℂ,
    (∀ z F, (D.PTw u μ).period z F = ∑ c, ((Nat.card ((T.fm u μ).stabilizer₂ c) : ℕ) : ℂ)⁻¹ * pc c z F) ∧
    ∀ x ∈ (T.fm u μ).ptLat.L, ∀ F ∈ (D.what₂.Mtilde μ).carrier, ∀ c,
      ∃ y : D.what₂.LL, D.what₂.embLL y = pc c ((T.fm u μ).ptEmb x) ((D.eMtTw u μ).symm F) ∧
        ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w ∉ Dx.Qp μ → y = 0 ∨ 0 ≤ vAdd (D.plEq w) y
def PeriodTwistCompatibility (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  (∀ u, PerDec0 D u) ∧ ∀ u μ, μ ≠ D.what₂.mu0 → PerDecTw D Dx T u μ
def aPairAt (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  WeightDegreeSizes.MemberChainIntegral D ∧ WeightDegreeSizes.TwistedChainIntegral D T ∧ WeightDegreeSizes.PeriodClassSumWeyl D ∧ WeightDegreeSizes.TwistedPeriodIntegral D Dx T
def PointPeriodConditional (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  WeightDegreeSizes.MemberChainIntegral D ∧ WeightDegreeSizes.TwistedChainIntegral D T ∧ (PeriodTwistCompatibility D Dx T → WeightDegreeSizes.PeriodClassSumWeyl D ∧ WeightDegreeSizes.TwistedPeriodIntegral D Dx T)
section Fam
variable {eps : ℝ} (Fm : FamP eps)
def TieF : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, PeriodTwistCompatibility (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw
def PointPeriodConditionalFamily : Prop :=
  DIV.Ev Fm fun x hx i => PointPeriodConditional (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw
def PeriodPointCompatibilityFamily : Prop :=
  TieF Fm ∧ DIV.Ev Fm fun x hx i => WeightDegreeSizes.MemberChainIntegral (Fm.D x i) ∧ WeightDegreeSizes.TwistedChainIntegral (Fm.D x i) (Fm.ex x hx i).tw
def LiftErrorFamilyInClassOfChainIntegrality (𝒪 : LiftErrorLocal.ObjClass) (H : WeightAlgebra.KHyp) (C2h A2 CR CRd C1 C2 C3 CA CD : ℝ) (_CH : ℝ) : Prop :=
  ∀ XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch,
    (∀ x hx i, 𝒪 (Fm.L x i) (Fm.ex x hx i).nch (XF x hx i)) → PeriodPointCompatibilityFamily Fm →
    LiftErrorLocal.AdmF Fm XF H C2h A2 CR CRd → LiftErrorLocal.OrbitValuationBound Fm XF CRd C1 C2 C3 CA CD
end Fam
end Formalism.MainNotions.RT.PeriodPointConditions


