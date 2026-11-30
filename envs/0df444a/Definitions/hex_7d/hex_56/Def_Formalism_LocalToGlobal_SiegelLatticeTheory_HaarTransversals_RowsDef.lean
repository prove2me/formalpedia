-- Prove2me | Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:09:00.285525+00:00
-- url     : https://prove2.me/theorems/7d56e4e1-2447-46e8-9de7-561347ce0e88
-- title:
--   Rows Def
-- statement:
--   Definitions and structural lemmas for Rows Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
namespace Formalism.L2.SG.RowsDef
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
section Defs
variable (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] (fund : Set I.GA)
def HH (Re T : I.L2 μf fund →L[ℂ] I.L2 μf fund) : Submodule ℂ (I.L2 μf fund) :=
  LinearMap.range ((Re.comp T : I.L2 μf fund →L[ℂ] I.L2 μf fund) : I.L2 μf fund →ₗ[ℂ] I.L2 μf fund)
def evAt {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (σs : I.Ginf → (Hs →L[ℂ] Hs)) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
    (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund) (w₀ : Hs) :
    I.eHom σs μf fund R Re →ₗ[ℂ] I.L2 μf fund :=
  ((ContinuousLinearMap.apply ℂ (I.L2 μf fund) w₀ : (Hs →L[ℂ] I.L2 μf fund) →L[ℂ] I.L2 μf fund) :
      (Hs →L[ℂ] I.L2 μf fund) →ₗ[ℂ] I.L2 μf fund).comp (I.eHom σs μf fund R Re).subtype
end Defs
def RowsProj : Prop :=
  ∀ (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA),
    I.IsFundDom (I.muA μf) fund →
    ∀ R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRightReg μf fund R →
    ∀ (e : I.Gf → ℂ) (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund),
      IsLocallyConstant e → I.convF μf e e = e → (∀ x, e x⁻¹ = star (e x)) →
      I.IsRConvF μf fund R e Re →
    ∀ (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
      (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (dv : InfinitePlace I.F → ℝ) (w : ∀ v, H v),
      (∀ v, IsURepOn (UJset (I.ε v)) (σ v)) → (∀ v, IsFdeg (Formalism.REAL.muG (I.ε v)) (σ v) (dv v)) →
      (∀ v, ‖w v‖ = 1) → (∀ v, Integrable (phLoc (ε := I.ε v) (σ v) (w v) (dv v)) (Formalism.REAL.muG (I.ε v))) →
      ∀ T : I.L2 μf fund →L[ℂ] I.L2 μf fund,
        IsOpInt (muInf I) (fun g => R (g, 1)) (phInf I σ w dv) T →
        Re.comp T = T.comp Re ∧
        I.IsRConv μf fund R (fun g => phInf I σ w dv g.1 * e g.2) (Re.comp T) ∧
        (∀ x y : I.L2 μf fund, ⟪(Re.comp T) x, y⟫_ℂ = ⟪x, (Re.comp T) y⟫_ℂ) ∧
        (Re.comp T).comp (Re.comp T) = Re.comp T
def RowsBij : Prop :=
  ∀ (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA),
    I.IsFundDom (I.muA μf) fund →
    ∀ R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRightReg μf fund R →
    ∀ (e : I.Gf → ℂ) (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRConvF μf fund R e Re →
    ∀ (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
      [∀ v, CompleteSpace (H v)]
      (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (dv : InfinitePlace I.F → ℝ) (w : ∀ v, H v),
      (∀ v, IsURepOn (UJset (I.ε v)) (σ v)) → (∀ v, IsIrredOn (UJset (I.ε v)) (σ v)) →
      (∀ v, IsFdeg (Formalism.REAL.muG (I.ε v)) (σ v) (dv v)) →
      (∀ v, ‖w v‖ = 1) → (∀ v, Integrable (phLoc (ε := I.ε v) (σ v) (w v) (dv v)) (Formalism.REAL.muG (I.ε v))) →
      ∀ T : I.L2 μf fund →L[ℂ] I.L2 μf fund,
        IsOpInt (muInf I) (fun g => R (g, 1)) (phInf I σ w dv) T →
      ∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs]
        (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs), I.IsHilbTensor σ σs tens →
        Function.Injective (evAt I μf fund σs R Re (tens w)) ∧
          LinearMap.range (evAt I μf fund σs R Re (tens w)) = HH I μf fund Re T
def RowsFinDim : Prop :=
  ∀ (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA),
    I.IsFundDom (I.muA μf) fund →
    ∀ R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRightReg μf fund R →
    ∀ (e : I.Gf → ℂ) (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund),
      IsLocallyConstant e → (∀ x, e x ≠ 0 → x ∈ I.Kset) → I.IsRConvF μf fund R e Re →
    ∀ (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
      [∀ v, CompleteSpace (H v)]
      (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (dv : InfinitePlace I.F → ℝ) (w : ∀ v, H v),
      (∀ v, IsURepOn (UJset (I.ε v)) (σ v)) → (∀ v, IsIrredOn (UJset (I.ε v)) (σ v)) →
      (∀ v, IsFdeg (Formalism.REAL.muG (I.ε v)) (σ v) (dv v)) →
      (∀ v, ‖w v‖ = 1) → (∀ v, Integrable (phLoc (ε := I.ε v) (σ v) (w v) (dv v)) (Formalism.REAL.muG (I.ε v))) →
      ∀ T : I.L2 μf fund →L[ℂ] I.L2 μf fund,
        IsOpInt (muInf I) (fun g => R (g, 1)) (phInf I σ w dv) T →
        FiniteDimensional ℂ (HH I μf fund Re T)
section Count
variable {I : AutInst} {μf : Measure I.Gf} [SigmaFinite μf] {fund : Set I.GA}
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {σs : I.Ginf → (Hs →L[ℂ] Hs)} {R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)}
  {Re T : I.L2 μf fund →L[ℂ] I.L2 μf fund} {w₀ : Hs}
def eHomEquivHH (hinj : Function.Injective (evAt I μf fund σs R Re w₀))
    (hran : LinearMap.range (evAt I μf fund σs R Re w₀) = HH I μf fund Re T) :
    I.eHom σs μf fund R Re ≃ₗ[ℂ] HH I μf fund Re T :=
  (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hran)
end Count
section Bundle
open Formalism.MainNotions.S
abbrev HHB (B : RowsAut) (T : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund) :
    Submodule ℂ (B.I.L2 B.μf B.fund) :=
  HH B.I B.μf B.fund B.Re T
end Bundle
end Formalism.L2.SG.RowsDef


