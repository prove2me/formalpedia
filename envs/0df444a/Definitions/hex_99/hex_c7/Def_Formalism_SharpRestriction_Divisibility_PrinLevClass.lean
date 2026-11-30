-- Prove2me | Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
-- name    : Formalism_SharpRestriction_Divisibility_PrinLevClass
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:34:05.597747+00:00
-- url     : https://prove2.me/theorems/99c71cb8-c738-421a-97fe-99d570d5e3a4
-- title:
--   Prin Lev Class
-- statement:
--   Definitions and structural lemmas for Prin Lev Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrinLevClass.lean

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV.Align
open Formalism.BasicNotions Formalism.MainNotions
def tauMul (D : D7) (g : D.R.Psi) : Equiv.Perm D.what₂.Tau :=
  D.eTau.trans ((Equiv.mulRight g).trans D.eTau.symm)
def rtMul (D : D7) (N : ℕ) (g : D.R.Psi) : DV.Rt D.what₂.Tau N → DV.Rt D.what₂.Tau N :=
  fun x => (tauMul D g x.1, x.2)
structure PrinLev {D : D7} (V : DivX D) where

  κg : V.Lev

  κs : V.Lev
  κg_pr : V.levPr κg = {D.host.g 0, D.host.g 1}
  κs_pr : V.levPr κs = {D.host.g 0, D.host.g 1, 3, 5}
def LevB {D : D7} {V : DivX D} (P : PrinLev V) (κ : V.Lev) : Prop := κ = P.κg ∨ κ = P.κs
abbrev PrinLevF {eps : ℝ} (Fm : FamP eps) : Type :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), PrinLev (Fm.X x i)
abbrev PrinLevClass : Type 1 := ∀ {eps : ℝ} (Fm : FamP eps), PrinLevF Fm → Prop
def FanAt (D : D7) (V : DivX D) (P : PrinLev V) : Prop :=
  letI := D.host.cmStar
  ∀ (S : HSpace D.host.E) (κ : V.Lev), DV.HidaSetting D V S κ → LevB P κ → ∀ g : D.R.Psi,
    ∃ (a : Equiv.Perm (V.shv S κ).XC) (b : Equiv.Perm (V.shv S κ).Comp),
      ∀ z,
        (V.shv S κ).compOf (a z) = b ((V.shv S κ).compOf z) ∧
        (V.shv S κ).rfn (a z) = (V.shv S κ).rfn z ∧
        (V.shv S κ).hLo (a z) = (V.shv S κ).hLo z ∧
        (V.shv S κ).hUp (a z) = (V.shv S κ).hUp z ∧
        (V.shv S κ).connN (a z) = (V.shv S κ).connN z ∧
        (V.shv S κ).curvN (a z) = (V.shv S κ).curvN z
def FanArAt (D : D7) (V : DivX D) (P : PrinLev V) : Prop :=
  letI := D.host.cmStar
  ∀ (S : HSpace D.host.E) (κ : V.Lev), DV.HidaSetting D V S κ → LevB P κ → ∀ g : D.R.Psi,
    ∀ T : Finset ℕ, Nat.primeFactors (2 * (NumberField.discr D.host.E).natAbs) ∪ (V.shv S κ).lev ⊆ T →
      ∀ (R : ℝ) (Q : MvPolynomial (DV.Rt D.what₂.Tau (V.shv S κ).N) ℝ),
        (V.shv S κ).arDeg T R (MvPolynomial.rename (rtMul D (V.shv S κ).N g) Q) = (V.shv S κ).arDeg T R Q
def FanGal {eps : ℝ} (Fm : FamP eps) (PL : PrinLevF Fm) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FanAt (Fm.D x i) (Fm.X x i) (PL x hx i)
def FanArGal {eps : ℝ} (Fm : FamP eps) (PL : PrinLevF Fm) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FanArAt (Fm.D x i) (Fm.X x i) (PL x hx i)
def TameAtG {eps : ℝ} (Fm : FamP eps)
    (tc : ∀ x (i : Fm.Ix x), ℕ → ∀ k : Fin 2, (ZMod ((Fm.D x i).host.g k))ˣ →* ℂˣ) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x),
    (∀ k : Fin 2, ∃ om : (ZMod ((Fm.D x i).host.g k))ˣ →* ℂˣ,
      orderOf om = (Fm.D x i).host.g k - 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ (Fm.D x i).R.m → tc x i j k = om ^ (2 * j)) ∧
    ∀ j : Fin (Fm.D x i).R.m, ∃ n : ℤ, (∑ τ, (((Fm.D x i).hc τ).e j : ℚ)) = 2 * n
def FunData {eps : ℝ} (Fm : FamP eps) (cF : List ℝ → ℝ)
    (cond : ∀ x (_ : Fm.Ix x), ℕ → ℕ → ℕ) (q0 : ∀ x (_ : Fm.Ix x), ℕ)
    (nb : ∀ x (_ : Fm.Ix x), Fin 2 → ℕ) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x),
    (∀ k, 1 ≤ k → k ≤ (Fm.D x i).R.m → ∀ p : ℕ, p.Prime →
      cond x i k p =
        if p = (Fm.D x i).host.g 0 ∨ p = (Fm.D x i).host.g 1 ∨ p = (Fm.D x i).host.pde ∨
            p = (Fm.D x i).host.pde' then 2
        else if p = q0 x i then 1 else 0) ∧
    Real.log (q0 x i : ℝ) ≤ cF Fm.cOut * (Fm.L x i).sc.L ∧
    ∀ k, Real.log (nb x i k : ℝ) ≤ cF Fm.cOut * ((Fm.D x i).R.f : ℝ) ^ 2 * (Fm.L x i).sc.L
end Formalism.MainNotions.DIV.Align
end


