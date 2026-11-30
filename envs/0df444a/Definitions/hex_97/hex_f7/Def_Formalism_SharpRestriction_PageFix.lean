-- Prove2me | Definitions.hex_97.hex_f7.Def_Formalism_SharpRestriction_PageFix
-- name    : Formalism_SharpRestriction_PageFix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:05:37.368574+00:00
-- url     : https://prove2.me/theorems/97f7f087-5922-47e4-a0fa-68a41ee5b669
-- title:
--   Page Fix
-- statement:
--   Definitions and structural lemmas for Page Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/PageFix.lean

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
namespace Formalism.MainNotions
open Formalism.BasicNotions
def PageFix {eps : ℝ} (Fm : FamP eps) : Prop :=
  Fm.Cp = 1 ∧ Fm.eP = 12 ∧ Fm.cTO = 28 * Fm.eP + 41 ∧ Fm.Ct = Fm.cTO + 24 ∧ Fm.CetaF = 6 ∧ Fm.Cc = 2 ∧ Fm.cw = 9 / 10 ∧ Fm.CYL = 9 ∧
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x),
    (Fm.D x i).host.ccK = ⊤ ∧
    (∀ τ τ', ((Fm.D x i).hc τ).v = ((Fm.D x i).hc τ').v) ∧
    (∀ j : Fin 2, (((Fm.D x i).host.g j : ℕ) : ℝ) ≤ Real.exp (9 * (Fm.L x i).sc.L)) ∧
    ((Fm.D x i).host.pde : ℝ) < (Fm.L x i).sc.X' ∧ ((Fm.D x i).host.pde' : ℝ) < (Fm.L x i).sc.X' ∧
    (Fm.L x i).j0 = ⌈Real.logb 5 (((Fm.D x i).R.n : ℝ) * (Fm.D x i).R.N (Fm.D x i).R.m / (Fm.D x i).R.m)⌉₊ ∧
    (Fm.D x i).host.Lw = 10 * ⌈(Fm.Ct + 4) * Real.log x⌉₊ + 2 * ⌈30 / eps⌉₊ + 22 ∧
    (Fm.parT x hx i).TO = ⌈x ^ Fm.cTO⌉₊
def PageWin {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x),
    (x ^ (2 + 8 * eps) ≤ ((Fm.D x i).R.n : ℝ) ∧ ((Fm.D x i).R.n : ℝ) ≤ 2 * x ^ (2 + 8 * eps)) ∧
    (Real.sqrt (x * (Fm.L x i).sc.delta1) ≤ ((Fm.D x i).R.m : ℝ) ∧
      ((Fm.D x i).R.m : ℝ) ≤ 2 * Real.sqrt (x * (Fm.L x i).sc.delta1)) ∧
    (x ^ (9 / 2 + 10 * eps) ≤ ((Fm.D x i).R.k : ℝ) ∧ ((Fm.D x i).R.k : ℝ) ≤ 2 * x ^ (9 / 2 + 10 * eps))
def WithPage (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ PageFix Fm
end Formalism.MainNotions
end


