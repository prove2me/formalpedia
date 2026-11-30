-- Prove2me | Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:42:44.1276+00:00
-- url     : https://prove2.me/theorems/0d3412fb-4f59-5832-a447-7218744b1299
-- title:
--   Covol NOf Steps
-- statement:
--   Definitions and structural lemmas for Covol NOf Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CovolNOfSteps.lean

import Mathlib
import Definitions.hex_71.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolumeExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
noncomputable section
namespace Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
abbrev LtPair (r : ℕ) : Type := {p : Fin r × Fin r // p.1 < p.2}
abbrev CIdx (r k : ℕ) : Type :=
  ((LtPair r × Bool) ⊕ (Fin r × Bool)) ⊕ ((Fin r × Fin k × Bool) ⊕ ((LtPair r × Bool) ⊕ Fin r))
def reim (c : ℂ) (t : Bool) : ℝ := if t then c.im else c.re
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def kapV (v : InfinitePlace X.B.I.F) (s : X.B.I.Ginf) : CIdx D.R.rS D.R.k → ℝ := fun i =>
  match i with
  | Sum.inl (Sum.inl (p, t)) => reim (xMat X v s p.1.1 p.1.2) t
  | Sum.inl (Sum.inr (b, t)) => reim (yVec X u v s b) t
  | Sum.inr (Sum.inl (b, j, t)) => reim (phiMat X u v s b j) t
  | Sum.inr (Sum.inr (Sum.inl (p, t))) =>
      reim ((mMat X v s p.1.1 p.1.2 - star (mMat X v s p.1.2 p.1.1)) / 2) t
  | Sum.inr (Sum.inr (Sum.inr a)) => (mMat X v s a a).im
def kap (s : X.B.I.Ginf) : InfinitePlace X.B.I.F × CIdx D.R.rS D.R.k → ℝ := fun i => kapV X u i.1 s i.2
def twoU : ℝ := (2 : ℝ) ^ (Fintype.card (InfinitePlace X.B.I.F) * (D.R.rS * (D.R.rS + 1) / 2))
def CoordMeas : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word),
    Measurable (kap X u) ∧ MeasurableSet (X.NinfU u) ∧ Set.InjOn (kap X u) (X.NinfU u)
def CoordHaar : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (μ : Measure X.B.I.Ginf),
    IsHaarOnSet X.B.I (X.NinfU u) μ → μ.map (kap X u) = μ (boxN X u) • volume
def CoordCovol : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (FdN : Set X.B.I.Ginf),
    IsSFund X.B.I (Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u) FdN →
    MeasurableSet (kap X u '' (FdN ∩ X.NinfU u)) ∧
      volume (kap X u '' (FdN ∩ X.NinfU u)) = ENNReal.ofReal (covolN X u / twoU X)
end Formalism.L2.SG.Pf.LsNc5


