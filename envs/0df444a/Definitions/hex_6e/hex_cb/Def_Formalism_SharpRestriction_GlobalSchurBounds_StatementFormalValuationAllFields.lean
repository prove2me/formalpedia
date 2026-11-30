-- Prove2me | Definitions.hex_6e.hex_cb.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFormalValuationAllFields
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_StatementFormalValuationAllFields
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:47:47.071296+00:00
-- url     : https://prove2.me/theorems/6ecb01f6-1ee1-58fa-9f22-1ffb5180bb78
-- title:
--   Statement Formal Valuation All Fields
-- statement:
--   Definitions and structural lemmas for Statement Formal Valuation All Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementFormalValuationAllFields.lean

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
section Numbers
variable {n' : ℕ}
def Fv (p rb : ℕ) (TT : Finset (Fin n')) (nu : Fin n' → ℕ → ℤ) : ℝ :=
  (gam p - 1 / (p : ℝ)) * ∑ s : Fin n', (low rb TT nu s : ℝ)
end Numbers
section Val
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
end Val
section Core
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc) (Sh : Shape)
def InMM (vp : Kc) (Th : MvPowerSeries Sh.ZV Kc) : Prop :=
  ∃ u : ∀ v : Fin Sh.nV, Fin (Sh.n' v) → Kc, (∀ v s, u v s ∈ Oc) ∧
    Sh.InProd Oc p (fun v => Sh.hhV p v (u v)) (Sh.atPi vp Th)
def formalValuationLowerBound (rb : ℕ) (nu : Sh.Wt) (TT : ∀ v, Finset (Fin (Sh.n' v))) : ℝ :=
  ∑ v, (gsum p (TT v) (nu v) + Fv p rb (TT v) (nu v) - de p Sh.r0 Sh.r1 rb (TT v) (nu v))
def FormalValuationOneSeries (rb : ℕ) (nu : Sh.Wt) (Th : MvPowerSeries Sh.ZV Kc) : Prop :=
  ∀ (TT : ∀ v, Finset (Fin (Sh.n' v))) (I : Sh.ColCh),
    gaussGe p Oc (FormalGroupSystem.applyD (Sh.PI rb nu I) Th) (formalValuationLowerBound p Sh rb nu TT)
def FormalValuationBoundInHidaSetting : Prop :=
  ∀ (rb : ℕ) (nu : Sh.Wt) (vp : Kc) (Th : MvPowerSeries Sh.ZV Kc), HidaSetting p Oc Sh rb nu vp →
    InMM p Oc Sh vp Th → FormalValuationOneSeries p Oc Sh rb nu Th
end Core
def StatementFormalValuationAllFields : Prop := ∀ (p : ℕ) (Kc : Type) [Field Kc] (Oc : Subring Kc) (Sh : Shape), FormalValuationBoundInHidaSetting p Oc Sh
section AtG
variable {p : ℕ} [Fact p.Prime]
def FL_G (_D : D7) (X : FormalGroupSystem.Sys p) (Y : FormalGroupSystem.Pend X) : Prop :=
  ∀ j < X.mm, ∀ c : ℝ,
    (∀ (La : X.Lt j) (La' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 →
      ∀ (φ : Y.Frm j La La') (I : (shX X j).ColCh),
        gaussGe p Y.Oc (FormalGroupSystem.applyD ((shX X j).PI (rbX X j) (nuX X j) I) (ThX Y j La La' φ)) c) →
    ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Kz j G) (c - X.dG j)
end AtG
def TwoOrbitExponentialValuation : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (i0 : Fin 1) (t : Fin 1 → PowerSeries ℚ), IsLeaf p t → ∀ e : ℕ,
    padicValRat p (PowerSeries.coeff (p ^ 3 * p ^ e) ((-ze3 p t (posAdd i0 1)) ^ (p ^ e)) / ((p ^ e).factorial : ℚ)) =
      -(((p : ℤ) + 1) * (p : ℤ) ^ e + padicValNat p (p ^ e).factorial)
end Formalism.MainNotions.KernelEntryData
end


