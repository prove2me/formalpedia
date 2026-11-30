-- Prove2me | Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:04:52.186471+00:00
-- url     : https://prove2.me/theorems/5903af05-5da5-4ec9-b0e7-1ea40e714641
-- title:
--   Weight Vector Small Shares Seven
-- statement:
--   Definitions and structural lemmas for Weight Vector Small Shares Seven, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesSeven.lean

import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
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
section AtRecord
variable {D : D7} (L : SizeData₂ D)
def ThickSetDensity : Prop := L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n
variable {L}
def ChBadp_at (X : G.Inst D L) : Prop :=
  ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p * ((badTops X p).card : ℝ) ≤ (D.host.TT.card : ℝ) * L.sc.x ^ (-2 + L.sc.eps)
variable (L)
open Classical in

def cands (K : G.Consts) : Finset ℕ := (Finset.range ⌈L.sc.X'⌉₊).filter (fun p => G.Cand D L K p)
variable {L}
open Classical in

def ChW_at (X : G.Inst D L) (K : G.Consts) : Prop :=
  ∑ p ∈ cands L K, Real.log p / p *
      ((if L.sc.x ^ (-L.sc.eps) < G.Sig X K (G.aL L) (G.bL L) p then 2 else 0) +
        4 * G.Sig X K (G.aL L) (G.bL L) p) ≤ L.sc.x ^ (-9 : ℝ)
end AtRecord
section Family
variable {eps : ℝ} (Fm : FamP eps)
def ThickSetDensityEventually : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ThickSetDensity (Fm.L x i)
def ChosenBadp : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ChBadp_at (Fm.Gx x i)
def ChosenW : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ∃ (i0 : Fm.Ix x) (av bv : ℕ → ℤ),
    (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (av t) ∧ (Fm.L x i0).sc.b' ≤ (bv t : ℝ) ∧ (bv t : ℝ) ≤ Fm.bTop x) ∧
    ∀ i : Fm.Ix x, (∀ t : (Fm.D x i).host.TT,
        (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val) → ChW_at (Fm.Gx x i) Fm.GK
def ChosenWS : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ∃ (i0 : Fm.Ix x) (av bv : ℕ → ℤ),
    (∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (av t) ∧ (Fm.L x i0).sc.b' ≤ (bv t : ℝ) ∧ (bv t : ℝ) ≤ Fm.bTop x) ∧
    (∃ i1 : Fm.Ix x, ∀ t : (Fm.D x i1).host.TT,
        (Fm.L x i1).aT t = av (t : (Fm.D x i1).R.A).val ∧
        (Fm.L x i1).bT t = bv (t : (Fm.D x i1).R.A).val) ∧
    ∀ i : Fm.Ix x, (∀ t : (Fm.D x i).host.TT,
        (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val) → ChW_at (Fm.Gx x i) Fm.GK
def Chosen7 (CH C0 C5 c6 : ℝ) : Prop :=
  ThickSetDensityEventually Fm ∧ ChosenTT Fm ∧ ChosenBadp Fm ∧ ChosenWS Fm ∧ ChosenQD Fm C5 ∧ ChosenThin Fm c6 ∧
    ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH
def WeightVectorSmallSharesSeven (C0 CH : ℝ) : Prop := ∃ C5 c6 : ℝ, 0 < C5 ∧ 0 < c6 ∧ Chosen7 Fm CH C0 C5 c6
end Family
end Formalism.MainNotions
end


