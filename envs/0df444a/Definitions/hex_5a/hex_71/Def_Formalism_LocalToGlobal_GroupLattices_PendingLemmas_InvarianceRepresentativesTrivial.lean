-- Prove2me | Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:33:58.341271+00:00
-- url     : https://prove2.me/theorems/5a711d62-0e43-5ce6-9d24-a9ff60969abd
-- title:
--   Invariance Representatives Trivial
-- statement:
--   Definitions and structural lemmas for Invariance Representatives Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
section Local
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
end Local
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
section Kap
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
def pP (K : Type) [Field K] (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) : K :=
  ∏ v : X.Pl, (p : K) ^ (-(X.vm v (j + 1) *
    ordP (X.G.P.W v) p (B v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det))
def chiC (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) : Kc :=
  algebraMap X.G.Kf Kc (algebraMap X.G.O X.G.Kf (((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O))
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
include hp0
end Kap
section Ker
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
def eSX (j : ℕ) (La : X.Lt j) : X.G.Kf := ∏ v : X.Pl, (p : X.G.Kf) ^ (X.vm v (j + 1) * len X v j La.2)
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
def DelEquivOn (Gd : ∀ j, (X.Pj j).Xsp → Prop) : Prop :=
  ∀ (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (f : MvPowerSeries (X.ZA j) Kc), Gd j G →
    delF X Kc j ((X.Pj j).natAct A G) (SA X Kc j (glAt X j A) f) = cA X Kc j (glAt X j A) • delF X Kc j G f
def VtIn (Gd : ∀ j, (X.Pj j).Xsp → Prop) : Prop := ∀ j, ∀ G ∈ (X.Pj j).Vtup, Gd j G
def VtGood : Prop := VtIn X (GoodG X Kc)
end Ker
section Geo
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
def thGeo (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) : MvPowerSeries (X.ZA j) Kc :=
  SA X Kc j (gamAt X j La.1 (delt X hfin j La.1 La.2))
    (ThR j (La.1, (X.Lv.lev j La.1).smul (delt X hfin j La.1 La.2)⁻¹ La.2) La')
def StabGeo : Prop :=
  ∀ j (c : X.Lv.comp j) (L0 : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (ε : (X.Lv.lev j c).Γ), (c, L0) ∈ repOf X.Lv hfin j →
    (X.Lv.lev j c).smul ε L0 = L0 → SA X Kc j (gamAt X j c ε) (ThR j (c, L0) La') = ThR j (c, L0) La'
end Geo
section Rec
def RationalInvarianceOnValues {X : Sys p} (Y : Pend X) (Gd : ∀ j, (X.Pj j).Xsp → Prop) : Prop :=
  ∀ j < X.mm, ∀ (c : X.Lv.comp j) (L : (X.Pj j).Tup) (La' : X.Lt (j + 1)) (γ : (X.Lv.lev j c).Γ)
    (G : (X.Pj j).Xsp), Gd j G → (X.Pj j).IsLatTup L → (X.Pj (j + 1)).IsLatTup La'.2 →
      Y.ker j (c, (X.Lv.lev j c).smul γ L) La' ((((X.Lv.lev j c).χ γ : X.G.Oˣ) : X.G.O) • (X.Lv.lev j c).actX γ G) =
        Y.ker j (c, L) La' G
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
abbrev pendN : Pend X :=
  letI := wittFractionAlgebraCp p
  letI := algKfC E
  pendC X E hfin hst be (thFN X ℂ_[p] hfin Th0)
abbrev pendR (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p]) : Pend X :=
  letI := wittFractionAlgebraCp p
  letI := algKfC E
  pendN X E hfin hst be (thGeo X ℂ_[p] hfin ThR)
end Rec
end Formalism.L2.G.Pend


