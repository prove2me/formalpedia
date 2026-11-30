-- Prove2me | Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:06:01.926053+00:00
-- url     : https://prove2.me/theorems/8b1338bc-f4eb-4931-b0b2-968cfa02100e
-- title:
--   Family Packet Of Equivalent Statement
-- statement:
--   Definitions and structural lemmas for Family Packet Of Equivalent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfEquivalentStatement.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section HS
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
end HS
section Pair
variable {D : D7}
def aT (X : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u') : ℝ := Real.sqrt (hsNormSq (X.Jt t))
def wP (X : TermTie D) {u u' : D.what₂.Word} (p : D.s.Pair u u') : ℝ :=
  X.wRow p * (aT X (D.s.pfst p) * aT X (D.s.psnd p))
end Pair
section Rows
open Classical
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def RowBound (Q : D.s.Pair u u' → Prop) (B : ℝ) : Prop :=
  ∀ S : Finset (D.s.Pair u u'), (∀ p ∈ S, Q p) →
    ∑ p ∈ S, wP X p ≤ massRows D Y.F0 Y.what₂ * dimPi (hc := D.hcW) u * B
def ndP (p : D.s.Pair u u') : Prop :=
  BNondeg (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.beta p)
def clsND (s : ℕ) (p : D.s.Pair u u') : Prop :=
  D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧ D.s.s0 p = s ∧ ndP X p
def clsDeg (s : ℕ) (p : D.s.Pair u u') : Prop :=
  D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧ D.s.s0 p = s ∧ ¬ ndP X p
def clsOne (p : D.s.Pair u u') : Prop :=
  D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
    D.s.generic (D.s.pfst p) ∧ D.s.generic (D.s.psnd p) ∧ D.s.s0 p = 1 ∧ ¬ D.s.scalarPair p
end Rows
section Num
variable (D : D7) (large₂ : SizeData₂ D)
def XiB (u : D.what₂.Word) (C : ℝ) (s : ℕ) : ℝ :=
  XiS D u (Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.m : ℝ))) C s
end Num
section Main
def rDD (D : D7) (u' : D.what₂.Word) : ℝ := (D.duS u' : ℝ) / D.what₂.Dstar
def oneB (D : D7) (large₂ : SizeData₂ D) (C : ℝ) : ℝ :=
  C ^ D.R.f * LatticeSumBounds.bigH C (2 * D.R.rS + 2) D.R.f large₂.sc.b ^ (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3) * GamS D large₂ *
    Real.exp (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) *
    Real.sqrt ((C * (gg D)⁻¹ ^ (2 * D.R.rS + 1) * ((D.R.k : ℝ) ^ D.R.rS)⁻¹) ^ (D.R.k * D.R.f))
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def RowsND (C : ℝ) : Prop :=
  ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsND X s)
    (LatticeSumBounds.ndRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C) * rDD D u')
def RowsDeg (C : ℝ) : Prop :=
  ∀ s, 2 ≤ s → s ≤ D.R.k → RowBound X Y (clsDeg X s)
    (LatticeSumBounds.degRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C))
def RowsOne (C : ℝ) : Prop := RowBound X Y clsOne (oneB D large₂ C * rDD D u')
end Main
section Fam
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
def RowsF : Prop :=
  ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u',
    Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A →
      RowsND (X x hx i) (Y x hx i u u') C ∧ RowsDeg (X x hx i) (Y x hx i u u') C ∧
        RowsOne (X x hx i) (Y x hx i u u') C
end Fam
section Dict
open Matrix
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Dict
section Term
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Term
section Missing
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def TermPtsTie : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t →
    TermPts D u u' (fun τ => (Y.W τ).z) (fun τ => (Y.W τ).z') (Y.γ t) (Y.pt t)
def LatticeDeterminantFactorization : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 →
    G0 (X.abelian₂ t) (gS D) (X.fl t) (X.fl' t) =
      (∏ τ, Gz D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ) * ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f)
variable {X}
end Missing
section Size
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Size
section AuxiliaryNormPrimes
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
end AuxiliaryNormPrimes
end Formalism.MainNotions.BridgeLemma
end


