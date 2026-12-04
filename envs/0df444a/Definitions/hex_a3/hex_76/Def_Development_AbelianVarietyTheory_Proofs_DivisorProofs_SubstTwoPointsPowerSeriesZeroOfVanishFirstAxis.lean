-- Prove2me | Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:01:35.871949+00:00
-- url     : https://prove2.me/theorems/a3766f8e-b400-501c-92ef-2ea6f90eab22
-- title:
--   Subst Two Points Power Series Zero Of Vanish First Axis
-- statement:
--   Definitions and structural lemmas for Subst Two Points Power Series Zero Of Vanish First Axis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
abbrev NC (a : Fin d → MvPowerSeries τ C) : Prop := ∀ i, constantCoeff (a i) = 0
def ev1 (a : Fin d → MvPowerSeries τ C) (f : PS C 1 d) : MvPowerSeries τ C :=
  subst (fun p : Fin 1 × Fin d => (![a] : Fin 1 → Fin d → MvPowerSeries τ C) p.1 p.2) f
def ev2 (a b : Fin d → MvPowerSeries τ C) (f : PS C 2 d) : MvPowerSeries τ C :=
  subst (fun p : Fin 2 × Fin d => (![a, b] : Fin 2 → Fin d → MvPowerSeries τ C) p.1 p.2) f
section Germ
variable [CharZero C] {n m : ℕ} (hL : PS C 1 d) (h : PS C 2 d) (k : ℕ) (g : PS C n d)
def germ (ψ : Fin n → Fin d → MvPowerSeries τ C) (s : Fin m → Fin d → MvPowerSeries τ C)
    (t : Fin m → Fin m → Fin d → MvPowerSeries τ C) : MvPowerSeries τ C :=
  subst (fun q : Fin n × Fin d => ψ q.1 q.2) g *
    PowerSeries.subst ((k : C) • (∑ j, ev1 (ψ j) hL - ∑ b, ∑ b', ev2 (s b) (t b b') h)) (PowerSeries.exp C)
variable {hL h}
end Germ
section Exp
variable {v : AddValuation C (WithTop ℝ)} (L : LogFGL v d)
def exPt (w : Fin d → MvPowerSeries τ C) : Fin d → MvPowerSeries τ C := fun e => subst w (expOf L e)
end Exp
section Core
variable {Λ : Type} [Fintype Λ]
def lin (u : Λ → Fin d → C) (c : Λ → C) : Fin d → MvPowerSeries Λ C :=
  fun e => ∑ l, (c l * u l e) • (X l : MvPowerSeries Λ C)
variable [CharZero C] {v : AddValuation C (WithTop ℝ)} {R : Type} [CommRing R] [Algebra R C] {O : Type} [CommRing O]
  [StarRing O] (B : FB R d O)
def colSum {m : ℕ} (x : Fin m → O) (s : List (Fin m)) : Pt C m d :=
  s.foldr (fun b acc => addOf (B.FK C) (comp1 (B.actK C (x b)) (pt C d b)) acc) 0
variable {G : FGLaw C d} (hGF : G.F = B.FK C) (hG : ∀ a, MvIsInt v (subst (twoVars C d) (G.F a)))
  {m : ℕ} (col : Λ → Fin m) (u : Λ → Fin d → C) (σ : Fin m → O → C)
  (heig : ∀ a l, (dAct C B a).mulVec (u l) = σ (col l) a • u l)
def colExp (L : LogFGL v d) : Fin m × Fin d → MvPowerSeries Λ C :=
  fun q => exPt L (lin u fun l => if col l = q.1 then 1 else 0) q.2
def coefs {n : ℕ} (γ : Fin m → Fin n → C) (δ : Fin m → Fin m → C) : Fin n ⊕ Fin m ⊕ Fin m × Fin m → Λ → C :=
  Sum.elim (fun j l => γ (col l) j)
    (Sum.elim (fun b l => if col l = b then 1 else 0) fun q l => if col l = q.2 then δ q.1 q.2 else 0)
end Core
end GlobalTheory.ColApprox


