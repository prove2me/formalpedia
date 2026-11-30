-- Prove2me | Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:22.516356+00:00
-- url     : https://prove2.me/theorems/381ad202-b93d-5e5d-b9ff-71c5cd3b9132
-- title:
--   Level Clause Of Open Tool
-- statement:
--   Definitions and structural lemmas for Level Clause Of Open Tool, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
section Alg
variable {R : Type} [CommRing R]
end Alg
section Core
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def boxM (d : ℕ) (b : ZMod n → ℕ) (S η : ℕ) (i : ZMod n) : ℕ :=
  if (i.val + d) % 2 = 0 then b i + S else η
def boxh (d : ℕ) (b : ZMod n → ℕ) (S η : ℕ) (i : ZMod n) : ℕ :=
  if (i.val + d) % 2 = 0 then η else b i + S
def QToolOpen [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ)
    (Mi hi : ZMod n → ℕ),
    Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m → Formalism.MainNotions.LiftingTheory.JumpsLet W T₁ Mi hi →
    (∀ i : ZMod n,
      Formalism.MainNotions.LiftingTheory.Kills W F i (W.π₀ ^ (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi / (PD.p - 1) + 1))) ∧
    ∀ (Y : LocLat G Qp LL O) (ι : LatHom T₂.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (G := G) (Qp := Qp) (LL := LL) (O := O) ι π → IsCrys PD Y.ρ →
      ∀ i : ZMod n,
        Formalism.MainNotions.LiftingTheory.Kills W π i (W.π₀ ^ (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi / (PD.p - 1) + 1)) ∧
        Formalism.MainNotions.LiftingTheory.Kills W π i (Formalism.MainNotions.LiftingTheory.lp W (Formalism.MainNotions.LiftingTheory.eWA PD.p (Formalism.MainNotions.LiftingTheory.Hmax n Mi hi)))
end Core
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
section RNum
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (LL : FinExt l)
end RNum
section RDef
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def RToolNum (W : LocWach PD LL O v n) : Prop :=
  cR W 0 = 0 ∧ ∀ j j' : ℤ, j ≠ j' →
    v (cR W j - cR W j') = ((padicValInt PD.p (j - j') : ℚ) : WithTop ℚ)
def RToolMod [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W →
    ∀ (T : LocLat G Qp LL O), IsCrys PD T.ρ →
    ∀ (i : ZMod n) (y y' : ℤ) (Bd : ℕ), y' < y →
      (∀ τ, Formalism.MainNotions.LiftingTheory.Over W τ i → JumpsInV PD T.ρ τ (Set.Icc (-(Bd : ℤ)) Bd)) →
      (∀ x, InQN W T i y x → InQN W T i y (dOp W T x)) ∧
      (∀ x, InQN W T i y' x → InQN W T i y' (dOp W T x)) ∧
      (∀ x, InQN W T i y x → InQN W T i y' (((PD.p : ℕ) : O) • x) → InQN W T i y' x) ∧
      ∃ k : ℕ, ∀ x, InQN W T i y x →
        InQN W T i y' (((PD.p : ℕ) : O) ^ k •
          dProd W T ((rootsR W T i y y' Bd).sort (· ≤ ·)) x)
end RDef
end Formalism.MainNotions.CrystallineLiftingInputs


