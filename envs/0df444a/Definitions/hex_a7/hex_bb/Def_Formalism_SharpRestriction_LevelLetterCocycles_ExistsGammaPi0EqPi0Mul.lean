-- Prove2me | Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:48:20.733043+00:00
-- url     : https://prove2.me/theorems/a7bb3b94-b634-5bb4-b928-7dffd19e90dd
-- title:
--   Exists Gamma Pi0 Eq Pi0 Mul
-- statement:
--   Definitions and structural lemmas for Exists Gamma Pi0 Eq Pi0 Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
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
namespace Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
abbrev γL : Module.End O W.EE := (W.γE W.gam).toLinearMap
def fac (e : ℕ) (i : ℤ) : Polynomial O :=
  Polynomial.X ^ (PD.p ^ e) - Polynomial.C (((W.χΓ W.gam) ^ (i * (PD.p : ℤ) ^ e) : Oˣ) : O)
section ThetaShiftProofs
open Formalism.MainNotions.LocalTheoryWindows
def mmF (A : ArcP n) : LT → ℕ
  | .thin => A.G₀
  | .up b => b + A.S
  | .down _ => 0
def dnF : LT → ℕ
  | .thin => 0
  | .up _ => 0
  | .down b => b
def nnNF (A : ArcP n) : LT → ℕ
  | .thin => A.G₀
  | .up _ => 0
  | .down b => b + A.S
def nnDF : LT → ℕ
  | .thin => 0
  | .up b => b
  | .down _ => 0
end ThetaShiftProofs
section Pi0
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
def InIdπ (a : ZMod n) (e : ℕ) (α : ℕ → ℤ) (f : W.EE) : Prop :=
  ∃ u ∈ W.AΔ, ιE (denI W e α) * f = ιE (letE a * numI W e α * (W.π₀ * u))
end Pi0
section Down
def αk (e s : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℕ → ℤ := fun t => if t = s then (k : ℤ) else -(d t : ℤ)
end Down
section Main
open Formalism.MainNotions.LocalTheoryWindows
end Main
end Formalism.MainNotions.UnusedSlot80.KWP


