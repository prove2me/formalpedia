-- Prove2me | Definitions.hex_07.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:40.311377+00:00
-- url     : https://prove2.me/theorems/07ed8b55-a4a0-4c21-90ce-dc7fb0825d96
-- title:
--   Inv Lev Core Of
-- statement:
--   Definitions and structural lemmas for Inv Lev Core Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvLevCoreOf.lean

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_db.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrecompConst
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
import Theorems.hex_e7.hex_64.Thm_Formalism_CL_CSharpG_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ab.hex_10.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_ev_letE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.UnusedSlot80.InvW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
structure LevEv (W : LocWach PD LL O v n) (a : ZMod n) (s : ℕ) where
  F : Type
  fF : Field F
  algOF : Algebra O F
  hp : ((PD.p : ℕ) : F) ≠ 0
  ev : Rs F PD.p s → LetA O n →+* F
  ev_O : ∀ ζ (x : O), ev ζ (algebraMap O (LetA O n) x) = algebraMap O F x
  ev_letE : ∀ ζ, ev ζ (letE a) = 1
  ev_ps : ∀ ζ, ev ζ (ps W s) = 0
  ev_pt : ∀ t, t ≠ s → ∀ ζ, ev ζ (ps W t) ≠ 0
  σ : W.Gam → (ZMod (PD.p ^ (s + 1)))ˣ
  ev_γ : ∀ g ζ x, ev ζ (W.γA g x) = ev (powR F PD.p s (σ g) ζ) x
  gen : Subgroup.closure (insert (σ W.gam) (σ '' (W.DelF : Set W.Gam))) = ⊤
  div : ∀ g ∈ W.AΔ, (∀ ζ, ev ζ g = 0) → ∃ (κ : ℕ) (w : LetA O n), w ∈ W.AΔ ∧
    ((PD.p : ℕ) : LetA O n) ^ κ * (letE a * g) = ps W s * w
  rat : ∀ g ∈ W.AΔ, ∀ d ∈ W.AΔ, (∀ ζ, ev ζ d ≠ 0) → ∀ c : F, (∀ ζ, ev ζ g = c * ev ζ d) →
    ∃ (κ : ℕ) (x : O), ((PD.p : ℕ) : F) ^ κ * c = algebraMap O F x
attribute [instance] LevEv.fF LevEv.algOF
end Core
end Formalism.MainNotions.UnusedSlot80.InvW


