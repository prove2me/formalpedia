-- Prove2me | Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:55.426722+00:00
-- url     : https://prove2.me/theorems/074002e5-28ba-4377-a4e9-7db7268cb35b
-- title:
--   Arc Parameters Shift Invariant
-- statement:
--   Definitions and structural lemmas for Arc Parameters Shift Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
section Comb
variable {n : ℕ} (a : ZMod n)
def sh {α : Type*} (f : ZMod n → α) : ZMod n → α := fun i => f (i - a)
def shC (cuts : Finset (ZMod n)) : Finset (ZMod n) := cuts.image (· + a)
variable [NeZero n]
end Comb
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
variable [Fintype (K →ₐ[Qp] LL)]
end Formalism.MainNotions.WachCoordinates.Br


