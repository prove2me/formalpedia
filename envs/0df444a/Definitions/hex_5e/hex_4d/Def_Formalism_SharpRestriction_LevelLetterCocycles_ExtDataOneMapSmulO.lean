-- Prove2me | Definitions.hex_5e.hex_4d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:03.394125+00:00
-- url     : https://prove2.me/theorems/5e4deb57-662d-5191-b02c-7a5f34ebb95f
-- title:
--   Ext Data One Map Smul O
-- statement:
--   Definitions and structural lemmas for Ext Data One Map Smul O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtDataOneMapSmulO.lean

import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def extDataOne_Rel (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (Mi hi : ZMod n → ℕ) (a N : ℕ)
    (y z : W.DD T) (μ ν : ZMod n → W.DD T) : Prop :=
  ∀ i : ZMod n, DL W T i (μ i) ∧ DL W T i (ν i) ∧
    InPN W T 1 (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • z) + (W.γ T (μ i) - μ i)) ∧
    qp W ^ Mi i • (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i) ∈ W.N T ∧
    (∃ s : ℕ, ((PD.p : ℕ) : O) ^ s • (qp W ^ hi i •
      (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i)) ∈
        pullJ W T (i - 1) 1) ∧
    ((PD.p : ℕ) : O) ^ N • ν i - qp W ^ a • μ i ∈ W.N T
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
end


