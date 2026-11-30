-- Prove2me | Definitions.hex_50.hex_a8.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T02:59:44.360158+00:00
-- url     : https://prove2.me/theorems/50a87110-800a-5216-b496-d53c5781edc1
-- title:
--   Twist Def
-- statement:
--   Definitions and structural lemmas for Twist Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistDef.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
namespace UpperTheory.N.TwistK
section
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
def TBe (PD : PeriodData G Qp K₀ K B BdR) (LL O : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O]
    [Algebra O LL] (I : Subgroup G) : Prop :=
  ∀ (e : ℕ) (Ve : LocLat G Qp LL O), Module.finrank LL Ve.V = 1 →
    (∀ g x, Ve.ρ g x = ((algebraMap Qp LL (PD.χ g : Qp))⁻¹) ^ e • x) →
    (∀ n : ℕ, Module.length O ↥(Submodule.torsionBy O (DivisibleCohomology Ve.L ⧸ divisibleFiniteCohomology PD Ve.L)
        (((PD.p : ℕ) : O) ^ n)) ≤ (((Module.finrank Qp K + 1) * n : ℕ) : ℕ∞) * lenOl PD (O := O)) ∧
    (0 < e → HfD PD Ve.L = BD Ve.L) ∧
    (e = 0 → ∀ c : G → Ve.V ⧸ Ve.L.T, c ∈ HfD PD Ve.L ↔
      (c ∈ divisibleCocycles Ve.L ∧ ∃ x, ∀ g ∈ I, c g = actD Ve.L g x - x))
end
end UpperTheory.N.TwistK
end


