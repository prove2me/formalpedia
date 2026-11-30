-- Prove2me | Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:06:15.785789+00:00
-- url     : https://prove2.me/theorems/ca361c85-f635-5d2d-a117-e99c2d8ab844
-- title:
--   Tate Dual Crystalline
-- statement:
--   Definitions and structural lemmas for Tate Dual Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TateDualCrystalline.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HTW
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
def TateDualRule {G : Type}
    [Group G]
    [TopologicalSpace G]
    {Qp K₀ K : Type}
    [Field Qp]
    [Field K₀]
    [Field K]
    [Algebra Qp K₀]
    [Algebra Qp K]
    [Algebra K₀ K]
    [IsScalarTower Qp K₀ K]
    {B BdR : Type}
    [CommRing B]
    [CommRing BdR]
    [Algebra Qp B]
    [Algebra K₀ B]
    [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR]
    [Algebra K₀ BdR]
    [Algebra K BdR]
    [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR]
    [IsScalarTower Qp K₀ BdR]
    [TopologicalSpace Qp] (PD : PeriodData G Qp K₀ K B BdR) : Prop :=
  ∀ (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] (O : Type) [CommRing O]
    [Algebra O LL], GoodO (Qp := Qp) LL O →
  ∀ (A A' : GRep G Qp LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsCrys PD A.ρ → IsDual1 PD A.ρ A'.ρ P →
    IsCrys PD A'.ρ ∧ ∀ (τ : K →ₐ[Qp] LL) (a : ℤ), multV PD A'.ρ τ (-a - 1) = multV PD A.ρ τ a
end GlobalTheory.HTW
namespace GlobalTheory.Published
open Formalism.BasicNotions Formalism.BasicNotions.Loc
def TateDualCrystalline : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ K : FinExt l, GlobalTheory.HTW.TateDualRule (P.PD K)
end GlobalTheory.Published


