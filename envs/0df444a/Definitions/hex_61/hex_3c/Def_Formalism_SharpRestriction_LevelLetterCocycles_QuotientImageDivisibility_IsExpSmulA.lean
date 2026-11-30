-- Prove2me | Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:32.388349+00:00
-- url     : https://prove2.me/theorems/613c53b2-9ce2-4b27-92ba-d74cb5ac9710
-- title:
--   Is Exp Smul A
-- statement:
--   Definitions and structural lemmas for Is Exp Smul A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IsExpSmulA.lean

import Mathlib
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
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
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
section Crit
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def GamNΔ : Prop :=
  ∀ (T : LocLat G Qp LL O), IsCrys PD T.ρ → ∀ (i : ZMod n) (ζ ζ' : LL) (δ : W.Gam) (a : ℕ),
    IsPrimitiveRoot ζ PD.p → ζ' = ζ ^ a →
    ((1 : ℕ) : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ δ : O) - (a : LL)) →
    ∀ (x : ↥(W.N T)) (hx : W.γD T δ (x : W.DD T) ∈ W.N T) (k : ℤ),
      W.levN T i ζ ⟨W.γD T δ x, hx⟩ k = (algebraMap O LL (W.χΓ δ : O)) ^ k • W.levN T i ζ' x k
def PtTrans : Prop :=
  ∀ ζ ζ' : LL, IsPrimitiveRoot ζ PD.p → IsPrimitiveRoot ζ' PD.p → ∃ δ ∈ W.DelF, ∃ a : ℕ,
    ζ' = ζ ^ a ∧ ((1 : ℕ) : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ δ : O) - (a : LL))
end Crit
end Formalism.MainNotions.N.Pv.LocalLengthBound


