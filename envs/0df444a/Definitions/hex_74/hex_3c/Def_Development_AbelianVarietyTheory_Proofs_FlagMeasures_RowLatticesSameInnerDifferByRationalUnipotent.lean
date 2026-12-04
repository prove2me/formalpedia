-- Prove2me | Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:07:41.180051+00:00
-- url     : https://prove2.me/theorems/743c5638-e4bb-5fed-82ae-8e3942ba43c3
-- title:
--   Row Lattices Same Inner Differ By Rational Unipotent
-- statement:
--   Definitions and structural lemmas for Row Lattices Same Inner Differ By Rational Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesSameInnerDifferByRationalUnipotent.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SameInner
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def pr (e f : Fin r → S.V) : S.V →ₗ[E] S.V :=
  LinearMap.id - ∑ a, (S.hT (f a)).smulRight (e a) - ∑ a, (S.hT (e a)).smulRight (f a)
def DualFr (e f : Fin r → S.V) : Prop :=
  (∀ a b, S.hT (e a) (e b) = 0) ∧ (∀ a b, S.hT (f a) (f b) = 0) ∧
    ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0
variable {e f : Fin r → S.V}
end Gen
end GlobalTheory.SameInner
namespace GlobalTheory.SameInner
section Gen2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f fa fb : Fin r → S.V}
def G (e fa fb : Fin r → S.V) (σ : S.V →ₗ[E] S.V) : S.V →ₗ[E] S.V :=
  ∑ a, (S.hT (fa a)).smulRight (e a) + ∑ a, (S.hT (e a)).smulRight (fb a) + pr e fb ∘ₗ σ ∘ₗ pr e fa
variable (σ : S.V ≃ₗ[E] S.V) (hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y)
  (hσX : ∀ x ∈ Submodule.span E (Set.range e), σ x ∈ Submodule.span E (Set.range e))
  (hσX' : ∀ x ∈ Submodule.span E (Set.range e), σ.symm x ∈ Submodule.span E (Set.range e))
end Gen2
end GlobalTheory.SameInner
namespace GlobalTheory.SameInner
section Gen3
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T : E} (F0 : FlagG S r T)
end Gen3
end GlobalTheory.SameInner
namespace GlobalTheory.SameInner
section Gen4
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E} (F0 : FlagG S r T)
variable {F0} (σ : S.V ≃ₗ[E] S.V) (hσe : ∀ i : Fin r, σ (F0.e i) - F0.e i ∈ F0.Xa i.val)
include hσe
end Gen4
end GlobalTheory.SameInner
namespace GlobalTheory.SameInner
end GlobalTheory.SameInner
namespace GlobalTheory.SameInner
section Gen5
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen5
end GlobalTheory.SameInner
namespace GlobalTheory.Unfold
open Formalism.L2.SG.NGData
end GlobalTheory.Unfold


