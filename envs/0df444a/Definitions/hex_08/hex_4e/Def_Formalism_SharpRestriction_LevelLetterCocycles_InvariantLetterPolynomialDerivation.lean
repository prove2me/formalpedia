-- Prove2me | Definitions.hex_08.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterPolynomialDerivation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterPolynomialDerivation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:26.424104+00:00
-- url     : https://prove2.me/theorems/084e150a-5b32-571b-a101-cb3735e6a323
-- title:
--   Invariant Letter Polynomial Derivation
-- statement:
--   Definitions and structural lemmas for Invariant Letter Polynomial Derivation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterPolynomialDerivation.lean

import Definitions.hex_fb.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_CocyclesToWachVectorsBoundOfExtTool
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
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
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section Op
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
def uniformizerInverse : W.EE := Ring.inverse (algebraMap (LetA O n) W.EE W.π₀)
def derivationOnWachModule : W.DD T →ₗ[O] W.DD T := Formalism.MainNotions.LiftingTheory.lifta_δ W T (uniformizerInverse W)
def DerivationPreservesQLattice [NeZero n] : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (i : ZMod n) (k : ℤ) (x : W.DD T),
    Formalism.MainNotions.CrystallineLiftingInputs.InQN W T i k x → Formalism.MainNotions.CrystallineLiftingInputs.InQN W T i k (Formalism.MainNotions.CrystallineLiftingInputs.dOp W T x)
def QLattice (c : ZMod n) (k : ℕ) (x : W.DD T) : Prop :=
  Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x ∧ Formalism.MainNotions.LiftingTheory.qp W ^ k • x ∈ W.N T
end Op
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
end


