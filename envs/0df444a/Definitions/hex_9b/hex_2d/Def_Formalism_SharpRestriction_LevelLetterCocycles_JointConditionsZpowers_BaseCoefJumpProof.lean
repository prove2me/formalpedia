-- Prove2me | Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:32:40.788841+00:00
-- url     : https://prove2.me/theorems/9b2d61e5-062f-4a26-af2b-492888e34c25
-- title:
--   Base Coef Jump Proof
-- statement:
--   Definitions and structural lemmas for Base Coef Jump Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseCoefJumpProof.lean

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace CJ
section Ext
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
noncomputable def extS (L : Type) [Field L] [Algebra K L] (S : Submodule K W) : Submodule L (L ⊗[K] W) :=
  LinearMap.range (S.subtype.baseChange L)
end Ext
section Equiv
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
end Equiv
section Main
open Formalism.WeaklyAdmissibleFiltrations
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
    [Algebra LL LL'] [IsScalarTower Qp LL LL'] {k : ℕ}
noncomputable abbrev rep {F : Type} [Field F] (M : G →* Matrix (Fin k) (Fin k) F) :
    Representation F G (Fin k → F) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin k) (Fin k) F ≃ₐ[F] _).toAlgHom.toRingHom.toMonoidHom.comp M
noncomputable abbrev EE (BB : Type) [AddCommGroup BB] [Module Qp BB] :
    LL' ⊗[LL] ((Fin k → LL) ⊗[Qp] BB) ≃ₗ[LL'] (Fin k → LL') ⊗[Qp] BB :=
  PI.CoefExt.coefEquiv
end Main
end CJ


