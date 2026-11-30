-- Prove2me | solution 1 for GlobalTheory.Cusp.mapVec_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:25:33.188132+00:00
-- url     : https://prove2.me/submissions/e11010d4-1edb-4117-843d-bfafaa6f1ecb

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]
variable {R} {R' : Type} [CommRing R'] [Algebra F R']
namespace GlobalTheory.Cusp
theorem _root_.solution (φ : R →ₐ[F] R') (y z : Fin V.rank → R ⊗[F] E) :
    mapVec V φ (y - z) = mapVec V φ y - mapVec V φ z := funext fun _ => map_sub _ _ _
end GlobalTheory.Cusp
