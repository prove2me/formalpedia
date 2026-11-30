-- Prove2me | Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:15:45.022212+00:00
-- url     : https://prove2.me/theorems/a162a40a-1ba2-5fed-a246-1a85eac3712d
-- title:
--   Exists Weak Topology Witt Tilt Tensor
-- statement:
--   Definitions and structural lemmas for Exists Weak Topology Witt Tilt Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
namespace GlobalTheory.WeakTop
section Val
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]
end Val
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [TopologicalSpace R]
@[reducible] def wittTop (p : ℕ) (R : Type) [TopologicalSpace R] :
    TopologicalSpace (WittVector p R) :=
  TopologicalSpace.induced WittVector.coeff inferInstance
end Witt
section Tensor
variable {R O W T ι : Type} [CommRing R] [CommRing O] [Algebra R O] [CommRing W] [Algebra R W]
  [AddCommGroup T] [Module O T] [Module R T] [IsScalarTower R O T] [Fintype ι] [DecidableEq ι]
def coords (W : Type) [CommRing W] [Algebra R W] (O : Type) [CommRing O] [Algebra R O] [Module O T]
    [IsScalarTower R O T] (b : Module.Basis ι R T) : ((O ⊗[R] W) ⊗[O] T) ≃+ (ι → W) :=
  (TensorProduct.comm O (O ⊗[R] W) T).toAddEquiv.trans
    ((AlgebraTensorModule.cancelBaseChange R O O T W).toAddEquiv.trans
      ((TensorProduct.equivFinsuppOfBasisLeft b).toAddEquiv.trans
        (Finsupp.linearEquivFunOnFinite R W ι).toAddEquiv))
end Tensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
end GlobalTheory.WeakTop


