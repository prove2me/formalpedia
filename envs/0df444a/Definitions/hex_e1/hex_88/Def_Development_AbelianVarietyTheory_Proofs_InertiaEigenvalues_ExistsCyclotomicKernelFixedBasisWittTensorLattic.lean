-- Prove2me | Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:16:52.743298+00:00
-- url     : https://prove2.me/theorems/e188b534-88c5-51f0-94fa-a3f6b9cce8b4
-- title:
--   Exists Cyclotomic Kernel Fixed Basis Witt Tensor Lattic
-- statement:
--   Definitions and structural lemmas for Exists Cyclotomic Kernel Fixed Basis Witt Tensor Lattic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.FixedBasis
section Average
variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]
end Average
section Complete
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
def mult (M : Type) [AddCommGroup M] [Module R M] (p : R) (n : ℕ) : Submodule R M :=
  LinearMap.range (LinearMap.lsmul R M (p ^ (n + 1)))
end Complete
section Independent
end Independent
section Generic
variable {H Z O W T ι κ : Type} [Group H] [CommRing Z] [CommRing O] [CommRing W] [Algebra Z O]
  [Algebra Z W] [AddCommGroup T] [Module O T] [Module Z T] [IsScalarTower Z O T] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
end Generic
section Concrete
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
section Lattice
variable {G L O : Type} [Group G] [TopologicalSpace G] [Field L] [Algebra ℚ_[l] L] [CommRing O]
  [Algebra O L] [TopologicalSpace L] [Algebra ℤ_[l] O] [FiniteDimensional ℚ_[l] L]
  [IsTopologicalRing L] [T2Space L] [ContinuousSMul ℚ_[l] L]
end Lattice
end Concrete
end GlobalTheory.HWL.FixedBasis


