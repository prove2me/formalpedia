-- Prove2me | Definitions.hex_53.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:10:48.990437+00:00
-- url     : https://prove2.me/theorems/531891e6-5d93-49f0-81f9-5036a9064a0f
-- title:
--   T2 Space Scalar Tensor Ext
-- statement:
--   Definitions and structural lemmas for T2 Space Scalar Tensor Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/T2SpaceScalarTensorExt.lean

import Mathlib
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
instance imt (v : HeightOneSpectrum (𝓞 F)) : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
def mulE (e : E) : (Fin n → Fv F v ⊗[F] E) →ₗ[Fv F v] (Fin n → Fv F v ⊗[F] E) :=
  LinearMap.pi fun i => (LinearMap.mulLeft (Fv F v) (inclR (F := F) (Fv F v) e)) ∘ₗ LinearMap.proj i
end MassDataIdxK


