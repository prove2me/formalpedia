-- Prove2me | Definitions.hex_70.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGlobalFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGlobalFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:20:12.739547+00:00
-- url     : https://prove2.me/theorems/705459e4-9447-50b8-bc20-b022313cdf49
-- title:
--   Seesaw Pair Restriction Global Factor
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Restriction Global Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGlobalFactor.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_8d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoublingSchrodingerFormulaStatement
import Definitions.hex_a5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedWStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.DblUniq
open scoped Classical
abbrev ev0 {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ] : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : (κ → AF F) => ℂ) 0
variable {F : Type} [Field F] [NumberField F] {V V₁ : Type} [AddCommGroup V] [Module (AF F) V] [AddCommGroup V₁]
  [Module (AF F) V₁] {b : V → V → AF F} {b₁ : V₁ → V₁ → AF F} {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
end GlobalTheory.DblUniq


