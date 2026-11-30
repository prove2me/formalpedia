-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.map_baseChange_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:25:32.756367+00:00
-- url     : https://prove2.me/submissions/0e8a0e4e-9f7f-42e5-b0a9-4212a4d1815f

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.IrreducibleCountingLemmas
variable {O : Type} [CommRing O] [IsDomain O] {W : Type} [AddCommGroup W] [Module O W]
  [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
omit [IsDomain O] [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (O' : Type) [CommRing O'] [Algebra O O'] {P V : Submodule O W}
    (f : W →ₗ[O] W) (h : P.map f ≤ V) : (P.baseChange O').map (f.baseChange O') ≤ V.baseChange O' := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem 1 (h ⟨x, hx, rfl⟩)
end Formalism.MainNotions.IntegralHeckeForms
