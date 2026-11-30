-- Prove2me | solution 1 for P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:51.742587+00:00
-- url     : https://prove2.me/submissions/1e62a318-dfaa-49c9-965f-fe59f2f4be86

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
theorem _root_.solution (O' : Type) [CommRing O'] [Algebra O O'] {P V : Submodule O W} (h : P ≤ V) :
    P.baseChange O' ≤ V.baseChange O' := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem 1 (h hx)
end Formalism.MainNotions.IntegralHeckeForms
