-- Prove2me | solution 2 for GlobalTheory.T.exists_kFiniteModule_irreducible_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T00:56:16.242577+00:00
-- url     : https://prove2.me/submissions/0978db3c-d41c-4aa8-9cfb-acfab8ad5586

import Mathlib
import Definitions.hex_75.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKFiniteModuleIrreducibleUnitary
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_75.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKFiniteModuleIrreducibleUnitaryStatement
import Theorems.hex_09.hex_30.Thm_CompanionTheory_D_LK_hKModExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.solution : CompanionTheory.D.LK.KModExists := by
  first
  | exact CompanionTheory.D.LK.hKModExists
  | (intros; exact CompanionTheory.D.LK.hKModExists)
  | (apply CompanionTheory.D.LK.hKModExists <;> first | assumption | infer_instance)
