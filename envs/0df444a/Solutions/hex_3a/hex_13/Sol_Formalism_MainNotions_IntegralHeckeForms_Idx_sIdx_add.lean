-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.sIdx_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:25.195622+00:00
-- url     : https://prove2.me/submissions/ded431f3-a9e0-4d56-8d79-ba787bdf1d85

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_99.hex_ed.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_isLatIn_inf
import Theorems.hex_8f.hex_68.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_sIdx_eq_sub
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_7b.hex_4d.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_sIdx_eq_sub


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
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {R W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup W] [Module R W]
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution {M N P V : Submodule R W} (hM : IsLatIn M V) (hN : IsLatIn N V) (hP : IsLatIn P V) :
    Formalism.IrreducibleCountingLemmas.TW.sIdx M N + Formalism.IrreducibleCountingLemmas.TW.sIdx N P = Formalism.IrreducibleCountingLemmas.TW.sIdx M P := by
  have hQ := isLatIn_inf (isLatIn_inf hM hN) hP
  have q1 : M ⊓ N ⊓ P ≤ M := inf_le_left.trans inf_le_left
  have q2 : M ⊓ N ⊓ P ≤ N := inf_le_left.trans inf_le_right
  have q3 : M ⊓ N ⊓ P ≤ P := inf_le_right
  rw [sIdx_eq_sub hM hN hQ q1 q2, sIdx_eq_sub hN hP hQ q2 q3, sIdx_eq_sub hM hP hQ q1 q3]
  ring
end Formalism.MainNotions.IntegralHeckeForms.Idx
