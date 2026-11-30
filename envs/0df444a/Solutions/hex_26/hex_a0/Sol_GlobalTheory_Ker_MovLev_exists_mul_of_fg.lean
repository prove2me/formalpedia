-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.exists_mul_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:47.465048+00:00
-- url     : https://prove2.me/submissions/e1a3071f-05e0-417f-a877-10a6be883999

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_7f.hex_66.Thm_GlobalTheory_CommonSmulMembership_exists_common_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (P : Submonoid O)
    {L L' : Submodule O M} (hL : L.FG) (h : ∀ v ∈ L, ∃ s ∈ P, s • v ∈ L') :
    ∃ s ∈ P, ∀ v ∈ L, s • v ∈ L' := by
  first
  | exact @_root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem
  | exact _root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem
  | (apply _root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.CommonSmulMembership.exists_common_smul_mem ..)
end GlobalTheory.Ker.MovLev
