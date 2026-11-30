-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.NI_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:54:25.081053+00:00
-- url     : https://prove2.me/submissions/4d386ad9-ff16-4c74-a775-441b4600b814

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_AutFunCompare_mem_unipRad_colSpan
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_AutFunCompare_dual_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) :
    NI V C = unipRad D.sp.cm V (AF D.host.F) (colSpan V C) := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun g hg => ?_) fun g hg => Subgroup.subset_closure ?_
  · exact (mem_unipRad_colSpan D.sp.cm V _ C g).2 ⟨hg.1, hg.2.2⟩
  · have := (mem_unipRad_colSpan D.sp.cm V _ C g).1 hg
    exact ⟨this.1, dual_fixed D.sp.cm V _ C g this.1, this.2⟩
end GlobalTheory.AutFunCompare
