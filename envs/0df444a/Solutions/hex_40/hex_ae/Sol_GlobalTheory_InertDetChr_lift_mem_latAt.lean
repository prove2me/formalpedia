-- Prove2me | solution 1 for GlobalTheory.InertDetChr.lift_mem_latAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:48:56.694744+00:00
-- url     : https://prove2.me/submissions/0b43f7cf-b40e-4621-96aa-864f99e89e31

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_InertDetChr_evFin_inFin_self
import Theorems.hex_5b.hex_93.Thm_GlobalTheory_InertDetChr_at_inFin_one
import Theorems.hex_a1.hex_5b.Thm_P2M_GlobalTheory_InertDetChr_piW__algebraMap_eaabd2cbb3e5
import Theorems.hex_37.hex_89.Thm_P2M_GlobalTheory_InertDetChr_piW__inclR_8f666ee8b765
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v)
namespace GlobalTheory.InertDetChr
theorem _root_.solution {d : ℕ} (W : Spc F E d) {y : Fin d → E} (hy : y ∈ W.L) :
    (inFin v (1 : Fv F v) • fun i => inclR (F := F) (AF F) (y i)) ∈ GlobalTheory.InertSph.latAt W v ∧
      piW' h ∘ (inFin v (1 : Fv F v) • fun i => inclR (F := F) (AF F) (y i)) =
        fun i => algebraMap E (w.adicCompletion E) (y i) := by
  refine ⟨AddSubgroup.subset_closure ⟨_, at_inFin_one v, ?_, y, hy, rfl⟩, ?_⟩
  · rw [evFin_inFin_self]; exact one_mem _
  · funext i
    show piW' h (inFin v (1 : Fv F v) • inclR (F := F) (AF F) (y i)) = _
    rw [Algebra.smul_def, map_mul, piW'_algebraMap, piW'_inclR, evFin_inFin_self, map_one, one_mul]
end GlobalTheory.InertDetChr
