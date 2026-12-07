-- Prove2me | solution 1 for GlobalTheory.ThK.locOpInf_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:50:26.928052+00:00
-- url     : https://prove2.me/submissions/aae5fd9a-a338-4001-a363-5676e70e6454

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_ThK_exists_rest_inf
import Theorems.hex_f1.hex_46.Thm_GlobalTheory_ThK_eq_of_tens_inf
import Theorems.hex_64.hex_1d.Thm_GlobalTheory_ThK_tens_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK
theorem _root_.solution {T : ((κ → AF F) → ℂ) → ((κ → AF F) → ℂ)} (hT : IsLinearMap ℂ T)
    (hex : ∀ f : SInf F κ, ∃ f₁ : SInf F κ, Acts (evI F) T f f₁) (a b : ℂ) (f f' : SInf F κ) :
    locOpInf T (a • f + b • f') = a • locOpInf T f + b • locOpInf T f' := by
  obtain ⟨r, h0, hr⟩ := exists_rest_inf F κ
  refine DFunLike.coe_injective (eq_of_tens_inf h0 (hr f).1 ?_)
  rw [← acts_locOpInf (hex _) r (hr _)]
  change T (tens (evI F) (a • ⇑f + b • ⇑f') r) = tens (evI F) (a • ⇑(locOpInf T f) + b • ⇑(locOpInf T f')) r
  rw [tens_lin, tens_lin, hT.map_add, hT.map_smul, hT.map_smul, acts_locOpInf (hex _) r (hr _),
    acts_locOpInf (hex _) r (hr _)]
end GlobalTheory.ThK
