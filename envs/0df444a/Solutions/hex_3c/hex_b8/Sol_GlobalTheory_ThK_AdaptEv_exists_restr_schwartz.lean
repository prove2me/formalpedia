-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.exists_restr_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:54.745417+00:00
-- url     : https://prove2.me/submissions/1e78d359-f68c-43fc-8390-49256af961f1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Theorems.hex_3d.hex_8b.Thm_GlobalTheory_ThK_AdaptEv_Restr_restrS_ne_zero
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
namespace GlobalTheory.ThK.AdaptEv
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] {κ ι κ₁ : Type} [Fintype κ] [Fintype ι] [Fintype κ₁] (eq : κ ≃ ι ⊕ κ₁),
    ∃ ei : SInf F κ →L[ℂ] SInf F κ₁, ei ≠ 0 ∧ ∀ f y, ei f y = f (ext0 eq y) := by
  intro F _ _ κ ι κ₁ _ _ _ eq
  exact ⟨Restr.restrS F eq, Restr.restrS_ne_zero F eq, fun f y => rfl⟩
end GlobalTheory.ThK.AdaptEv
