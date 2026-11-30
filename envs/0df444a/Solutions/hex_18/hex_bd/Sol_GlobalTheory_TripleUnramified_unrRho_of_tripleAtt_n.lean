-- Prove2me | solution 1 for GlobalTheory.TripleUnramified.unrRho_of_tripleAtt_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:52.186705+00:00
-- url     : https://prove2.me/submissions/cd24e66a-9766-48d5-8e10-e3dfad5abaf1

import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttached
import Definitions.hex_3e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeOfAttached
import Definitions.hex_58.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PureOfAttached
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttached
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobDualOfAttached
import Definitions.hex_fe.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttached
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPure
import Definitions.hex_e5.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_FrobDualOfTripleAttN
import Theorems.hex_d4.hex_38.Thm_GlobalTheory_TripleUnramified_conj_mem_Ine_of_smul
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open GlobalTheory GlobalTheory.TripleUnramified
namespace GlobalTheory.TripleUnramified
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i),
    TripleAttN D.naut bkP i s → UnrRho i s := by
  rintro D bkP i s ⟨ι, π₁, π, h1, -, hR, -⟩ v hv hg A hA σ hσ
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isPlaceOver (F := D.host.E) (D.nd.plOm.2 v) hA
  have h := h1.unr v hv (hR.unr₁ v hg) _ (conj_mem_Ine_of_smul hσ)
  have e : σ = g * (g⁻¹ * σ * g) * g⁻¹ := by group
  rw [e, map_mul, map_mul, h, mul_one, ← map_mul, mul_inv_cancel, map_one]
end GlobalTheory.TripleUnramified
