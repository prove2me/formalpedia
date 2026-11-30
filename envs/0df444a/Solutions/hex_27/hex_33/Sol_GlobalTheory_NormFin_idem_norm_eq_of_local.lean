-- Prove2me | solution 1 for GlobalTheory.NormFin.idem_norm_eq_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:31:07.614782+00:00
-- url     : https://prove2.me/submissions/7a5fa012-ef55-48d5-914d-e1e60122db0a

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_88.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdelicNormEqOfLocalNormEq
import Theorems.hex_3a.hex_98.Thm_GlobalTheory_NormFin_phi_mul
import Theorems.hex_69.hex_66.Thm_GlobalTheory_NormFin_phi_sig
import Theorems.hex_f2.hex_a3.Thm_GlobalTheory_NormFin_idem_mul_phi
import Theorems.hex_f9.hex_5f.Thm_GlobalTheory_NormFin_phi_inclR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormFin
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.NormFin
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (v : HeightOneSpectrum (𝓞 F)) (ε : AF F), IsPlacesIdem ∅ {v} ε → ∀ c : E,
    (∃ t : Fv F v ⊗[F] E, t * sigR (Fv F v) σ t + inclR (Fv F v) c = 0) →
    ∃ t : AF F ⊗[F] E, algebraMap (AF F) (AF F ⊗[F] E) ε * (t * sigR (AF F) σ t + inclR (AF F) c) = 0 := by
  intro F E _ _ _ _ σ v ε hε c ⟨t, ht⟩
  refine ⟨phi v t, ?_⟩
  rw [← phi_sig, ← phi_mul, mul_add, idem_mul_phi v ε hε, ← phi_inclR v ε hε, ← map_add, ht, map_zero]
end GlobalTheory.NormFin
