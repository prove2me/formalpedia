-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.idempotentCalculation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:07:16.788216+00:00
-- url     : https://prove2.me/submissions/70e6583a-953c-413e-b3e9-7b7adcf33ebe

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_de.hex_d1.Thm_Formalism_L2_GenusGluing_Gen_adele_sum_apply
import Theorems.hex_b8.hex_8a.Thm_Formalism_L2_GenusGluing_Gen_eP_mem
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : IdemCalc := by
  intro F E _ _ _ _ _
  refine ⟨fun P => eP_mem P, fun P Q => ?_, fun T => ?_⟩
  · show (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd P : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) *
        (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd Q : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) =
      (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd (fun v => P v ∧ Q v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1
    ext1 w
    show ((Formalism.L2.DIV.idemAd P : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w *
        ((Formalism.L2.DIV.idemAd Q : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w =
      ((Formalism.L2.DIV.idemAd (fun v => P v ∧ Q v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w
    by_cases hP : P w
    · by_cases hQ : Q w
      · rw [Formalism.L2.DIV.idemAd_pos hP, Formalism.L2.DIV.idemAd_pos hQ,
          Formalism.L2.DIV.idemAd_pos (P := fun v => P v ∧ Q v) ⟨hP, hQ⟩, one_mul]
      · rw [Formalism.L2.DIV.idemAd_neg hQ, Formalism.L2.DIV.idemAd_neg (P := fun v => P v ∧ Q v) (fun h => hQ h.2),
          mul_zero]
    · rw [Formalism.L2.DIV.idemAd_neg hP, Formalism.L2.DIV.idemAd_neg (P := fun v => P v ∧ Q v) (fun h => hP h.1),
        zero_mul]
  · show ∑ v ∈ T, (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) +
        (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd (fun v => v ∉ T) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) = 1
    rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
    congr 1
    ext1 w
    show (∑ v ∈ T, ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F)) w +
        ((Formalism.L2.DIV.idemAd (fun v => v ∉ T) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w = 1
    rw [adele_sum_apply]
    by_cases hw : w ∈ T
    · rw [Finset.sum_eq_single w, Formalism.L2.DIV.idemAd_pos (P := fun x => x = w) rfl,
        Formalism.L2.DIV.idemAd_neg (P := fun x => x ∉ T) (not_not.2 hw), add_zero]
      · intro b _ hb
        exact Formalism.L2.DIV.idemAd_neg (P := fun x => x = b) (v := w) (fun h => hb h.symm)
      · intro h
        exact absurd hw h
    · rw [Finset.sum_eq_zero, Formalism.L2.DIV.idemAd_pos (P := fun x => x ∉ T) hw, zero_add]
      intro b hb
      exact Formalism.L2.DIV.idemAd_neg (P := fun x => x = b) (v := w) (fun h => hw (by subst h; exact hb))
end Formalism.L2.GenusGluing.Gen
