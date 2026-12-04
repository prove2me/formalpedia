-- Prove2me | solution 1 for GlobalTheory.InertNbr.coordMod_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:50.873587+00:00
-- url     : https://prove2.me/submissions/bd954183-2198-498d-b600-eb6915f8c37f

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Theorems.hex_ac.hex_6e.Thm_GlobalTheory_InertNbr_exists_approx
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_InertNbr_resI_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.InertNbr
theorem _root_.solution (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (J : Fin n → Ideal (𝓞 E)) (hJ : ∀ i, J i ≠ ⊥) :
    Function.Surjective (coordMod x J hJ) := by
  intro c
  choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
  obtain ⟨v, hv, h⟩ := exists_approx x (∏ i, J i) (Finset.prod_ne_zero_iff.2 fun i _ => hJ i)
    (fun i => iA F E (algebraMap (𝓞 E) E (a i))) fun i => iA_mem (a i)
  refine ⟨⟨v, hv⟩, funext fun i => ?_⟩
  obtain ⟨t, ht, e⟩ := h i
  have ht' : t ∈ idS F (J i) := Ideal.map_mono (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))) ht
  have e' : oToS F E (a i) = ⟨pullV x v i, (mem_globLat x v).1 hv i⟩ + t := Subtype.ext e
  rw [← ha, ← resI_oToS (F := F) (J i) (hJ i), e', map_add, (resI_eq_zero _ _ t).2 ht', add_zero]
  rfl
end GlobalTheory.InertNbr
