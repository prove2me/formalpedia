-- Prove2me | solution 1 for GlobalTheory.LiftLevel.cong_of_redFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:42.775479+00:00
-- url     : https://prove2.me/submissions/edf20f3b-e320-4ff4-b161-0f27ba0619ce

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Theorems.hex_1b.hex_c5.Thm_GlobalTheory_LiftLevel_mem_idS
import Theorems.hex_65.hex_31.Thm_GlobalTheory_LiftLevel_redFn_eq_one_iff
import Theorems.hex_69.hex_1a.Thm_GlobalTheory_LiftLevel_inv_mulVec_sub
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LiftLevel
theorem _root_.solution {β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {Λ : Submodule (𝓞 E) (Fin n → E)}
    (hβ : IsFrame β Λ) {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hx : x ∈ St β) {M : ℕ} {I J : Ideal (𝓞 E)}
    (hI : Squarefree I) (hIJ : I * J = Ideal.span {(M : 𝓞 E)})
    (h : ∀ PP : Pl E, I ≤ PP.asIdeal → redFn β PP x = 1) {b : 𝓞 E} (hb : b ∈ J) :
    ∀ z ∈ Formalism.L2.Herm.hatL (F := F) Λ, ∃ w ∈ Formalism.L2.Herm.hatL (F := F) Λ,
      x.1 *ᵥ (oToS F E b • z) - oToS F E b • z = M • w := by
  obtain ⟨y, rfl⟩ := hx
  intro z hz
  have h1 : ∀ i j, ∃ t, t * (M : Formalism.L2.Herm.intAf F E) = (y.1 - 1) i j * oToS F E b := fun i j => by
    have h2 : (y.1 - 1) i j ∈ idS F I :=
      mem_idS hI fun PP hP => (redFn_eq_one_iff β PP y).1 (h PP hP) i j
    have h3 := Ideal.mul_mem_mul h2 (Ideal.mem_map_of_mem (oToS F E) hb)
    rw [idS, ← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.mem_span_singleton'] at h3
    exact h3
  choose t ht using h1
  let u : Fin n → E ⊗[F] Formalism.L2.Herm.Af F := fun i => ∑ j, (t i j : E ⊗[F] Formalism.L2.Herm.Af F) * ((β⁻¹).1 *ᵥ z) j
  refine ⟨β.1 *ᵥ u, ?_, ?_⟩
  · rw [hβ]
    intro i
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (t i j).2 ((hβ z).1 hz j)
  · have e : (β⁻¹).1 *ᵥ ((frGL β y).1 *ᵥ (oToS F E b • z) - oToS F E b • z) = M • u := by
      funext i
      rw [inv_mulVec_sub, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 := congrArg Subtype.val (ht i j)
      push_cast at h4
      rw [Subring.smul_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
        mul_comm (M : E ⊗[F] Formalism.L2.Herm.Af F), h4]
    rw [← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
end GlobalTheory.LiftLevel
