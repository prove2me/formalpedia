-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.SatEx.pull_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:32:21.342556+00:00
-- url     : https://prove2.me/submissions/e9cfeb8e-d9f1-46b4-a574-a68cbaf0d443

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_CuspRep_LocEx_eq_zero_of_mem_nullPart
import Theorems.hex_e1.hex_28.Thm_GlobalTheory_CuspRep_LocEx_le_nullPart
import Theorems.hex_b3.hex_bd.Thm_GlobalTheory_CuspRep_LocEx_nullPart_act
import Theorems.hex_fb.hex_03.Thm_GlobalTheory_CuspRep_LocEx_nullPart_comm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {G H : Type} [Group G] [Group H]
variable [TopologicalSpace H] {π : Submodule ℂ (G → ℂ)} {hst : ∀ x, ∀ φ ∈ π, rightReg ℂ G ℂ x φ ∈ π}
  {j : H →* G} {p : G →* H} {Z : Subgroup G}
namespace GlobalTheory.UnitaryBC.SatEx
theorem _root_.solution [IsTopologicalGroup H]
    (hirr : ∀ W ≤ π, (∀ x, ∀ φ ∈ W, rightReg ℂ G ℂ x φ ∈ W) → W = ⊥ ∨ W = π)
    (hdec : ∀ x, (j (p x))⁻¹ * x ∈ Z) (hZ : ∀ x ∈ Z, ∀ h, x * j h = j h * x) (hsm : IsSmooth (pull π hst j))
    {K : Subgroup H} (hK : IsCompact (K : Set H)) {φ : π} (h0 : φ ≠ 0) (hφ : φ ∈ fixed (pull π hst j) K)
    (W : Submodule ℂ π) (hW : ∀ g, ∀ v ∈ W, pull π hst j g v ∈ W) (h : W ⊓ fixed (pull π hst j) K = ⊥) : W = ⊥ := by
  have hi := Submodule.map_injective_of_injective π.injective_subtype
  have hst' : ∀ (x : G) (v : π), v ∈ nullPart (pull π hst j) K →
      sub (rightReg ℂ G ℂ) π hst x v ∈ nullPart (pull π hst j) K := by
    intro x v hv
    have h1 := nullPart_act (pull π hst j) K (p x) (nullPart_comm (pull π hst j) K
      (sub (rightReg ℂ G ℂ) π hst ((j (p x))⁻¹ * x)) (fun g y => by
        change sub (rightReg ℂ G ℂ) π hst _ (sub (rightReg ℂ G ℂ) π hst (j g) y) =
          sub (rightReg ℂ G ℂ) π hst (j g) (sub (rightReg ℂ G ℂ) π hst _ y)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hZ _ (hdec x)]) hv)
    have h2 : pull π hst j (p x) (sub (rightReg ℂ G ℂ) π hst ((j (p x))⁻¹ * x) v) =
        sub (rightReg ℂ G ℂ) π hst x v := by
      change sub (rightReg ℂ G ℂ) π hst (j (p x)) (sub (rightReg ℂ G ℂ) π hst _ v) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    rwa [h2] at h1
  rcases hirr ((nullPart (pull π hst j) K).map π.subtype) (Submodule.map_subtype_le _ _) (by
    rintro x _ ⟨v, hv, rfl⟩
    exact ⟨_, hst' x v hv, rfl⟩) with h1 | h1
  · have h2 : nullPart (pull π hst j) K = ⊥ := hi (h1.trans (Submodule.map_bot _).symm)
    exact le_bot_iff.1 (h2 ▸ le_nullPart hsm hK W hW h)
  · have h2 : nullPart (pull π hst j) K = ⊤ := hi (h1.trans (Submodule.map_subtype_top _).symm)
    exact absurd (eq_zero_of_mem_nullPart hsm hK hφ (h2 ▸ Submodule.mem_top)) h0
end GlobalTheory.UnitaryBC.SatEx
