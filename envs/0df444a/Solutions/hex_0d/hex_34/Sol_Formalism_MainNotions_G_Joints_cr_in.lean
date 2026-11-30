-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.cr_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:13.399361+00:00
-- url     : https://prove2.me/submissions/6072320a-a789-40d7-8599-b5b6e1f5bdf5

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_94.hex_73.Thm_Formalism_MainNotions_G_Joints_crRes_isGLRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) {n : ℕ} {K V : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (E : GLOps n K V) (h : GLRel E) (P : Submodule K V) [FiniteDimensional K P]
    (hP : Stab E P)
    (hPwt : ∀ x ∈ P, ∃ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → V),
      (∀ mu ∈ T, f mu ∈ weightSp E mu ∧ f mu ∈ P) ∧ x = ∑ mu ∈ T, f mu)
    (W : Submodule K V) (hWP : W ≤ P) (hW : Stab E W) :
    ∃ W' : Submodule K V, W' ≤ P ∧ Stab E W' ∧ W ⊓ W' = ⊥ ∧ W ⊔ W' = P := by
  obtain ⟨W0', hc, hst⟩ := h2 K P n (crRes E P hP) (crRes_isGLRep E h P hP hPwt) (W.comap P.subtype)
    (fun a b x hx => hW a b _ hx)
  refine ⟨W0'.map P.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · rintro a b x ⟨y, hy, rfl⟩
    exact ⟨crRes E P hP a b y, hst a b y hy, rfl⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxW, y, hy, rfl⟩
    have h0 : y ∈ W.comap P.subtype ⊓ W0' := ⟨hxW, hy⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
    rw [h0]
    exact Submodule.zero_mem _
  · have hWm : W = (W.comap P.subtype).map P.subtype := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 hWP]
    conv_lhs => rw [hWm]
    rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
end Formalism.MainNotions.G.Joints
