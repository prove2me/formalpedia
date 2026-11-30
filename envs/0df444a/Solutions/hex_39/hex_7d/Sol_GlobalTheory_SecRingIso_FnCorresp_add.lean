-- Prove2me | solution 1 for GlobalTheory.SecRingIso.FnCorresp.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:55.387105+00:00
-- url     : https://prove2.me/submissions/9e78e98d-8704-4f95-8779-d58674d58e1d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_SecRingIso_mem_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}
namespace GlobalTheory.SecRingIso
namespace FnCorresp
theorem _root_.solution (hM : PresMul θ) (hA : PresAdd θ) {f f' : Γ(X, nonzeroLocus (θ n hn s))}
    {g g' : Γ(X', nonzeroLocus s)} (h : FnCorresp θ hn s f g) (h' : FnCorresp θ hn s f' g') :
    FnCorresp θ hn s (f + f') (g + g') := by
  obtain ⟨k, hk, t, u, hu, hv, hf, hg⟩ := h
  obtain ⟨k', hk', t', u', hu', hv', hf', hg'⟩ := h'
  have hkk : 1 ≤ k + k' := hk.trans (Nat.le_add_right _ _)
  obtain ⟨p₁, hp₁, hp₁'⟩ := hM.exists_mul hk hk' hkk rfl t u'
  obtain ⟨p₂, hp₂, hp₂'⟩ := hM.exists_mul hk hk' hkk rfl u t'
  obtain ⟨p, hp, hp'⟩ := hA.exists_add hkk p₁ p₂
  obtain ⟨q, hq, hq'⟩ := hM.exists_mul hk hk' hkk rfl u u'
  exact ⟨_, hkk, p, q, fun _ hx => mem_mul hq (hu hx) (hu' hx), fun _ hx => mem_mul hq' (hv hx) (hv' hx),
    hf.add hf' hp₁' hp₂' hp' hq', hg.add hg' hp₁ hp₂ hp hq⟩
end FnCorresp
end GlobalTheory.SecRingIso
