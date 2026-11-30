-- Prove2me | solution 1 for GlobalTheory.SecRingIso.exists_local_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:27.655326+00:00
-- url     : https://prove2.me/submissions/f3c8319a-ca79-4712-972b-e3e440a182e4

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_ae.hex_c9.Thm_GlobalTheory_SecRingIso_exists_hom_of_ringHom
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_SecRingIso_exists_ch
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul
import Theorems.hex_fb.hex_39.Thm_GlobalTheory_SecRingIso_sv_pow
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_SecRingIso_mem_pow
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_65.hex_36.Thm_GlobalTheory_SecRingIso_exists_isQuot
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_f2.hex_1a.Thm_GlobalTheory_SecRingIso_exists_ringHom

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
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (hM : PresMul θ)
    (hA : PresAdd θ) (hn : 1 ≤ n) (s : H0 L' n) (hs : IsAffineOpen (nonzeroLocus (θ n hn s))) :
    ∃ φ : (nonzeroLocus s).toScheme ⟶ X, Corresp θ φ (nonzeroLocus s).ι := by
  obtain ⟨ρ, hρ⟩ := exists_ringHom hL hM hA hn s
  obtain ⟨φ, hφ, hg⟩ := exists_hom_of_ringHom hs (nonzeroLocus s) ρ
  refine ⟨φ, fun m hm a b z => ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hz : (nonzeroLocus s).ι z ∈ nonzeroLocus s := z.2
  have h₁ : 1 ≤ (m' + 1) * (2 * n' + 1) := Nat.mul_pos hm (Nat.succ_pos _)
  have h₂ : 1 ≤ (n' + 1) * (2 * m' + 1 + 1) := Nat.mul_pos hn (Nat.succ_pos _)
  obtain ⟨w, hw, hw'⟩ := hM.exists_pow hm b (2 * n') _ h₁ rfl
  obtain ⟨u, hu, hu'⟩ := hM.exists_pow hn s (2 * m' + 1) _ h₂ rfl
  have key : ∀ c : H0 L' (m' + 1), ∃ v : (nonzeroLocus s).toScheme.presheaf.stalk z,
      (∀ j, φ z ∈ ch L j → sv φ z (θ _ hm c) j * sv φ z (θ _ hm b) j ^ (2 * n' + 1) = sv φ z (θ _ h₂ u) j * v) ∧
      ∀ j, (nonzeroLocus s).ι z ∈ ch L' j → sv (nonzeroLocus s).ι z c j * sv (nonzeroLocus s).ι z b j ^ (2 * n' + 1) =
        sv (nonzeroLocus s).ι z u j * v := fun c => by
    obtain ⟨t, ht, ht'⟩ := hM.exists_mul hm h₁ h₂ (by ring) c w
    obtain ⟨f, hf⟩ := exists_isQuot (θ _ h₂ t) (θ _ h₂ u) (nonzeroLocus (θ _ hn s)) fun _ hx => mem_pow hu' hx
    obtain ⟨g, hg'⟩ := exists_isQuot t u (nonzeroLocus s) fun _ hx => mem_pow hu hx
    obtain rfl := hρ f g ⟨_, h₂, t, u, fun _ hx => mem_pow hu hx, fun _ hx => mem_pow hu' hx, hf, hg'⟩
    refine ⟨gs φ z _ f, fun j hj => ?_, fun j hj => ?_⟩
    · rw [← hf.pull φ z (hφ z) hj, sv_mul ht' φ z hj, sv_pow hw' φ z hj]
    · rw [hg, ← hg'.pull _ z hz hj, sv_mul ht _ z hj, sv_pow hw _ z hj]
  obtain ⟨va, ha, ha'⟩ := key a
  obtain ⟨vb, hb, hb'⟩ := key b
  have loc : φ z ∈ nonzeroLocus (θ _ hm b) ↔ (nonzeroLocus s).ι z ∈ nonzeroLocus b := by
    obtain ⟨j, hj⟩ := exists_ch (hφ z)
    obtain ⟨j', hj'⟩ := exists_ch hz
    have e := congrArg IsUnit (hb j hj)
    have e' := congrArg IsUnit (hb' j' hj')
    rw [← pow_succ', isUnit_pow_succ_iff, IsUnit.mul_iff] at e e'
    rw [mem_iff _ φ z hj, mem_iff _ _ z hj', e, e', and_iff_right ((mem_iff _ φ z hj).1 (mem_pow hu' (hφ z))),
      and_iff_right ((mem_iff _ _ z hj').1 (mem_pow hu hz))]
  refine ⟨loc, fun j j' hzb hj hj' => ?_⟩
  refine ((((mem_iff _ φ z hj).1 (loc.2 hzb)).pow (2 * n' + 1)).mul
    (((mem_iff _ _ z hj').1 hzb).pow (2 * n' + 1))).mul_left_cancel ?_
  have e₁ := congrArg₂ (· * ·) (ha j hj) (hb' j' hj')
  have e₂ := congrArg₂ (· * ·) (hb j hj) (ha' j' hj')
  linear_combination e₁ - e₂
end GlobalTheory.SecRingIso
