-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.local_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:19.318867+00:00
-- url     : https://prove2.me/submissions/22f34799-d889-4109-9263-bbc34e114545

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_c1.hex_9d.Thm_GlobalTheory_AmpleLocal_IsLoc_eq_basicOpen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {W : Z.Opens} (B : Subring (Fn Z)) (hB : B ≤ Reg W) {T : Type} (w : T → B)
    (hw : van B W ⊔ Ideal.span (Set.range w) = ⊤) (O : T → Z.Opens) (hO : ∀ t, IsLoc (O t) W (w t).1)
    (haff : ∀ t, IsAffineOpen (O t)) (hgen : ∀ t, Gen (O t) (insert (inv (w t).1) B)) :
    IsAffineOpen W ∧ Gen W B := by
  choose r hr using fun b : B => hB b.2
  let ρ : B →+* Γ(Z, W) :=
    { toFun := r
      map_one' := sec_ext fun z hz => by rw [hr, map_one]; rfl
      map_mul' := fun a b => sec_ext fun z hz => by rw [map_mul, hr, hr, hr]; rfl
      map_zero' := sec_ext fun z hz => by rw [hr, map_zero]; rfl
      map_add' := fun a b => sec_ext fun z hz => by rw [map_add, hr, hr, hr]; rfl }
  have hW : IsAffineOpen W := by
    refine isAffineOpen_of_isAffineOpen_basicOpen W (Set.range fun t => ρ (w t)) ?_ ?_
    · have := congrArg (Ideal.map ρ) hw
      rw [Ideal.map_sup, Ideal.map_top, Ideal.map_span, ← Set.range_comp,
        (Ideal.map_eq_bot_iff_le_ker ρ).2 (fun b hb => sec_ext fun z hz => (hr b z hz).trans
          ((hb z hz).trans (map_zero _).symm)), bot_sup_eq] at this
      exact this
    · rintro _ ⟨t, rfl⟩
      have := haff t
      rwa [(hO t).eq_basicOpen (hr (w t))] at this
  refine ⟨hW, fun F hF => ?_⟩
  let J : Ideal B :=
    { carrier := {b | ∃ b' : B, ∀ z ∈ W, b.1 z * F z = b'.1 z}
      add_mem' := fun {a b} ⟨a', ha⟩ ⟨b', hb⟩ => ⟨a' + b', fun z hz => by
        show (a.1 z + b.1 z) * F z = a'.1 z + b'.1 z
        rw [add_mul, ha z hz, hb z hz]⟩
      zero_mem' := ⟨0, fun z _ => zero_mul _⟩
      smul_mem' := fun c a ⟨a', ha⟩ => ⟨c * a', fun z hz => by
        show (c.1 z * a.1 z) * F z = c.1 z * a'.1 z
        rw [mul_assoc, ha z hz]⟩ }
  have hJ : J.radical = ⊤ := by
    rw [eq_top_iff, ← hw, sup_le_iff, Ideal.span_le]
    refine ⟨fun b hb => Ideal.le_radical ⟨0, fun z hz => by rw [hb z hz, zero_mul]; rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨b, hb, e⟩ := hgen t F (reg_mono (hO t).le hF)
    obtain ⟨n, b', e'⟩ : ∃ n : ℕ, ∃ b' : B, ∀ z ∈ O t, (w t).1 z ^ n * b z = b'.1 z := by
      clear e
      induction hb using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨1, 1, fun z hz => by rw [pow_one]; exact Ring.mul_inverse_cancel _ ((hO t).unit hz)⟩
        · exact ⟨0, ⟨x, hx⟩, fun z hz => by rw [pow_zero, one_mul]⟩
      | zero => exact ⟨0, 0, fun _ _ => mul_zero _⟩
      | one => exact ⟨0, 1, fun _ _ => by rw [pow_zero, one_mul]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨n, a, e⟩ := hx
        obtain ⟨m, b, e'⟩ := hy
        refine ⟨n + m, w t ^ m * a + w t ^ n * b, fun z hz => ?_⟩
        show (w t).1 z ^ (n + m) * (x z + y z) = (w t).1 z ^ m * a.1 z + (w t).1 z ^ n * b.1 z
        rw [← e z hz, ← e' z hz]; ring
      | neg x _ hx =>
        obtain ⟨n, a, e⟩ := hx
        refine ⟨n, -a, fun z hz => ?_⟩
        show (w t).1 z ^ n * (-x z) = -a.1 z
        rw [← e z hz]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨n, a, e⟩ := hx
        obtain ⟨m, b, e'⟩ := hy
        refine ⟨n + m, a * b, fun z hz => ?_⟩
        show (w t).1 z ^ (n + m) * (x z * y z) = a.1 z * b.1 z
        rw [← e z hz, ← e' z hz]; ring
    obtain ⟨m, hm⟩ := kill hW.isCompact (hO t) (hB (w t).2)
      (sub_mem (mul_mem (pow_mem (hB (w t).2) n) hF) (hB b'.2)) (fun z hz => by
        show (w t).1 z ^ n * F z - b'.1 z = 0
        rw [e z hz, e' z hz, sub_self])
    refine ⟨m + n, w t ^ m * b', fun z hz => ?_⟩
    have := hm z hz
    show (w t).1 z ^ (m + n) * F z = (w t).1 z ^ m * b'.1 z
    change (w t).1 z ^ m * ((w t).1 z ^ n * F z - b'.1 z) = 0 at this
    linear_combination this
  rw [Ideal.radical_eq_top, Ideal.eq_top_iff_one] at hJ
  obtain ⟨b, hb⟩ := hJ
  exact ⟨b.1, Subring.subset_closure b.2, fun z hz => (one_mul _).symm.trans (hb z hz)⟩
end GlobalTheory.AmpleLocal
