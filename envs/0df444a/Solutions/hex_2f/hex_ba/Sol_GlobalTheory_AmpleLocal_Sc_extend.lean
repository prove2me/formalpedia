-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Sc.extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:15.341799+00:00
-- url     : https://prove2.me/submissions/99147b16-5dee-4eea-b4c9-fab69439748a

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_AmpleLocal_reg_glue
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
variable (hU : ∀ z, ∃ i, z ∈ U i) (hG : ∀ i z, IsUnit (G i z))
include hU hG
namespace GlobalTheory.AmpleLocal
namespace Sc
theorem _root_.solution [CompactSpace Z] [QuasiSeparatedSpace Z] (hT : ∀ i j, G i * inv (G j) ∈ Reg (U i ⊓ U j))
    {W : Z.Opens} {f : Fn Z} (hf : f ∈ Reg ⊤) (hW : IsLoc W ⊤ f) {n : ℕ} {F : Fn Z} (h : Sc U G W n F) :
    ∃ k : ℕ, ∃ σ, Sc U G ⊤ n σ ∧ ∀ z ∈ W, σ z = f z ^ k * F z := by
  classical
  choose c hc using hU
  choose V₀ hV₀ hm hle using fun z => exists_isAffineOpen_mem_and_subset (X := Z) (U := U (c z)) (x := z) (hc z)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z => (V₀ z : Set Z)) (fun z => (V₀ z).isOpen)
    (fun z _ => Set.mem_iUnion.2 ⟨z, hm z⟩)
  let V : s → Z.Opens := fun α => V₀ α.1
  have hV : ∀ α, IsAffineOpen (V α) := fun α => hV₀ α.1
  let e : s → ι := fun α => c α.1
  have he : ∀ α, V α ≤ U (e α) := fun α => hle α.1
  have cov : ∀ z, ∃ α, z ∈ V α := fun z => by
    obtain ⟨α, hα, h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ z))
    exact ⟨⟨α, hα⟩, h⟩
  have loc : ∀ O : Z.Opens, IsLoc (W ⊓ O) O f := fun O z =>
    ⟨fun hz => ⟨hz.2, hW.unit hz.1⟩, fun hz => ⟨(hW z).2 ⟨trivial, hz.2⟩, hz.1⟩⟩
  have cancel : ∀ i z, Ring.inverse (G i z) ^ n * G i z ^ n = 1 := fun i z => by
    rw [← mul_pow, Ring.inverse_mul_cancel _ (hG i z), one_pow]
  choose p H hH eH using fun α => frac (hV α) (loc (V α)) (reg_mono le_top hf)
    (reg_mono (inf_le_inf_left _ (he α)) (h (e α)))
  obtain ⟨k, hk⟩ := (Set.finite_range p).bddAbove
  let t : s → Fn Z := fun α => f ^ (k - p α) * H α * inv (G (e α)) ^ n
  have ht : ∀ α i, G i ^ n * t α ∈ Reg (U i ⊓ V α) := fun α i => by
    have : G i ^ n * t α = (G i * inv (G (e α))) ^ n * (f ^ (k - p α) * H α) := by simp only [t]; ring
    rw [this]
    exact mul_mem (pow_mem (reg_mono (inf_le_inf_left _ (he α)) (hT _ _)) _)
      (mul_mem (pow_mem (reg_mono le_top hf) _) (reg_mono inf_le_right (hH α)))
  have et : ∀ α, ∀ z ∈ W ⊓ V α, t α z = f z ^ k * F z := fun α z hz => by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (hk ⟨α, rfl⟩)
    show f z ^ (k - p α) * H α z * Ring.inverse (G (e α) z) ^ n = _
    rw [← eH α z hz, hq, Nat.add_sub_cancel_left]
    show f z ^ q * (f z ^ p α * (G (e α) z ^ n * F z)) * _ = _
    linear_combination (f z ^ (p α + q) * F z) * cancel (e α) z
  have hk2 : ∀ q : s × s, ∃ m : ℕ, ∀ z ∈ V q.1 ⊓ V q.2, f z ^ m * t q.1 z = f z ^ m * t q.2 z := fun ⟨α, β⟩ => by
    obtain ⟨m, hm⟩ := kill (W := V α ⊓ V β) (QuasiSeparatedSpace.inter_isCompact _ _ (V α).isOpen (hV α).isCompact
      (V β).isOpen (hV β).isCompact) (loc _) (reg_mono le_top hf)
      (sub_mem (reg_mono (le_inf (inf_le_left.trans (he α)) inf_le_left) (ht α (e α)))
        (reg_mono (le_inf (inf_le_left.trans (he α)) inf_le_right) (ht β (e α)))) (fun z hz => by
        show G (e α) z ^ n * t α z - G (e α) z ^ n * t β z = 0
        rw [et α z ⟨hz.1, hz.2.1⟩, et β z ⟨hz.1, hz.2.2⟩, sub_self])
    refine ⟨m, fun z hz => ?_⟩
    have h₁ := hm z hz
    change f z ^ m * (G (e α) z ^ n * t α z - G (e α) z ^ n * t β z) = 0 at h₁
    show f z ^ m * t α z = f z ^ m * t β z
    linear_combination Ring.inverse (G (e α) z) ^ n * h₁ - (f z ^ m * t α z - f z ^ m * t β z) * cancel (e α) z
  choose m hm using hk2
  obtain ⟨r, hr⟩ := (Set.finite_range m).bddAbove
  have agree : ∀ α β, ∀ z ∈ V α ⊓ V β, f z ^ r * t α z = f z ^ r * t β z := fun α β z hz => by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (hr ⟨(α, β), rfl⟩)
    rw [hq]
    linear_combination f z ^ q * hm (α, β) z hz
  choose a ha using cov
  refine ⟨r + k, fun z => f z ^ r * t (a z) z, fun i => reg_glue fun z hz => ⟨U i ⊓ V (a z), ⟨hz.2, ha z⟩, ?_⟩,
    fun z hz => ?_⟩
  · refine reg_congr (mul_mem (pow_mem (reg_mono le_top hf) r) (ht (a z) i)) fun y hy => ?_
    show f y ^ r * (G i y ^ n * t (a z) y) = G i y ^ n * (f y ^ r * t (a y) y)
    rw [← agree (a z) (a y) y ⟨hy.2, ha y⟩]; ring
  · show f z ^ r * t (a z) z = _
    rw [et _ z ⟨hz, ha z⟩]; ring
end Sc
end GlobalTheory.AmpleLocal
