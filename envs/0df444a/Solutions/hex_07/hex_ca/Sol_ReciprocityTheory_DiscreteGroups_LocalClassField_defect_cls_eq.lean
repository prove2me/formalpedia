-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.defect_cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:26:56.044383+00:00
-- url     : https://prove2.me/submissions/15f192ed-62e6-4fbc-a4c0-226eef90259b

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Theorems.hex_01.hex_f1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_int_of_mk_eq
import Theorems.hex_63.hex_38.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_trep_dn_one
import Theorems.hex_ec.hex_27.Thm_ReciprocityTheory_Coh_Cx_cls_eq_iff
import Theorems.hex_53.hex_94.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Deg2_IsTwoCocycle_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep ℤ G)
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {a : M.V} (ha : ∀ g, M.rho g a = a) {t t' : G → ℚ} (ht : IsLocallyConstant t)
    (ht' : IsLocallyConstant t') (htt : ∀ g, (QuotientAddGroup.mk (t g) : QZ) = QuotientAddGroup.mk (t' g))
    {m m' : (Fin 2 → G) → ℤ} (hm : ∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1))
    (hm' : ∀ g, (m' g : ℚ) = t' (g 0) + t' (g 1) - t' (g 0 * g 1))
    {z z' : M.coch.X 2} (hz : M.coch.d 2 z = 0) (hz' : M.coch.d 2 z' = 0)
    (hzv : ∀ g, z.1 g = m g • a) (hzv' : ∀ g, z'.1 g = m' g • a) :
    M.coch.cls 2 z hz = M.coch.cls 2 z' hz' := by
  choose u hu using fun g => exists_int_of_mk_eq (htt g)
  have hul : IsLocallyConstant u := by
    refine IsLocallyConstant.desc u (fun n : ℤ => (n : ℚ)) ?_ Int.cast_injective
    have e : (fun n : ℤ => (n : ℚ)) ∘ u = fun g => t g - t' g := funext hu
    rw [e]; exact ht.sub ht'
  rw [Cx.cls_eq_iff]
  refine ⟨⟨fun g => u (g 0) • a,
    ((hul.comp_continuous (continuous_apply 0)).comp (· • a)).continuous⟩, Subtype.ext (funext fun v => ?_)⟩
  refine (trep_dn_one M (fun g => u (g 0) • a) v).trans ?_
  show M.rho (v 0) (u (v 1) • a) - u (v 0 * v 1) • a + u (v 0) • a = z.1 v - z'.1 v
  rw [hzv, hzv']
  rw [map_zsmul, ha, ← sub_smul, ← add_smul, ← sub_smul]
  congr 1
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hu, hu, hu, hm, hm']
  ring
end ReciprocityTheory.DiscreteGroups.LocalClassField
