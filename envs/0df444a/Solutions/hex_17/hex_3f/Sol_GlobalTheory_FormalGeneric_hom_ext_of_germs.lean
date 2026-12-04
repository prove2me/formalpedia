-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.hom_ext_of_germs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:30.558011+00:00
-- url     : https://prove2.me/submissions/3bb8a2e4-6b79-4c96-baf4-74b692232581

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_e6.hex_aa.Thm_GlobalTheory_SectionRingIso_mem_iff_isUnit
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_exists_sec_extend_pos
import Theorems.hex_76.hex_ba.Thm_GlobalTheory_gs_pull_extend
import Theorems.hex_00.hex_c8.Thm_P2M_GlobalTheory___comp_eq_of_gs_eq_33c77841e604
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
namespace GlobalTheory.FormalGeneric
theorem _root_.solution {X Z : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] {L : LB X} (hL : L.IsLB)
    {N : ℕ} (hN : 1 ≤ N) {κ : Type} (s : κ → H0 L N) (hcov : ⨆ i, nonzeroLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (f g : Z ⟶ X)
    (H : ∀ (z : Z) (j j' : L.ι), g z ∈ L.U j → f z ∈ L.U j' → ∃ u : (Z.presheaf.stalk z)ˣ, ∀ n : ℕ, 1 ≤ n →
      ∀ a : H0 L n, gs g z _ (a.f (fun _ => j)) = (u ^ n).val * gs f z _ (a.f (fun _ => j'))) : f = g := by
  have unit : ∀ (r : Z ⟶ X) (z : Z) (k : κ) (i : L.ι), r z ∈ L.U i →
      (r z ∈ nonzeroLocus (s k) ↔ IsUnit (gs r z _ ((s k).f fun _ => i))) := fun r z k i hi =>
    SectionRingIso.mem_iff_isUnit (s k) r z (j := fun _ => i) hi
  have hfg : ∀ (k : κ) (z : Z), f z ∈ nonzeroLocus (s k) → g z ∈ nonzeroLocus (s k) := by
    intro k z hz
    obtain ⟨j, hj⟩ := exists_chart hL (g z)
    obtain ⟨j', hj'⟩ := exists_chart hL (f z)
    obtain ⟨u, hu⟩ := H z j j' hj hj'
    rw [unit g z k j hj, hu N hN (s k), Units.isUnit_units_mul]
    exact (unit f z k j' hj').1 hz
  refine Scheme.hom_ext_of_forall f g fun z => ?_
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (show f z ∈ ⨆ i, nonzeroLocus (s i) by rw [hcov]; trivial)
  refine ⟨f ⁻¹ᵁ nonzeroLocus (s k), hk, ι_comp_eq_of_gs_eq f g (haff k) _ le_rfl (fun y hy => hfg k y hy) ?_⟩
  intro a y hy
  have hy' := hfg k y hy
  obtain ⟨m, t, hm, ht⟩ := exists_sec_extend_pos hL (s k) a
  obtain ⟨j, hj⟩ := exists_chart hL (g y)
  obtain ⟨j', hj'⟩ := exists_chart hL (f y)
  obtain ⟨u, hu⟩ := H y j j' hj hj'
  have e₁ := hu (N * m) (Nat.mul_pos hN hm) t
  have e₂ := hu N hN (s k)
  have u := ((unit g y k j hj).1 hy').pow m
  rw [gs_pull_extend (s k) t a ht g y j hy' hj, gs_pull_extend (s k) t a ht f y j' hy hj', pow_mul,
    Units.val_pow_eq_pow_val, ← _root_.mul_assoc, ← mul_pow, ← e₂] at e₁
  exact (u.mul_left_cancel e₁).symm
end GlobalTheory.FormalGeneric
