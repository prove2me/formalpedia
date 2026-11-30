-- Prove2me | solution 1 for UpperTheory.P2.gch_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:54:25.461244+00:00
-- url     : https://prove2.me/submissions/18756139-0579-425e-b8d5-b18af4ca1c92

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_34.hex_e1.Thm_UpperTheory_P2_ws_mk
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_cf.Thm_UpperTheory_P2_prod_sx_ext
import Theorems.hex_a9.hex_b4.Thm_UpperTheory_P2_vx_prop
import Theorems.hex_3e.hex_3e.Thm_UpperTheory_affineLine_hom_existsUnique_of_globalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
namespace UpperTheory.P2
theorem _root_.solution (b : Fin 2) {p : ℕ} {T : Scheme.{0}} (x : Sx (E ⨯ Dv 2) p T)
    (h : IsUnit ((vx (x.map prod.snd) 0).1 b)) : ∃ y : Sx (WS E A1) p T, y.map (gch b) = x := by
  set v : Fin (p + 1) → Um 2 Γ(T, ⊤) := vx (x.map prod.snd) with hv
  have hp : ∀ k, ∃ u : Γ(T, ⊤)ˣ, (v k).1 = (u : Γ(T, ⊤)) • (v 0).1 := by
    intro k
    obtain ⟨u, hu⟩ := vx_prop (x.map prod.snd) (Fin.zero_le k)
    refine ⟨u⁻¹, ?_⟩
    change (vx (x.map prod.snd) k).1 = _
    rw [show (v 0).1 = _ from hu, smul_smul, Units.inv_mul, one_smul]
  have hu : ∀ k, IsUnit ((v k).1 b) := by
    intro k
    obtain ⟨u, hu⟩ := hp k
    rw [hu]
    exact u.isUnit.mul h
  let cv : Fin (p + 1) → Um 1 Γ(T, ⊤) := fun k => ⟨fun _ => (v k).1 b, by
    rw [Set.range_const, Ideal.span_singleton_eq_top]
    exact hu k⟩
  have hcv : ∀ i j, ∃ u : Γ(T, ⊤)ˣ, (cv i).1 = (u : Γ(T, ⊤)) • (cv j).1 := by
    intro i j
    obtain ⟨a, ha⟩ := hu i
    obtain ⟨c, hc⟩ := hu j
    refine ⟨a * c⁻¹, funext fun _ => ?_⟩
    change (v i).1 b = ((a * c⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) * (v j).1 b
    rw [← ha, ← hc, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi, hall⟩ := other b
  obtain ⟨s, hs, -⟩ := UpperTheory.affineLine_hom_existsUnique_of_globalSection T ((v 0).1 i * ((w⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)))
  obtain ⟨y, h1, h2, h3⟩ := ws_mk (E := E) s (x.map prod.fst) (Dv.mk cv hcv)
  refine ⟨y, prod_sx_ext ?_ (vx_ext fun k => Subtype.ext (funext fun j => ?_))⟩
  · rw [gch_pe, h2]
  · have hck : cu pc y k = (v k).1 b := by
      unfold cu
      rw [h3]
      rfl
    rcases hall j with rfl | rfl
    · rw [vx_gch_self, hck]
    · rw [vx_gch_other _ _ hi, hck, h1, hs]
      obtain ⟨u, hu'⟩ := hp k
      change _ = (v k).1 j
      rw [hu']
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hw]
      calc (v 0).1 j * ((w⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) * ((u : Γ(T, ⊤)) * (w : Γ(T, ⊤)))
          = (u : Γ(T, ⊤)) * (v 0).1 j * (((w⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) * (w : Γ(T, ⊤))) := by ring
        _ = _ := by rw [Units.inv_mul, mul_one]
end UpperTheory.P2
