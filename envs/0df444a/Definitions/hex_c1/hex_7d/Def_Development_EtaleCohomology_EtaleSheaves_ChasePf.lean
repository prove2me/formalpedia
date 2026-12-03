-- Prove2me | Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- name    : Development_EtaleCohomology_EtaleSheaves_ChasePf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:36.059322+00:00
-- url     : https://prove2.me/theorems/c17de1ea-4563-52d3-96ed-04a021ebc5ea
-- title:
--   Chase Pf
-- statement:
--   Definitions and structural lemmas for Chase Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
namespace LateralTheory.E.ChasePf
def psi {Z : Scheme.{0}} (A B C : Z.Opens) (hC : C = A ⊓ B) : pullback A.ι B.ι ≅ C.toScheme :=
  IsOpenImmersion.isoOfRangeEq (pullback.fst A.ι B.ι ≫ A.ι) C.ι (by
    rw [IsOpenImmersion.range_pullback_to_base_of_left, Scheme.Opens.range_ι, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι, hC]; rfl)
section
variable {J : Type} [SmallCategory J] (D : J ⥤ Scheme.{0}) (c : Cone D) (j0 : J) (W : (D.obj j0).Opens)
abbrev rL {k : J} (f : k ⟶ j0) : (c.π.app j0 ⁻¹ᵁ W).toScheme ⟶ (D.map f ⁻¹ᵁ W).toScheme :=
  (c.π.app k).resLE (D.map f ⁻¹ᵁ W) (c.π.app j0 ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, c.w])
abbrev rT {l k : J} (g : l ⟶ k) (f : k ⟶ j0) (f' : l ⟶ j0) (h : g ≫ f = f') :
    (D.map f' ⁻¹ᵁ W).toScheme ⟶ (D.map f ⁻¹ᵁ W).toScheme :=
  (D.map g).resLE (D.map f ⁻¹ᵁ W) (D.map f' ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, ← D.map_comp, h])
end
end LateralTheory.E.ChasePf


