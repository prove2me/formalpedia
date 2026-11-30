-- Prove2me | Definitions.hex_73.hex_df.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AffineLeafOfProjectiveLeaves
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AffineLeafOfProjectiveLeaves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:04.491135+00:00
-- url     : https://prove2.me/theorems/73dfe1f1-ab5d-5319-a50e-329dad4503e3
-- title:
--   Affine Leaf Of Projective Leaves
-- statement:
--   Definitions and structural lemmas for Affine Leaf Of Projective Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/AffineLeafOfProjectiveLeaves.lean

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfAffineBijective
import Definitions.hex_f3.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfConstantSection
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedAffineBijective
import Definitions.hex_a4.hex_d2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InclusionConnectedTwist
import Definitions.hex_3c.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectedOfUnimodularSub
import Definitions.hex_ab.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveFirstProjection
import Definitions.hex_9c.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_VectorBundleAffineRep
import Definitions.hex_01.hex_2e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveAffineRepresentable
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentableOfAffine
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory.Aff
variable (D : Type) [CommRing D]
def sectionAppendOne (d : ℕ) : (Vec D d).Hom (lift_levelP_alt₂ D d) where
  app A _ x := ⟨((sec1 D d).app A x.1).1, by
    refine ⟨?_, ((sec1 D d).app A x.1).2⟩
    change Ideal.span (Set.range fun j : Fin d => Fin.snoc (α := fun _ => A) x.1.2 1 j.castSucc) = ⊤
    simpa using x.2⟩
  nat {A B} _ _ f x := by
    have h := (sec1 D d).nat f x.1
    exact Subtype.ext (congrArg (fun z : (L1 D d).obj B => z.1) h)
end UpperTheory.Aff


