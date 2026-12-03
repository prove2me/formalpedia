-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T02:39:16.681385+00:00
-- url     : https://prove2.me/submissions/d5cfe934-235a-463e-bd2e-ccf7f4267fb0

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_fa.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
theorem _root_.solution {ρ : A →+* ℂ} (x : (self A N).complexPoints ρ) {j : Fin (N + 1)}
    (hp : (self A N).point x ∈ ProjSpace.stdOpen A N j) {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A}
    (hP : P ∈ ProjSpace.grading A N n) :
    (self A N).evalAtPoint x (germR (X := (self A N).X) hp (fracOn hP j)) = evalAt ρ x.1.rep P / x.1.rep j ^ n := by
  have e := Scheme.Hom.germ_stalkMap_apply (self A N).ι (ProjSpace.stdOpen A N j) ((self A N).point x)
    hp (fracOn hP j)
  have e2 : germR (X := (self A N).X) hp (fracOn hP j) = ((self A N).ι.stalkMap ((self A N).point x)).hom
      ((projectiveSpace A N).presheaf.germ (ProjSpace.stdOpen A N j)
        ((self A N).ι.base ((self A N).point x)) hp (fracOn hP j)) := by
    rw [e]
    rfl
  rw [e2]
  change (self A N).evalStalk ((self A N).isOver_point x) _ = _
  rw [evalStalk_stalkMap]
  unfold evalStalkProj
  rw [RingHom.comp_apply]
  have e1 : (Proj.stalkIso (ProjSpace.grading A N) _).hom.hom
      ((projectiveSpace A N).presheaf.germ (ProjSpace.stdOpen A N j)
        ((self A N).ι.base ((self A N).point x)) hp (fracOn hP j)) = (fracOn hP j).1 ⟨_, hp⟩ :=
    Proj.stalkIso'_germ _ _ _ hp _
  rw [e1]
  refine (evalAtPrime_mk _ _).trans ?_
  simp [evalAt]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
