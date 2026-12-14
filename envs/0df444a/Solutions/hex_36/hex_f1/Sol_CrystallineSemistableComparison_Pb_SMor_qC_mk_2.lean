-- Prove2me | solution 2 for CrystallineSemistableComparison.Pb.SMor.qC_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:11.324474+00:00
-- url     : https://prove2.me/submissions/c54508d9-d9be-4a3d-bf2b-8822df3c4848

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {R' : Type} [CommRing R'] {C' : Type u'} [Category.{v'} C']
  {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'}
theorem solution (m : SMor Φ Φ' σ) (c : R') {b : IdF Φ.A} {b' : IdF Φ'.A} (hb : m.LeC c b b') (T : C') (x) :
    m.qC c hb T (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R' _ c * m.ρ T x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold m.qC; try unfold Ideal.Quotient.mk; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
