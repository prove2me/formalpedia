-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.SMor.qC_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:58:10.255565+00:00
-- url     : https://prove2.me/submissions/c9ee88c2-308a-47ce-a3f3-24ed7d082bf5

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
namespace CrystallineSemistableComparison.Pb
namespace SMor
theorem _root_.solution (m : SMor Φ Φ' σ) (c : R') {b : IdF Φ.A} {b' : IdF Φ'.A} (hb : m.LeC c b b') (T : C') (x) :
    m.qC c hb T (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R' _ c * m.ρ T x) := rfl
end SMor
end CrystallineSemistableComparison.Pb
