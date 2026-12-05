-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.SubquotientResolution.bij_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:42.861983+00:00
-- url     : https://prove2.me/submissions/d18b2bd4-ea19-4483-b0a3-bdec8785f48c

import Mathlib
import Definitions.hex_5c.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ResVq
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_e0.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijOfSub
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp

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
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.SubquotientResolution
variable {R : Type} [CommRing R] {D D' : Type 1} [Category.{0} D] [Category.{0} D'] {Θ : PDF R D} {Θ' : PDF R D'}
  {P : ObjectProperty D} {P' : ObjectProperty D'}
theorem solution {c : R} (m : QMor (Θ.res P.ι) (Θ'.res P'.ι) (IdF.span _ c)) (Q : ObjectProperty D) (Q' : ObjectProperty D')
    (hQ : Q ≤ P) (hQ' : Q' ≤ P') (hG : ∀ T : Q'.FullSubcategory, Q (m.G.obj ⟨T.obj, hQ' _ T.property⟩).obj) (j : ℕ)
    (z0 : Function.Bijective ((rA Θ hQ).pull j)) (zq : Function.Bijective ((rQ Θ' hQ' c).pull j))
    (g : Function.Bijective (((subQ m Q Q' hQ' hG).o (IdF.span _ c) fun _ => le_rfl).pull j)) :
    Function.Bijective ((m.o (IdF.span _ c) fun _ => le_rfl).pull j) := by
  refine (Function.Bijective.of_comp_iff' zq _).1 ?_
  have e : ⇑((rQ Θ' hQ' c).pull j) ∘ ⇑((m.o (IdF.span _ c) fun _ => le_rfl).pull j) =
      ⇑(((subQ m Q Q' hQ' hG).o (IdF.span _ c) fun _ => le_rfl).pull j) ∘ ⇑((rA Θ hQ).pull j) := by
    funext x
    refine ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (m.o (IdF.span _ c) fun _ => le_rfl) (rQ Θ' hQ' c) j x).1).symm.trans
      (Eq.trans ?_ ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (rA Θ hQ)
        ((subQ m Q Q' hQ' hG).o (IdF.span _ c) fun _ => le_rfl) j x).1))
    rfl
  rw [e]
  exact g.comp z0
