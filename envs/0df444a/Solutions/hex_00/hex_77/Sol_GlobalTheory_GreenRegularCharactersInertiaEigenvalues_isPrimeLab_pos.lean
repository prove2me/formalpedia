-- Prove2me | solution 1 for GlobalTheory.GreenRegularCharactersInertiaEigenvalues.isPrimeLab_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:51:36.754493+00:00
-- url     : https://prove2.me/submissions/4fa025d5-bd16-4711-9c4d-7de5fdf9eafc

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalCharacterOfRegularCharacterGLnStatement
import Definitions.hex_11.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbitsStatement
import Definitions.hex_68.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCuspidalMultisetsTotalDegreeLeStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardMonicNatDegreeCoeffZeroNeZeroStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenCuspidalCharsByRegularCharsProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GreenRegularCharactersInertiaEigenvalues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GreenRegularCharactersInertiaEigenvalues
theorem _root_.solution {e : ℕ} {P : (ZMod g)[X]} (h : IsPrimeLab e P) : 0 < e := by
  have := degree_pos_of_irreducible h.2.1
  rw [← h.2.2.2]
  exact natDegree_pos_iff_degree_pos.mpr this
end GlobalTheory.GreenRegularCharactersInertiaEigenvalues
