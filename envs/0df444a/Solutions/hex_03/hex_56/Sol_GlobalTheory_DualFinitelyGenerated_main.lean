-- Prove2me | solution 1 for GlobalTheory.DualFinitelyGenerated.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:36.786777+00:00
-- url     : https://prove2.me/submissions/4fc73e13-70a4-4a96-9996-adf0fdbd47e9

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
import Theorems.hex_42.hex_f7.Thm_GlobalTheory_DualFinitelyGenerated_dual_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualFinitelyGenerated
variable {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ}
namespace GlobalTheory.DualFinitelyGenerated
theorem _root_.solution : ∀ {K : Type} [inst : Field K] [NumberField K] [inst_2 : StarRing K] {d : ℕ}
    (H : Matrix (Fin d) (Fin d) K), Matrix.det H ≠ (0 : K) →
    ∀ (T : Submodule (NumberField.RingOfIntegers K) (Fin d → K)), Submodule.IsLattice K T →
      Submodule.FG (Formalism.HermitianLatticesTheory.dual (Formalism.DivisionValues.hform H) T) :=
  fun H hH T hT => dual_fg H hH T hT
end GlobalTheory.DualFinitelyGenerated
