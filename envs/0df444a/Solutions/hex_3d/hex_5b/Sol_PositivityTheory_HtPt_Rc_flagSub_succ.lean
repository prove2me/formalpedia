-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.flagSub_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:27:48.761581+00:00
-- url     : https://prove2.me/submissions/91fe623c-9e6c-4fb1-96b8-96ec9f9b0403

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_dc.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Invres
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_f0.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
variable {N Q : Type} [AddCommGroup N] [AddCommGroup Q] [Module F N] [Module F Q]
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution {n : ℕ} (b : Module.Basis (Fin n) F N) (i : Fin n) :
    flagSub b ((i : ℕ) + 1) = Submodule.span F {b i} ⊔ flagSub b i := by
  have hs : {j : Fin n | (j : ℕ) < (i : ℕ) + 1} = insert i {j : Fin n | (j : ℕ) < (i : ℕ)} := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  unfold flagSub
  rw [hs, Set.image_insert_eq, Submodule.span_insert]
end PositivityTheory.HtPt.Rc
