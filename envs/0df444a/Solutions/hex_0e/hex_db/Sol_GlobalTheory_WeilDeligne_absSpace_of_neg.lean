-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.absSpace_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:33.786289+00:00
-- url     : https://prove2.me/submissions/8260a3da-767d-4605-b73e-3804e8bfca02

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqPowOfWeilDegreeEqSmoothStatement
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (f : End ℂ V) {r : ℝ}
    (hr : r < 0) : absSpace f r = ⊥ := by
  rw [absSpace, eq_bot_iff]
  exact iSup₂_le fun α hα => absurd (hα ▸ norm_nonneg α) (not_le.mpr hr)
end GlobalTheory.WeilDeligne
