-- Prove2me | solution 1 for GlobalTheory.NL.IoXQ.tmul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:32:15.537648+00:00
-- url     : https://prove2.me/submissions/a8a37989-e147-44c2-a739-59a4c69a4f2a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
namespace GlobalTheory.NL.IoXQ
theorem _root_.solution {Z O A : Type} [CommRing Z] [CommRing O] [CommRing A] [Algebra Z O] [Algebra Z A]
    (t u : A) (m : ℕ) (h : t ^ m = u) :
    (1 + (1 : O) ⊗ₜ[Z] (t - 1)) ^ m - 1 = (1 : O) ⊗ₜ[Z] (u - 1) := by
  rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_add, add_sub_cancel,
    Algebra.TensorProduct.tmul_pow, one_pow, h, TensorProduct.tmul_sub]
end GlobalTheory.NL.IoXQ
