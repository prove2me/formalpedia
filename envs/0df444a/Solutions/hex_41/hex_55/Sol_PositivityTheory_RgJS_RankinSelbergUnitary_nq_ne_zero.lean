-- Prove2me | solution 1 for PositivityTheory.RgJS.RankinSelbergUnitary.nq_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:37:38.496619+00:00
-- url     : https://prove2.me/submissions/67a7d7db-0380-4035-9a05-d860ca30473c

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary
namespace PositivityTheory.RgJS.RankinSelbergUnitary
theorem _root_.solution {E : Type} [Field E] [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (w : Off E S) :
    (nq w : ℂ) ≠ 0 := by
  unfold nq
  exact Nat.cast_ne_zero.2 fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
end PositivityTheory.RgJS.RankinSelbergUnitary
