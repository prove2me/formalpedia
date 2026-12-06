-- Prove2me | solution 1 for period_ring_base.BaseC.coeff_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:12:40.266104+00:00
-- url     : https://prove2.me/submissions/72184de7-6fea-4c8f-a9b7-dc01ce1eb088

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution (b : AInf ℂ_[l] l) (hb : b.coeff 0 ≠ 0) (h : ℕ) :
    ((WittVector.frobenius : AInf ℂ_[l] l →+* AInf ℂ_[l] l)^[h] b).coeff 0 ≠ 0 := by
  rw [WittVector.iterate_frobenius_coeff]
  intro h0
  apply hb
  have hinj : Function.Injective (⇑(frobenius (PreTilt ↥(normInteger ℂ_[l]) l) l))^[h] :=
    Function.Injective.iterate (PerfectRing.bijective_frobenius (R := PreTilt ↥(normInteger ℂ_[l]) l)
      (p := l)).1 h
  apply hinj
  rw [iterate_frobenius, iterate_frobenius, h0, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
end period_ring_base.BaseC
