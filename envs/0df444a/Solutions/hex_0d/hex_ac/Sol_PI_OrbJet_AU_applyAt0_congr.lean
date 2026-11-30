-- Prove2me | solution 1 for PI.OrbJet.AU.applyAt0_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:26:51.831686+00:00
-- url     : https://prove2.me/submissions/b6bcf63c-e479-45c0-9f00-5d16f0402760

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} {l : ℕ} [Fact l.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution (T T' : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (XZ Lt N0 N1) ℤ)
    (h : ∀ μ ∈ P.support, coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 T =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 T') :
    applyAt0 N0 N1 l T P = applyAt0 N0 N1 l T' P := by
  unfold OJ.applyAt0
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [h μ hμ]
end PI.OrbJet.AU
