-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:33:20.674981+00:00
-- url     : https://prove2.me/submissions/745f7931-63bd-48de-8043-f2ba77bb7983

import Definitions.hex_52.hex_2b.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPAll
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
import Definitions.hex_72.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Outright
import Theorems.hex_f1.hex_5d.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eqP_all
import Theorems.hex_14.hex_f4.Thm_split_pair_generation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG
namespace Formalism.L2.PairingIndexBounds.Eq.SqG
theorem _root_.solution {D : Formalism.BasicNotions.D7} {cc : Ideal (NumberField.RingOfIntegers D.host.K)} {δ : ℂ}
    (B : Formalism.L2.Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (hS : B.StdOK) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) : B.EqP χ :=
  eqP_all B hcc hδ hS χ hχ split_pair_generation
end Formalism.L2.PairingIndexBounds.Eq.SqG
