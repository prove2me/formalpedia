-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies.ptz_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T01:21:37.475186+00:00
-- url     : https://prove2.me/submissions/f350fcc7-fd92-4e69-8fbb-c17ef562566d

import Definitions.hex_6e.hex_a8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FormalGroupOnCopies
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_7f.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FormalGroupCopies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies
open MvPowerSeries Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupOnCopies Formalism.MainNotions.ModuliIntegralCharts.H1.PartialDerivativeExponent
variable {R : Type} [CommRing R] {d n : ℕ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies
theorem _root_.solution (T : Finset (Fin n)) (b : Fin n) (hb : b ∈ T) :
    ∀ (q : Fin 2) (i : Fin d), (![pt R d b, 0] : Fin 2 → Pt R n d) q i ∈ subV R (Vc d T) := by
  intro q i
  fin_cases q
  · show OnV (Vc d T) (pt R d b i)
    unfold OnV pt
    intro e he p hp
    rw [MvPowerSeries.coeff_X] at he
    split_ifs at he with h
    · subst h
      have hp' := Finsupp.support_single_subset hp
      rw [Finset.mem_singleton] at hp'
      subst hp'
      exact hb
    · exact absurd rfl he
  · exact (subV R (Vc d T)).zero_mem
end Formalism.MainNotions.ModuliIntegralCharts.H1.FormalGroupCopies
