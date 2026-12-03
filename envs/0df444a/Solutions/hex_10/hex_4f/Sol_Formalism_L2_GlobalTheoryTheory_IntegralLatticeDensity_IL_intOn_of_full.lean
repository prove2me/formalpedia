-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.intOn_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:29.340294+00:00
-- url     : https://prove2.me/submissions/348f79a1-0bf5-4896-aa84-d55d3610a0fb

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution {M : AddSubgroup (VC D N N')} (hM : FullLat M) {t : Set (VC D N N')}
    (ht : IsAddFundamentalDomain M t volume) (f : VC D N N' → ℂ) (hf : Continuous f)
    (hper : ∀ m ∈ M, ∀ z, f (z + m) = f z) : IntegrableOn f t volume := by
  obtain ⟨hd, hs⟩ := hM
  let L : Submodule ℤ (VC D N N') := M.toIntSubmodule
  have : DiscreteTopology L := hd
  have : IsZLattice ℝ L := ⟨hs⟩
  have : Countable M := (inferInstance : Countable L)
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have h0 : IsAddFundamentalDomain M (ZSpan.fundamentalDomain b) volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume
  have hb : Bornology.IsBounded (ZSpan.fundamentalDomain b) := ZSpan.fundamentalDomain_isBounded b
  have hc : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hi : IntegrableOn f (ZSpan.fundamentalDomain b) volume :=
    (hf.continuousOn.integrableOn_compact hc).mono_set subset_closure
  refine (h0.integrableOn_iff ht ?_).1 hi
  intro g z
  rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
  exact hper g g.2 z
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
