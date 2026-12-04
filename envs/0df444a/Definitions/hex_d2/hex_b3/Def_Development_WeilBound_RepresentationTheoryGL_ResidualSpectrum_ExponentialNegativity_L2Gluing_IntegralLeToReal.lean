-- Prove2me | Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:35:02.7013+00:00
-- url     : https://prove2.me/theorems/d2b33b80-c722-5f8c-9c47-34ef7b97d3fc
-- title:
--   Integral Le To Real
-- statement:
--   Definitions and structural lemmas for Integral Le To Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CompanionTheory_LatCount_countable_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
namespace PositivityTheory.Rg.Rs.l2glue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance countable_lat : Countable (An.lat K n) := GlobalTheory.CompanionTheory.LatCount.countable_lat K n
def sset (K : Type) [Field K] [NumberField K] (n r : ℕ) (t : ℝ) (D : Set (UPos n r → AdeleRing (𝓞 K) K))
    (Q : Set (AdelicGLn.AdelicGL K n)) : Set (AdelicGLn.AdelicGL K n) :=
  (fun p : (UPos n r → AdeleRing (𝓞 K) K) × AdelicGLn.AdelicGL K n => unipGL p.1 * An.aR K n r t * p.2) '' (D ×ˢ Q)
end PositivityTheory.Rg.Rs.l2glue
namespace PositivityTheory.Rg.Rs
end PositivityTheory.Rg.Rs


