-- Prove2me | solution 1 for Formalism.L2.Ker.value_at_q_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:28.767568+00:00
-- url     : https://prove2.me/submissions/2b3ff142-4dc5-412d-abe0-704de84a2e82

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_8c.hex_24.Thm_Formalism_L2_Ker_qe_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.UG.P
namespace Formalism.L2.Ker
theorem _root_.solution : QValExists := by
  intro F E _ _ _ _ _ L _ ξ P hξ hq2
  classical
  by_cases hex : ∃ (v : HeightOneSpectrum (𝓞 F)) (y : (AfE F E)ˣ) (y₀ : RInt F E), P.asIdeal.under (𝓞 F) = v.asIdeal ∧
      (y₀ : AfE F E) = (y : AfE F E) ∧ y ∈ suppAt E v ∧
      y₀ - toRInt F E ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∈ (P.asIdeal ^ 2).map (toRInt F E) ∧
      ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → y₀ - 1 ∈ P'.asIdeal.map (toRInt F E)
  · obtain ⟨v1, y1, y1₀, hv1, hy1, hs1, h11, h12⟩ := hex
    refine ⟨ξ y1, fun v hv y y₀ hy hs h1 h2 => ?_⟩
    have hvv : v = v1 := HeightOneSpectrum.ext (hv.symm.trans hv1)
    subst hvv
    exact qe_same ξ hξ P _ (Ideal.absNorm_mem P.asIdeal) hq2 v y y1 y₀ y1₀ hy hy1 hs hs1 h1 h11 h2 h12
  · exact ⟨1, fun v hv y y₀ hy hs h1 h2 => absurd ⟨v, y, y₀, hv, hy, hs, h1, h2⟩ hex⟩
end Formalism.L2.Ker
