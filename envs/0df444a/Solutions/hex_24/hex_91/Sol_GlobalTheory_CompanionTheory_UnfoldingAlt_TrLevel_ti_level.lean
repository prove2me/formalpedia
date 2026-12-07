-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:30:11.230257+00:00
-- url     : https://prove2.me/submissions/22fcb62f-abaf-48cc-8d99-5d10633236c2

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_continuous_tiHom
import Theorems.hex_f1.hex_6b.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_ti_mul_adelic
import Theorems.hex_a3.hex_14.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_ti_finEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
theorem _root_.solution : ∀ U₀ : OpenSubgroup (AdelicGLn.FiniteAdelicGL ℚ 3), ∃ U₁ : OpenSubgroup (AdelicGLn.FiniteAdelicGL ℚ 3),
    ∀ u ∈ U₁, ∃ u' ∈ U₀, ∀ g : G3, ti (g * finEmb ℚ 3 u) = ti g * finEmb ℚ 3 u' := by
  intro U₀
  refine ⟨U₀.comap tiHom continuous_tiHom, fun u hu => ⟨ti u, hu, fun g => ?_⟩⟩
  rw [ti_mul_adelic, ti_finEmb]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
