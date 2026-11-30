-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.inM_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:15:28.150497+00:00
-- url     : https://prove2.me/submissions/6c8eff20-3c76-4188-8b82-d246d01c6e4e

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_add
import Theorems.hex_2e.hex_48.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {M : ℕ} {x y : FiniteAdeleRing (𝓞 k) k} (hx : InM M x) (hy : InM M y) :
    InM M (x - y) := by
  rw [sub_eq_add_neg]
  exact inM_add hx (inM_neg hy)
end GlobalTheory.CompanionTheory.RgEisFin
