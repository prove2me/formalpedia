-- Prove2me | solution 2 for Formalism.L2.Col.brp_lidx_delK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:01:09.433678+00:00
-- url     : https://prove2.me/submissions/25af25b9-08df-41db-94d4-727d6046a4af

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Theorems.hex_dc.hex_5e.Thm_P2M_Formalism_L2_Col_localization_map__e878b73b8f00
import Theorems.hex_40.hex_81.Thm_Formalism_L2_Col_localization_delK_eq_map
import Theorems.hex_4d.hex_f8.Thm_Formalism_L2_Col_bridge_lidx_det_holds
import Theorems.hex_d6.hex_5d.Thm_Formalism_L2_Col_stdDelL_isLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M)
    (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    lidx w.asIdeal (stdDelL K lam) (delK (oneW lam) fun _ => M) = vAdd w (chiW K lam B) := by
  have : FiniteDimensional K (VV K (oneW lam)) := Module.Finite.of_basis (bVV K (oneW lam))
  rw [bridge_lidx_det_holds K (VV K (oneW lam)) w (stdDelL K lam) (delK (oneW lam) fun _ => M) (brpRhoEquiv K lam B)
    (stdDelL_isLattice K lam) ?_]
  · rfl
  · rw [localization_map₃, localization_delK_eq_map K lam M hM w B hB]
    rfl
end Formalism.L2.Col
