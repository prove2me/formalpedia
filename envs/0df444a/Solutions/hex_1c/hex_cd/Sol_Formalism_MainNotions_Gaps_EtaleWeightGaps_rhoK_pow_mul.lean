-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoK_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:28:42.253128+00:00
-- url     : https://prove2.me/submissions/c81fdf4c-0884-4759-bff6-2bfefa04caf2

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_pow_mul
import Theorems.hex_b6.hex_43.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoK_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (u : WeightFamilies.Wt D j) (a T m : ℕ) (f : ↥(Vw X la N (addL u wL T))) :
    rhoK X la w u a (T + m) ⟨sec X la w 0 ^ m * f, sec_pow_mul_mem X la w 0 u T m f.2⟩ = rhoK X la w u a T f := by
  rw [rhoK_apply, rhoK_apply]
  congr 1
  exact Subtype.ext (frac_pow_mul X la w T m f)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
