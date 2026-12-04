-- Prove2me | solution 1 for GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_toReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:12:56.011583+00:00
-- url     : https://prove2.me/submissions/188374cd-f4ac-457e-bacc-40e6286c46d3

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_db.hex_4d.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdeleMeasure K (idealFiniteAdeles I)).toReal =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ))⁻¹ *
        (NNReal.sqrt ‖discr K‖₊ : ℝ)⁻¹ := by
  rw [finiteAdeleMeasure_idealFiniteAdeles, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (by exact_mod_cast (FractionalIdeal.absNorm_nonneg _))),
    ENNReal.coe_toReal, NNReal.coe_inv]
end GroundTheory.Global
