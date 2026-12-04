-- Prove2me | solution 1 for GroundTheory.Global.mem_unitFiltrationUnits_zero_iff_valued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:50:19.340443+00:00
-- url     : https://prove2.me/submissions/2d8b39c2-6ecd-490e-89da-a91cc64eaf2f

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_54.hex_50.Thm_GroundTheory_Global_isEquiv_valuation_valued
import Theorems.hex_59.hex_30.Thm_GroundTheory_LocalField_mem_unitFiltrationUnits_zero_iff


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
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
variable {v}
namespace GroundTheory.Global
theorem _root_.solution {x : (v.adicCompletion K)ˣ} :
    x ∈ unitFiltrationUnits (v.adicCompletion K) 0 ↔ Valued.v (x : v.adicCompletion K) = 1 := by
  rw [mem_unitFiltrationUnits_zero_iff]
  exact (isEquiv_valuation_valued v).eq_one_iff_eq_one
end GroundTheory.Global
