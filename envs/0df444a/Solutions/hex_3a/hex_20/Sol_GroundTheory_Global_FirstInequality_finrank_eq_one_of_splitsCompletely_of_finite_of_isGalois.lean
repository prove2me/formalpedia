-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:45.757647+00:00
-- url     : https://prove2.me/submissions/e0487f7f-e8b0-49d5-a480-336c0a7c2b95

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Theorems.hex_2c.hex_12.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_eventually_splitsCompletely_of_isGalois
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10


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
open IsDedekindDomain NumberField Filter Module AdeleBaseChange
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
namespace FirstInequality
theorem _root_.solution
    (hFI : FirstInequality.{u}) {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite)
    (h : ∀ v ∉ T, SplitsCompletely L v) :
    finrank K L = 1 :=
  hFI.finrank_eq_one_of_eventually_splitsCompletely_of_isGalois
    (eventually_cofinite.2 (hT.subset fun v hv ↦ by_contra fun hvT ↦ hv (h v hvT)))
end FirstInequality
end GroundTheory.Global
