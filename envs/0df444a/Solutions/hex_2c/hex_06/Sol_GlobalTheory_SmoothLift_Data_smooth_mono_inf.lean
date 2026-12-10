-- Prove2me | solution 1 for GlobalTheory.SmoothLift.Data.smooth_mono_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:48:56.737961+00:00
-- url     : https://prove2.me/submissions/2f382d77-8696-4a0c-82d9-72876d5cf2d2

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_SmoothLift_Data_sec_smooth
import Theorems.hex_c5.hex_54.Thm_GlobalTheory_SmoothLift_Data_mono_i
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_SmoothLift_Data_affine_inf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_7f.Thm_GlobalTheory_PDForm_Inhab_mono_i


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.SmoothLift
namespace GlobalTheory.SmoothLift
namespace Data
theorem _root_.solution : ∀ D : Data, (∀ U : D.X.affineOpens, Algebra.Smooth D.R (Sec D.s U.1)) ∧ Mono D.i ∧
    ∀ U V : D.X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V) :=
  fun D ↦ ⟨D.sec_smooth, D.mono_i, fun _ _ hU hV ↦ D.affine_inf hU hV⟩
end Data
end GlobalTheory.SmoothLift
