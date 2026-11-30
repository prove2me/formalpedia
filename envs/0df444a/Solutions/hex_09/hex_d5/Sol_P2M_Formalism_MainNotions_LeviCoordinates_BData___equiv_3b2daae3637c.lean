-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:24.360858+00:00
-- url     : https://prove2.me/submissions/8dbfcc1b-035a-4fe0-b53d-362a8c62bf81

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_61.hex_4a.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hs : X.OrbitSmooth) {χ : Mat X.k X.r → ℝ}
    (hχ : X.IsCut B χ) : IsSPsiEquiv X.z X.ψ X.π (X.Φ B χ) := by
  intro h hh m hm g hg
  unfold Φ
  rw [hχ.2.1 (h * m) ⟨h, hh, m, hm, rfl⟩ g hg, W'_equiv hX hB hs h hh m hm g hg, map_smul, smul_comm]
end Formalism.MainNotions.LeviCoordinates.BData
