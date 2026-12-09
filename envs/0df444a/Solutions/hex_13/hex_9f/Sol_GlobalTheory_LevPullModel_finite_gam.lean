-- Prove2me | solution 1 for GlobalTheory.LevPullModel.finite_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:48.800337+00:00
-- url     : https://prove2.me/submissions/c05a174b-f140-463b-913b-ea19e6ea0d0a

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv
import Theorems.hex_f5.hex_b2.Thm_GlobalTheory_LevPullModel_finite_laQ
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective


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
open GlobalTheory GlobalTheory.LevPullModel
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LevPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LevPullModel
theorem _root_.solution : Finite (Gam Dw l) := by
  have := finite_laQ (Dw := Dw) (l := l)
  exact Finite.of_injective (fun γ : Gam Dw l => (γ : LaQ Dw l → LaQ Dw l)) DFunLike.coe_injective
end GlobalTheory.LevPullModel
