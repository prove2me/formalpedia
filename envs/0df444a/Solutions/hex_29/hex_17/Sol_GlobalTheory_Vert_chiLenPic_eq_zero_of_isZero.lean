-- Prove2me | solution 1 for GlobalTheory.Vert.chiLenPic_eq_zero_of_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:06.12361+00:00
-- url     : https://prove2.me/submissions/5ca8d52d-46c7-4425-a9b4-29207544801d

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_Vert_chiLen_eq_zero_of_isZero
import Theorems.hex_2e.hex_d6.Thm_GlobalTheory_Twist_isZero_twist_iff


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
namespace GlobalTheory.Vert
theorem _root_.solution (h : IsZero F) : chiLenPic R F = 0 := by
  funext c
  obtain ⟨M, hM, rfl⟩ := cls_surj c
  exact chiLen_eq_zero_of_isZero R ((isZero_twist_iff hM).2 h)
end GlobalTheory.Vert
