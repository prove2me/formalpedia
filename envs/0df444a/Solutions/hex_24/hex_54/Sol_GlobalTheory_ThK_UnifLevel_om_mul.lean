-- Prove2me | solution 1 for GlobalTheory.ThK.UnifLevel.om_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:19:07.723712+00:00
-- url     : https://prove2.me/submissions/2d1b7c73-c2cd-4f3b-b7c5-1fe6debc4404

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximationStatement
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixed
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnifLevel
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.ConeEuler
open scoped TensorProduct Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.UnifLevel
theorem _root_.solution {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) (g h : UA σ W.J) (Φ : Fn F n d) :
    om (1, g * h) Φ = om (1, g) (om (1, h) Φ) := by
  rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one]
end GlobalTheory.ThK.UnifLevel
