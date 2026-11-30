-- Prove2me | solution 1 for GlobalTheory.MemberDetLaws.invProd_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:55:34.146542+00:00
-- url     : https://prove2.me/submissions/465c6327-df2f-4bfc-9dff-3009705f74df

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.MemberDetLaws
namespace GlobalTheory.MemberDetLaws
theorem _root_.solution {E ι : Type} [Field E] [StarRing E] [Fintype ι] (σ : ι → E →+* ℂ)
    (z : unitary E) : ((invProd σ z : ℂˣ) : ℂ) = ∏ i, (σ i (z : E))⁻¹ := by
  unfold invProd
  rw [MonoidHom.finsetProd_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  rfl
end GlobalTheory.MemberDetLaws
