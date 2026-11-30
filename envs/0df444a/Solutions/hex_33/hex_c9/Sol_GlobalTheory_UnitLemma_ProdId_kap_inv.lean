-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ProdId.kap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:05:37.889126+00:00
-- url     : https://prove2.me/submissions/f871b88a-aa09-4f27-b061-2005b80e5be8

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fc.hex_7b.Thm_GlobalTheory_T_latticeCount_and_gramDetSign_norm_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
namespace GlobalTheory.UnitLemma.ProdId
theorem _root_.solution (B C : InvAlg K) (x : (B.prod C).A) (u : (B.prod C).Aˣ) :
    K.eta (B.gramDet (x * (u * (B.prod C).σ (u : (B.prod C).A))).1) *
      (B.prod C).N (x * (u * (B.prod C).σ (u : (B.prod C).A))) = K.eta (B.gramDet x.1) * (B.prod C).N x := by
  rw [(GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K (B.prod C) x u).1]
  congr 1
  exact (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K B x.1 (MulEquiv.prodUnits (M := B.A) (N := C.A) u).1).2
end GlobalTheory.UnitLemma.ProdId
