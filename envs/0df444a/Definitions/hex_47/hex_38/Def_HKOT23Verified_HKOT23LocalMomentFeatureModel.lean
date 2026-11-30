-- Prove2me | Definitions.hex_47.hex_38.Def_HKOT23Verified_HKOT23LocalMomentFeatureModel
-- name    : HKOT23Verified_HKOT23LocalMomentFeatureModel
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:23:48.513127+00:00
-- url     : https://prove2.me/theorems/47387eeb-b815-5fed-add2-acc9acb49198
-- title:
--   Linear reconstruction of tensor moments from monomial features
-- statement:
--   This bundle defines the feature coordinate selected by each paired tensor-moment matrix entry, the resulting matrix-valued and operator-valued linear maps, and the family of these maps for all orders below t. The local observables factor through this common feature space. Existence of a finite probability ensemble and efficient circuit realization are separate claims.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_06.hex_ec.Def_HKOT23Verified_HKOT23LocalMomentFeatures
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH

noncomputable def pairedMomentFeatureIndex (d t k : ℕ) (hk : k+1 ≤ t)
    (x y : HKOT23.MomentIndex d k) : LocalFeatureIndex d t :=
  (monomialCounts hk (Fin.cons (x.1.1,y.1.1) (fun q => (x.2.1 q,y.2.1 q))),
   monomialCounts hk (Fin.cons (x.1.2,y.1.2) (fun q => (x.2.2 q,y.2.2 q))))



noncomputable def momentFeatureMatrixLinear (d t k : ℕ) (hk : k+1 ≤ t) :
    (LocalFeatureIndex d t → ℂ) →ₗ[ℂ]
      Matrix (HKOT23.MomentIndex d k) (HKOT23.MomentIndex d k) ℂ where
  toFun v := Matrix.of fun x y => v (pairedMomentFeatureIndex d t k hk x y)
  map_add' _ _ := by ext x y; rfl
  map_smul' _ _ := by ext x y; rfl

noncomputable def momentFeatureLinear (d t k : ℕ) (hk : k+1 ≤ t) :
    (LocalFeatureIndex d t → ℂ) →L[ℂ]
      (EuclideanSpace ℂ (HKOT23.MomentIndex d k) →L[ℂ]
        EuclideanSpace ℂ (HKOT23.MomentIndex d k)) :=
  let L := (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex d k) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.comp
    (momentFeatureMatrixLinear d t k hk)
  ⟨L,L.continuous_of_finiteDimensional⟩



abbrev LocalMomentFamily (d t : ℕ) :=
  (k : Fin t) → EuclideanSpace ℂ (HKOT23.MomentIndex d k) →L[ℂ]
    EuclideanSpace ℂ (HKOT23.MomentIndex d k)

noncomputable def momentFeatureFamilyLinear (d t : ℕ) :
    (LocalFeatureIndex d t → ℂ) →L[ℂ] LocalMomentFamily d t :=
  let L := LinearMap.pi (fun k : Fin t =>
    (momentFeatureLinear d t k (by omega)).toLinearMap)
  ⟨L,L.continuous_of_finiteDimensional⟩



end HKOT23.BHH

end


