-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalPrimeFractionBranch_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T04:05:46.34619+00:00
-- url     : https://prove2.me/submissions/838e4bb1-88a2-4eb9-8dfb-adea854b2670

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_2d.hex_66.Def_QEC_Coding_ExpanderCodes_LPSHeckeCosetCover
import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Definitions.hex_56.hex_55.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeModularBranches
import Theorems.hex_b6.hex_6a.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPrimeBranchHolomorphic_injective

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    Function.Injective (lpsOriginalPrimeFractionBranch p) :=
  (IsFractionRing.injective LPSOriginalHolomorphicRing
    LPSOriginalHolomorphicFractionField).comp (lpsOriginalPrimeBranchHolomorphic_injective p)
end QEC.Coding.TannerLiftedProduct
