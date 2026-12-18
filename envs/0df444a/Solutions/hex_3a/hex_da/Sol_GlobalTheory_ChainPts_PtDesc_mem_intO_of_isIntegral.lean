-- Prove2me | solution 1 for GlobalTheory.ChainPts.PtDesc.mem_intO_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:33:31.879317+00:00
-- url     : https://prove2.me/submissions/0a383f4e-5419-4ec0-bb87-a0be766a3ceb

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPullback
import Theorems.hex_dc.hex_8c.Thm_GlobalTheory_TorsCharExt_intO_isFractionRing
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_TorsCharExt_intO_valuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PtDesc
open GlobalTheory.VB (IsFrame IsVB)
open GlobalTheory.ChainPts.PullHT
namespace GlobalTheory.ChainPts.PtDesc
theorem _root_.solution (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (x : C)
    (hx : IsIntegral (intO C) x) : x ∈ intO C := by
  haveI := GlobalTheory.TorsCharExt.intO_valuationRing C
  haveI := GlobalTheory.TorsCharExt.intO_isFractionRing C
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact y.2
end GlobalTheory.ChainPts.PtDesc
