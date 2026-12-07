-- Prove2me | solution 1 for GlobalTheory.HSCore.RatPt.ht_eq_ptHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:53:38.198504+00:00
-- url     : https://prove2.me/submissions/cedee943-d85f-4a2e-be98-502595e57ab3

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecHeightSmulAlgebraMap
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
import Theorems.hex_77.hex_49.Thm_GlobalTheory_Adelic_LinSys_BasePointFree_coords_ne_zero
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_ed.hex_6f.Thm_GlobalTheory_Adelic_vecHeight_smul_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.HSCore.RatPt
variable {G : Geo K} {s : Fin G.D → Fin G.N → K} (x : RatPt G s)
namespace GlobalTheory.HSCore.RatPt
theorem _root_.solution : x.ht = G.ptHeight x.pt := by
  have := vecHeight_smul_algebraMap K K _ _ G.w G.A G.geom.alg.spans G.herm K (G.coords x.pt.1) 1
    (G.geom.alg.bpf.coords_ne_zero _) one_ne_zero
  rw [one_smul] at this
  exact this.symm
end GlobalTheory.HSCore.RatPt
