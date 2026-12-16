-- Prove2me | solution 1 for GlobalTheory.T.allGoodPrimeDepthDataExist_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:11:04.019144+00:00
-- url     : https://prove2.me/submissions/ce2d4940-e4e5-4810-855b-8b803bee6a3f

import Mathlib
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AllGoodPrimeDepthDataExistProof
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_d7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AllGoodPrimeDepthDataExistProofStatement
import Theorems.hex_e3.hex_dc.Thm_GlobalTheory_goodPrime_packages


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgSt Xo c := by
  first | exact @GlobalTheory.goodPrime_packages | exact GlobalTheory.goodPrime_packages | (intros; apply GlobalTheory.goodPrime_packages <;> assumption)
end _root_.GlobalTheory.T
