-- Prove2me | solution 1 for GlobalTheory.T.frobenius_acts_on_type_at_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:37.236848+00:00
-- url     : https://prove2.me/submissions/c25e1e8b-ddc2-4344-976b-80471d6d5de2

import Mathlib
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusActsOnTypeAtValuation
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_c1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusActsOnTypeAtValuationStatement
import Theorems.hex_fd.hex_52.Thm_GlobalTheory_PrimePart_frobOnType_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l) (p : ℕ) [Fact p.Prime] (T : CDVR) (io : c.F →+* T.Fr) (X : ValExt T p), FrobOnType io X := by
  first | exact @GlobalTheory.PrimePart.frobOnType_all | exact GlobalTheory.PrimePart.frobOnType_all | (intros; apply GlobalTheory.PrimePart.frobOnType_all <;> assumption)
end _root_.GlobalTheory.T
