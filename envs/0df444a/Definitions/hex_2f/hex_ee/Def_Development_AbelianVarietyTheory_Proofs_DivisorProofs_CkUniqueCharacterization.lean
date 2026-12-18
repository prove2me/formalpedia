-- Prove2me | Definitions.hex_2f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterization
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:00:51.642199+00:00
-- url     : https://prove2.me/theorems/2feeee90-91e8-5aea-a323-767b73c97ca6
-- title:
--   Ck Unique Characterization
-- statement:
--   Definitions and structural lemmas for Ck Unique Characterization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkUniqueCharacterization.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowupStatement
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFlagPairIndependentStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_ea.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModelsStatement
import Definitions.hex_6f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicativeStatement
import Definitions.hex_da.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackStatement
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackCompositeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CkPairWd
open GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  [CharZero O] [CharP (ResidueField O) p]
def ckLin {Z : ITh} {r : ℕ} (P : FPair Z r) (k : ℕ) : Z.Ch →ₗ[ℚ] ℚ :=
  ∑ i, (Z.capDeg (P.Dv i)) ∘ₗ LinearMap.mulLeft ℚ (Gk Z k (Z.c1 (P.x i)) (Z.c1 (P.x' i)))
end GlobalTheory.CkPairWd
end


