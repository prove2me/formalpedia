-- Prove2me | Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:42.037662+00:00
-- url     : https://prove2.me/theorems/6b1913b4-18a7-58f8-a4ad-6123306ce56a
-- title:
--   Mul Sub Eq Zero Of Sum
-- statement:
--   Definitions and structural lemmas for Mul Sub Eq Zero Of Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulSubEqZeroOfSum.lean

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_CompanionTheory_PadicShift_isLocallyConstant_toZModPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
namespace GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
instance neZeroPow (m : ℕ) : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
def ind (A : PAlg l) (m : ℕ) (c : ZMod (l ^ m)) : (A.cont ℤ_[l]).A :=
  ⟨fun z => if PadicInt.toZModPow m z = c then 1 else 0, fun k =>
    ((GlobalTheory.CompanionTheory.PadicShift.isLocallyConstant_toZModPow l m).comp fun a =>
      if a = c then (1 : A.A) else 0).comp (Ideal.Quotient.mk (Ideal.span {A.pi ^ k}))⟩
end GlobalTheory.CompanionTheory.ContUniv


