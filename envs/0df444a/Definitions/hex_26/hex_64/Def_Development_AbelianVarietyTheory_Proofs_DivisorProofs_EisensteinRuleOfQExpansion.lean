-- Prove2me | Definitions.hex_26.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:45:08.210582+00:00
-- url     : https://prove2.me/theorems/2664d453-a530-56fe-a6c8-3f173479a48e
-- title:
--   Eisenstein Rule Of QExpansion
-- statement:
--   Definitions and structural lemmas for Eisenstein Rule Of QExpansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinRuleOfQExpansion.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformizationStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EisRuleProof
def smulGen {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {X : Obj F 𝔠 (Sp ℂ)} (δ : X.DetGen) (c : ℂ)
    (hc : c ≠ 0) : X.DetGen :=
  ⟨c • δ.1, by rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]; exact δ.2⟩
end GlobalTheory.EisRuleProof


