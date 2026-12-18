-- Prove2me | Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:05:55.002588+00:00
-- url     : https://prove2.me/theorems/d9f9f814-8cae-5b2b-8c5b-6ca49fa638b4
-- title:
--   Local Chains Glue Char PFibre
-- statement:
--   Definitions and structural lemmas for Local Chains Glue Char PFibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPFibre.lean

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc.SheafPsi
section SlopeTestRemainingChoices
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  {Λ : Type} [CommRing Λ] {h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}
  {n : ℕ} {Q Q' : AM B Λ} {t : E n ⟶ Q.V} {t' : E (n + 1) ⟶ Q'.V}
end SlopeTestRemainingChoices
end GlobalTheory.ChainDesc.SheafPsi
end


