-- Prove2me | Definitions.hex_d0.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobNSucc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobNSucc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:18:20.087256+00:00
-- url     : https://prove2.me/theorems/d0acf68a-e2d1-5c4e-a129-11fe8a8ae58d
-- title:
--   Frob NSucc
-- statement:
--   Definitions and structural lemmas for Frob NSucc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/FrobNSucc.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_ad.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Root
import Definitions.hex_80.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobEpi
import Definitions.hex_98.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_CohHomNatCastZero
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_4c.hex_74.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_Natural_primPull
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct
namespace UpperTheory.Gal.Ord
section Va
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
noncomputable def rho {A : Over (Sp k)} [GrpObj A] {C : Type} [CommRing C] (i : OAct C A) (c : C) :
    Module.End k (primDR A) :=
  haveI := i.hom c
  primPull (dp0 k) (𝟙 _) (i.act c)
end Va
end UpperTheory.Gal.Ord


