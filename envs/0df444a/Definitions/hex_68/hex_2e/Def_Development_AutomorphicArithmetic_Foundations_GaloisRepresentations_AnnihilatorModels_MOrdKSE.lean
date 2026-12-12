-- Prove2me | Definitions.hex_68.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MOrdKSE
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MOrdKSE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:02:23.686633+00:00
-- url     : https://prove2.me/theorems/682e8276-1831-5b22-b009-b45ec4f45821
-- title:
--   MOrd KSE
-- statement:
--   Definitions and structural lemmas for MOrd KSE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/MOrdKSE.lean

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_e2.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PulledRead
import Definitions.hex_a6.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_IdealSplit
import Definitions.hex_c4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullbackStatement
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory.IwLevel (InSub IsIsogDeg)
open GlobalTheory.AbDual (evc IsAdditive swap)
attribute [local instance] Ideal.Quotient.field
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Mod
open GlobalTheory.UPel.HT.EtLev
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {M : Model b N} {r : ℤ}
  {w 𝔞 : Ideal (𝓞 D.F)} {j c ρ : ℕ}
  {E : EtModel b N 𝔞 ρ} {π : E.X ⟶ M.X} {mπ : ObjMap E.univ M.univ π} {T : TjD M r w j c}
end


