-- Prove2me | Definitions.hex_32.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_NegSqPowNeOneOfOddOrder
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_NegSqPowNeOneOfOddOrder
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:48:37.359793+00:00
-- url     : https://prove2.me/theorems/329af02f-f399-531b-b079-59ff74fea379
-- title:
--   Neg Sq Pow Ne One Of Odd Order
-- statement:
--   Definitions and structural lemmas for Neg Sq Pow Ne One Of Odd Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/NegSqPowNeOneOfOddOrder.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_71.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_MkTower
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_ce.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_RedOne
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_00.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltTwo
import Definitions.hex_a9.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltOdd
import Definitions.hex_89.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_QuadEx
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixAb
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixInf
import Definitions.hex_d8.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_BigOm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
noncomputable section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
abbrev bU (c : Coef l) : c.Oˣ →* (ResidueField c.O)ˣ := Units.map (residue c.O : c.O →* ResidueField c.O)
def sgnP (pr : Bool) : ℤ := if pr then -1 else 1
def del (D : Raw Ω c) (pr : Bool) : G ℚ Ω →* (ResidueField c.O)ˣ :=
  (bU c).comp (D.al ^ 2 * (D.Psi ^ sgnP pr)⁻¹)
end SlopeTestRemainingChoices


