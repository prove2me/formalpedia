-- Prove2me | Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:12:09.143838+00:00
-- url     : https://prove2.me/theorems/0fd8ffb9-4ed1-5d99-883b-f161edc7add6
-- title:
--   Polydisc Cm Uniformization
-- statement:
--   Definitions and structural lemmas for Polydisc Cm Uniformization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscCmUniformization.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk
import Theorems.hex_64.hex_1a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latM_eq_dual
import Theorems.hex_d1.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_latPt_ne_zero
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
namespace GlobalTheory.LatSumCmp
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end GlobalTheory.LatSumCmp
namespace GlobalTheory.LatSumCmp
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt latM_eq_dual eisClass_mk latPt_ne_zero)
section Pairs
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
def vPt (e : Fin (Module.finrank ℚ (FR E)) ≃ (FR E →+* ℝ)) (τ : (FR E →+* ℝ) → ℂ)
    (lam : Fin (Module.finrank ℚ (FR E)) → ℂ) (p : FR E × FR E) : Fin (Module.finrank ℚ (FR E)) → ℂ :=
  fun j ↦ lam j * (2 * Real.pi * Complex.I * ((e j p.1 : ℂ) + (e j p.2 : ℂ) * τ (e j)))
def wPt (φ : I → E →+* ℂ) (z : I → ℂ) (ue : Fin (Module.finrank ℚ (FR E)) ≃ I) (x : E) :
    Fin (Module.finrank ℚ (FR E)) → ℂ :=
  fun j ↦ defCoord φ z x (ue j)
end Pairs
end GlobalTheory.LatSumCmp
namespace GlobalTheory.LatSumCmp
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt latM_eq_dual eisClass_mk latPt_ne_zero)
section Equiv
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end Equiv
end GlobalTheory.LatSumCmp
namespace GlobalTheory.LatSumCmp
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt eisClass_mk)
end GlobalTheory.LatSumCmp


