-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.af_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:22.185135+00:00
-- url     : https://prove2.me/submissions/8f765d23-5ea8-489d-a089-a980f218b22f

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
import Theorems.hex_16.hex_04.Thm_UpperTheory_Reformulated_B_AffineGenerators_af_gens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type} [AddCommGroup E] [Module Ω E]
variable {F : Type} [Zero F] [One F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p N : ℕ) (χ : F → Ω) (h0 : χ 0 = 0)
    (h1 : χ 1 = 1) (hl : LocFree R N (D.l1 R p))
    (hs : Summand (D.l1 R p) (LinearMap.range (linMap n χ))) :
    ∃ S : Finset (Fin n → Ω), (S : Set (Fin n → Ω)) ⊆ D.af R p χ ∧
      D.af R p χ ≤ spanOver R (S : Set (Fin n → Ω)) :=
  _root_.UpperTheory.Reformulated.B.AffineGenerators.af_gens D R p N χ h0 h1 hl hs
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
