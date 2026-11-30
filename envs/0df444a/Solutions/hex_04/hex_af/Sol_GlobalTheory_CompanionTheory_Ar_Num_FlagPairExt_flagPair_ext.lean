-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.flagPair_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:42.473423+00:00
-- url     : https://prove2.me/submissions/1340c7dd-5874-4f46-a2ae-3102dc2c4fa4

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
import Theorems.hex_27.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_extBasis_apply
import Theorems.hex_b5.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_extBasis_repr
import Theorems.hex_cf.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_isFlagFrame_ext
import Theorems.hex_7d.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_aeval_map
import Theorems.hex_dc.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_isVerticalDivisor_ext
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [CharZero Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (d : ℕ), IsModelOver (pointIdeal O y) d → IsIntegrallyClosedIn O Ω → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')] [Algebra.IsAlgebraic O O'] (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω'], Function.Injective (algebraMap O' Ω') → ∀ (ϖ : O) (ϖ' : O'), Irreducible ϖ → Irreducible ϖ' → ∀ (r : ℕ) (B B' : ChartBundle O (segreVec y) r (Fin r → Ω)) (w w' : Module.Basis (Fin r) Ω (Fin r → Ω)) (T : LocPair J O (Fin r)), IsFlagPair ϖ y B B' w w' T.x T.x' T.f T.g → ∃ (C₁ C₁' : ChartBundle O' (segreVec (fun v => algebraMap Ω Ω' (y v))) r (Fin r → Ω')) (v v' : Module.Basis (Fin r) Ω' (Fin r → Ω')), (∀ c, segreVec y c ≠ 0 → C₁.lat c = spanOver (chartRing O' (segreVec (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' B.lat c) ∧ C₁'.lat c = spanOver (chartRing O' (segreVec (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' B'.lat c)) ∧ IsFlagPair ϖ' (fun v => algebraMap Ω Ω' (y v)) C₁ C₁' v v' T.x T.x' (T.map (algebraMap O O')).f (T.map (algebraMap O O')).g := by
  intro O _ _ _ Ω _ _ _ K _ _ J _ y d hmodel _ O' _ _ _ _ _ _ Ω' _ _ _ _ _ _ _ ϖ ϖ' hϖ hϖ' r B B' w w' T hp
  have hinj : Function.Injective (algebraMap O Ω) := by
    intro a a' haa
    have hz : ∀ z : O, algebraMap O Ω z = 0 → z = 0 := by
      intro z hz
      have hm : (MvPolynomial.C z : GroundTheory.Heights₂.Heights.NumbersDVR.MRing J O) ∈ pointIdeal O y := by
        simp [pointIdeal, RingHom.mem_ker, GroundTheory.Heights₂.Heights.NumbersDVR.pointConeMap,
          MvPolynomial.algebraMap_apply, hz]
      have := hmodel.noTorsion
      have hb : z ∈ (pointIdeal O y).comap (MvPolynomial.C : O →+* GroundTheory.Heights₂.Heights.NumbersDVR.MRing J O) := hm
      rw [this] at hb
      simpa using hb
    exact sub_eq_zero.1 (hz _ (by rw [map_sub, haa, sub_self]))
  refine ⟨extBundle O' B, extBundle O' B', extBasis Ω' w, extBasis Ω' w', fun c _ => ⟨rfl, rfl⟩,
    ⟨isFlagFrame_ext B w _ hp.flag, isFlagFrame_ext B' w' _ hp.flag', fun i j hij => ?_,
      fun i => isVerticalDivisor_ext y hinj hϖ hϖ' (hp.vertical i), fun i => ?_⟩⟩
  · rw [extBasis_apply, extBasis_repr, hp.sameFlag i j hij, map_zero]
  · show aeval (bcPt Ω' y) (MvPolynomial.map (algebraMap O O') (T.f i)) =
      (extBasis Ω' w).repr (extBasis Ω' w' i) i *
        aeval (bcPt Ω' y) (MvPolynomial.map (algebraMap O O') (T.g i))
    rw [aeval_map, aeval_map, extBasis_apply, extBasis_repr, hp.generic i, map_mul]
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
