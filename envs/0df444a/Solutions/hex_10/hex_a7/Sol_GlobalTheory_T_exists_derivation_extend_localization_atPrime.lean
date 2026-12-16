-- Prove2me | solution 1 for GlobalTheory.T.exists_derivation_extend_localization_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:33:39.144856+00:00
-- url     : https://prove2.me/submissions/5fc6cad2-b2f4-43f1-9238-d4657d8bc554

import Mathlib
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendLocalizationAtPrime
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_86.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendLocalizationAtPrimeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (F A R : Type) [CommRing F] [CommRing A] [CommRing R] [Algebra F A] [Algebra A R] [Algebra F R] [IsScalarTower F A R] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P] (D : Derivation F A R), ∃ D' : Derivation F R R, ∀ a, D' (algebraMap A R a) = D a := by
  intro F A R _ _ _ _ _ _ _ P _ _ D
  have : Algebra.FormallyEtale A R := Algebra.FormallyEtale.of_isLocalization (Rₘ := R) P.primeCompl
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F A R
  let L : KaehlerDifferential F R →ₗ[R] R :=
    (LinearMap.liftBaseChange R D.liftKaehlerDifferential).comp e.symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D F R), fun a => ?_⟩
  simp [L, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul]
