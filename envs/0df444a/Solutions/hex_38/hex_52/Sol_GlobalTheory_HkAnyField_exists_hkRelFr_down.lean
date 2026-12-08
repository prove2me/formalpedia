-- Prove2me | solution 1 for GlobalTheory.HkAnyField.exists_hkRelFr_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:59:17.941563+00:00
-- url     : https://prove2.me/submissions/5b76cb83-4f2a-4cf2-a3e7-bb2c5427e78d

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_f4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnitNatCastUp
import Definitions.hex_df.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSq
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIff
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransportStatement
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeFrameIntAnyField
import Theorems.hex_26.hex_79.Thm_GlobalTheory_HkAnyField_exists_isPair
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_HkAnyField_heckeKer_down
import Theorems.hex_50.hex_0d.Thm_GlobalTheory_HkAnyField_isHkIsog_up
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_HeckePointLaw_exists_hkRelFr
import Theorems.hex_01.hex_8d.Thm_GlobalTheory_HeckePointLaw_hkRelFr_unique
import Theorems.hex_c8.hex_15.Thm_GlobalTheory_HkIntegral_PairBC_exists_isBC_and_isPair_iff
import Theorems.hex_6a.hex_7f.Thm_GlobalTheory_HkIntegral_hkWith_iff
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_T_heckeIsogeny_thetaGenerator_transport
import Theorems.hex_75.hex_ec.Thm_GlobalTheory_TorsionRat_allRat_of_isAlgClosure
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HkAnyField
open GlobalTheory.FlagTan GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39 GlobalTheory.HkIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
namespace GlobalTheory.HkAnyField
theorem _root_.solution (hP : IsHeckePrime H l P p) {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    [IsAlgClosed L] [Algebra c.F K] [Algebra c.F L] (φ : K →ₐ[c.F] L) {y : FrPt Xo c K} {w z : FrPt Xo c L}
    (hw : FrMap φ y w) (C : hkKer (Xo := Xo) P p i L w) (hz : hkRelFr P p i (hkTr Xo c p) L w C z) :
    ∃ (C₀ : hkKer (Xo := Xo) P p i K y) (z₀ : FrPt Xo c K), hkRelFr P p i (hkTr Xo c p) K y C₀ z₀ ∧ FrMap φ z₀ z := by
  have hp := hP.2.2.1.pos
  obtain ⟨hT, hU⟩ := GlobalTheory.T.heckeIsogeny_thetaGenerator_transport E H Dw l Xo c P p i hP
  let C₀ : hkKer (Xo := Xo) P p i K y := ⟨_, heckeKer_down hw.1 hp hP.2.2.2.1 C.2⟩
  obtain ⟨z₀, hz₀⟩ := GlobalTheory.HeckePointLaw.exists_hkRelFr hP hT K y C₀
  obtain ⟨z₁, hz₁⟩ := exists_frMap φ z₀
  refine ⟨C₀, z₀, hz₀, ?_⟩
  obtain ⟨ψ, ψp, h, hLie, hTr⟩ := hz₀
  let f : Fib Xo y.x ⟶ Fib Xo z₀.x := Over.homMk ψ h.2.1
  obtain ⟨f', hf⟩ := exists_isPair (f := f) hP C₀.2 h
  obtain ⟨g, hg⟩ := (PairBC.exists_isBC_and_isPair_iff E H Dw l Xo K L φ.toRingHom y.x z₀.x w.x z₁.x).1 hw.1 hz₁.1 f
  obtain ⟨g', hg'⟩ := (PairBC.exists_isBC_and_isPair_iff E H Dw l Xo K L φ.toRingHom z₀.x y.x z₁.x w.x).1 hz₁.1 hw.1 f'
  have e : spMap (algebraMap K K) = 𝟙 (Sp K) := Spec.map_id _
  have hR : AllRat Xo y.x (p ^ 2) := TorsionRat.allRat_of_isAlgClosure Xo (pow_pos hp 2) (F := K) y.x y.x
    (by rw [e, Category.id_comp]) fun a _ => ⟨a, by rw [e, Category.id_comp]⟩
  obtain ⟨a₁, a₂, a₃⟩ := (hkWith_iff φ hp hw hz₁ hg hg' hR).1 ⟨hf, hLie, hTr⟩
  obtain ⟨χ, hχ⟩ := isHkIsog_up (f := f) hP hw.1 C.2 h hg a₁
  rwa [GlobalTheory.HeckePointLaw.hkRelFr_unique hP hU L w C z z₁ hz ⟨g.left, χ, hχ, a₂, a₃⟩]
end GlobalTheory.HkAnyField
