-- Prove2me | solution 1 for GlobalTheory.OneBasis.NormsPf.basis_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:08.392363+00:00
-- url     : https://prove2.me/submissions/c0781fbc-4291-4fb1-bb3b-e3797a62da0e

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChange
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_54.hex_09.Thm_GlobalTheory_ZH_BasisBaseChange_basis_pullback
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.NormsPf
open GlobalTheory.ZH
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.OneBasis.NormsPf
theorem _root_.solution (hT : TwistBaseChangeStatement) [IsLocalRing R] [IsNoetherianRing R] (hk : 1 ≤ k) {α : D.X}
    {R' : Type} [CommRing R'] (φ : R →+* R') {B : Scheme.{0}} {pB : B ⟶ Sp R'} {π : B ⟶ D.P.A.left}
    (H : IsPullback π pB D.P.A.hom (spMap φ)) {I : Type} [Fintype I] {β : I → D.SecB k α} (hβ : IsBasisB D β)
    (ψ : Fin 4 → (B ⟶ D.P.A.left)) (hψ : ψ = fun i => π ≫ D.famφB α i)
    (t : I → LB.Sec (LB.LinComb D.P.L ψ (DegPre.famε k)))
    (ht : ∀ i, GeneratorPullback.SecScal D.P.L ψ (DegPre.famε k) (t i) (D.famφB α) (DegPre.famε k) (β i) π 1)
    (b : LB.Sec (LB.LinComb D.P.L ψ (DegPre.famε k))) : ∃! a : I → R', IsLin pB t a b := by
  subst hψ
  have e : t = fun i => DVR.pullSec D.P.L (D.famφB α) (DegPre.famε k) (β i) π := funext fun i =>
    SecOps.sec_ext fun j => sec_ext_val D.P.isLB (fun y J hJ =>
      (SectionScalarValuation.secScal_sval (ht i) _ y hJ).symm.trans (SectionScalarValuation.sval_pullSec _ _ _ _ _ y hJ).symm) j
  rw [e]
  exact BasisBaseChange.basis_pullback hT R D k hk α R' φ B pB π H I β hβ b
end GlobalTheory.OneBasis.NormsPf
