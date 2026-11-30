-- Prove2me | Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
-- name    : Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:11.512597+00:00
-- url     : https://prove2.me/theorems/bb8bb0d0-0dc1-5e28-abbb-20c3ae8f8457
-- title:
--   Theta Value Ramified Extension
-- statement:
--   Definitions and structural lemmas for Theta Value Ramified Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/ThetaValueRamifiedExtension.lean

import Mathlib
import Definitions.hex_82.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueOfFiniteExtension
import Definitions.hex_54.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThValFinExtSplit
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_ed.hex_00.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Over.cartesianMonoidalCategory
def IsRamExt (V V' : CDVR) (i : V.Fr →+* V'.Fr) (r : ℕ) : Prop :=
  0 < r ∧ ∀ a : V.Fr, a ≠ 0 → vV V'.V (i a) = (r : ℤ) * vV V.V a
example (V : CDVR) : IsRamExt V V (RingHom.id _) 1 := ⟨one_pos, fun a _ => by simp⟩
section Defs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
def extAlg {V V' : CDVR} (io : c.F →+* V.Fr) (i : V.Fr →+* V'.Fr) :
    letI := io.toAlgebra
    letI := (i.comp io).toAlgebra
    V.Fr →ₐ[c.F] V'.Fr :=
  letI := io.toAlgebra
  letI := (i.comp io).toAlgebra
  { i with commutes' := fun _ => rfl }
def IsBaseChange {V V' : CDVR} {io : c.F →+* V.Fr} (i : V.Fr →+* V'.Fr) (y : IntFr Xo c V io)
    (y' : IntFr Xo c V' (i.comp io)) : Prop :=
  letI := io.toAlgebra
  letI := (i.comp io).toAlgebra
  FrMap (extAlg io i) y.1 y'.1
def ModelsSplit {V : CDVR} {io : c.F →+* V.Fr} (y : IntFr Xo c V io) : Prop :=
  ∀ I : IntData Xo c V io y.1, SplitModel I
abbrev LevelSec {V : CDVR} {io : c.F →+* V.Fr} (y : IntFr Xo c V io) : Type :=
  letI := io.toAlgebra
  LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo y.1.x))
def IsLevelTranslate {V : CDVR} {io : c.F →+* V.Fr} (y : IntFr Xo c V io) (x : Dw.La) (F : LevelSec y) : Prop :=
  letI := io.toAlgebra
  IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) y.1.s (levPt Xo y.1.x x) F
variable [StarRing (𝓞 E)]
def IsLevelGerm {V : CDVR} {io : c.F →+* V.Fr} {y : IntFr Xo c V io} (C : IntegralChartA3 Xo c V io y)
    (F : LevelSec y) (g : Germ.PS V.Fr 1 (chD C.ch)) : Prop :=
  letI := io.toAlgebra
  IsGerm y.1 C.ch.d C.ch.x C.ch.B.A.act C.ch.e C.ch.wP (l.M ^ 2) (zCast Xo.univ.t.G (natCast_sq l.M) F) g
def harmComb {V : CDVR} {io : c.F →+* V.Fr} {y : IntFr Xo c V io} (C : IntegralChartA3 Xo c V io y) {n : ℕ}
    (P : MvPolynomial (LtN Dw n) c.F) (g : Fin n → Germ.PS V.Fr 1 (chD C.ch)) : V.Fr :=
  letI := io.toAlgebra
  ∑ m ∈ P.support, io (P.coeff m) *
    ∏ b, C.ch.B.nabVal V.Fr C.ch.h H.w0 (l.M ^ 2) (g b) C.ch.uvec (MvPolynomial.monomial (colOf m b) 1)
example {V : CDVR} {io : c.F →+* V.Fr} {y : IntFr Xo c V io} (C : IntegralChartA3 Xo c V io y) {n : ℕ}
    (g : Fin n → Germ.PS V.Fr 1 (chD C.ch)) : harmComb C (0 : MvPolynomial (LtN Dw n) c.F) g = 0 := by
  simp [harmComb]
end Defs
def ThetaValueIdentity : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)]
    (nab : NabV (T.Q.Xo j) T.Q.c), IsNab (T.Q.Xo j) T.Q.c nab →
    ∀ (w : WeightFamilies.Wt D j) (x : Fin w.n → (T.Q.Dw j).La) (P : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F),
    P ∈ harmA T.Q.c (wtA w) w.n →
    ∀ f : T.R j, IsThRule (T.Q.Xo j) T.Q.c nab x P f →
    ∀ (V : CDVR) (io : T.Q.c.F →+* V.Fr) (y : IntFr (T.Q.Xo j) T.Q.c V io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la V.V io e → y.IsAlg →
      ((T.Q.l.M : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
      ∃ (V' : CDVR) (i : V.Fr →+* V'.Fr) (r : ℕ) (y' : IntFr (T.Q.Xo j) T.Q.c V' (i.comp io))
        (F : Fin w.n → LevelSec y') (C : IntegralChartA3 (T.Q.Xo j) T.Q.c V' (i.comp io) y')
        (g : Fin w.n → Germ.PS V'.Fr 1 (chD C.ch)),
        IsRamExt V V' i r ∧ y'.IsAlg ∧ IsBaseChange i y y' ∧ ModelsSplit y' ∧
        (∀ b, IsLevelTranslate y' (x b) (F b)) ∧
        (∀ b, IsLevelGerm C (F b) (g b)) ∧ (∀ b, IsIntPS V' (g b)) ∧
        i (evI y f) = ((T.Q.l.M : V'.Fr) ^ P.totalDegree)⁻¹ * harmComb C P g
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension


