-- Prove2me | solution 1 for GlobalTheory.Balanced.exists_equiv_qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:17:09.748715+00:00
-- url     : https://prove2.me/submissions/fe3bfdb1-6f43-4bb4-94fa-ab3490dc9516

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemOfNonempty
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvrStatement
import Definitions.hex_dc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculusStatement
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationDataStatement
import Definitions.hex_38.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointEndomorphismImageEqMovedGtPointStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndomorphismTorusExtensionPeriodOfAdjointStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_fc.Thm_GlobalTheory_Balanced_gtExt_injective
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_TorusExt_gtExt_iota
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_45.hex_79.Thm_GlobalTheory_UT_card_qk
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.Balanced
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable (hL : LL) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} (hR : AdmBase R I) {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (hG : IsSemiAbelian G) {U : Unif I D A G} (E : EndU U.toUnifPre) {h : D.toPre.X →+ D.toPre.X}
  {F F' : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Field F'] [IsAlgClosed F']
  [Algebra (FractionRing R) F']
variable (σ : F →ₐ[FractionRing R] F')
include hL hR
namespace GlobalTheory.Balanced
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (p : QkPt D.toPre F' k) :
    ∃ q : QkPt D.toPre F k, QkPt.Equiv D.toPre F' (qkExt D.tau_bimult σ.toRingHom (hom_comp σ) q) p := by
  have hB := D.tau_bimult
  have c := GlobalTheory.UT.card_qk hL R I hR D F k hk
  have c' := GlobalTheory.UT.card_qk hL R I hR D F' k hk
  let e : Quot (QkPt.Equiv D.toPre F (k := k)) → Quot (QkPt.Equiv D.toPre F' (k := k)) :=
    Quot.map (qkExt hB σ.toRingHom (hom_comp σ)) fun _ _ => qkExt_congr hB _ _
  have inj : Function.Injective e := by
    rintro ⟨a⟩ ⟨b⟩ hab
    obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 ((equiv_equivalence hB).eqvGen_iff.1 (Quot.eq.1 hab))
    refine Quot.sound ((equiv_iff hB _ _).2 ⟨z, hy, gtExt_injective σ.toRingHom (hom_comp σ) _ ?_⟩)
    rw [map_add, gtExt_iota]
    exact hg
  have : Finite (Quot (QkPt.Equiv D.toPre F' (k := k))) :=
    Nat.finite_of_card_ne_zero (by rw [c']; exact pow_ne_zero _ (by omega))
  obtain ⟨⟨q⟩, hq⟩ := ((Nat.bijective_iff_injective_and_card e).2 ⟨inj, c.trans c'.symm⟩).2 (Quot.mk _ p)
  exact ⟨q, (equiv_equivalence hB).eqvGen_iff.1 (Quot.eq.1 hq)⟩
end GlobalTheory.Balanced
