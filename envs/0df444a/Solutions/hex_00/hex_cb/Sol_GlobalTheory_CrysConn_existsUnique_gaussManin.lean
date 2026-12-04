-- Prove2me | solution 1 for GlobalTheory.CrysConn.existsUnique_gaussManin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:31:56.69304+00:00
-- url     : https://prove2.me/submissions/f1b9352a-1eb0-407a-ab26-d8576bc3e000

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Theorems.hex_c9.hex_5f.Thm_GlobalTheory_CrysConn_isGrpPullback_refl
import Theorems.hex_70.hex_07.Thm_GlobalTheory_CrysConn_existsUnique_isConn_of_lift
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open CategoryTheory AlgebraicGeometry DividedPowers TensorProduct TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CrysConn
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
variable (M : Type) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  {M' : Type} [AddCommGroup M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
variable {M}
variable {T T' : Type} [CommRing T] [Algebra T R] [Module T M] [IsScalarTower T R M]
  [CommRing T'] [Algebra T' R'] [Module T' M'] [IsScalarTower T' R' M']
open GlobalTheory.Published
variable {R₀ R₀' : Type} [CommRing R₀] [CommRing R₀'] {κ : DividedPowers I} {κ' : DividedPowers I'}
  {π : R →+* R₀} {π' : R' →+* R₀'} {A₀ : Over (Sp R₀)} [GrpObj A₀] {A₀' : Over (Sp R₀')} [GrpObj A₀']
  {A : Over (Sp R)} [GrpObj A] {i : A₀.left ⟶ A.left} {g : ℕ}
namespace GlobalTheory.CrysConn
theorem _root_.solution (H : AbelianDeRham) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (D : Derivation T R M) (c : primDR A) :
    ∃! ω, IsConn (𝟙 _) A (isDPDerivation_zero_ideal D) c ω := by
  have := existsUnique_isConn_of_lift H hA hg (isDPNilpotent_bot R) (π := RingHom.id R) Function.surjective_id
    ((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id)
    ((isGrpPullback_refl A).congr (Cris.spMap_id R).symm rfl) (isDPDerivation_zero_ideal D)
  revert this
  rw [Cris.spMap_id]
  exact fun h ↦ h c
end GlobalTheory.CrysConn
