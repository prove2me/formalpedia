-- Prove2me | Definitions.hex_0d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalDeRhamRigidExtensionFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalDeRhamRigidExtensionFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:06:41.494485+00:00
-- url     : https://prove2.me/theorems/0df6eb13-2dee-571c-855a-32e0fc194685
-- title:
--   Exists Canonical De Rham Rigid Extension Family
-- statement:
--   Definitions and structural lemmas for Exists Canonical De Rham Rigid Extension Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalDeRhamRigidExtensionFamily.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_16.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearCanonicalMapPrimitiveDeRhamRigExtStatement
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionPullbackNaturalityStatement
import Definitions.hex_ca.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToRigidifiedExtensionBijectivePNilpotentStatement
import Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianTorsionTowerStatement
import Definitions.hex_a1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalIsoHodgeFiltrationEqRangeInvariantFormsStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageIffLieCorrespondenceDeRhamExtensionStatement
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_4a.hex_dc.Thm_GlobalTheory_T_deRham_to_rigidified_extension_bijective_p_nilpotent
import Theorems.hex_f5.hex_01.Thm_GlobalTheory_T_exists_linear_canonical_map_primitiveDeRham_rigExt
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_T_exists_relativeDimension_abelian_torsionTower
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.DeRhamExt
def canMap (p : ℕ) {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] (hA : IsAbelianScheme A)
    {G : PDivGroup p R} (t : G.TorsionTower A) : primDR A →ₗ[R] G.RigExt :=
  Classical.choose (GlobalTheory.T.exists_linear_canonical_map_primitiveDeRham_rigExt R A p G t hA)
theorem isCan_iff_canMap (p : ℕ) {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
    (hA : IsAbelianScheme A) {G : PDivGroup p R} (t : G.TorsionTower A) (c : primDR A)
    (x : G.RigExt) : IsCan t c x ↔ canMap p hA t c = x :=
  Classical.choose_spec (GlobalTheory.T.exists_linear_canonical_map_primitiveDeRham_rigExt R A p G t hA) c x
theorem isCan_canMap (p : ℕ) {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
    (hA : IsAbelianScheme A) {G : PDivGroup p R} (t : G.TorsionTower A) (c : primDR A) :
    IsCan t c (canMap p hA t c) :=
  (isCan_iff_canMap p hA t c _).2 rfl
theorem canMap_bijective (hP : GlobalTheory.Published.AbelianHodgeDeRham) (p : ℕ) [Fact p.Prime] {R : Type}
    [CommRing R] (hR : IsNilpotent (p : R)) {A : Over (Sp R)} [GrpObj A] (hA : IsAbelianScheme A)
    {G : PDivGroup p R} (t : G.TorsionTower A) : Function.Bijective (canMap p hA t) := by
  obtain ⟨g, hg⟩ := GlobalTheory.T.exists_relativeDimension_abelian_torsionTower hP p R hR A hA G t
  exact GlobalTheory.T.deRham_to_rigidified_extension_bijective_p_nilpotent hP p R hR A g hA hg G t _ (isCan_canMap p hA t)
def canFamily (hP : GlobalTheory.Published.AbelianHodgeDeRham) (p : ℕ) [Fact p.Prime] :
    GlobalTheory.Published.DeRhamVectorExtension.Family p :=
  fun _ _ hR _ _ hA _ t => LinearEquiv.ofBijective (canMap p hA t) (canMap_bijective hP p hR hA t)
end GlobalTheory.DeRhamExt


