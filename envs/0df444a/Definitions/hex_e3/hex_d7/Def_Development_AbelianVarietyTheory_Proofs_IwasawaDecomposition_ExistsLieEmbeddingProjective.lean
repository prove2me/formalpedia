-- Prove2me | Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEmbeddingProjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEmbeddingProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:41:27.332269+00:00
-- url     : https://prove2.me/theorems/e3d79f2c-3bfb-50d4-b7bf-7bb1e46e77cc
-- title:
--   Exists Lie Embedding Projective
-- statement:
--   Definitions and structural lemmas for Exists Lie Embedding Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLieEmbeddingProjective.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasisStatement
import Definitions.hex_68.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CocycleTrivialOnProjectiveCoverStatement
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.FactorDepth GlobalTheory.Points
namespace GlobalTheory.LieEmb
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t : SAB H X}
section Bas
variable {R : Type} [CommRing R] {x : Sp R ⟶ X} {n : ℕ} {u : Fin n → Tn t R}
variable (x u) in

def Bas : Prop := (∀ j, IsTanAtG t x (u j)) ∧ ∀ w, IsTanAtG t x w → ∃! a : Fin n → R, IsCombAtG t x u a w
open Classical in
variable (x u) in

def co (w : Tn t R) : Fin n → R := if h : ∃ a, IsCombAtG t x u a w then h.choose else 0
variable (x u) in

def mat {m : ℕ} (w : Fin m → Tn t R) : Matrix (Fin n) (Fin m) R := Matrix.of fun a b => co x u (w b) a
end Bas
section At
variable {U : X.Opens} {n : ℕ} (v : Fin n → Tn t Γ(X, U)) {R : Type} [CommRing R]
def vAt (x : Sp R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Fin n → Tn t R := fun j => spMap (dualMap (valMap x U h).hom) ≫ v j
variable {v}
theorem le_fromSpec' {W : X.Opens} (hW : IsAffineOpen W) (e : W ≤ U) : ⊤ ≤ hW.fromSpec ⁻¹ᵁ U :=
  le_preimage_mono (C := Γ(X, W)) _ e hW.fromSpec_preimage_self.ge
variable (v) in

def trM {U' : X.Opens} {n' : ℕ} (v' : Fin n' → Tn t Γ(X, U')) (hW : IsAffineOpen (U ⊓ U')) :
    Matrix (Fin n) (Fin n') Γ(X, U ⊓ U') :=
  mat (R := Γ(X, U ⊓ U')) hW.fromSpec (vAt v _ (le_fromSpec' hW inf_le_left)) (vAt v' _ (le_fromSpec' hW inf_le_right))
end At
end GlobalTheory.LieEmb


