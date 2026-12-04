-- Prove2me | Definitions.hex_62.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PHypEmb
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PHypEmb
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:54:07.601435+00:00
-- url     : https://prove2.me/theorems/620fafd6-d30a-5b45-8981-05255bce8e2c
-- title:
--   PHyp Emb
-- statement:
--   Definitions and structural lemmas for PHyp Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PHypEmb.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum
attribute [local instance] MvPolynomial.gradedAlgebra in
def chartIso (k : Type) [Field k] (d : ℕ) :
    (GlobalTheory.ProjSpace.chart k (d + 1) 0 : Scheme.{0}) ≅ Spec (CommRingCat.of (MvPolynomial (Fin (d + 1)) k)) :=
  Proj.basicOpenIsoSpec _ (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X k 0 |> (MvPolynomial.mem_homogeneousSubmodule _ _).2) one_pos ≪≫
    Scheme.Spec.mapIso (((GroundTheory.Arith.SchemeCoh.ProjSpace.chartEquiv k (0 : Fin (d + 2))).trans
      (MvPolynomial.renameEquiv k (finSuccAboveEquiv (0 : Fin (d + 2))).symm).toRingEquiv).toCommRingCatIso).symm.op


