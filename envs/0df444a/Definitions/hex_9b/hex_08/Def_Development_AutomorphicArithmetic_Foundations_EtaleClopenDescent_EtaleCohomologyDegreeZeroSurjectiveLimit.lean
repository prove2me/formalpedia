-- Prove2me | Definitions.hex_9b.hex_08.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleCohomologyDegreeZeroSurjectiveLimit
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleCohomologyDegreeZeroSurjectiveLimit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:03.914093+00:00
-- url     : https://prove2.me/theorems/9b083be9-b041-58d4-b82e-1b537633750e
-- title:
--   Etale Cohomology Degree Zero Surjective Limit
-- statement:
--   Definitions and structural lemmas for Etale Cohomology Degree Zero Surjective Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleCohomologyDegreeZeroSurjectiveLimit.lean

import Mathlib
import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
import Definitions.hex_ec.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_RelativeCohomologyForgetInjectiveDegreeZeroOfSub
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCofilteredLimitAffineEtaleOfIsStalkStatement
import Definitions.hex_b5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictlyHenselianEtaleStalkOverPointStatement
import Definitions.hex_20.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSepGlueOfSurjectiveFamily
import Definitions.hex_ee.hex_50.Def_Development_EtaleCohomology_EtaleDuality_TASCohSplitPfEmpty
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory.Cb.TensorPullbackSquares
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
abbrev TF {S X : Scheme.{0}} (r : X ⟶ S) : Over S ⥤ Scheme.{0} := Over.pullback r ⋙ Over.forget X
def tm {S X : Scheme.{0}} (r : X ⟶ S) {Z Z' : Over S} (g : Z ⟶ Z') :
    pullback Z.hom r ⟶ pullback Z'.hom r := (TF r).map g
end UpperTheory.Cb.TensorPullbackSquares
namespace UpperTheory.Cb.TensorPullbackSquares
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
def tmP {I : Type} [SmallCategory I] (G : I ⥤ Scheme.{0}) {j : I} {W : Scheme.{0}} (v : W ⟶ G.obj j)
    {m' m : Over j} (g : m' ⟶ m) : pullback (G.map m'.hom) v ⟶ pullback (G.map m.hom) v :=
  tm v ((Over.post G).map g)
end UpperTheory.Cb.TensorPullbackSquares
namespace UpperTheory.Cb.TensorPullbackSquares
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
end UpperTheory.Cb.TensorPullbackSquares


