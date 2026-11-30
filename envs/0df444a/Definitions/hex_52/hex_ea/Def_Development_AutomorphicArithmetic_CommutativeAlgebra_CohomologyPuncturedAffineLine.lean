-- Prove2me | Definitions.hex_52.hex_ea.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyPuncturedAffineLine
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyPuncturedAffineLine
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:49.960219+00:00
-- url     : https://prove2.me/theorems/52ea823f-e2b8-4a4c-baa7-a43371d00150
-- title:
--   Cohomology Punctured Affine Line
-- statement:
--   Definitions and structural lemmas for Cohomology Punctured Affine Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CohomologyPuncturedAffineLine.lean

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_24.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsNearRootOfUnityProductDecomposition
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsGoodRootOfHenselianSepClosedResidue
import Definitions.hex_ae.hex_0b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsAffineIsDomainPullbackStandardOpens
import Definitions.hex_cb.hex_3a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ClosedFiberAffineSurjectiveKerMaximalIdeal
import Definitions.hex_fa.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiberPullbackSquareOfOpenImmersions
import Definitions.hex_1e.hex_63.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SchemeRootsOfUnityEqLocallyConstantPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC UpperTheory.Et LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut LateralTheory.E.StandardEtaleChartsMultivariableHensel
abbrev st {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of A)) : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom
end


