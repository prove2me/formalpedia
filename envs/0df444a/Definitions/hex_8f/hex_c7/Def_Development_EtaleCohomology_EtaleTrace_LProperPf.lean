-- Prove2me | Definitions.hex_8f.hex_c7.Def_Development_EtaleCohomology_EtaleTrace_LProperPf
-- name    : Development_EtaleCohomology_EtaleTrace_LProperPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:11.030055+00:00
-- url     : https://prove2.me/theorems/8fc71b9f-8fc2-5173-b01e-eedb4aae64e2
-- title:
--   LProper Pf
-- statement:
--   Definitions and structural lemmas for LProper Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LProperPf.lean

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.EtaleTrace.LProperPf
open LateralTheory.EtaleTrace
instance tower (k : Type) [Field k] (N : ℕ) :
    IsScalarTower k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0) (MvPolynomial (Fin (N + 1)) k) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
instance ft (k : Type) [Field k] (N : ℕ) :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0) (MvPolynomial (Fin (N + 1)) k) :=
  Algebra.FiniteType.of_restrictScalars_finiteType k _ _
end LateralTheory.EtaleTrace.LProperPf


