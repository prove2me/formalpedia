-- Prove2me | Definitions.hex_b2.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange_P2Mc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange_P2Mc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-03T19:17:37.796421+00:00
-- url     : https://prove2.me/theorems/b2a46416-f679-5400-966c-2b3eb1c9cdd3
-- title:
--   Gr Eq Range (helper-renamed copy)
-- statement:
--   Definitions and structural lemmas for Gr Eq Range (helper-renamed copy), from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/GrEqRange.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
section
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A] {k : ℕ} (N : Fin k → Submodule B A)
noncomputable def P2M_GrEqRange_monoL (m : Fin k →₀ ℕ) : lat N m →ₗ[B] rees N where
  toFun f := mono N m f.1 f.2
  map_add' f g := Subtype.ext (by
    show MvPolynomial.monomial m (f.1 + g.1) = MvPolynomial.monomial m f.1 + MvPolynomial.monomial m g.1
    rw [map_add])
  map_smul' c f := Subtype.ext (by
    show MvPolynomial.monomial m (c • f.1) = c • MvPolynomial.monomial m f.1
    rw [MvPolynomial.smul_monomial])
end


