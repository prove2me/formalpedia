-- Prove2me | Definitions.hex_46.hex_9f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteDimensionalHodgeCohomologyOfSmoothProj
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteDimensionalHodgeCohomologyOfSmoothProj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:22:30.443215+00:00
-- url     : https://prove2.me/theorems/469ff33c-ddb2-5500-b0e7-9e370bb00336
-- title:
--   Finite Dimensional Hodge Cohomology Of Smooth Proj
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Hodge Cohomology Of Smooth Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteDimensionalHodgeCohomologyOfSmoothProj.lean

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_cohOn_smul_eq_map
import Theorems.hex_45.hex_d6.Thm_GlobalTheory_coh_toH_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh
set_option maxSynthPendingDepth 1
noncomputable section
theorem smulHom_eq {X : Scheme.{0}} (F : X.Modules) (r : Γ(X, ⊤)) :
    GlobalTheory.smulHom F r = GroundTheory.Arith.SchemeCoh.smulHom F r := by
  ext U x
  rfl
def cohEquiv {X : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)] (F : X.Modules)
    (n : ℕ) : coh F n ≃ₗ[R] Sheaf.H.{0} (GroundTheory.Arith.SchemeCoh.modulesAb F) n :=
  { (coh.toH F n) with
    map_smul' := fun r x => by
      have h := coh.toH_map R (smulHom F (algebraMap R Γ(X, ⊤) r)) n x
      rw [← cohOn.smul_eq_map] at h
      refine h.trans ?_
      rw [smulHom_eq]
      rfl }
end


