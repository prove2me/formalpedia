-- Prove2me | Definitions.hex_83.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HodgeTraceEqSumClopenDecomposition
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HodgeTraceEqSumClopenDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:36:28.998951+00:00
-- url     : https://prove2.me/theorems/831af913-5959-57ad-b504-98c16369f384
-- title:
--   Hodge Trace Eq Sum Clopen Decomposition
-- statement:
--   Definitions and structural lemmas for Hodge Trace Eq Sum Clopen Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HodgeTraceEqSumClopenDecomposition.lean

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
namespace UpperTheory.TrSum
section Alg
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
end Alg
section Geo
variable {k : Type} [CommRing k] {Z Y : Scheme.{0}}
noncomputable def piece (s' : Y ⟶ Sp k) (c : Y ⟶ Z) (V : Y.Opens) (j : ℕ) :
    (Scheme.Modules.pushforward c).obj (Omega s' j) ⟶
      (Scheme.Modules.pushforward (V.ι ≫ c)).obj (Omega (V.ι ≫ s') j) :=
  (Scheme.Modules.pushforward c).map (omegaPull (f := V.ι) rfl j) ≫
    (Scheme.Modules.pushforwardComp V.ι c).hom.app _
end Geo
end UpperTheory.TrSum


