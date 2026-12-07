-- Prove2me | Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:37:50.258061+00:00
-- url     : https://prove2.me/theorems/99b1e997-257b-5ebb-adea-700eff32eefb
-- title:
--   Rat Isom
-- statement:
--   Definitions and structural lemmas for Rat Isom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatIsom.lean

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.CxPts
namespace GlobalTheory.HermIsom
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
def RatIsom [IsIntegral X] (L M : HermLB p) : Prop :=
  ∃ (Δ : CartierDiv X) (r : L.B.ι → X.functionFieldˣ) (s : M.B.ι → X.functionFieldˣ),
    Presents Δ L.B r ∧ Presents Δ M.B s ∧ ∀ (σ : k →+* ℂ) (y : CxPts p σ) (i : L.B.ι) (j : M.B.ι),
      y ∈ ptsIn p σ (L.B.U i) → y ∈ ptsIn p σ (M.B.U j) →
        (M.φ σ).φ j y = (L.φ σ).φ i y + Real.log (‖ratVal ((s j / r i : X.functionFieldˣ) : X.functionField) y‖ ^ 2)
end GlobalTheory.HermIsom


