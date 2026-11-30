-- Prove2me | solution 1 for ALCS.causality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:20.837131+00:00
-- url     : https://prove2.me/submissions/37ea0915-6a18-47ff-ba35-a65137e71297

module
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Theorems.hex_7a.hex_99.Thm_ALCS_Phi_zero

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ALCS 𝕜 X U p)
namespace ALCS
theorem _root_.solution (τ : ℝ) (hτ : 0 ≤ τ) (u v w : Lp U p muPlus)
    (hw : ⇑w =ᵐ[muPlus] concat τ ⇑u ⇑v) :
    S.Φ τ w = S.Φ τ u := by
  have h := S.composition τ 0 hτ le_rfl u v w hw
  simpa [S.T_zero, S.Phi_zero] using h
end ALCS
