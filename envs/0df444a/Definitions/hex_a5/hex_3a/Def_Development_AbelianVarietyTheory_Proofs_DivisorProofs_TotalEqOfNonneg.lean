-- Prove2me | Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:59.930513+00:00
-- url     : https://prove2.me/theorems/a53ad87c-0efc-550f-b374-8012d6a04d7f
-- title:
--   Total Eq Of Nonneg
-- statement:
--   Definitions and structural lemmas for Total Eq Of Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalEqOfNonneg.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnDiagValExtTrace
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ContDiff ComplexOrder
namespace GlobalTheory.CurveDens
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
def part (ρ : AlgChart p σ 1 → CxPts p σ → ℝ) : Measure (CxPts p σ) :=
  ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e) fun c y => ENNReal.ofReal (ρ c y)
def IsDens (ρ : AlgChart p σ 1 → CxPts p σ → ℝ) : Prop :=
  (∀ (c c' : AlgChart p σ 1) (y : CxPts p σ), y ∈ c.e.source → y ∈ c'.e.source →
    ρ c y = ‖ChartGlue.transDet c.e c'.e y‖ ^ 2 * ρ c' y) ∧
  ∀ c : AlgChart p σ 1, ContinuousOn (fun v => ρ c (c.e.symm v)) c.e.target
def total (ρ : AlgChart p σ 1 → CxPts p σ → ℝ) : ℝ :=
  (part ρ univ).toReal - (part (fun c y => -ρ c y) univ).toReal
variable {ρ ρ' : AlgChart p σ 1 → CxPts p σ → ℝ}
section BC
variable {S : ShortComplex X.Modules} {r s : ℕ} {h : Met p σ S.X₂ (r + s)} (hS : S.ShortExact)
  (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s)
end BC
def IsCosSq {V L L' : X.Modules} {r : ℕ} (h : Met p σ V r) (l : L ⟶ V) (l' : L' ⟶ V)
    (v : CxPts p σ → ℝ) : Prop :=
  ∀ (U : X.Opens) (t : Γ(L, U)) (t' : Γ(L', U)), ∀ y ∈ ptsIn p σ U,
    ‖h.form (l'.app U t') (l.app U t) y‖ ^ 2 =
      v y * (h.form (l.app U t) (l.app U t) y).re * (h.form (l'.app U t') (l'.app U t') y).re
def VanishesAt {F Q : X.Modules} (s : F ⟶ Q) (z : X) : Prop :=
  ∀ (U : X.Opens) (t : Γ(F, U)) (e : Γ(Q, U)) (b : Γ(X, U)), z ∈ U →
    IsFrame (fun _ : Fin 1 => e) → s.app U t = b • e → z ∉ X.basicOpen b
section Calc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
def angleForm (n : ℕ) (a a' : E → ℝ) (q : E → ℂ) (ξ z : E) : ℂ :=
  ((‖q z‖ ^ 2 / (a z * a' z)) ^ n : ℝ) *
    (starRingEnd ℂ (q z) * (del q z ξ - q z * del (fun x => (Real.log (a' x) : ℂ)) z ξ) -
      q z * starRingEnd ℂ (dbar q z ξ - q z * dbar (fun x => (Real.log (a x) : ℂ)) z ξ)) /
    ((a z * a' z : ℝ) : ℂ)
end Calc
end GlobalTheory.CurveDens


