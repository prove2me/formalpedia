-- Prove2me | Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
-- name    : GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:43.573832+00:00
-- url     : https://prove2.me/theorems/c1d411b6-e23e-5eba-9c2e-2bad95fdce49
-- title:
--   Constant Term
-- statement:
--   Definitions and structural lemmas for Constant Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
instance : Unique (UPos 2 1) where
  default := ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩
  uniq p := by
    obtain ⟨⟨i, j⟩, hi, hj⟩ := p
    have hj2 := j.isLt
    have hi' : (i : ℕ) < 1 := hi
    have hj' : 1 ≤ (j : ℕ) := hj
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · show (i : ℕ) = 0
      omega
    · show (j : ℕ) = 1
      omega
def unipAdele (x : 𝔸[ℚ]) : AdelicGL ℚ 2 := unipGL (n := 2) (r := 1) fun _ => x
def unipReal (t : ℝ) : GL (Fin 2) ℝ := unipGL (n := 2) (r := 1) fun _ => t
def unipFin (y : 𝔸f) : FiniteAdelicGL ℚ 2 := unipGL (n := 2) (r := 1) fun _ => y
instance countable_principalSubgroup : Countable (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ) :=
  Set.Countable.to_subtype ((Set.countable_range (algebraMap ℚ 𝔸[ℚ])).mono fun _ hx => hx)
def realHomeomorph : InfiniteAdeleRing ℚ ≃ₜ ℝ where
  toEquiv := RationalIdeles.realEquiv.toEquiv
  continuous_toFun := RationalIdeles.continuous_realEquiv
  continuous_invFun := RationalIdeles.continuous_realEquiv_symm
variable (N : ℕ) [NeZero N]
def levelDomain : Set 𝔸[ℚ] :=
  (RationalIdeles.realEquiv ⁻¹' Set.Ico (0 : ℝ) N) ×ˢ levelIdeal N
instance isAddHaarMeasure_map_realHomeomorph :
    ((infiniteAdeleMeasure ℚ).map realHomeomorph).IsAddHaarMeasure :=
  RationalIdeles.realEquiv.toAddEquiv.isAddHaarMeasure_map (infiniteAdeleMeasure ℚ)
    RationalIdeles.continuous_realEquiv RationalIdeles.continuous_realEquiv_symm
def levelConstant : ℝ :=
  (finiteAdeleMeasure ℚ (levelIdeal N)).toReal *
    Measure.addHaarScalarFactor ((infiniteAdeleMeasure ℚ).map realHomeomorph) volume
variable {N} {k : ℤ}
end GL2Classical
end
end GroundTheory.Automorphic


