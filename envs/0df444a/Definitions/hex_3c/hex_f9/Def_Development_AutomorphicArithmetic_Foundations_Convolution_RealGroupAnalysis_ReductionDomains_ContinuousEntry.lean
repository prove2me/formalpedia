-- Prove2me | Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:59:04.588713+00:00
-- url     : https://prove2.me/theorems/3cf93335-f4b4-5790-92db-430395d2fdb2
-- title:
--   Continuous Entry
-- statement:
--   Definitions and structural lemmas for Continuous Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/ContinuousEntry.lean

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_6e.hex_03.Def_GroundTheory_HeightsAndTheta_Theta_FundDomain
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_2f.hex_6b.Thm_GroundTheory_Automorphic_AdelicGLn_discreteTopology_rationalGL
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
namespace UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
instance : SecondCountableTopology (G1 F) :=
  TopologicalSpace.Subtype.secondCountableTopology {M : Matrix (Fin 2) (Fin 2) (A F) | M.det = 1}
instance : LocallyCompactSpace (G1 F) := by
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (A F)) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → A F))
  have h : IsClosed {M : Matrix (Fin 2) (Fin 2) (A F) | M.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  exact h.locallyCompactSpace
namespace M
theorem gl_inj : Function.Injective (gl : G1 F → GL (Fin 2) (A F)) := Matrix.SpecialLinearGroup.toGL_injective
theorem continuous_gl : Continuous (gl : G1 F → GL (Fin 2) (A F)) := Matrix.SpecialLinearGroup.continuous_toGL
instance : Countable (Matrix.SpecialLinearGroup (Fin 2) F) := by
  haveI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  exact inferInstanceAs (Countable {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})
instance : Countable (Gam F) := (Set.countable_range _).to_subtype
instance : DiscreteTopology (Gam F) := by
  haveI := AdelicGLn.discreteTopology_rationalGL F 2
  have hm : ∀ g : Gam F, gl g.1 ∈ AdelicGLn.rationalGL F 2 := by
    rintro ⟨_, γ, rfl⟩
    exact ⟨Matrix.SpecialLinearGroup.toGL γ, Units.ext rfl⟩
  refine DiscreteTopology.of_continuous_injective
    (f := fun g : Gam F => (⟨gl g.1, hm g⟩ : AdelicGLn.rationalGL F 2)) ?_
    fun a b h => Subtype.ext (gl_inj (congrArg (·.1) h))
  exact (continuous_gl.comp continuous_subtype_val).subtype_mk _
variable (F) in

def Ks : Subgroup (G1 F) := (Reduction.maxCompact (K := F) (n := 2)).comap Matrix.SpecialLinearGroup.toGL
variable (F) in

def Bor : Subgroup (G1 F) := (Reduction.adelicBorel (K := F) (n := 2)).comap Matrix.SpecialLinearGroup.toGL
def wt (a : (A F)ˣ) : ℝ≥0∞ := ENNReal.ofReal ((ab a)⁻¹ ^ 2)
def J0 (M : Meas F) (u : G1 F → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ p, wt p.1 * u (mD p.1 * p.2) ∂M.ν
def NWt (β : G1 F → ℝ≥0∞) : Prop := Measurable β ∧ ∀ g, ∑' ξ : F, β (nU (rt ξ) * g) = 1
def RowSec (σ : {r : Fin 2 → F // r ≠ 0} → Matrix.SpecialLinearGroup (Fin 2) F) : Prop := ∀ r, (σ r).1 1 = r.1
end M
end UpperTheory.ConvolutionTheory.R2
end


