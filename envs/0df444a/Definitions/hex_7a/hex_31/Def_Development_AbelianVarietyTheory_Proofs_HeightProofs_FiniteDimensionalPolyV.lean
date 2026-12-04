-- Prove2me | Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:50.931536+00:00
-- url     : https://prove2.me/theorems/7a31a38d-6cfb-584b-bddd-91c5b3ca0387
-- title:
--   Finite Dimensional Poly V
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Poly V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FiniteDimensionalPolyV.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KFourier
open MeasureTheory Matrix Formalism.REAL
variable {n : ℕ}
def coord (ε : Fin n → Bool) (c : Fin n × Fin n × Bool) (k : KG ε) : ℂ :=
  if c.2.2 then toMK k c.1 c.2.1 else star (toMK k c.1 c.2.1)
def polyV (ε : Fin n → Bool) (d : ℕ) : Submodule ℂ (KG ε → ℂ) :=
  Submodule.span ℂ {φ | ∃ s : List (Fin n × Fin n × Bool), s.length ≤ d ∧
    φ = fun k => (s.map fun c => coord ε c k).prod}
def lowV (ε : Fin n → Bool) : ℕ → Submodule ℂ (KG ε → ℂ)
  | 0 => ⊥
  | i + 1 => polyV ε i
def IsKer (ε : Fin n → Bool) (i : ℕ) (e : KG ε → ℂ) : Prop :=
  e ∈ polyV ε i ∧ (∀ q ∈ lowV ε i, ∫ k, e k * q k ∂(muK ε) = 0) ∧
    ∀ p ∈ polyV ε i, (∀ q ∈ lowV ε i, ∫ k, star (q k) * p k ∂(muK ε) = 0) → ∫ k, e k * p k ∂(muK ε) = p 1
open Classical in

def kerE (ε : Fin n → Bool) (i : ℕ) : KG ε → ℂ :=
  if h : ∃ e, IsKer ε i e then h.choose else 0
def rder (ε : Fin n → Bool) (l : List (Matrix (Fin n) (Fin n) ℂ)) (φ : KG ε → ℂ) : KG ε → ℂ :=
  l.foldr (fun X ψ => fun k => deriv (fun t : ℝ => ψ (k * expK ε X t)) 0) φ
def avgK (ε : Fin n → Bool) (e : KG ε → ℂ) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (y : Matrix (Fin n) (Fin n) ℂ) :
    KG ε → ℂ :=
  fun k' => ∫ k, e k * f (y * toMK k' * toMK k) ∂(muK ε)
end GlobalTheory.KFourier
namespace GlobalTheory.KFourier
open MeasureTheory Matrix Formalism.REAL
variable {n : ℕ}
def mono (ε : Fin n → Bool) (s : List (Fin n × Fin n × Bool)) : KG ε → ℂ :=
  fun k => (s.map fun c => coord ε c k).prod
theorem finite_gen (ε : Fin n → Bool) (d : ℕ) :
    {φ : KG ε → ℂ | ∃ s : List (Fin n × Fin n × Bool), s.length ≤ d ∧ φ = fun k => (s.map fun c => coord ε c k).prod}.Finite := by
  refine ((List.finite_length_le (Fin n × Fin n × Bool) d).image (mono ε)).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, hs, rfl⟩
instance finiteDimensional_polyV (ε : Fin n → Bool) (d : ℕ) : FiniteDimensional ℂ (polyV ε d) :=
  FiniteDimensional.span_of_finite ℂ (finite_gen ε d)
def flipC (c : Fin n × Fin n × Bool) : Fin n × Fin n × Bool := (c.1, c.2.1, !c.2.2)
end GlobalTheory.KFourier
end


