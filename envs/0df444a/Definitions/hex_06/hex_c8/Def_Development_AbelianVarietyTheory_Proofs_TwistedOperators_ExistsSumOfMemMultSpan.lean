-- Prove2me | Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:10.222229+00:00
-- url     : https://prove2.me/theorems/06c87eeb-21cc-56d4-aeea-97891333ebb0
-- title:
--   Exists Sum Of Mem Mult Span
-- statement:
--   Definitions and structural lemmas for Exists Sum Of Mem Mult Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSumOfMemMultSpan.lean

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_Eis_EisValueAt_rTr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
open Classical
namespace GlobalTheory.CuspGK
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) {V : HSp D} {S : D.what₂.Tau → SPar}
  (M : Formalism.IndefR.Mult.DSModel V S)
def InK (τ : D.what₂.Tau) (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Prop :=
  g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) ∧ M.fr τ * g * (M.fr τ)⁻¹ ∈ Formalism.REAL.Kset (M.ε τ)
structure IsGKSub (A : Submodule ℂ (GA D V → ℂ)) : Prop where
  k : ∀ τ g, InK M τ g → ∀ f ∈ A, rTr V (atTau θ V τ g) f ∈ A
  lie : ∀ τ, ∀ X ∈ lieAt V τ, ∀ f ∈ A, Rder θ V τ X f ∈ A
def IsIrrGKSub (A : Submodule ℂ (GA D V → ℂ)) : Prop :=
  IsGKSub θ M A ∧ A ≠ ⊥ ∧ ∀ B : Submodule ℂ (GA D V → ℂ), B ≤ A → IsGKSub θ M B → B = ⊥ ∨ B = A
def gkGen (ψ : GA D V → ℂ) : Submodule ℂ (GA D V → ℂ) :=
  sInf {A | ψ ∈ A ∧ IsGKSub θ M A}
structure IsGKMult
    (F : MultilinearMap ℂ (fun τ : D.what₂.Tau => GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ)) (GA D V → ℂ)) : Prop where
  aut : ∀ u, IsAutFunSm θ V (F u)
  cusp : ∀ u, IsCuspFun V (F u)
  equivK : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), M.fr τ * g * (M.fr τ)⁻¹ ∈ Formalism.REAL.Kset (M.ε τ) →
    ∀ (u : ∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ)) (w : GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ)),
      (w : M.H τ) = M.rep τ g (u τ) → F (Function.update u τ w) = rTr V (atTau θ V τ g) (F u)
  equivLie : ∀ τ, ∀ X ∈ lieAt V τ, ∀ (u : ∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ))
      (w : GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ)),
      HasDerivAt (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) (u τ : M.H τ)) (w : M.H τ) 0 →
      F (Function.update u τ w) = Rder θ V τ X (F u)
def multSpan : Submodule ℂ (GA D V → ℂ) :=
  Submodule.span ℂ {f | ∃ (F : MultilinearMap ℂ (fun τ : D.what₂.Tau => GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ))
    (GA D V → ℂ)) (u : ∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes.kFin (M.ε τ) (M.σ τ)), IsGKMult θ M F ∧ f = F u}
def IsKFinCuspOfType (f : GA D V → ℂ) : Prop :=
  IsAutFunSm θ V f ∧ IsCuspFun V f ∧ (∀ τ, IsTypeAt θ V τ (S τ) f) ∧
    ∃ W : Submodule ℂ (GA D V → ℂ), FiniteDimensional ℂ W ∧ f ∈ W ∧ ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ),
      M.fr τ * g * (M.fr τ)⁻¹ ∈ Formalism.REAL.Kset (M.ε τ) → ∀ h ∈ W, rTr V (atTau θ V τ g) h ∈ W
end GlobalTheory.CuspGK
end


