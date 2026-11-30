-- Prove2me | Definitions.hex_53.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:53:07.973181+00:00
-- url     : https://prove2.me/theorems/532ccae6-a3b6-445c-8e2c-4589ccf9909a
-- title:
--   Continuous Ev I
-- statement:
--   Definitions and structural lemmas for Continuous Ev I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ContinuousEvI.lean

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
namespace Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
abbrev TI : Type := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F ⊗[I.F] I.E
def evI (v : InfinitePlace I.F) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp
    (Pi.evalRingHom (fun w : InfinitePlace I.F => w.Completion) v)
theorem evI_algebraMap (v : InfinitePlace I.F) (a : I.F) :
    evI I v (algebraMap I.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) a) = v.embedding a := by
  change InfinitePlace.Completion.extensionEmbedding v (algebraMap I.F v.Completion a) = _
  exact InfinitePlace.Completion.extensionEmbedding_coe v ((WithAbs.equiv v.1).symm a)
def thI (v : InfinitePlace I.F) : TI I →+* ℂ :=
  letI : Algebra I.F ℂ := v.embedding.toAlgebra
  (Algebra.TensorProduct.lift
    ({ evI I v with commutes' := fun a => evI_algebraMap I v a } :
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F →ₐ[I.F] ℂ)
    ({ I.φ v with commutes' := I.φ_over v } : I.E →ₐ[I.F] ℂ)
    (fun _ _ => Commute.all _ _)).toRingHom
def kap : TT I →+* TI I := Formalism.L2.SG.Measures.tensMap (E := I.E) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.fstA I.F)
instance imtTI : IsModuleTopology (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (TI I) := ⟨rfl⟩
instance topRingTI : IsTopologicalRing (TI I) :=
  IsModuleTopology.isTopologicalRing (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (TI I)
end Formalism.L2.SG.Pf.MeasInfW


