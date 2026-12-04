-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.redK_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:26.851555+00:00
-- url     : https://prove2.me/submissions/f8f4b777-a811-49f4-9224-a7f83f8b22b4

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
theorem _root_.solution (a : GL (Fin n) 𝒪[k]) :
    redK k (Fin n) ⟨incl k n a, incl_mem_KO a⟩ = red k n a := by
  ext i l
  rw [redK_apply]
  rfl
end PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
