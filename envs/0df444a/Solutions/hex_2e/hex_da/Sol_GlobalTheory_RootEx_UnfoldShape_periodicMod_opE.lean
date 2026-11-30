-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.periodicMod_opE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:56.231534+00:00
-- url     : https://prove2.me/submissions/d7132067-8cda-44b6-813f-fe6622fbd76c

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_21.hex_57.Thm_GlobalTheory_RootEx_UnfoldShape_relIndex_mul_mulVol
import Theorems.hex_3a.hex_42.Thm_GlobalTheory_RootEx_UnfoldShape_mem_chainLat
import Theorems.hex_48.hex_c6.Thm_GlobalTheory_RootEx_UnfoldShape_opE_one_eq_volFree
import Theorems.hex_78.hex_d5.Thm_GlobalTheory_RootEx_UnfoldShape_pt_add_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution {ϖ : 𝒪[k]} (ψ : AddChar k Circle) (ν : Measure k) {L' : Submodule 𝒪[k] (n' → k)}
    {L : Submodule 𝒪[k] (n → k)} {Ψ : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ}
    (hP : PeriodicMod ϖ Ψ (chainLat ϖ (c + 1) L') (chainLat ϖ c L)) : PeriodicMod ϖ (opE ψ ν 1 Ψ) L' L := by
  intro x₀ x₁ hx
  have h1 : MapsInto (fromBlocks x₁ 0 0 0 : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k)
      (chainLat ϖ (c + 1) L') (chainLat ϖ c L) := by
    intro v hv
    rw [fromBlocks_mulVec, mem_chainLat]
    refine ⟨?_, fun i => ⟨0, by simp⟩⟩
    simpa [Function.comp_def] using hx _ (mem_chainLat.1 hv).1
  have h2 : (fromBlocks ((ϖ : k) • x₁) 0 0 0 : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k) =
      (ϖ : k) • fromBlocks x₁ 0 0 0 := by simp [fromBlocks_smul]
  simp only [opE_one_eq_volFree, pt_add_base, h2, hP _ _ h1]
end GlobalTheory.RootEx.UnfoldShape
