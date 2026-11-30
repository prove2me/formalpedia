-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_le_filV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:42:56.105857+00:00
-- url     : https://prove2.me/submissions/32373c56-68c9-402d-a509-6064e4d56a1c

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_bd.hex_cf.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filVB_anti
import Theorems.hex_0e.hex_b1.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filV_exh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (D : Submodule LL (V ⊗[Qp] BdR)) [FiniteDimensional LL D] :
    ∃ a : ℤ, D ≤ FilV PD (LL := LL) (V := V) a := by
  have key : ∀ S : Finset (V ⊗[Qp] BdR), ∃ a : ℤ, ∀ x ∈ S, x ∈ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a := by
    intro S
    refine Finset.induction_on S ⟨0, by simp⟩ ?_
    intro x S hx ih
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := filV_exh PD (LL := LL) x
    refine ⟨min a b, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact filVB_anti PD (min_le_right a b) hb
    · exact filVB_anti PD (min_le_left a b) (ha y hy)
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (inferInstance : FiniteDimensional LL D)
  obtain ⟨a, ha⟩ := key S
  refine ⟨a, ?_⟩
  rw [← hS]
  exact Submodule.span_le.mpr ha
end Formalism.MainNotions.N.Ln34.CrystallineExponents
