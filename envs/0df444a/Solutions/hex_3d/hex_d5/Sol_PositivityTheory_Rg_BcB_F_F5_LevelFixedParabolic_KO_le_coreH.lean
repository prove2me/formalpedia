-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic.KO_le_coreH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:40.312486+00:00
-- url     : https://prove2.me/submissions/8f8bd5f4-408f-42c3-af67-adf55c15c11e

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_00.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PLevelFactorB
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SmGL.DepthZero GlobalTheory.LocLanglands.SphFac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
namespace PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
theorem _root_.solution {K : Subgroup (GL n k)} (hK : KO k n ≤ K) : KO k n ≤ coreH k n K := by
  intro x hx
  have htop : K.subgroupOf (KO k n) = ⊤ := Subgroup.subgroupOf_eq_top.2 hK
  have hc : (⊤ : Subgroup (KO k n)) ≤ (K.subgroupOf (KO k n)).normalCore :=
    Subgroup.normal_le_normalCore.2 (by rw [htop])
  exact Subgroup.mem_map.2 ⟨⟨x, hx⟩, hc (Subgroup.mem_top _), rfl⟩
end PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
