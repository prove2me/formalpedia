-- Prove2me | Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:50:35.408364+00:00
-- url     : https://prove2.me/theorems/80c73d9a-457e-5c2f-84d4-fa9f560cd26c
-- title:
--   PS conj
-- statement:
--   Definitions and structural lemmas for PS conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PS_conj.lean

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace PositivityTheory.Gud.Symm.Pf
open PositivityTheory.RgGu.NR (ConjEquiv)
section Gen
variable {G V W U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U]
  [Module ℂ U]
end Gen
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def C1 (x y : IrrGL k) : Prop :=
  ∃ (n : ℕ) (c c' : IrrCl (GL (Fin n) k)), x = ⟨n, c⟩ ∧ y = ⟨n, c'⟩ ∧ ConjEquiv c.rep.ρ c'.rep.ρ
open GlobalTheory.ProdFlatten
def CjB {n : ℕ} (A C : BR k n) : Prop := ConjEquiv A.ρ C.ρ
def ctr {n : ℕ} (A : BR k n) : BR k n := ⟨_, contra A.ρ⟩
def IU {n : ℕ} (A : BR k n) : Prop := A.ρ.IsIrreducible ∧ IsUnitarisable A.ρ
attribute [irreducible] CjB ctr IU
end Local
end PositivityTheory.Gud.Symm.Pf
end


