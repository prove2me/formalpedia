-- Prove2me | solution 1 for SeveralComplexVariables.continuous_holomorphicPartialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:41:54.776235+00:00
-- url     : https://prove2.me/submissions/7cc07bba-6ed8-4e01-8741-c12259ec14cb

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Theorems.hex_fd.hex_4b.Thm_SeveralComplexVariables_holomorphicMap_tendsto_iff

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution (U : TopologicalSpace.Opens (ι → ℂ)) (i : ι) :
    Continuous (holomorphicPartialDeriv (F := F) U i) := by
  rw [continuous_iff_continuousAt]
  intro f
  change Tendsto _ (𝓝 f) _
  rw [holomorphicMap_tendsto_iff]
  have hlim := (holomorphicMap_tendsto_iff (f := fun g : HolomorphicMap U F => g)).mp
    (tendsto_id : Tendsto (fun g : HolomorphicMap U F => g) (𝓝 f) (𝓝 f))
  have hd := hlim.partialDeriv (Eventually.of_forall fun g => g.property) U.isOpen i
  apply (hd.congr (fun g z hz => ?_)).congr_right (fun z hz => ?_)
  all_goals
    rw [openExtension_apply U _ hz]
    rfl
end SeveralComplexVariables
