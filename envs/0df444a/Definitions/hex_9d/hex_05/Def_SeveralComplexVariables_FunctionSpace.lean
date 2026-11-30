-- Prove2me | Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
-- name    : SeveralComplexVariables_FunctionSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:18:45.528904+00:00
-- url     : https://prove2.me/theorems/9d05cff2-3897-4015-a910-a832b2a44131
-- title:
--   Function Space
-- statement:
--   Definitions and structural lemmas for Function Space, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Filter Set
open scoped Classical Topology
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
def openExtension (U : TopologicalSpace.Opens (ι → ℂ)) (f : C(U, F)) (z : ι → ℂ) : F :=
  if hz : z ∈ U then f ⟨z, hz⟩ else 0
omit [Fintype ι] [NormedSpace ℂ F] in
theorem openExtension_apply (U : TopologicalSpace.Opens (ι → ℂ))
    (f : C(U, F)) {z : ι → ℂ} (hz : z ∈ U) : openExtension U f z = f ⟨z, hz⟩ :=
  dif_pos hz
omit [Fintype ι] [NormedSpace ℂ F] in
@[simp] theorem openExtension_coe (U : TopologicalSpace.Opens (ι → ℂ))
    (f : C(U, F)) (z : U) : openExtension U f z = f z := by
  simp [openExtension, z.property]
def holomorphicSubmodule (U : TopologicalSpace.Opens (ι → ℂ)) : Submodule ℂ C(U, F) where
  carrier := {f | AnalyticOnNhd ℂ (openExtension U f) U}
  zero_mem' := by
    change AnalyticOnNhd ℂ (openExtension U 0) U
    have h : openExtension U (0 : C(U, F)) = fun _ => 0 := by
      funext z
      simp [openExtension]
    rw [h]
    exact analyticOnNhd_const
  add_mem' := by
    intro f g hf hg
    change AnalyticOnNhd ℂ (openExtension U (f + g)) U
    have h : openExtension U (f + g) = openExtension U f + openExtension U g := by
      funext z
      by_cases hz : z ∈ U <;> simp [openExtension, hz]
    rw [h]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change AnalyticOnNhd ℂ (openExtension U (c • f)) U
    have h : openExtension U (c • f) = c • openExtension U f := by
      funext z
      by_cases hz : z ∈ U <;> simp [openExtension, hz]
    rw [h]
    exact hf.const_smul
abbrev HolomorphicMap (U : TopologicalSpace.Opens (ι → ℂ)) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] := ↥(holomorphicSubmodule (F := F) U)
variable [CompleteSpace F]
omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- Convergence in the continuous-map space is exactly locally uniform convergence of the
ambient extensions on the open domain. -/
theorem tendsto_iff_openExtension {U : TopologicalSpace.Opens (ι → ℂ)}
    {κ : Type*} {l : Filter κ} {f : κ → C(U, F)} {g : C(U, F)} :
    Tendsto f l (𝓝 g) ↔
      TendstoLocallyUniformlyOn (fun n => openExtension U (f n)) (openExtension U g) l U := by
  let := U.isOpen.locallyCompactSpace
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simp only [Function.comp_def, openExtension_coe]
  rfl
theorem isClosed_holomorphicSubmodule (U : TopologicalSpace.Opens (ι → ℂ)) :
    IsClosed (holomorphicSubmodule (F := F) U : Set C(U, F)) := by
  rw [isClosed_iff_forall_filter]
  intro f l hl hmem hlim
  have hc : Tendsto (fun g : C(U, F) => g) l (𝓝 f) := hlim
  exact (tendsto_iff_openExtension.mp hc).analyticOnNhd_pi
    (le_principal_iff.mp hmem) U.isOpen
instance (U : TopologicalSpace.Opens (ι → ℂ)) : CompleteSpace (HolomorphicMap U F) :=
  (isClosed_holomorphicSubmodule (F := F) U).isComplete.completeSpace_coe
def holomorphicPartialDeriv (U : TopologicalSpace.Opens (ι → ℂ)) (i : ι)
    (f : HolomorphicMap U F) : HolomorphicMap U F := by
  have ha := f.property.partialDeriv U.isOpen i
  refine ⟨⟨fun z => partialDeriv i (openExtension U f.val) z,
    ha.continuousOn.domRestrict⟩, ?_⟩
  apply AnalyticOnNhd.congr U.isOpen ha
  intro z hz
  rw [openExtension_apply U _ hz]
  rfl
omit [CompleteSpace F] in
/-- Restriction to a smaller open domain preserves holomorphy. -/
def holomorphicRestrict {U V : TopologicalSpace.Opens (ι → ℂ)} (hVU : V ≤ U)
    (f : HolomorphicMap U F) : HolomorphicMap V F := by
  let inc : C(V, U) := ⟨fun z => ⟨z, hVU z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨f.val.comp inc, ?_⟩
  apply AnalyticOnNhd.congr V.isOpen (f.property.mono hVU)
  intro z hz
  rw [openExtension_apply U _ (hVU hz), openExtension_apply V _ hz]
  rfl
end SeveralComplexVariables
end


