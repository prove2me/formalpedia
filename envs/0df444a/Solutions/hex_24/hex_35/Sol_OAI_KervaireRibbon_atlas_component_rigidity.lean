-- Prove2me | solution 1 for OAI.KervaireRibbon.atlas_component_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T22:11:25.280424+00:00
-- url     : https://prove2.me/submissions/c18adabb-7010-4158-9b9b-888079b0f401

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/RelatorRigidity.lean:L390-L441
-- (upload_full_project.md Phase 4): solution for node OAI.KervaireRibbon.atlas_component_rigidity. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces
import Definitions.hex_09.hex_72.Def_OAI_GroupTheory_Kervaire_Traversal
import Definitions.hex_07.hex_1b.Def_OAI_GroupTheory_Kervaire_BoundaryFlow
import Definitions.hex_42.hex_99.Def_OAI_GroupTheory_Kervaire_RelatorRigidity
import Theorems.hex_a8.hex_1e.Thm_OAI_KervaireRibbon_disk_sameCycle
import Theorems.hex_43.hex_d1.Thm_OAI_KervaireRibbon_fiber_connected
import Theorems.hex_9c.hex_93.Thm_OAI_KervaireRibbon_planar_fiber
import Theorems.hex_7c.hex_eb.Thm_OAI_KervaireRibbon_relator_corner_rigidity

-- ---- from OAI.GroupTheory.Kervaire.RelatorRigidity ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

end

section
open Equiv Equiv.Perm
open scoped Classical
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

end

section
open Equiv Equiv.Perm
open scoped Classical
variable {V I D : Type*} [Fintype V] [Fintype I] [Fintype D]

end

open Equiv Equiv.Perm
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

/-- Restricting whole relator disks to one component retains the literal word
coordinates, including the actual reversed corners of negative disks. -/
theorem atlas_component_rigidity [Nonempty I]
    (ρ : Perm I) (hρ : ∀ i j, ρ.SameCycle i j) (a : I → A)
    (s : I → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hsum : (∑ i, s i) = 1 ∨ (∑ i, s i) = -1)
    (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d) (t : D → ℤ)
    (ht : ∀ d, t (θ d) = -t d) (hp : planar σ θ)
    (b : DiskAtlas (V := V) ρ a s σ t) (u : D → A) (p : D)
    (hcovered : ∀ d, components σ θ p d → ∃ vi, b.disk vi = d)
    (hu : ∀ v i, b.disk (v,i) ≠ p → vertexCorner ρ a b.ε (v,i) = corner σ θ u (b.disk (v,i))) :
    ∀ vi, b.disk vi = p → vertexCorner ρ a b.ε vi = corner σ θ u p := by
  let r := components σ θ
  let i₀ := Classical.arbitrary I
  let W := {v : V // r p (b.disk (v,i₀))}
  let c : Quotient r := Quotient.mk r p
  let F := Fiber r c
  let σ' := fiberPerm σ r le_sup_left c
  let θ' := fiberPerm θ r le_sup_right c
  have hvi (v : W) (i : I) : r p (b.disk (v.val,i)) :=
    r.trans' v.property ((le_sup_left : SameCycle.setoid σ ≤ r) (disk_sameCycle ρ hρ a s σ t b v.val i₀ i))
  let f : W × I → F := fun vi ↦ ⟨b.disk (vi.1.val,vi.2),Quotient.sound (r.symm' (hvi vi.1 vi.2))⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v,i⟩ ⟨w,j⟩ hh
      have hcov := b.disk.injective (congrArg Subtype.val hh)
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst hcov)
      · change i = j
        exact congrArg Prod.snd hcov
    · intro d
      have hd : r p d.val := r.symm' (Quotient.exact d.property)
      obtain ⟨⟨v,i⟩,hi⟩ := hcovered d.val hd
      have hv : r p (b.disk (v,i₀)) :=
        r.trans' (hi ▸ hd) ((le_sup_left : SameCycle.setoid σ ≤ r)
          (disk_sameCycle ρ hρ a s σ t b v i i₀))
      exact ⟨(⟨v,hv⟩,i),Subtype.ext hi⟩
  let e : W × I ≃ F := Equiv.ofBijective f hf
  let p' : F := ⟨p,rfl⟩
  have hh := relator_corner_rigidity ρ hρ a s hs hsum e (fun v : W ↦ b.ε v.val)
    (fun v ↦ b.polarity v.val) σ' θ'
    (by intro v i; apply Subtype.ext; exact b.next v.val i)
    (by intro d; apply Subtype.ext; exact hθ d.val)
    (fun d : F ↦ t d.val) (fun d ↦ ht d.val) (fun v i ↦ b.sign v.val i)
    (fiber_connected σ θ c) (planar_fiber σ θ hp c) (fun d : F ↦ u d.val) p'
    (by intro v i hne; exact hu v.val i (fun h ↦ hne (Subtype.ext h)))
  intro vi hvi'
  have hev : (e.symm p').1.val = vi.1 ∧ (e.symm p').2 = vi.2 := by
    have hh' := congrArg Subtype.val (e.apply_symm_apply p')
    change b.disk ((e.symm p').1.val,(e.symm p').2) = p at hh'
    exact Prod.mk.inj (b.disk.injective (hh'.trans hvi'.symm))
  change vertexCorner ρ a (fun v : W ↦ b.ε v.val) (e.symm p') = corner σ θ u p at hh
  simpa only [vertexCorner,hev] using hh
end KervaireRibbon

end

end OAI

-- ---- platform node ----
open OAI OAI.KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical


theorem solution : type_of% @_root_.OAI.KervaireRibbon.atlas_component_rigidity := @_root_.OAI.KervaireRibbon.atlas_component_rigidity
