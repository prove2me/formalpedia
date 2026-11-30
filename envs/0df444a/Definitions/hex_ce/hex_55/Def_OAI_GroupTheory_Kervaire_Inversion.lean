-- Prove2me | Definitions.hex_ce.hex_55.Def_OAI_GroupTheory_Kervaire_Inversion
-- name    : OAI_GroupTheory_Kervaire_Inversion
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T17:11:22.145566+00:00
-- url     : https://prove2.me/theorems/ce55fc74-ef4d-4fa0-9849-442e9f839499
-- title:
--   Inverse ribbons
-- statement:
--   These notions belong to a formal proof of the Kervaire conjecture in its unimodular form. For a group $A$ and an element $w$ of the free product $A*\langle t\rangle$ whose exponent sum in $t$ is $\pm1$, the natural map from $A$ to $(A*\langle t\rangle)/\langle\!\langle w\rangle\!\rangle$ is injective, so adjoining one generator and one such relation never kills a nontrivial group. The proof writes $w$ with unit $t$-exponents and represents elements of the normal closure by planar ribbon diagrams. These are pairs of permutations of darts satisfying an Euler equation, whose disks read off copies of the relator. A capping induction removes cancelling pairs of darts. Its key rigidity step at relator corners is proved analytically, with the fractional spectral phase of unitary operators over the group von Neumann algebra of $A$, which is subadditive under a trace.
--
--   1. **Inverse ribbon.** From an outer ribbon with value $w$, the ribbon with vertex permutation $\sigma^{-1}$ and the same edge involution. Its boundary circle is reversed and its potentials are adjusted, and its value is $w^{-1}$.
--
--   Inverting $\sigma$ preserves the cycle partition, so $c(\sigma^{-1})=c(\sigma)$. For an involution $\theta$, the pair $(\sigma^{-1},\theta)$ is planar when $(\sigma,\theta)$ is:
--   $$
--   c(\sigma^{-1})+c(\theta)+c(\sigma^{-1}\theta)=c(\sigma)+c(\theta)+c(\sigma\theta).
--   $$
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/Inversion.lean

-- Generated from openai/math@1581d4c lean/OAI/GroupTheory/Kervaire/Inversion.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the Kervaire mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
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
import Definitions.hex_1d.hex_9a.Def_OAI_GroupTheory_Kervaire_VertexJoin
import Definitions.hex_34.hex_76.Def_OAI_GroupTheory_Kervaire_Circles
import Definitions.hex_4f.hex_79.Def_OAI_GroupTheory_Kervaire_Splicing
import Definitions.hex_15.hex_ff.Def_OAI_GroupTheory_Kervaire_Capping
import Definitions.hex_00.hex_85.Def_OAI_GroupTheory_Kervaire_OuterRibbon
import Definitions.hex_1d.hex_06.Def_OAI_GroupTheory_Kervaire_RibbonProducts
import Definitions.hex_9c.hex_98.Def_OAI_GroupTheory_Kervaire_Conjugation

namespace OAI

section
noncomputable section

namespace KervaireRibbon
open Equiv Equiv.Perm Monoid Multiplicative
open scoped Classical
variable {V I D A : Type*} [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A]

omit [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A] in
lemma perm_apply_inverse (σ : Perm D) (d : D) : σ (σ⁻¹ d) = d := by
  rw [Equiv.Perm.inv_def]; exact σ.apply_symm_apply d
omit [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A] in
lemma perm_inverse_apply (σ : Perm D) (d : D) : σ⁻¹ (σ d) = d := by
  rw [Equiv.Perm.inv_def]; exact σ.symm_apply_apply d

omit [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A] in
lemma cycles_inv (σ : Perm D) : SameCycle.setoid σ⁻¹ = SameCycle.setoid σ := by
  ext x y; exact sameCycle_inv

omit [Fintype V] [Fintype I] [DecidableEq D] [Group A] in
lemma numCycles_inverse (σ : Perm D) : numCycles σ⁻¹ = numCycles σ := by
  exact Fintype.card_congr (Quotient.congrRight (fun _ _ ↦ sameCycle_inv))

omit [Fintype V] [Fintype I] [DecidableEq D] [Group A] in
lemma planar_inverse (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d) (hp : planar σ θ) :
    planar σ⁻¹ θ := by
  have heθ : θ⁻¹ = θ := by
    apply Equiv.ext; intro d
    apply θ.injective
    simp only [perm_apply_inverse,hθ]
  have hf : numCycles (σ⁻¹*θ) = numCycles (σ*θ) := by
    calc
      _ = numCycles (θ*σ)⁻¹ := by rw [mul_inv_rev,heθ]
      _ = numCycles (θ*σ) := numCycles_inverse _
      _ = _ := numCycles_mul_comm _ _
  unfold planar at hp ⊢
  simpa only [numCycles_inverse,hf,components,cycles_inv] using hp

omit [Fintype V] [Fintype I] [Fintype D] [DecidableEq D] [Group A] in
lemma circle_inverse (σ : Perm D) (o : D) (l : List D) (h : Circle σ o l) :
    Circle σ⁻¹ o l.reverse := by
  have hh : (o::(l++[o])).IsChain (fun a b ↦ σ⁻¹ b = a) := by
    apply h.imp
    intro x y he
    apply σ.injective
    simpa only [perm_apply_inverse] using he.symm
  have hr := List.isChain_reverse.mpr hh
  simpa only [Circle,List.reverse_cons,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.append_assoc,List.cons_append,List.nil_append,List.reverse_nil] using hr

/-- Reflection reverses every vertex, negates the traversal signs, and exchanges
both sides of each band potential. -/
def OuterRibbon.inv {ρ : Perm I} {a : I → A} {s : I → ℤ} {o : D} {l : List D}
    (r : OuterRibbon (V := V) ρ a s o l) : OuterRibbon (V := V) ρ a s o l.reverse := by
  let ε : V → ℤ := fun v ↦ -r.atlas.ε v
  have hn (v : V) (i : I) : r.σ⁻¹ (r.atlas.disk (v,i)) = r.atlas.disk (vertexNext ρ ε (v,i)) := by
    apply r.σ.injective
    rw [perm_apply_inverse]
    rcases r.atlas.polarity v with hv | hv
    · simp only [vertexNext,ε,hv,show -(1:ℤ) ≠ 1 by omega,ite_false]
      rw [r.atlas.next]
      simp only [vertexNext,hv,ite_true,ρ.apply_symm_apply]
    · simp only [vertexNext,ε,hv,neg_neg,ite_true]
      rw [r.atlas.next]
      simp only [vertexNext,hv,show (-1:ℤ) ≠ 1 by omega,ite_false,ρ.symm_apply_apply]
  let b : DiskAtlas (V := V) ρ a s r.σ⁻¹ (fun d ↦ -r.t d) := {
    disk := r.atlas.disk, ε := ε
    polarity := by intro v; rcases r.atlas.polarity v with hv|hv <;> simp [ε,hv]
    next := hn
    sign := by intro v i; rw [r.atlas.sign]; exact (neg_mul _ _).symm }
  refine {
    σ := r.σ⁻¹, θ := r.θ, t := fun d ↦ -r.t d, u := r.u ∘ r.θ, atlas := b
    involutive := r.involutive, planar' := planar_inverse _ _ r.involutive r.planar'
    opposite := by intro d; rw [r.opposite]
    marker := r.marker, marker_sign := by rw [r.marker_sign,neg_zero]
    circle := circle_inverse _ _ _ r.circle
    nodup := by simpa only [List.nodup_cons,List.mem_reverse,List.nodup_reverse] using r.nodup
    unit := by intro d hd; rcases r.unit d (List.mem_reverse.mp hd) with h|h <;> simp [h]
    disjoint := by intro vi; simpa only [List.mem_cons,List.mem_reverse] using r.disjoint vi
    cover := ?_, corners := ?_ }
  · intro d
    obtain hd | hd | ⟨hs,ht⟩ := r.cover d
    · exact Or.inl hd
    · exact Or.inr (Or.inl (by simpa only [List.mem_cons,List.mem_reverse] using hd))
    · exact Or.inr (Or.inr ⟨by rw [show r.σ⁻¹ d = r.σ⁻¹ (r.σ d) from congrArg (fun x ↦ r.σ⁻¹ x) hs.symm,perm_inverse_apply],ht⟩)
  · intro v i
    have hc : corner r.σ⁻¹ r.θ (r.u ∘ r.θ) (r.atlas.disk (v,i)) =
        (corner r.σ r.θ r.u (r.σ⁻¹ (r.atlas.disk (v,i))))⁻¹ := by
      simp only [corner,Function.comp_apply,r.involutive,perm_apply_inverse,mul_inv_rev,inv_inv]
    rw [hc,hn]
    rcases r.atlas.polarity v with hv|hv
    · change vertexCorner ρ a ε (v,i) = _
      simp only [vertexNext,ε,hv,show -(1:ℤ) ≠ 1 by omega,ite_false]
      rw [← r.corners]
      simp only [vertexCorner,hv,show -(1:ℤ) ≠ 1 by omega,ite_false,ite_true]
    · change vertexCorner ρ a ε (v,i) = _
      simp only [vertexNext,ε,hv,neg_neg,ite_true]
      rw [← r.corners]
      simp only [vertexCorner,hv,neg_neg,ite_true,show (-1:ℤ) ≠ 1 by omega,ite_false,ρ.symm_apply_apply,inv_inv]

omit [Fintype V] [Fintype I] [DecidableEq D] in
lemma OuterRibbon.value_inv {ρ : Perm I} {a : I → A} {s : I → ℤ} {o : D} {l : List D}
    (r : OuterRibbon (V := V) ρ a s o l) : r.inv.value = r.value⁻¹ := by
  have he (d) : transportLetter r.θ (fun d ↦ -r.t d) (r.u ∘ r.θ) d =
      (transportLetter r.θ r.t r.u d)⁻¹ := by
    simp only [transportLetter,Function.comp_apply,r.involutive,ofAdd_neg,map_inv,mul_inv_rev,inv_inv]
    group
  have hh : transportEval r.θ (fun d ↦ -r.t d) (r.u ∘ r.θ) l.reverse =
      (transportEval r.θ r.t r.u l)⁻¹ := by
    rw [transportEval,transportEval,List.prod_inv_reverse,List.map_map,List.map_reverse]
    congr 2
    exact List.map_congr_left (fun d _ ↦ he d)
  rw [OuterRibbon.value_formula,OuterRibbon.value_formula]
  change Coprod.inl (r.u (r.θ o)) * transportEval r.θ (fun d ↦ -r.t d) (r.u ∘ r.θ) l.reverse * (Coprod.inl (r.u (r.θ o)))⁻¹ = _
  rw [r.marker,hh]
  group
end KervaireRibbon

end
end

end OAI


