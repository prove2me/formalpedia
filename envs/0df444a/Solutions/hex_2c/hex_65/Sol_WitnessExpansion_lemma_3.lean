-- Prove2me | solution 1 for WitnessExpansion.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:21:58.047677+00:00
-- url     : https://prove2.me/submissions/80c97bb2-3f40-4b13-a816-2c11cd02247a

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

instance instSCmat (D : Type) [Fintype D] [DecidableEq D] :
    SecondCountableTopology (Matrix D D ℂ) :=
  inferInstanceAs (SecondCountableTopology (D → D → ℂ))


theorem swap_kron (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    swapOp d * (X ⊗ₖ Y) = (Y ⊗ₖ X) * swapOp d := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp [swapOp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ite_and]
  exact mul_comm _ _

theorem kron_unitary (d : ℕ) (A B : unitaryGroup (Fin d) ℂ) :
    ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ)) ∈ unitaryGroup (Bip d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hA := Matrix.mem_unitaryGroup_iff.mp A.2
  have hB := Matrix.mem_unitaryGroup_iff.mp B.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Matrix.star_eq_conjTranspose] at hA hB
  rw [hA, hB, Matrix.one_kronecker_one]

def kronU (d : ℕ) (A B : unitaryGroup (Fin d) ℂ) : unitaryGroup (Bip d) ℂ :=
  ⟨_, kron_unitary d A B⟩

def phi (d : ℕ) : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ →* unitaryGroup (Bip d) ℂ where
  toFun p := kronU d p.1 p.2
  map_one' := by
    apply Subtype.ext
    simp [kronU]
  map_mul' p q := by
    apply Subtype.ext
    simp [kronU, Matrix.mul_kronecker_mul]

theorem phi_cont (d : ℕ) : Continuous (phi d) := by
  apply Continuous.subtype_mk
  show Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
    (p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.kroneckerMap_apply]
  have hv1 : Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val.comp continuous_fst
  have hv2 : Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) a.1 b.1 :=
    ((continuous_apply b.1).comp ((continuous_apply a.1).comp hv1))
  have h2 : Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ) a.2 b.2 :=
    ((continuous_apply b.2).comp ((continuous_apply a.2).comp hv2))
  exact h1.mul h2

theorem local_eq_range (d : ℕ) : localUnitaries d = (phi d).range := by
  apply le_antisymm
  · unfold localUnitaries
    rw [Subgroup.closure_le]
    rintro U ⟨A, B, h⟩
    exact ⟨(A, B), Subtype.ext h.symm⟩
  · rintro _ ⟨p, rfl⟩
    exact Subgroup.subset_closure ⟨p.1, p.2, rfl⟩


theorem haarProb_prob {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

theorem haarProb_top_inv (d : ℕ) (g : unitaryGroup (Fin d) ℂ) :
    Measure.map (fun x => g * x) (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) =
      haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)) := by
  have hg : g ∈ (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_top g)
  unfold haarProb
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe]
  have : ((fun x => g * x) ∘ (Subtype.val : (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure → _)) =
      (Subtype.val ∘ fun x => (⟨g, hg⟩ : (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure) * x) := by
    funext x; rfl
  rw [this, ← Measure.map_map measurable_subtype_coe (by fun_prop)]
  rw [map_mul_left_eq_self]


instance instSCu (D : Type) [Fintype D] [DecidableEq D] :
    SecondCountableTopology (unitaryGroup D ℂ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instSCc (D : Type) [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    SecondCountableTopology G.topologicalClosure :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance (d : ℕ) : IsProbabilityMeasure (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) :=
  haarProb_prob _

theorem closure_eq (d : ℕ) (x : unitaryGroup (Bip d) ℂ)
    (hx : x ∈ (localUnitaries d).topologicalClosure) : ∃ p, phi d p = x := by
  have hc : IsClosed (Set.range (phi d)) :=
    (isCompact_range (phi_cont d)).isClosed
  have : x ∈ closure (Set.range (phi d)) := by
    have h2 : ((localUnitaries d : Subgroup _) : Set _) = Set.range (phi d) := by
      rw [local_eq_range]; rfl
    have h3 : x ∈ closure ((localUnitaries d : Subgroup _) : Set _) := hx
    rwa [h2] at h3
  rw [hc.closure_eq] at this
  exact this

def psi (d : ℕ) : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ →*
    (localUnitaries d).topologicalClosure where
  toFun p := ⟨phi d p, by
    apply Subgroup.le_topologicalClosure
    rw [local_eq_range]; exact ⟨p, rfl⟩⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' p q := by apply Subtype.ext; simp

theorem psi_cont (d : ℕ) : Continuous (psi d) :=
  Continuous.subtype_mk (phi_cont d) _

theorem haarProb_local (d : ℕ) :
    haarProb (localUnitaries d) =
      Measure.map (phi d) ((haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))).prod
        (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))) := by
  set P := haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)) with hP
  have hphi : (phi d : _ → _) = Subtype.val ∘ (psi d) := rfl
  have key : Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (localUnitaries d).topologicalClosure) =
      Measure.map (psi d) (P.prod P) := by
    haveI : IsProbabilityMeasure (Measure.map (psi d) (P.prod P)) :=
      Measure.isProbabilityMeasure_map (psi_cont d).aemeasurable
    haveI : (Measure.map (psi d) (P.prod P)).IsMulLeftInvariant := by
      constructor
      intro g
      obtain ⟨q, hq⟩ := closure_eq d g.1 g.2
      have hg : g = psi d q := Subtype.ext hq.symm
      subst hg
      rw [Measure.map_map (by fun_prop) (psi_cont d).measurable]
      have : ((fun x => psi d q * x) ∘ psi d) = psi d ∘ (fun x => q * x) := by
        funext x; simp
      rw [this, ← Measure.map_map (psi_cont d).measurable (by fun_prop)]
      congr 1
      have e : (fun x : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ => q * x) =
          Prod.map (fun x => q.1 * x) (fun x => q.2 * x) := rfl
      rw [e, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
      rw [hP, haarProb_top_inv, haarProb_top_inv]
    rw [Measure.haarMeasure_eq_iff]
    simp
  unfold haarProb
  rw [key, Measure.map_map measurable_subtype_coe (psi_cont d).measurable]
  rfl


def hh (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) (U : unitaryGroup (Fin d) ℂ) : ℝ :=
  (((1 - swapOp d) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) *
          ρ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (U : Matrix (Fin d) (Fin d) ℂ))).trace.re)

theorem M2lem (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (hU : star U * U = 1) :
    star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) * swapStd d * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) =
      1 - (U ⊗ₖ star U) * swapOp d := by
  unfold swapStd
  have hs : star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.star_eq_conjTranspose]
  have e1 : star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) = 1 := by
    rw [hs, ← Matrix.mul_kronecker_mul, hU, one_mul, Matrix.one_kronecker_one]
  rw [mul_sub, sub_mul, mul_one, e1, mul_assoc, swap_kron, ← mul_assoc, hs,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem M1lem (d : ℕ) (a b : Matrix (Fin d) (Fin d) ℂ) (hsa : star a * a = 1) (hsb : star b * b = 1) :
    star (a ⊗ₖ b) * swapStd d * (a ⊗ₖ b) =
      1 - ((star a * b) ⊗ₖ (star b * a)) * swapOp d := by
  unfold swapStd
  have hs : star (a ⊗ₖ b) = star a ⊗ₖ star b := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  have e1 : star (a ⊗ₖ b) * (a ⊗ₖ b) = 1 := by
    rw [hs, ← Matrix.mul_kronecker_mul, hsa, hsb, Matrix.one_kronecker_one]
  rw [mul_sub, sub_mul, mul_one, e1, mul_assoc, swap_kron, ← mul_assoc, hs,
    ← Matrix.mul_kronecker_mul]

theorem wexp_phi (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) (A B : unitaryGroup (Fin d) ℂ) :
    wexp (swapStd d) (phi d (A, B)) ρ = hh d ρ (star A * B) := by
  have hA' := Matrix.mem_unitaryGroup_iff'.mp A.2
  have hB := Matrix.mem_unitaryGroup_iff'.mp B.2
  have hUU := Matrix.mem_unitaryGroup_iff'.mp (star A * B).2
  have hU : (((star A * B : unitaryGroup (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
      star (A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ) := rfl
  have hsU : star (((star A * B : unitaryGroup (Fin d) ℂ)) : Matrix (Fin d) (Fin d) ℂ) =
      star (B : Matrix (Fin d) (Fin d) ℂ) * (A : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hU, star_mul, star_star]
  have M1 := M1lem d _ _ hA' hB
  have M2 := M2lem d _ hUU
  rw [hsU] at M2
  rw [hU] at M2
  unfold wexp hh
  have e : (star ((phi d (A, B) : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ)) = star ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ)) := rfl
  have e' : ((phi d (A, B) : unitaryGroup (Bip d) ℂ) : Matrix (Bip d) (Bip d) ℂ) = ((A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (B : Matrix (Fin d) (Fin d) ℂ)) := rfl
  have hs : ∀ U : Matrix (Fin d) (Fin d) ℂ, star ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U) =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star U := by
    intro U
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.star_eq_conjTranspose]
  rw [hU, hsU] at *
  rw [e, e', M1, ← M2, hs]
  have : swapStd d = 1 - swapOp d := rfl
  rw [this, star_mul, star_star]
  conv_rhs => rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]


theorem hh_cont (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) : Continuous (hh d ρ) := by
  unfold hh
  have hv : Continuous fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ) :=
    continuous_subtype_val
  have hk : ∀ f : unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ, Continuous f →
      Continuous fun U => (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ f U := by
    intro f hf
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Matrix.kroneckerMap_apply]
    exact continuous_const.mul ((continuous_apply b.2).comp ((continuous_apply a.2).comp hf))
  have h1 := hk _ hv
  have h2 := hk _ (continuous_star.comp hv)
  exact Complex.continuous_re.comp
    (Continuous.matrix_trace (((continuous_const.mul h1).mul continuous_const).mul h2))

theorem main (d : ℕ) (α : ℝ) (hα : 0 < α) (ρ : Matrix (Bip d) (Bip d) ℂ) :
    weMomentR (swapStd d) (localUnitaries d) α ρ =
      ∫ U, (hh d ρ U) ^ α ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) := by
  set P := haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)) with hP
  have hg : Continuous fun U => (hh d ρ U) ^ α :=
    (hh_cont d ρ).rpow_const (fun _ => Or.inr hα.le)
  have hw : Continuous fun U : unitaryGroup (Bip d) ℂ => (wexp (swapStd d) U ρ) ^ α := by
    unfold wexp
    have hv : Continuous fun U : unitaryGroup (Bip d) ℂ => (U : Matrix (Bip d) (Bip d) ℂ) :=
      continuous_subtype_val
    have h0 : Continuous fun U : unitaryGroup (Bip d) ℂ =>
        (star (U : Matrix (Bip d) (Bip d) ℂ) * swapStd d * (U : Matrix (Bip d) (Bip d) ℂ) * ρ).trace.re :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        ((((continuous_star.comp hv).mul continuous_const).mul hv).mul continuous_const))
    exact h0.rpow_const (fun _ => Or.inr hα.le)
  unfold weMomentR
  rw [haarProb_local, integral_map (phi_cont d).aemeasurable hw.aestronglyMeasurable]
  have : ∀ p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ,
      (wexp (swapStd d) (phi d p) ρ) ^ α = (hh d ρ (star p.1 * p.2)) ^ α := by
    intro p; rw [← wexp_phi]
  simp only [this]
  rw [integral_prod]
  · have : ∀ A : unitaryGroup (Fin d) ℂ, ∫ B, (hh d ρ (star A * B)) ^ α ∂P =
        ∫ U, (hh d ρ U) ^ α ∂P := by
      intro A
      have h1 := integral_map (μ := P) (φ := fun x => star A * x) (f := fun U => (hh d ρ U) ^ α)
        (by fun_prop) hg.aestronglyMeasurable
      have h2 := haarProb_top_inv d (star A)
      rw [← hP] at h2
      rw [h2] at h1
      exact h1.symm
    refine (integral_congr_ae (Filter.Eventually.of_forall fun A => this A)).trans ?_
    simp
  · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hc : Continuous fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
        (hh d ρ (star p.1 * p.2)) ^ α :=
      hg.comp ((continuous_star.comp continuous_fst).mul continuous_snd)
    exact hc

end WitnessExpansion

theorem solution (d : ℕ) (α : ℝ) (hα : 0 < α) (ρ : Matrix (WitnessExpansion.Bip d) (WitnessExpansion.Bip d) ℂ) (hρ : WitnessExpansion.IsState ρ) :
    WitnessExpansion.weMomentR (WitnessExpansion.swapStd d) (WitnessExpansion.localUnitaries d) α ρ =
      ∫ U, (((1 - WitnessExpansion.swapOp d) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) *
          ρ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (U : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ α
        ∂(WitnessExpansion.haarProb (⊤ : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))) :=
  WitnessExpansion.main d α hα ρ
