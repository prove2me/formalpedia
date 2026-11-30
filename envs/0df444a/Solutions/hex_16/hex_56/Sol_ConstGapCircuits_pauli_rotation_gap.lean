-- Prove2me | solution 1 for ConstGapCircuits.pauli_rotation_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:35:21.134237+00:00
-- url     : https://prove2.me/submissions/0f8ad0b5-7f58-42ac-a0b8-f71971458032

import Theorems.hex_1c.hex_1b.Thm_ConstGapCircuits_CG_circle_triangle_gap
import Theorems.hex_f8.hex_45.Thm_ConstGapCircuits_CG_triangle_hamiltonian
import Theorems.hex_ea.hex_21.Thm_ConstGapCircuits_CG_avg_projector_norm
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
import Theorems.hex_8e.hex_b9.Thm_ConstGapCircuits_CG_closedGenerated_fixed
import Theorems.hex_fe.hex_49.Thm_ConstGapCircuits_CG_subgroupProjector_commute
import Theorems.hex_55.hex_cd.Thm_ConstGapCircuits_CG_moment_average
import Theorems.hex_96.hex_78.Thm_ConstGapCircuits_CG_circleTheta_fixed
import Theorems.hex_e4.hex_18.Thm_ConstGapCircuits_CG_su_closure_rotations
import Theorems.hex_a2.hex_3d.Thm_ConstGapCircuits_CG_pauli_anticomm

open scoped ComplexOrder
open ConstGapCircuits

namespace RPRAux

theorem closedGenerated_commute {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (S T : Set G) (hST : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) :
    ∀ a ∈ closedGenerated S, ∀ b ∈ closedGenerated T, a * b = b * a := by
  have hcl : ∀ (X : Set G), IsClosed (Set.centralizer X) := by
    intro X
    have : Set.centralizer X = ⋂ x ∈ X, {a : G | x * a = a * x} := by
      ext a; simp [Set.mem_centralizer_iff]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_eq (by fun_prop) (by fun_prop)
  -- closure S ⊆ centralizer T
  have h1 : ∀ a ∈ closedGenerated S, ∀ t ∈ T, t * a = a * t := by
    have hle : Subgroup.closure S ≤ Subgroup.centralizer T := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro t ht; exact (hST s hs t ht).symm
    have hle2 : (Subgroup.closure S).topologicalClosure ≤ Subgroup.centralizer T :=
      Subgroup.topologicalClosure_minimal _ hle (by
        exact hcl T)
    intro a ha t ht
    have := hle2 ha
    rw [Subgroup.mem_centralizer_iff] at this
    exact this t ht
  have h2 : ∀ b ∈ closedGenerated T, ∀ a ∈ closedGenerated S, a * b = b * a := by
    have hle : Subgroup.closure T ≤ Subgroup.centralizer (closedGenerated S : Set G) := by
      rw [Subgroup.closure_le]
      intro t ht
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro a ha; exact (h1 a ha t ht).symm
    have hle2 : (Subgroup.closure T).topologicalClosure ≤ Subgroup.centralizer (closedGenerated S : Set G) :=
      Subgroup.topologicalClosure_minimal _ hle (by
        exact hcl (closedGenerated S : Set G))
    intro b hb a ha
    have := hle2 hb
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this a ha)
  intro a ha b hb
  exact h2 b hb a ha

instance repNonempty {G : Type} [Group G] [TopologicalSpace G] : Nonempty (UnitaryRep G) :=
  ⟨⟨0, 1, continuous_const⟩⟩

theorem rotation_commute {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ CG.anti p q) (θ φ : ℝ) :
    ConstGapCircuits.rotation p θ * ConstGapCircuits.rotation q φ = ConstGapCircuits.rotation q φ * ConstGapCircuits.rotation p θ := by
  obtain ⟨-, hc, -⟩ := CG.pauli_anticomm p q
  have hpq := hc h
  unfold ConstGapCircuits.rotation
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hpq]
  module

theorem card_pauliIndex (n : ℕ) : (Fintype.card (PauliIndex n) : ℝ) = (4 : ℝ) ^ n - 1 := by
  have h1 : Fintype.card (PauliIndex n) = Fintype.card (Fin n → Fin 4) - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  rw [h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  push_cast [this]
  ring

end RPRAux

open RPRAux in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ((4 : ℝ)^n + 16) / (16 * ((4 : ℝ)^n - 1)) ≤ spectralGap (rpr n) ∧
    (1 / 16 : ℝ) < ((4 : ℝ)^n + 16) / (16 * ((4 : ℝ)^n - 1)) := by
  have h4 : (4 : ℝ) ≤ 4 ^ n := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨?_, ?_⟩
  swap
  · rw [lt_div_iff₀ (by nlinarith)]; nlinarith
  apply le_ciInf
  intro ρ
  unfold repGap essentialNorm
  -- the family of circle projectors
  set K : (Fin n → Fin 4) → ClosedSubgroup (SU n) := fun x => thetaSubgroup (MonoidHom.id (SU n)) circleAngles x
  have hmom : moment (rpr n) ρ = (Fintype.card (PauliIndex n) : ℂ)⁻¹ • ∑ p : PauliIndex n, subgroupProjector (K p.val) ρ := by
    unfold rpr
    rw [CG.moment_average (fun p : PauliIndex n => haarOn (K p.val)) (fun _ => inferInstance) ρ]
    rfl
  rw [hmom]
  set μ : ℝ := 1 + (4 : ℝ) ^ (n - 1) * (5 / 4 - 1) with hμdef
  have hpow : (4 : ℝ) ^ (n - 1) = 4 ^ n / 4 := by
    rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel hn]
  have hcard := card_pauliIndex n
  have hμ0 : 0 ≤ μ := by rw [hμdef, hpow]; positivity
  have hμL : μ ≤ Fintype.card (PauliIndex n) := by rw [hcard, hμdef, hpow]; nlinarith
  have hbound := CG.avg_projector_norm (fun p : PauliIndex n => subgroupProjector (K p.val) ρ) (invariantProjector ρ)
    (fun p => ⟨(CG.subgroupProjector_spec (K p.val) ρ).1, (CG.subgroupProjector_spec (K p.val) ρ).2.1⟩)
    ⟨(CG.invariantProjector_spec ρ).1, (CG.invariantProjector_spec ρ).2.1⟩
    (by
      intro v
      rw [(CG.invariantProjector_spec ρ).2.2.2 v]
      constructor
      · intro h p
        rw [(CG.subgroupProjector_spec (K p.val) ρ).2.2.2 v]
        intro k _; exact h k
      · intro h
        have hrot : ∀ s ∈ {U : SU n | ∃ p : PauliIndex n, ∃ θ : ℝ, (U : Mat n) = rotation p.val θ},
            Matrix.mulVec (ρ.hom s : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
          rintro s ⟨p, θ, hs⟩
          have hp := h p
          rw [(CG.subgroupProjector_spec (K p.val) ρ).2.2.2 v] at hp
          exact (CG.circleTheta_fixed n hn p ρ v).1 hp s ⟨θ, hs⟩
        have hall := (CG.closedGenerated_fixed _ ρ v).2 hrot
        intro g
        apply hall g
        show g ∈ (Subgroup.closure _).topologicalClosure
        rw [CG.su_closure_rotations n hn]; trivial)
    μ hμ0 hμL
    (by
      have htri := CG.triangle_hamiltonian n hn (fun x => 1 - subgroupProjector (K x) ρ)
        (by
          intro p
          obtain ⟨h1, h2, -, -⟩ := CG.subgroupProjector_spec (K p) ρ
          refine ⟨?_, ?_⟩
          · rw [sub_mul, mul_sub, mul_sub, h1]; simp
          · exact (Matrix.isHermitian_one).sub h2)
        (by
          intro p q hpq
          have hc := CG.subgroupProjector_commute (K p) (K q) (by
            apply closedGenerated_commute
            intro s hs t ht
            rcases hs with ⟨θ, -, hθ⟩ | ⟨-, hd⟩
            · rcases ht with ⟨φ, -, hφ⟩ | ⟨-, hd'⟩
              · apply Subtype.ext
                show (s : Mat n) * t = t * s
                simp only [MonoidHom.id_apply] at hθ hφ
                rw [hθ, hφ]; exact rotation_commute p q hpq θ φ
              · apply Subtype.ext
                show (s : Mat n) * t = t * s
                have := Subgroup.mem_center_iff.mp hd' s
                simp only [MonoidHom.id_apply] at this
                exact congrArg Subtype.val this
            · have := Subgroup.mem_center_iff.mp hd t
              simp only [MonoidHom.id_apply] at this
              exact this.symm) ρ
          rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hc]
          simp only [one_mul, mul_one]; abel)
        (5 / 4)
        (fun p q hpq => by
          have := CG.circle_triangle_gap n hn ρ p q hpq
          simpa [K] using this)
      simpa [μ] using htri)
  have hfinal : μ / (Fintype.card (PauliIndex n) : ℝ) = ((4 : ℝ)^n + 16) / (16 * ((4 : ℝ)^n - 1)) := by
    rw [hcard, hμdef, hpow]; field_simp; ring
  rw [hfinal] at hbound
  linarith
