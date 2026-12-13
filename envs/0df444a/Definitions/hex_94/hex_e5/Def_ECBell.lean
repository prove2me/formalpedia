-- Prove2me | Definitions.hex_94.hex_e5.Def_ECBell
-- name    : ECBell
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:36:35.435171+00:00
-- url     : https://prove2.me/theorems/94e5d100-b4af-5080-b96c-0e69b754800e
-- title:
--   Adding an integer number of Bell pairs to a flagged preparation
-- statement:
--   For an integer offset, the two alternatives can be placed on common registers by adding a maximally entangled state of the prescribed rank on one branch and pure local ancillas on the other. The dimension and both gains follow from two bounds on the individual costs and joint formation.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include EntanglementCost.BellPadding, EntanglementCost.Measurement, EntanglementCost.BellAncilla.

import Definitions.hex_5f.hex_97.Def_ECProfiles

/- EntanglementCost.BellPadding -/
section
/-! The construction required by the integer alternative of Theorem 3. -/
noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy

def LocalBlank {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : DensityMatrix (A × B)) : Prop := IsPure ρ ∧ (alice ρ).vonNeumann = 0

abbrev Pad (k : ℕ) := DensityMatrix (Fin (2^k) × Fin (2^k))

/-- A maximally entangled state of Schmidt rank 2^k. -/
def IsBell {k : ℕ} (ψ : Pad k) : Prop := IsPure ψ ∧ alice ψ = maximallyMixed _

/-- One branch receives a maximally entangled state.
The other registers are filled with local pure states. The sign of z
specifies which branch receives the entanglement. -/
def BellPadding (ρ σ : PairState) (z : ℤ) (ω : BitState) : Prop :=
  ∃ (r : DensityMatrix (ρ.A × ρ.B)) (s : DensityMatrix (σ.A × σ.B))
    (ψ χ : Pad z.natAbs), LocalBlank r ∧ LocalBlank s ∧
    ((z ≤ 0 ∧ IsBell ψ ∧ LocalBlank χ) ∨ (0 ≤ z ∧ LocalBlank ψ ∧ IsBell χ)) ∧
    ω = ⟨_,_,joint (joint ρ.state s) ψ, joint (joint r σ.state) χ⟩

end EntanglementCost
end
end

/- EntanglementCost.Measurement -/
section
/-!
# Theorem 3, equal conditional costs

The independent-mask construction suffices. To make the costs exactly
equal, append an auxiliary pure state to the less costly branch. All
basis permutations and empty local registers are accounted for.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Filter

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem cost_eq_of_pack {ρ : DensityMatrix (A × B)} {σ : DensityMatrix (C × D)}
    (h : pack ρ = pack σ) : cost ρ = cost σ := by
  have ht := rate ρ
  rw [h] at ht
  exact tendsto_nhds_unique ht (rate σ)

theorem common_space (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    ∃ α β : DensityMatrix ((A × C) × (B × D)),
      cost α = cost ρ ∧ cost β = cost σ ∧ formation (joint α β) = formation (joint ρ σ) := by
  obtain ⟨r,hr,he⟩ := blank ρ
  obtain ⟨s,hs,hf⟩ := blank σ
  refine ⟨joint ρ s, joint r σ, ?_, ?_, ?_⟩
  · rw [padded_cost _ hs, hf, zero_div, add_zero]
  · rw [cost_eq_of_pack (ρ := joint r σ) (σ := joint σ r) (by
      rw [pack_joint, pack_joint, add_comm]), padded_cost _ hr, he, zero_div, add_zero]
  · have hp : pack (joint (joint ρ s) (joint r σ)) =
        pack (joint (joint (joint ρ σ) r) s) := by
      simp only [pack_joint]
      ac_rfl
    rw [← entropy_pack, hp, entropy_pack, formation_padded _ hs, formation_padded _ hr, he, hf]
    simp

theorem append_common (ρ σ : DensityMatrix (A × B))
    (ψ χ : DensityMatrix (C × D)) (hp : IsPure ψ) (hq : IsPure χ) :
    formation (joint (joint ρ ψ) (joint σ χ)) =
      formation (joint ρ σ) + (alice ψ).vonNeumann / Real.log 2 +
      (alice χ).vonNeumann / Real.log 2 := by
  have he : pack (joint (joint ρ ψ) (joint σ χ)) =
      pack (joint (joint (joint ρ σ) ψ) χ) := by simp only [pack_joint]; ac_rfl
  rw [← entropy_pack, he, entropy_pack, formation_padded _ hq, formation_padded _ hp]


end EntanglementCost
end
end

/- EntanglementCost.BellAncilla -/
section
/-! Add a prescribed integral amount of entanglement to one alternative. -/
noncomputable section
namespace EntanglementCost
open Nonadditivity Channels Entropy ProductState StateEnsembles

theorem bell_exists (k : ℕ) : ∃ ψ : Pad k, IsBell ψ := by
  let I := Fin (2^k)
  let p := 1 / (Fintype.card I:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  let v (i : I × I) : ℂ := if i.1 = i.2 then Real.sqrt p else 0
  have hv : ∑ i, Complex.normSq (v i) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [v,apply_ite Complex.normSq,Complex.normSq_zero,Complex.normSq_ofReal,
      Real.mul_self_sqrt hp,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [p,Fintype.card_ne_zero]
  refine ⟨pureState v hv,⟨_,rfl⟩,?_⟩
  apply DensityMatrix.ext
  ext i j
  change (alice (pureState v hv)).matrix i j = ((p : ℂ) • (1 : Matrix I I ℂ)) i j
  simp only [alice,pureState,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,v,apply_ite star,star_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.one_apply,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [if_true,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt hp,mul_one]
  · simp [h,Ne.symm h]

theorem IsBell.ebits {k : ℕ} {ψ : Pad k} (h : IsBell ψ) :
    (alice ψ).vonNeumann / Real.log 2 = k := by
  rw [h.2,maximallyMixed_entropy,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']

theorem choose_pads (z : ℤ) :
    ∃ ψ χ : Pad z.natAbs,
      ((z ≤ 0 ∧ IsBell ψ ∧ LocalBlank χ) ∨ (0 ≤ z ∧ LocalBlank ψ ∧ IsBell χ)) ∧
      IsPure ψ ∧ IsPure χ ∧
      (alice ψ).vonNeumann / Real.log 2 = (-z).toNat ∧
      (alice χ).vonNeumann / Real.log 2 = z.toNat := by
  obtain ⟨ψ,hψ⟩ := bell_exists z.natAbs
  obtain ⟨χ,hχ,hx⟩ := blank ψ
  rcases le_total z 0 with hz | hz
  · exact ⟨ψ,χ,Or.inl ⟨hz,hψ,hχ,hx⟩, hψ.1,hχ, hψ.ebits.trans (by congr 1; omega),
      by rw [hx,zero_div,show z.toNat = 0 by omega,Nat.cast_zero]⟩
  · exact ⟨χ,ψ,Or.inr ⟨hz,⟨hχ,hx⟩,hψ⟩,hχ,hψ.1,
      by rw [hx,zero_div,show (-z).toNat = 0 by omega,Nat.cast_zero],
      hψ.ebits.trans (by congr 1; omega)⟩


theorem bell_branches (ρ σ : PairState) (z : ℤ) (k : ℕ)
    (size : ρ.dim * σ.dim ≤ 2^k)
    (g : ℝ) (hg : 0 ≤ g)
    (ha : 2*g ≤ 2*cost ρ.state - formation (joint ρ.state σ.state) - (z:ℝ))
    (hb : 2*g ≤ 2*cost σ.state - formation (joint ρ.state σ.state) + (z:ℝ)) :
    ∃ ω : BitState, BellPadding ρ σ z ω ∧ ω.dim ≤ 2^(5*k+1) ∧
      g ≤ min (cost ω.left) (cost ω.right) - cost ω.input := by
  obtain ⟨r,hr,he⟩ := blank ρ.state
  obtain ⟨s,hs,hf⟩ := blank σ.state
  obtain ⟨ψ,χ,hpads,hψ,hχ,hx,hy⟩ := choose_pads z
  let α := joint ρ.state s
  let β := joint r σ.state
  let ω : BitState := ⟨_,_,joint α ψ,joint β χ⟩
  have hα : cost α = cost ρ.state := by
    unfold α
    rw [padded_cost _ hs,hf,zero_div,add_zero]
  have hβ : cost β = cost σ.state := by
    rw [cost_eq_of_pack (ρ:=β) (σ:=joint σ.state r) (by
      unfold β; rw [pack_joint,pack_joint,add_comm]),padded_cost _ hr,he,zero_div,add_zero]
  have hj : formation (joint α β) = formation (joint ρ.state σ.state) := by
    have heq : pack (joint α β) = pack (joint (joint (joint ρ.state σ.state) r) s) := by
      simp only [α,β,pack_joint]
      ac_rfl
    rw [← entropy_pack,heq,entropy_pack,formation_padded _ hs,formation_padded _ hr,he,hf]
    simp
  refine ⟨ω,⟨r,s,ψ,χ,⟨hr,he⟩,⟨hs,hf⟩,hpads,rfl⟩,?_,?_⟩
  · have base : Fintype.card ((ρ.A × σ.A) × (ρ.B × σ.B)) ≤ 2^k := by
      rw [Fintype.card_congr (Equiv.prodProdProdComm ρ.A σ.A ρ.B σ.B),Fintype.card_prod]
      exact size
    have bound : Fintype.card (ρ.A × σ.A) ≤ 2^k := by
      have hp := (rank_pos α).trans_le (Matrix.rank_le_card_width _)
      rw [Fintype.card_prod] at hp base
      exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun hz => by
        rw [hz,mul_zero] at hp; omega))).trans base
    have a : cost ρ.state ≤ k := hα.symm.le.trans (cost_le_qubits (bundle α) k bound)
    have b : cost σ.state ≤ k := hβ.symm.le.trans (cost_le_qubits (bundle β) k bound)
    have hc := (cost_nonneg (joint ρ.state σ.state)).trans (cost_le_formation _)
    have limit : z.natAbs ≤ 2*k := by
      have hm : |(z:ℝ)| ≤ 2*k := by
        rw [abs_le]
        constructor <;> linarith only [a,b,ha,hb,hc,hg]
      rw [← Int.cast_abs] at hm
      have hmi : |z| ≤ 2*(k:ℤ) := by exact_mod_cast hm
      rw [← Int.natCast_natAbs] at hmi
      exact_mod_cast hmi
    change 2 * Fintype.card (((ρ.A × σ.A) × Fin (2^z.natAbs)) ×
      ((ρ.B × σ.B) × Fin (2^z.natAbs))) ≤ _
    rw [Fintype.card_congr (Equiv.prodProdProdComm (ρ.A × σ.A) (Fin (2^z.natAbs))
      (ρ.B × σ.B) (Fin (2^z.natAbs))), Fintype.card_prod,
      Fintype.card_prod (α:=Fin (2^z.natAbs)),Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ base)).trans ?_
    rw [← pow_add,← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hu := flagged_upper (joint α ψ) (joint β χ)
    rw [append_common _ _ _ _ hψ hχ,hj,hx,hy] at hu
    change g ≤ min (cost (joint α ψ)) (cost (joint β χ)) - cost (flagged _ _)
    rw [padded_cost _ hψ,padded_cost _ hχ,hx,hy,hα,hβ,le_sub_iff_add_le,le_min_iff]
    have hz : (z.toNat:ℝ)-((-z).toNat:ℝ) = (z:ℝ) := by
      exact_mod_cast (show (z.toNat:ℤ)-((-z).toNat:ℤ) = z by omega)
    constructor <;> linarith only [hz,hu,ha,hb]

end EntanglementCost
end
end


