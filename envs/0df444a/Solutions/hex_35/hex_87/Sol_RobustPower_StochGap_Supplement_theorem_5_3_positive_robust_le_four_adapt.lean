-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_5_3_positive_robust_le_four_adapt
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:02.454954+00:00
-- url     : https://prove2.me/submissions/0cbb4ded-e1e8-4f01-b461-46ae64ef395c

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_fb.hex_ca.Def_RobustPower_AdaptGap_Problems

open Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 5.3 (p. 30): if the paired uncertainty set `I_{(b,d)}(Ω)`, viewed in `ℝ^{m+n₂}` by
concatenating `b(ω)` and `d(ω)`, is convex and positive (Definition 1.3), then
`z_Rob(b, d) ≤ 4 · z_Adapt(b, d)`, with integer coordinates `I₁`, `I₂` allowed in both
stages. -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Ω → Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Ω → Fin n₂ → ℝ)
    (I₁ : Set (Fin n₁)) (I₂ : Set (Fin n₂))
    (hc : 0 ≤ c) (hb : ∀ ω, 0 ≤ b ω) (hd : ∀ ω, 0 ≤ d ω)
    (hpos : RobustPower.StochGap.IsPositive (Set.range fun ω => Fin.append (b ω) (d ω))) :
    RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
      4 * RobustPower.AdaptGap.zAdapt A B b c d I₁ I₂ := by
        obtain ⟨_, _, S, _, hS0, hPS, u, ⟨_, hsym⟩, huP⟩ := hpos
        obtain ⟨ω₀, rfl⟩ := huP
        have hbound : ∀ ω, ∀ i, Fin.append (b ω) (d ω) i ≤ 2 * Fin.append (b ω₀) (d ω₀) i := by
          intro ω i
          have hs : Fin.append (b ω) (d ω) ∈ S := hPS ⟨ω, rfl⟩
          have h1 : Fin.append (b ω₀) (d ω₀) + (Fin.append (b ω) (d ω) - Fin.append (b ω₀) (d ω₀))
              ∈ S := by simpa using hs
          have h2 := (hsym _).mp h1
          have h0 := hS0 _ h2 i
          simp only [Pi.sub_apply, Pi.zero_apply] at h0
          linarith
        have hb2 : ∀ ω i, b ω i ≤ 2 * b ω₀ i := by
          intro ω i; have := hbound ω (Fin.castAdd n₂ i); simpa using this
        have hd2 : ∀ ω j, d ω j ≤ 2 * d ω₀ j := by
          intro ω j; have := hbound ω (Fin.natAdd m j); simpa using this
        have hmono : Monotone (fun s : EReal => 4 * s) := fun a a' h =>
          mul_le_mul_of_nonneg_left h (by norm_num)
        have htop : (fun s : EReal => 4 * s) ⊤ = ⊤ := EReal.mul_top_of_pos (by norm_num)
        have hcont : ∀ t : EReal, ContinuousAt (fun s : EReal => 4 * s) t := fun t =>
          (EReal.continuousAt_mul (p := ((4 : EReal), t)) (Or.inl (by norm_num)) (Or.inl (by norm_num))
            (Or.inl (EReal.coe_ne_bot 4)) (Or.inl (EReal.coe_ne_top 4))).comp
            (continuousAt_const.prodMk continuousAt_id)
        -- key bound for each adaptive feasible solution
        have key : ∀ (x : Fin n₁ → ℝ) (y : Ω → Fin n₂ → ℝ),
            RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y →
            RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
              4 * RobustPower.AdaptGap.adaptCost c d x y := by
          intro x y hxy
          obtain ⟨hx, hy⟩ := hxy
          obtain ⟨hy0, hcon⟩ := hy ω₀
          have hfeas : RobustPower.StochGap.RobFeasible A B b I₁ I₂ ((2:ℝ) • x) ((2:ℝ) • y ω₀) := by
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
            · intro i; have := hx.1 i; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
              linarith
            · intro i hi; obtain ⟨z, hz⟩ := hx.2 i hi
              exact ⟨2 * z, by simp [hz]⟩
            · intro i; have := hy0.1 i; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
              linarith
            · intro i hi; obtain ⟨z, hz⟩ := hy0.2 i hi
              exact ⟨2 * z, by simp [hz]⟩
            · intro ω i
              have h1 := hb2 ω i
              have h2 := hcon i
              rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
              linarith
          have hle : RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
              RobustPower.AdaptGap.robCost c d ((2:ℝ) • x) ((2:ℝ) • y ω₀) :=
            (iInf_le _ ((2:ℝ) • x)).trans ((iInf_le _ ((2:ℝ) • y ω₀)).trans (iInf_le _ hfeas))
          refine hle.trans ?_
          unfold RobustPower.AdaptGap.robCost RobustPower.AdaptGap.adaptCost
          have hcx : 0 ≤ c ⬝ᵥ x := by
            unfold dotProduct
            exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hx.1 i)
          have hsup : (⨆ ω, (((d ω ⬝ᵥ ((2:ℝ) • y ω₀)) : ℝ) : EReal)) ≤
              (((4 * (d ω₀ ⬝ᵥ y ω₀)) : ℝ) : EReal) := by
            refine iSup_le fun ω => ?_
            refine EReal.coe_le_coe_iff.mpr ?_
            rw [dotProduct_smul]
            simp only [dotProduct, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have := hd2 ω j
            have := hy0.1 j
            simp only [Pi.zero_apply] at this
            nlinarith
          have hle2 : (((d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) ≤ ⨆ ω, (((d ω ⬝ᵥ y ω) : ℝ) : EReal) :=
            le_iSup (fun ω => (((d ω ⬝ᵥ y ω) : ℝ) : EReal)) ω₀
          calc ((c ⬝ᵥ ((2:ℝ) • x) : ℝ) : EReal) + ⨆ ω, (((d ω ⬝ᵥ ((2:ℝ) • y ω₀)) : ℝ) : EReal)
              ≤ ((c ⬝ᵥ ((2:ℝ) • x) : ℝ) : EReal) + (((4 * (d ω₀ ⬝ᵥ y ω₀)) : ℝ) : EReal) :=
                add_le_add le_rfl hsup
            _ ≤ (4 : EReal) * ((((c ⬝ᵥ x) : ℝ) : EReal) + (((d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal)) := by
                rw [← EReal.coe_add, ← EReal.coe_add, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl,
                  ← EReal.coe_mul]
                refine EReal.coe_le_coe_iff.mpr ?_
                rw [dotProduct_smul, smul_eq_mul]
                linarith
            _ ≤ 4 * ((((c ⬝ᵥ x) : ℝ) : EReal) + ⨆ ω, (((d ω ⬝ᵥ y ω) : ℝ) : EReal)) :=
                hmono (add_le_add le_rfl hle2)
        unfold RobustPower.AdaptGap.zAdapt
        rw [show (4 : EReal) * (⨅ (x : Fin n₁ → ℝ) (y : Ω → Fin n₂ → ℝ)
            (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y),
              RobustPower.AdaptGap.adaptCost c d x y) = ⨅ (x : Fin n₁ → ℝ), (4 : EReal) *
            (⨅ (y : Ω → Fin n₂ → ℝ) (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y),
              RobustPower.AdaptGap.adaptCost c d x y) from
          hmono.map_iInf_of_continuousAt (hcont _) htop]
        refine le_iInf fun x => ?_
        rw [show (4 : EReal) * (⨅ (y : Ω → Fin n₂ → ℝ)
            (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y),
              RobustPower.AdaptGap.adaptCost c d x y) = ⨅ (y : Ω → Fin n₂ → ℝ), (4 : EReal) *
            (⨅ (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y),
              RobustPower.AdaptGap.adaptCost c d x y) from
          hmono.map_iInf_of_continuousAt (hcont _) htop]
        refine le_iInf fun y => ?_
        rw [show (4 : EReal) * (⨅ (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y),
              RobustPower.AdaptGap.adaptCost c d x y) = ⨅ (_ : RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y), (4 : EReal) *
              RobustPower.AdaptGap.adaptCost c d x y from
          hmono.map_iInf_of_continuousAt (hcont _) htop]
        exact le_iInf fun hxy => key x y hxy
