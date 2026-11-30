-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:32.474991+00:00
-- url     : https://prove2.me/submissions/1f3d81d2-e2ac-40ff-8dc3-654f08ae2f6a

import Mathlib
import Definitions.hex_90.hex_14.Def_ArapostathisAC_CanonicalTriplet_CMP
import Definitions.hex_b6.hex_06.Def_ArapostathisAC_VanishingDiscount_Supplement_BorelCriteria

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.CanonicalTriplet

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 4.4 (p. 298). Finite state space `S` (discrete topology), compact metric action space
`A` with nonempty compact admissible sets `U(i)`. Under Assumptions 2.1–2.3, for every `ε > 0`
there is an `ε`-optimal `f ∈ Π_SD`: `J(μ, f) ≤ J*(μ) + ε` for every initial distribution `μ`,
where `J*(μ)` is the infimum over all admissible policies. -/
theorem solution {S A : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (M : BorelCMP S A) (h22 : Assumption22 M) (h23 : Assumption23 M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : StationaryPolicy M, IsAvgEpsOptimal M ε f.toPolicy := by
      classical
      have L3 : ∀ (β δ : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (u : S → ℝ) (hu : ∀ x, u x ≤ δ ∨ ∃ q : S → ℝ, (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1 ∧ u x ≤ β * ∑ y, q y * u y),
          ∀ x, u x ≤ δ := by
        intro β δ hβ0 hβ1 hδ u hu
        intro x
        obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ u ⟨x, Finset.mem_univ x⟩
        have hzx := hz x (Finset.mem_univ x)
        rcases hu z with h | ⟨q, hq0, hq1, h⟩
        · linarith
        · have h1 : ∑ y, q y * u y ≤ u z := by
            calc ∑ y, q y * u y ≤ ∑ y, q y * u z :=
                  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hz y (Finset.mem_univ y)) (hq0 y))
              _ = u z := by rw [← Finset.sum_mul, hq1, one_mul]
          have h2 : β * ∑ y, q y * u y ≤ β * u z := mul_le_mul_of_nonneg_left h1 hβ0
          have h3 : u z ≤ 0 := by nlinarith
          linarith
      have L1 : ∀ (U : S → Set A) (hU : ∀ x, IsCompact (U x)) (hUn : ∀ x, (U x).Nonempty) (c : S → A → ℝ) (p : S → A → S → ℝ) (hp0 : ∀ x a y, 0 ≤ p x a y) (hp1 : ∀ x a, ∑ y, p x a y = 1) (hpc : ∀ x y, ContinuousOn (fun a => p x a y) (U x)) (hcl : ∀ x, LowerSemicontinuousOn (c x) (U x)) (B : Finset S) (r : S → ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1),
          ∃ (v : S → ℝ) (f : S → A), (∀ x, f x ∈ U x) ∧ (∀ x ∈ B, v x = r x) ∧
        (∀ x, x ∉ B → v x = (1-β) * c x (f x) + β * ∑ y, p x (f x) y * v y) ∧
        (∀ x, x ∉ B → ∀ a ∈ U x, v x ≤ (1-β) * c x a + β * ∑ y, p x a y * v y) := by
        intro U hU hUn c p hp0 hp1 hpc hcl B r β hβ0 hβ1
        classical
        have hex : ∀ (v : S → ℝ) (x : S), ∃ a ∈ U x, ∀ b ∈ U x,
            (1-β) * c x a + β * ∑ y, p x a y * v y ≤ (1-β) * c x b + β * ∑ y, p x b y * v y := by
          intro v x
          have h1 : LowerSemicontinuousOn (fun a => (1-β) * c x a + β * ∑ y, p x a y * v y) (U x) := by
            apply LowerSemicontinuousOn.add
            · intro a ha y hy
              have hy' : y / (1-β) < c x a := by
                rw [div_lt_iff₀ (by linarith)]; linarith [mul_comm (1-β) (c x a)]
              filter_upwards [hcl x a ha _ hy'] with b hb
              have hb' : y / (1-β) < c x b := hb
              rw [div_lt_iff₀ (by linarith)] at hb'; show y < (1-β) * c x b; linarith [mul_comm (1-β) (c x b)]
            · apply ContinuousOn.lowerSemicontinuousOn
              exact continuousOn_const.mul (continuousOn_finsetSum _ (fun y _ => (hpc x y).mul continuousOn_const))
          obtain ⟨a, ha, hm⟩ := h1.exists_isMinOn (hUn x) (hU x)
          exact ⟨a, ha, fun b hb => hm hb⟩
        choose F hFU hFm using hex
        let T : (S → ℝ) → (S → ℝ) := fun v x => if x ∈ B then r x else
          (1-β) * c x (F v x) + β * ∑ y, p x (F v x) y * v y
        have hT1 : ∀ v u : S → ℝ, ∀ x, T v x - T u x ≤ β * dist v u := by
          intro v u x
          simp only [T]
          split_ifs with hx
          · have := dist_nonneg (x := v) (y := u); nlinarith
          · have h1 := hFm v x (F u x) (hFU u x)
            have h2 : ∑ y, p x (F u x) y * v y - ∑ y, p x (F u x) y * u y ≤ dist v u := by
              rw [← Finset.sum_sub_distrib]
              calc ∑ y, (p x (F u x) y * v y - p x (F u x) y * u y) ≤ ∑ y, p x (F u x) y * dist v u := by
                    apply Finset.sum_le_sum
                    intro y _
                    rw [← mul_sub]
                    apply mul_le_mul_of_nonneg_left _ (hp0 _ _ _)
                    have := dist_le_pi_dist v u y
                    rw [Real.dist_eq] at this
                    exact (le_abs_self _).trans this
                _ = dist v u := by rw [← Finset.sum_mul, hp1, one_mul]
            have h3 := mul_le_mul_of_nonneg_left h2 hβ0.le
            rw [mul_sub] at h3
            linarith
        have hT : ContractingWith ⟨β, hβ0.le⟩ T := by
          refine ⟨?_, ?_⟩
          · exact_mod_cast hβ1
          · apply LipschitzWith.of_dist_le_mul
            intro v u
            have hnn : 0 ≤ β * dist v u := mul_nonneg hβ0.le dist_nonneg
            show dist (T v) (T u) ≤ β * dist v u
            rw [dist_pi_le_iff hnn]
            intro x
            rw [Real.dist_eq, abs_le]
            have h1 := hT1 v u x
            have h2 := hT1 u v x
            rw [dist_comm] at h2
            constructor <;> linarith
        let v := hT.fixedPoint
        have hv : T v = v := hT.fixedPoint_isFixedPt
        have hv' : ∀ x, x ∉ B → v x = (1-β) * c x (F v x) + β * ∑ y, p x (F v x) y * v y := by
          intro x hx
          have := congrFun hv x
          simp only [T, if_neg hx] at this
          exact this.symm
        refine ⟨v, F v, hFU v, ?_, hv', ?_⟩
        · intro x hx
          have := congrFun hv x
          simp only [T, if_pos hx] at this
          exact this.symm
        · intro x hx a ha
          rw [hv' x hx]
          exact hFm v x a ha
      have L4 : ∀ (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (Q : S → S → ℝ) (hQ0 : ∀ x y, 0 ≤ Q x y) (hQ1 : ∀ x, ∑ y, Q x y = 1),
          ∃ R : S → S → ℝ, (∀ x y, 0 ≤ R x y) ∧ (∀ x, ∑ y, R x y = 1) ∧
        (∀ x y, R x y - β * ∑ z, R x z * Q z y = if x = y then 1 - β else 0) ∧
        (∀ x y, R x y - β * ∑ z, Q x z * R z y = if x = y then 1 - β else 0) := by
        intro β hβ0 hβ1 Q hQ0 hQ1
        let M : Matrix S S ℝ := 1 - β • (Matrix.of Q)
        have hM : IsUnit M := by
          rw [← Matrix.mulVec_injective_iff_isUnit]
          rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
          intro v hv
          have hv' : ∀ x, v x = β * ∑ y, Q x y * v y := by
            intro x
            have := congrFun hv x
            simp only [Matrix.mulVecLin_apply, M, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
              Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
            linarith
          have h1 := L3 β 0 hβ0.le hβ1 le_rfl v (fun x => Or.inr ⟨Q x, hQ0 x, hQ1 x, (hv' x).le⟩)
          have h2 := L3 β 0 hβ0.le hβ1 le_rfl (fun x => - v x) (fun x => Or.inr ⟨Q x, hQ0 x, hQ1 x, by
            simp only [mul_neg, Finset.sum_neg_distrib]; linarith [hv' x]⟩)
          funext x
          have := h1 x; have := h2 x
          simp only [Pi.zero_apply]; linarith
        let R : Matrix S S ℝ := (1 - β) • M⁻¹
        have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 hM
        have hRM : R * M = (1-β) • (1 : Matrix S S ℝ) := by
          simp only [R, Matrix.smul_mul, Matrix.nonsing_inv_mul M hdet]
        have hMR : M * R = (1-β) • (1 : Matrix S S ℝ) := by
          simp only [R, Matrix.mul_smul, Matrix.mul_nonsing_inv M hdet]
        have e1 : ∀ x y, R x y - β * ∑ z, R x z * Q z y = if x = y then 1 - β else 0 := by
          intro x y
          have hRM' : R - β • (R * Matrix.of Q) = (1-β) • (1 : Matrix S S ℝ) := by
            rw [← hRM]; simp only [M, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
          have := congrFun (congrFun hRM' x) y
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
            smul_eq_mul, Matrix.one_apply, Matrix.of_apply] at this
          refine this.trans ?_
          split_ifs <;> simp
        have e2 : ∀ x y, R x y - β * ∑ z, Q x z * R z y = if x = y then 1 - β else 0 := by
          intro x y
          have hRM' : R - β • (Matrix.of Q * R) = (1-β) • (1 : Matrix S S ℝ) := by
            rw [← hMR]; simp only [M, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
          have := congrFun (congrFun hRM' x) y
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
            smul_eq_mul, Matrix.one_apply, Matrix.of_apply] at this
          refine this.trans ?_
          split_ifs <;> simp
        obtain ⟨R', hR'⟩ : ∃ R' : S → S → ℝ, ∀ x y, R' x y = R x y := ⟨fun x y => R x y, fun _ _ => rfl⟩
        simp only [← hR'] at e1 e2
        clear hRM hMR hR'
        refine ⟨R', ?_, ?_, e1, e2⟩
        · intro x y
          have := L3 β 0 hβ0.le hβ1 le_rfl (fun x => - R' x y) (fun x => Or.inr ⟨Q x, hQ0 x, hQ1 x, by
            simp only [mul_neg, Finset.sum_neg_distrib]
            have := e2 x y
            split_ifs at this <;> linarith⟩) x
          linarith
        · intro x
          have h1 : ∀ x, 1 - ∑ y, R' x y = β * ∑ z, Q x z * (1 - ∑ y, R' z y) := by
            intro x
            have : ∑ y, (R' x y - β * ∑ z, Q x z * R' z y) = 1 - β := by
              simp only [e2]; simp
            have e3 : ∑ y, ∑ z, Q x z * R' z y = ∑ z, Q x z * ∑ y, R' z y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun z _ => (Finset.mul_sum _ _ _).symm)
            have e4 : ∑ z, Q x z * (1 - ∑ y, R' z y) = 1 - ∑ z, Q x z * ∑ y, R' z y := by
              simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hQ1]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e3] at this
            rw [e4]
            linarith
          have h2 := L3 β 0 hβ0.le hβ1 le_rfl (fun x => 1 - ∑ y, R' x y) (fun x => Or.inr ⟨Q x, hQ0 x, hQ1 x, (h1 x).le⟩) x
          have h3 := L3 β 0 hβ0.le hβ1 le_rfl (fun x => -(1 - ∑ y, R' x y)) (fun x => Or.inr ⟨Q x, hQ0 x, hQ1 x, by
            have := h1 x
            simp only [mul_neg, Finset.sum_neg_distrib]; linarith⟩) x
          linarith
      have L5 : ∀ (Q : S → S → ℝ) (hQ0 : ∀ x y, 0 ≤ Q x y) (hQ1 : ∀ x, ∑ y, Q x y = 1) (u : S → ℝ),
          ∃ g h : S → ℝ, (∀ x, ∑ y, Q x y * g y = g x) ∧ ∀ x, u x + ∑ y, Q x y * h y = g x + h x := by
        intro Q hQ0 hQ1 u
        classical
        let N : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - Matrix.mulVecLin (Matrix.of Q)
        have hN : ∀ v x, N v x = v x - ∑ y, Q x y * v y := by
          intro v x
          simp only [N, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hker : ∀ v, N v = 0 → ∀ x, ∑ y, Q x y * v y = v x := by
          intro v hv x
          have := congrFun hv x
          rw [hN] at this; simp only [Pi.zero_apply] at this; linarith
        have hdisj : Disjoint (LinearMap.ker N) (LinearMap.range N) := by
          rw [Submodule.disjoint_def]
          rintro g hg ⟨h, rfl⟩
          have hg' := hker _ (LinearMap.mem_ker.1 hg)
          set g := N h with hgdef
          -- h = g + Q h; |h| ≤ C; n g + Q^n h = h
          obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |h x| ≤ C :=
            ⟨∑ x, |h x|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x =>
              Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
          have hstep : ∀ n : ℕ, ∀ x, |h x - n * g x| ≤ C := by
            intro n
            induction n with
            | zero => intro x; simpa using hC x
            | succ n ih =>
              intro x
              have : h x - ((n + 1 : ℕ) : ℝ) * g x = ∑ y, Q x y * (h y - n * g y) := by
                simp only [mul_sub, Finset.sum_sub_distrib]
                have e1 : ∑ y, Q x y * ((n:ℝ) * g y) = n * g x := by
                  rw [← hg' x, Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun y _ => by ring)
                have e2 : g x = h x - ∑ y, Q x y * h y := by rw [hgdef, hN]
                rw [e1]; push_cast; linarith
              rw [this]
              calc |∑ y, Q x y * (h y - n * g y)| ≤ ∑ y, |Q x y * (h y - n * g y)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ y, Q x y * C := by
                    apply Finset.sum_le_sum
                    intro y _
                    rw [abs_mul, abs_of_nonneg (hQ0 x y)]
                    exact mul_le_mul_of_nonneg_left (ih y) (hQ0 x y)
                _ = C := by rw [← Finset.sum_mul, hQ1, one_mul]
          funext x
          simp only [Pi.zero_apply]
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / |g x|)
          have hpos : 0 < |g x| := abs_pos.2 hne
          rw [div_lt_iff₀ hpos] at hn
          have h1 := hstep n x
          have h2 := hC x
          have h3 : |(n:ℝ) * g x| ≤ |h x| + |h x - n * g x| := by
            have := abs_sub (h x) (h x - n * g x)
            simpa using this
          rw [abs_mul, Nat.abs_cast] at h3
          linarith
        have hcompl : IsCompl (LinearMap.ker N) (LinearMap.range N) := by
          apply Submodule.isCompl_iff_disjoint _ _ ?_ |>.2 hdisj
          have := LinearMap.finrank_range_add_finrank_ker N
          omega
        have hu : u ∈ LinearMap.ker N ⊔ LinearMap.range N := by
          rw [hcompl.sup_eq_top]; trivial
        obtain ⟨g, hg, z, ⟨h, rfl⟩, hgz⟩ := Submodule.mem_sup.1 hu
        refine ⟨g, h, hker g (LinearMap.mem_ker.1 hg), fun x => ?_⟩
        rw [← hgz, Pi.add_apply, hN]; ring
      have L6 : ∀ (U : S → Set A) (hU : ∀ x, IsCompact (U x)) (c : S → A → ℝ) (p : S → A → S → ℝ) (hp0 : ∀ x a y, 0 ≤ p x a y) (hp1 : ∀ x a, ∑ y, p x a y = 1) (hpc : ∀ x y, ContinuousOn (fun a => p x a y) (U x)) (hcl : ∀ x, LowerSemicontinuousOn (c x) (U x)) (B : Finset S) (w : S → ℝ) (hsup : ∀ x, ∀ a ∈ U x, w x ≤ ∑ y, p x a y * w y) (β : ℕ → ℝ) (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n < 1) (hβ : Tendsto β atTop (𝓝 1)) (v : ℕ → S → ℝ) (hvw : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (w x))) (fn : ℕ → S → A) (hfn : ∀ n x, fn n x ∈ U x) (hvB : ∀ n, ∀ x ∈ B, v n x = w x) (hvD : ∀ n x, x ∉ B → v n x = (1 - β n) * c x (fn n x) + β n * ∑ y, p x (fn n x) y * v n y),
          (∀ η > 0, ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ T : S → ℝ, (∀ x, 0 ≤ T x) ∧ (∀ x, T x ≤ η) ∧ (∀ x ∈ B, T x = 0) ∧
         ∀ x, x ∉ B → T x = (1 - β n) + β n * ∑ y, p x (fn n x) y * T y) ∨
      (∃ (C : Finset S) (f : S → A) (h : S → ℝ), C.Nonempty ∧ Disjoint B C ∧ ∀ x ∈ C, f x ∈ U x ∧
         (∀ y, y ∉ C → p x (f x) y = 0) ∧ ∑ y, p x (f x) y * w y ≤ w x ∧
         c x (f x) + ∑ y, p x (f x) y * h y ≤ w x + h x) := by
        intro U hU c p hp0 hp1 hpc hcl B w hsup β hβ0 hβ1 hβ v hvw fn hfn hvB hvD
        let Q : ℕ → S → S → ℝ := fun n x y => if x ∈ B then (if x = y then 1 else 0) else p x (fn n x) y
        have hQB : ∀ n x, x ∈ B → ∀ y, Q n x y = if x = y then 1 else 0 := fun n x hx y => by simp only [Q, if_pos hx]
        have hQD : ∀ n x, x ∉ B → ∀ y, Q n x y = p x (fn n x) y := fun n x hx y => by simp only [Q, if_neg hx]
        have hQ0 : ∀ n x y, 0 ≤ Q n x y := by
          intro n x y
          simp only [Q]; split_ifs
          · exact zero_le_one
          · exact le_rfl
          · exact hp0 _ _ _
        have hQ1 : ∀ n x, ∑ y, Q n x y = 1 := by
          intro n x
          by_cases hx : x ∈ B
          · simp only [hQB n x hx]; simp
          · simp only [hQD n x hx]; exact hp1 _ _
        have hQBv : ∀ n x, x ∈ B → ∀ u : S → ℝ, ∑ y, Q n x y * u y = u x := by
          intro n x hx u
          simp only [hQB n x hx]; simp
        choose R hR0 hR1 hRl hRr using fun n => L4 (β n) (hβ0 n) (hβ1 n) (Q n) (hQ0 n) (hQ1 n)
        have hRle : ∀ n x y, R n x y ≤ 1 := by
          intro n x y
          rw [← hR1 n x]
          exact Finset.single_le_sum (f := fun y => R n x y) (fun y _ => hR0 n x y) (Finset.mem_univ y)
        have hRu : ∀ n x, ∀ u : S → ℝ, ∑ y, R n x y * (u y - β n * ∑ z, Q n y z * u z) = (1 - β n) * u x := by
          intro n x u
          have h1 : ∑ y, (R n x y - β n * ∑ z, R n x z * Q n z y) * u y = (1 - β n) * u x := by
            simp only [hRl]; simp
          rw [← h1]
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by ring))
        -- compactness
        have hK : IsCompact ((Set.univ.pi U) ×ˢ (Set.univ.pi (fun _ : S => Set.univ.pi (fun _ : S => Set.Icc (0:ℝ) 1)))) :=
          (isCompact_univ_pi hU).prod (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc)))
        obtain ⟨⟨f, a⟩, hfa, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => (fn n, R n)) (fun n =>
          ⟨fun x _ => hfn n x, fun x _ y _ => ⟨hR0 n x y, hRle n x y⟩⟩)
        have hfU : ∀ x, f x ∈ U x := fun x => hfa.1 x trivial
        have ha0 : ∀ x y, 0 ≤ a x y := fun x y => (hfa.2 x trivial y trivial).1
        rw [Prod.tendsto_iff] at hlim
        have hlimf : ∀ x, Tendsto (fun n => fn (φ n) x) atTop (𝓝 (f x)) := fun x => (tendsto_pi_nhds.1 hlim.1) x
        have hlima : ∀ x y, Tendsto (fun n => R (φ n) x y) atTop (𝓝 (a x y)) := fun x y =>
          tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hlim.2) x) y
        have hlimfw : ∀ x, Tendsto (fun n => fn (φ n) x) atTop (𝓝[U x] (f x)) := fun x =>
          tendsto_nhdsWithin_iff.2 ⟨hlimf x, Eventually.of_forall (fun n => hfn _ x)⟩
        have hβφ : Tendsto (fun n => β (φ n)) atTop (𝓝 1) := hβ.comp hφ.tendsto_atTop
        let q : S → S → ℝ := fun x y => if x ∈ B then (if x = y then 1 else 0) else p x (f x) y
        have hqB : ∀ x, x ∈ B → ∀ y, q x y = if x = y then 1 else 0 := fun x hx y => by simp only [q, if_pos hx]
        have hqD : ∀ x, x ∉ B → ∀ y, q x y = p x (f x) y := fun x hx y => by simp only [q, if_neg hx]
        have hq0 : ∀ x y, 0 ≤ q x y := by
          intro x y
          simp only [q]; split_ifs
          · exact zero_le_one
          · exact le_rfl
          · exact hp0 _ _ _
        have hq1 : ∀ x, ∑ y, q x y = 1 := by
          intro x
          by_cases hx : x ∈ B
          · simp only [hqB x hx]; simp
          · simp only [hqD x hx]; exact hp1 _ _
        have hlimq : ∀ x y, Tendsto (fun n => Q (φ n) x y) atTop (𝓝 (q x y)) := by
          intro x y
          by_cases hx : x ∈ B
          · simp only [hQB _ x hx, hqB x hx]; exact tendsto_const_nhds
          · simp only [hQD _ x hx, hqD x hx]
            exact (hpc x y (f x) (hfU x)).tendsto.comp (hlimfw x)
        -- (1)
        have hinv : ∀ x y, ∑ z, a x z * q z y = a x y := by
          intro x y
          have h1 : Tendsto (fun n => R (φ n) x y - β (φ n) * ∑ z, R (φ n) x z * Q (φ n) z y) atTop
              (𝓝 (a x y - 1 * ∑ z, a x z * q z y)) :=
            (hlima x y).sub (hβφ.mul (tendsto_finsetSum _ (fun z _ => (hlima x z).mul (hlimq z y))))
          have h2 : Tendsto (fun n => R (φ n) x y - β (φ n) * ∑ z, R (φ n) x z * Q (φ n) z y) atTop (𝓝 0) := by
            simp only [hRl]
            split_ifs
            · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hβφ
            · exact tendsto_const_nhds
          have := tendsto_nhds_unique h1 h2
          linarith
        -- (2)
        have hw2 : ∀ x, w x ≤ ∑ y, a x y * w y := by
          intro x
          have h1 : ∀ n, w x ≤ ∑ y, R n x y * w y := by
            intro n
            have h2 := hRu n x w
            have h3 : ∑ y, R n x y * (w y - β n * ∑ z, Q n y z * w z) ≤ ∑ y, (1 - β n) * (R n x y * w y) := by
              apply Finset.sum_le_sum
              intro y _
              have h4 : w y ≤ ∑ z, Q n y z * w z := by
                by_cases hy : y ∈ B
                · rw [hQBv n y hy]
                · simp only [hQD n y hy]; exact hsup y _ (hfn n y)
              have h5 := mul_le_mul_of_nonneg_left h4 (hβ0 n).le
              have h6 : w y - β n * ∑ z, Q n y z * w z ≤ (1 - β n) * w y := by linarith
              calc _ ≤ R n x y * ((1 - β n) * w y) := mul_le_mul_of_nonneg_left h6 (hR0 n x y)
                _ = _ := by ring
            rw [h2, ← Finset.mul_sum] at h3
            exact le_of_mul_le_mul_left h3 (by linarith [hβ1 n])
          exact ge_of_tendsto (tendsto_finsetSum _ (fun y _ => (hlima x y).mul tendsto_const_nhds))
            (Eventually.of_forall (fun n => h1 (φ n)))
        -- (3)
        let c' : S → ℝ := fun y => if y ∈ B then w y else c y (f y)
        have hc3 : ∀ x, ∑ y, a x y * c' y ≤ w x := by
          intro x
          apply le_of_forall_pos_le_add
          intro η hη
          have hev : ∀ᶠ n in atTop, ∀ y ∈ (Finset.univ : Finset S), y ∉ B → c y (f y) - η < c y (fn (φ n) y) := by
            rw [Filter.eventually_all_finset]
            intro y _
            by_cases hy : y ∈ B
            · exact Eventually.of_forall (fun n h => absurd hy h)
            · filter_upwards [(hlimfw y).eventually (hcl y (f y) (hfU y) (c y (f y) - η) (by linarith))] with n hn _
              exact hn
          have hev2 : ∀ᶠ n in atTop, ∑ y, R (φ n) x y * c' y - η ≤ v (φ n) x := by
            filter_upwards [hev] with n hn
            have h1 := hRu (φ n) x (v (φ n))
            have hb := hβ1 (φ n)
            have h2 : ∑ y, (1 - β (φ n)) * (R (φ n) x y * (c' y - η)) ≤
                ∑ y, R (φ n) x y * (v (φ n) y - β (φ n) * ∑ z, Q (φ n) y z * v (φ n) z) := by
              apply Finset.sum_le_sum
              intro y _
              have h3 : (1 - β (φ n)) * (c' y - η) ≤ v (φ n) y - β (φ n) * ∑ z, Q (φ n) y z * v (φ n) z := by
                by_cases hy : y ∈ B
                · rw [hQBv _ y hy]
                  simp only [c', if_pos hy, hvB (φ n) y hy]
                  nlinarith
                · simp only [hQD _ y hy, c', if_neg hy]
                  have h4 := hvD (φ n) y hy
                  have h5 := hn y (Finset.mem_univ y) hy
                  have h6 := mul_le_mul_of_nonneg_left h5.le (by linarith : 0 ≤ 1 - β (φ n))
                  linarith
              calc _ = R (φ n) x y * ((1 - β (φ n)) * (c' y - η)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h3 (hR0 _ _ _)
            rw [h1, ← Finset.mul_sum] at h2
            have h7 := le_of_mul_le_mul_left h2 (by linarith)
            simp only [mul_sub, Finset.sum_sub_distrib] at h7
            rw [← Finset.sum_mul, hR1, one_mul] at h7
            exact h7
          have h8 : Tendsto (fun n => ∑ y, R (φ n) x y * c' y - η) atTop (𝓝 (∑ y, a x y * c' y - η)) :=
            (tendsto_finsetSum _ (fun y _ => (hlima x y).mul tendsto_const_nhds)).sub tendsto_const_nhds
          have := le_of_tendsto_of_tendsto h8 ((hvw x).comp hφ.tendsto_atTop) hev2
          linarith
        by_cases hcase : ∀ x, ∑ y ∈ Bᶜ, a x y = 0
        · left
          intro η hη N
          have h1 : ∀ᶠ n in atTop, ∀ x ∈ (Finset.univ : Finset S), ∑ y ∈ Bᶜ, R (φ n) x y < η := by
            rw [Filter.eventually_all_finset]
            intro x _
            have : Tendsto (fun n => ∑ y ∈ Bᶜ, R (φ n) x y) atTop (𝓝 (∑ y ∈ Bᶜ, a x y)) :=
              tendsto_finsetSum _ (fun y _ => hlima x y)
            rw [hcase x] at this
            exact this.eventually (gt_mem_nhds hη)
          obtain ⟨m, hm1, hm2⟩ := (h1.and (eventually_ge_atTop N)).exists
          refine ⟨φ m, hm2.trans (hφ.id_le m), fun x => ∑ y ∈ Bᶜ, R (φ m) x y, ?_, ?_, ?_, ?_⟩
          · exact fun x => Finset.sum_nonneg (fun y _ => hR0 _ _ _)
          · exact fun x => (hm1 x (Finset.mem_univ x)).le
          all_goals
            intro x hx
            have h2 : ∑ y ∈ Bᶜ, (R (φ m) x y - β (φ m) * ∑ z, Q (φ m) x z * R (φ m) z y) =
                ∑ y ∈ Bᶜ, if x = y then 1 - β (φ m) else 0 := by
              simp only [hRr]
            have h3 : ∑ y ∈ Bᶜ, ∑ z, Q (φ m) x z * R (φ m) z y = ∑ z, Q (φ m) x z * ∑ y ∈ Bᶜ, R (φ m) z y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun z _ => (Finset.mul_sum _ _ _).symm)
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h3, Finset.sum_ite_eq] at h2
          · rw [hQBv _ x hx (fun z => ∑ y ∈ Bᶜ, R (φ m) z y), if_neg (by simpa using hx)] at h2
            have := hβ1 (φ m)
            have h4 : (1 - β (φ m)) * ∑ y ∈ Bᶜ, R (φ m) x y = 0 := by linarith
            rcases mul_eq_zero.1 h4 with h5 | h5
            · linarith
            · exact h5
          · rw [if_pos (by simpa using hx)] at h2
            simp only [hQD _ x hx] at h2
            linarith
        · right
          push Not at hcase
          obtain ⟨x0, hx0⟩ := hcase
          set α := a x0 with hα
          have hα0 : ∀ y, 0 ≤ α y := ha0 x0
          have hαinv : ∀ u : S → ℝ, ∑ z, α z * ∑ y, q z y * u y = ∑ y, α y * u y := by
            intro u
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hα, ← hinv x0 y, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun z _ => by ring)
          let C : Finset S := Bᶜ.filter (fun y => 0 < α y)
          have hCm : ∀ y, y ∈ C ↔ y ∉ B ∧ 0 < α y := by intro y; simp [C]
          have hCne : ∃ y, y ∈ C := by
            by_contra hne
            push Not at hne
            apply hx0
            apply Finset.sum_eq_zero
            intro y hy
            have hyB : y ∉ B := by simpa using hy
            have := hne y
            rw [hCm] at this
            push Not at this
            exact le_antisymm (this hyB) (hα0 y)
          have hCcl : ∀ z ∈ C, ∀ y, y ∉ C → q z y = 0 := by
            intro z hz y hy
            obtain ⟨hzB, hzα⟩ := (hCm z).1 hz
            have hkey : α z * q z y ≤ 0 := by
              by_cases hyB : y ∈ B
              · have hzy : y ≠ z := fun h => hzB (h ▸ hyB)
                have h1 : ∑ i ∈ ({y, z} : Finset S), α i * q i y ≤ ∑ i, α i * q i y :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun i _ _ => mul_nonneg (hα0 i) (hq0 i y))
                rw [Finset.sum_pair hzy, hinv x0 y, hqB y hyB y, if_pos rfl] at h1
                linarith
              · have hαy : α y = 0 := by
                  rw [hCm] at hy; push Not at hy
                  exact le_antisymm (hy hyB) (hα0 y)
                have h1 : α z * q z y ≤ ∑ i, α i * q i y :=
                  Finset.single_le_sum (f := fun i => α i * q i y) (fun i _ => mul_nonneg (hα0 i) (hq0 i y)) (Finset.mem_univ z)
                rw [hinv x0 y] at h1
                linarith
            have := hq0 z y
            nlinarith
          have hqw : ∀ z, w z ≤ ∑ y, q z y * w y := by
            intro z
            by_cases hz : z ∈ B
            · simp only [hqB z hz]; simp
            · simp only [hqD z hz]; exact hsup z _ (hfU z)
          have hCw : ∀ z ∈ C, ∑ y, q z y * w y = w z := by
            intro z hz
            have h1 : ∑ z, α z * (∑ y, q z y * w y - w z) = 0 := by
              simp only [mul_sub, Finset.sum_sub_distrib]
              rw [hαinv]; ring
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (hα0 z) (sub_nonneg.2 (hqw z)))).1 h1 z (Finset.mem_univ z)
            rcases mul_eq_zero.1 h2 with h3 | h3
            · have := ((hCm z).1 hz).2; linarith
            · linarith
          obtain ⟨g, h, hg, hgh⟩ := L5 q hq0 hq1 (fun y => c' y - w y)
          have hgB : ∀ x ∈ B, g x = 0 := by
            intro x hx
            have h1 := hgh x
            have h2 : ∑ y, q x y * h y = h x := by simp only [hqB x hx]; simp
            rw [h2] at h1
            simp only [c', if_pos hx] at h1
            linarith
          have hαg : ∑ y, α y * g y ≤ 0 := by
            have h1 : ∑ y, α y * g y = ∑ y, α y * (c' y - w y) := by
              have h2 : ∀ y, α y * g y = α y * (c' y - w y) + α y * (∑ z, q y z * h z) - α y * h y := by
                intro y
                have := hgh y
                have h3 : g y = (c' y - w y) + (∑ z, q y z * h z) - h y := by linarith
                rw [h3]; ring
              simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              rw [hαinv]; ring
            rw [h1]
            simp only [mul_sub, Finset.sum_sub_distrib]
            have := hc3 x0
            have := hw2 x0
            linarith
          obtain ⟨y0, hy0C, hy0⟩ : ∃ y ∈ C, g y ≤ 0 := by
            by_contra hne
            push Not at hne
            obtain ⟨y1, hy1⟩ := hCne
            have : 0 < ∑ y, α y * g y := by
              apply Finset.sum_pos'
              · intro y _
                by_cases hyC : y ∈ C
                · exact mul_nonneg (hα0 y) (hne y hyC).le
                · by_cases hyB : y ∈ B
                  · rw [hgB y hyB, mul_zero]
                  · rw [hCm] at hyC; push Not at hyC
                    rw [le_antisymm (hyC hyB) (hα0 y), zero_mul]
              · exact ⟨y1, Finset.mem_univ _, mul_pos ((hCm y1).1 hy1).2 (hne y1 hy1)⟩
            linarith
          obtain ⟨z0, hz0C, hz0⟩ := Finset.exists_min_image C g ⟨y0, hy0C⟩
          have hz0n : g z0 ≤ 0 := (hz0 y0 hy0C).trans hy0
          refine ⟨C.filter (fun y => g y = g z0), f, h, ⟨z0, by simp [hz0C]⟩, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro y hyB hy
            exact ((hCm y).1 (Finset.mem_filter.1 hy).1).1 hyB
          · intro x hx
            obtain ⟨hxC, hxg⟩ := Finset.mem_filter.1 hx
            have hxB := ((hCm x).1 hxC).1
            refine ⟨hfU x, ?_, ?_, ?_⟩
            · intro y hy
              rw [← hqD x hxB]
              by_cases hyC : y ∈ C
              · have hlt : g z0 < g y := by
                  rcases (hz0 y hyC).lt_or_eq with h1 | h1
                  · exact h1
                  · exact absurd (Finset.mem_filter.2 ⟨hyC, h1.symm⟩) hy
                have h1 : ∑ y, q x y * (g y - g z0) = 0 := by
                  simp only [mul_sub, Finset.sum_sub_distrib]
                  rw [hg, ← Finset.sum_mul, hq1, hxg]; ring
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by
                  by_cases hzC : z ∈ C
                  · exact mul_nonneg (hq0 x z) (sub_nonneg.2 (hz0 z hzC))
                  · rw [hCcl x hxC z hzC, zero_mul])).1 h1 y (Finset.mem_univ y)
                rcases mul_eq_zero.1 h2 with h3 | h3
                · exact h3
                · linarith
              · exact hCcl x hxC y hyC
            · have := hCw x hxC
              simp only [hqD x hxB] at this
              exact this.le
            · have := hgh x
              simp only [hqD x hxB, c', if_neg hxB] at this
              linarith
      have L7 : ∀ (U : S → Set A) (hU : ∀ x, IsCompact (U x)) (hUn : ∀ x, (U x).Nonempty) (c : S → A → ℝ) (p : S → A → S → ℝ) (hp0 : ∀ x a y, 0 ≤ p x a y) (hp1 : ∀ x a, ∑ y, p x a y = 1) (hpc : ∀ x y, ContinuousOn (fun a => p x a y) (U x)) (hcl : ∀ x, LowerSemicontinuousOn (c x) (U x)) (hc0 : ∀ x, ∀ a ∈ U x, 0 ≤ c x a),
          ∃ (w : S → ℝ) (β : ℕ → ℝ) (Wn : ℕ → S → ℝ), (∀ x, 0 ≤ w x) ∧ (∀ n, 0 < β n) ∧ (∀ n, β n < 1) ∧
        Tendsto β atTop (𝓝 1) ∧ (∀ n x, 0 ≤ Wn n x) ∧
        (∀ n x, ∀ a ∈ U x, Wn n x ≤ (1 - β n) * c x a + β n * ∑ y, p x a y * Wn n y) ∧
        (∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (w x))) ∧
        ∀ ε > 0, ∃ (f : S → A) (g h : S → ℝ), (∀ x, f x ∈ U x) ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧
          (∀ x, g x ≤ w x + ε) ∧ (∀ x, ∑ y, p x (f x) y * g y ≤ g x) ∧
          (∀ x, c x (f x) + ∑ y, p x (f x) y * h y ≤ g x + h x) := by
        intro U hU hUn c p hp0 hp1 hpc hcl hc0
        choose f0 hf0 using hUn
        -- discounted values
        have hβ'0 : ∀ n : ℕ, (0:ℝ) < 1 - 1 / ((n:ℝ) + 2) := by
          intro n
          have : 1 / ((n:ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith
        have hβ'1 : ∀ n : ℕ, 1 - 1 / ((n:ℝ) + 2) < 1 := by
          intro n
          have : 0 < 1 / ((n:ℝ) + 2) := by positivity
          linarith
        have hβ't : Tendsto (fun n : ℕ => 1 - 1 / ((n:ℝ) + 2)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            refine this.congr (fun n => ?_)
            push_cast; ring
          simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h1
        choose V F hFU _ hVeq hVle using fun n : ℕ => L1 U hU (fun x => ⟨f0 x, hf0 x⟩) c p hp0 hp1 hpc hcl ∅ (fun _ => 0)
          (1 - 1 / ((n:ℝ) + 2)) (hβ'0 n) (hβ'1 n)
        have hV0 : ∀ n x, 0 ≤ V n x := by
          intro n x
          have := L3 _ 0 (hβ'0 n).le (hβ'1 n) le_rfl (fun x => - V n x) (fun x => Or.inr ⟨p x (F n x), hp0 x _, hp1 x _, by
            simp only [mul_neg, Finset.sum_neg_distrib]
            have h1 := hVeq n x (Finset.notMem_empty x)
            have h2 := mul_nonneg (sub_nonneg.2 (hβ'1 n).le) (hc0 x _ (hFU n x))
            linarith⟩) x
          linarith
        obtain ⟨C0, hC00, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x, c x (f0 x) ≤ C0 :=
          ⟨∑ x, |c x (f0 x)|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x => (le_abs_self _).trans
            (Finset.single_le_sum (f := fun x => |c x (f0 x)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x))⟩
        have hVC : ∀ n x, V n x ≤ C0 := by
          intro n x
          have := L3 _ 0 (hβ'0 n).le (hβ'1 n) le_rfl (fun x => V n x - C0) (fun x => Or.inr ⟨p x (f0 x), hp0 x _, hp1 x _, by
            simp only [mul_sub, Finset.sum_sub_distrib]
            rw [← Finset.sum_mul, hp1, one_mul]
            have h1 := hVle n x (Finset.notMem_empty x) (f0 x) (hf0 x)
            have h2 := mul_le_mul_of_nonneg_left (hC0 x) (sub_nonneg.2 (hβ'1 n).le)
            linarith⟩) x
          linarith
        obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_univ_pi (fun _ : S => isCompact_Icc (a := (0:ℝ)) (b := C0))).tendsto_subseq
          (x := V) (fun n x _ => ⟨hV0 n x, hVC n x⟩)
        have hlimx : ∀ x, Tendsto (fun n => V (φ n) x) atTop (𝓝 (w x)) := fun x => tendsto_pi_nhds.1 hlim x
        have hw0 : ∀ x, 0 ≤ w x := fun x => (hw x trivial).1
        have hwC : ∀ x, w x ≤ C0 := fun x => (hw x trivial).2
        obtain ⟨β, hβdef⟩ : ∃ β : ℕ → ℝ, ∀ n, β n = 1 - 1 / ((φ n : ℝ) + 2) := ⟨_, fun n => rfl⟩
        have hβ0 : ∀ n, 0 < β n := fun n => by rw [hβdef]; exact hβ'0 _
        have hβ1 : ∀ n, β n < 1 := fun n => by rw [hβdef]; exact hβ'1 _
        have hβt : Tendsto β atTop (𝓝 1) := by
          have : β = (fun n : ℕ => 1 - 1 / ((n:ℝ) + 2)) ∘ φ := by funext n; exact hβdef n
          rw [this]; exact hβ't.comp hφ.tendsto_atTop
        obtain ⟨Wn, hWn⟩ : ∃ Wn : ℕ → S → ℝ, ∀ n, Wn n = V (φ n) := ⟨_, fun n => rfl⟩
        obtain ⟨G, hG⟩ : ∃ G : ℕ → S → A, ∀ n, G n = F (φ n) := ⟨_, fun n => rfl⟩
        have hGU : ∀ n x, G n x ∈ U x := fun n x => by rw [hG]; exact hFU _ _
        have hW0 : ∀ n x, 0 ≤ Wn n x := fun n x => by rw [hWn]; exact hV0 _ _
        have hWle : ∀ n x, ∀ a ∈ U x, Wn n x ≤ (1 - β n) * c x a + β n * ∑ y, p x a y * Wn n y := by
          intro n x a ha
          rw [hWn, hβdef]; exact hVle _ x (Finset.notMem_empty x) a ha
        have hWeq : ∀ n x, Wn n x = (1 - β n) * c x (G n x) + β n * ∑ y, p x (G n x) y * Wn n y := by
          intro n x
          rw [hWn, hβdef, hG]; exact hVeq _ x (Finset.notMem_empty x)
        have hWt : ∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (w x)) := fun x => by
          simp only [hWn]; exact hlimx x
        have hsup : ∀ x, ∀ a ∈ U x, w x ≤ ∑ y, p x a y * w y := by
          intro x a ha
          have h1 : Tendsto (fun n => (1 - β n) * c x a + β n * ∑ y, p x a y * Wn n y) atTop
              (𝓝 ((1 - 1) * c x a + 1 * ∑ y, p x a y * w y)) :=
            ((tendsto_const_nhds.sub hβt).mul tendsto_const_nhds).add
              (hβt.mul (tendsto_finsetSum _ (fun y _ => tendsto_const_nhds.mul (hWt y))))
          have := le_of_tendsto_of_tendsto (hWt x) h1 (Eventually.of_forall (fun n => hWle n x a ha))
          linarith
        refine ⟨w, β, Wn, hw0, hβ0, hβ1, hβt, hW0, hWle, hWt, ?_⟩
        intro ε hε
        -- maximal good set
        let Good : Finset S → Prop := fun B => ∃ (f : S → A) (h : S → ℝ), ∀ x ∈ B, f x ∈ U x ∧
           (∀ y, y ∉ B → p x (f x) y = 0) ∧ ∑ y, p x (f x) y * w y ≤ w x ∧
           c x (f x) + ∑ y, p x (f x) y * h y ≤ w x + h x
        classical
        obtain ⟨B, hBgood, hBmax⟩ : ∃ B, Good B ∧ ∀ B', Good B' → B'.card ≤ B.card := by
          have hne : (Finset.univ.filter Good).Nonempty :=
            ⟨∅, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f0, fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
          obtain ⟨B, hB, hm⟩ := Finset.exists_max_image _ Finset.card hne
          exact ⟨B, (Finset.mem_filter.1 hB).2, fun B' hB' => hm B' (by simp [hB'])⟩
        obtain ⟨fB, hB, hBprop⟩ := hBgood
        choose v fn hfn hvB hvD hvle using fun n : ℕ => L1 U hU (fun x => ⟨f0 x, hf0 x⟩) c p hp0 hp1 hpc hcl B w
          (β n) (hβ0 n) (hβ1 n)
        -- v → w
        have hδ0 : ∀ n, 0 ≤ ∑ y, |Wn n y - w y| := fun n => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hδle : ∀ n x, |Wn n x - w x| ≤ ∑ y, |Wn n y - w y| := fun n x =>
          Finset.single_le_sum (f := fun y => |Wn n y - w y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
        have hδt : Tendsto (fun n => ∑ y, |Wn n y - w y|) atTop (𝓝 0) := by
          have : Tendsto (fun n => ∑ y, |Wn n y - w y|) atTop (𝓝 (∑ y : S, |w y - w y|)) :=
            tendsto_finsetSum _ (fun y _ => ((hWt y).sub tendsto_const_nhds).abs)
          simpa using this
        have hvW1 : ∀ n x, v n x - Wn n x ≤ ∑ y, |Wn n y - w y| := by
          intro n
          apply L3 (β n) _ (hβ0 n).le (hβ1 n) (hδ0 n)
          intro x
          by_cases hx : x ∈ B
          · left; rw [hvB n x hx]; have := neg_abs_le (Wn n x - w x); have := hδle n x; linarith
          · right
            refine ⟨p x (G n x), hp0 _ _, hp1 _ _, ?_⟩
            simp only [mul_sub, Finset.sum_sub_distrib]
            have h1 := hvle n x hx (G n x) (hGU n x)
            have h2 := hWeq n x
            linarith
        have hvW2 : ∀ n x, Wn n x - v n x ≤ ∑ y, |Wn n y - w y| := by
          intro n
          apply L3 (β n) _ (hβ0 n).le (hβ1 n) (hδ0 n)
          intro x
          by_cases hx : x ∈ B
          · left; rw [hvB n x hx]; have := le_abs_self (Wn n x - w x); have := hδle n x; linarith
          · right
            refine ⟨p x (fn n x), hp0 _ _, hp1 _ _, ?_⟩
            simp only [mul_sub, Finset.sum_sub_distrib]
            have h1 := hWle n x (fn n x) (hfn n x)
            have h2 := hvD n x hx
            linarith
        have hvt : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (w x)) := by
          intro x
          have h1 : Tendsto (fun n => Wn n x - ∑ y, |Wn n y - w y|) atTop (𝓝 (w x)) := by
            simpa using (hWt x).sub hδt
          have h2 : Tendsto (fun n => Wn n x + ∑ y, |Wn n y - w y|) atTop (𝓝 (w x)) := by
            simpa using (hWt x).add hδt
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
            (fun n => by have := hvW2 n x; simp only; linarith) (fun n => by have := hvW1 n x; simp only; linarith)
        have hv0 : ∀ n x, 0 ≤ v n x := by
          intro n x
          have := L3 (β n) 0 (hβ0 n).le (hβ1 n) le_rfl (fun x => - v n x) (fun x => by
            by_cases hx : x ∈ B
            · left; rw [hvB n x hx]; linarith [hw0 x]
            · right
              refine ⟨p x (fn n x), hp0 x _, hp1 x _, ?_⟩
              simp only [mul_neg, Finset.sum_neg_distrib]
              have h1 := hvD n x hx
              have h2 := mul_nonneg (sub_nonneg.2 (hβ1 n).le) (hc0 x _ (hfn n x))
              linarith) x
          linarith
        rcases L6 U hU c p hp0 hp1 hpc hcl B w hsup β hβ0 hβ1 hβt v hvt fn hfn hvB hvD with hcase | hcase
        · -- final certificate
          set K := C0 + 1 with hK
          have hKpos : 0 < K := by linarith
          set η := min (1/2) (ε / (4 * K)) with hη
          have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
          have hev : ∀ᶠ n in atTop, ∀ x ∈ (Finset.univ : Finset S), v n x < w x + min 1 (ε/2) := by
            rw [Filter.eventually_all_finset]
            intro x _
            exact (hvt x).eventually (gt_mem_nhds (by have : 0 < min 1 (ε/2) := lt_min one_pos (by linarith); linarith))
          obtain ⟨N, hN⟩ := eventually_atTop.1 hev
          obtain ⟨n, hn, T, hT0, hTη, hTB, hTD⟩ := hcase η hηpos N
          have hvn : ∀ x, v n x ≤ w x + min 1 (ε/2) := fun x => (hN n hn x (Finset.mem_univ x)).le
          have hvK : ∀ x, v n x ≤ K := fun x => by
            have := hvn x; have := min_le_left (1:ℝ) (ε/2); have := hwC x; linarith
          have hThalf : ∀ x, T x ≤ 1/2 := fun x => (hTη x).trans (min_le_left _ _)
          have hTε : ∀ x, 2 * K * T x ≤ ε / 2 := by
            intro x
            have h1 : T x ≤ ε / (4 * K) := (hTη x).trans (min_le_right _ _)
            rw [le_div_iff₀ (by positivity)] at h1
            linarith
          have hbn := hβ1 n
          let f : S → A := fun x => if x ∈ B then fB x else fn n x
          have hfB : ∀ x ∈ B, f x = fB x := fun x hx => by simp only [f, if_pos hx]
          have hfD : ∀ x, x ∉ B → f x = fn n x := fun x hx => by simp only [f, if_neg hx]
          obtain ⟨Mh, hMh0, hMh⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |hB x| ≤ C :=
            ⟨∑ x, |hB x|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x =>
              Finset.single_le_sum (f := fun x => |hB x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
          obtain ⟨Mc, hMc0, hMc⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |c x (f x)| ≤ C :=
            ⟨∑ x, |c x (f x)|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun x =>
              Finset.single_le_sum (f := fun x => |c x (f x)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
          have hPle : ∀ x a, ∀ u : S → ℝ, ∀ k : ℝ, (∀ y, u y ≤ k) → ∑ y, p x a y * u y ≤ k := by
            intro x a u k hu
            calc ∑ y, p x a y * u y ≤ ∑ y, p x a y * k :=
                  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hu y) (hp0 _ _ _))
              _ = k := by rw [← Finset.sum_mul, hp1, one_mul]
          obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H * ((1 - β n) / 2) = Mc + 2 * Mh := by
            refine ⟨(Mc + 2 * Mh) / ((1 - β n)/2), div_nonneg (by positivity) (by linarith), ?_⟩
            rw [div_mul_cancel₀]
            have : 0 < (1 - β n)/2 := by linarith
            exact this.ne'
          have hsumB : ∀ x ∈ B, ∀ u u' : S → ℝ, (∀ y ∈ B, u y = u' y) →
              ∑ y, p x (fB x) y * u y = ∑ y, p x (fB x) y * u' y := by
            intro x hx u u' huu
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y ∈ B
            · rw [huu y hy]
            · rw [(hBprop x hx).2.1 y hy, zero_mul, zero_mul]
          have hg0 : ∀ x, 0 ≤ v n x + 2 * K * T x := fun x => add_nonneg (hv0 n x) (by have := hT0 x; positivity)
          refine ⟨f, fun x => v n x + 2 * K * T x, fun x => hB x + H * T x + Mh, ?_, hg0, ?_, ?_, ?_, ?_⟩
          · intro x
            by_cases hx : x ∈ B
            · rw [hfB x hx]; exact (hBprop x hx).1
            · rw [hfD x hx]; exact hfn n x
          · intro x
            have h1 := (abs_le.1 (hMh x)).1
            have h2 := mul_nonneg hH0 (hT0 x)
            linarith
          · intro x
            have := hvn x; have := hTε x; have := min_le_right (1:ℝ) (ε/2); simp only; linarith
          · intro x
            beta_reduce
            by_cases hx : x ∈ B
            · rw [hfB x hx, hsumB x hx _ w (fun y hy => by rw [hvB n y hy, hTB y hy]; ring), hvB n x hx, hTB x hx]
              have := (hBprop x hx).2.2.1
              linarith
            · rw [hfD x hx]
              have h1 := hvD n x hx
              have h2 := hTD x hx
              have h3 : ∑ y, p x (fn n x) y * (v n y + 2 * K * T y) =
                  ∑ y, p x (fn n x) y * v n y + 2 * K * ∑ y, p x (fn n x) y * T y := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                exact Finset.sum_congr rfl (fun y _ => by ring)
              rw [h3]
              have h4 := hPle x (fn n x) (v n) K hvK
              have h5 := hPle x (fn n x) T (1/2) hThalf
              have h6 := hc0 x _ (hfn n x)
              generalize ∑ y, p x (fn n x) y * v n y = a1 at *
              generalize ∑ y, p x (fn n x) y * T y = a2 at *
              have h7 : 0 ≤ (1 - β n) * (c x (fn n x) + 2 * K - a1 - 2 * K * a2) := by
                apply mul_nonneg (by linarith)
                have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * K)
                linarith
              rw [h1, h2]
              linarith
          · intro x
            have h3 : ∀ a, ∑ y, p x a y * (hB y + H * T y + Mh) =
                  ∑ y, p x a y * hB y + H * ∑ y, p x a y * T y + Mh := by
              intro a
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              rw [← Finset.sum_mul, hp1, one_mul]
              congr 2
              exact Finset.sum_congr rfl (fun y _ => by ring)
            simp only
            rw [h3]
            by_cases hx : x ∈ B
            · rw [hfB x hx, hsumB x hx T (fun _ => 0) (fun y hy => hTB y hy), hvB n x hx, hTB x hx]
              have := (hBprop x hx).2.2.2
              simp only [mul_zero, Finset.sum_const_zero]
              linarith
            · have hMcx := (abs_le.1 (hMc x)).2
              rw [hfD x hx] at hMcx ⊢
              have h2 := hTD x hx
              have h4 := hPle x (fn n x) hB Mh (fun y => (abs_le.1 (hMh y)).2)
              have h5 := hPle x (fn n x) T (1/2) hThalf
              have h6 := (abs_le.1 (hMh x)).1
              have h8 := hg0 x
              generalize ∑ y, p x (fn n x) y * hB y = a1 at *
              generalize ∑ y, p x (fn n x) y * T y = a2 at *
              have h7 : H * ((1 - β n) / 2) ≤ H * (T x - a2) := by
                apply mul_le_mul_of_nonneg_left _ hH0
                rw [h2]
                have := mul_nonneg (by linarith : 0 ≤ 1 - β n) (by linarith : 0 ≤ 1/2 - a2)
                linarith
              rw [mul_sub] at h7
              linarith
        · exfalso
          obtain ⟨C, f, h, hCne, hdisj, hC⟩ := hcase
          have hgood : Good (B ∪ C) := by
            refine ⟨fun x => if x ∈ B then fB x else f x, fun x => if x ∈ B then hB x else h x, ?_⟩
            intro x hx
            by_cases hxB : x ∈ B
            · simp only [if_pos hxB]
              obtain ⟨h1, h2, h3, h4⟩ := hBprop x hxB
              refine ⟨h1, fun y hy => h2 y (fun hyB => hy (Finset.mem_union_left _ hyB)), h3, ?_⟩
              refine le_trans (le_of_eq ?_) h4
              congr 1
              apply Finset.sum_congr rfl
              intro y _
              by_cases hy : y ∈ B
              · rw [if_pos hy]
              · rw [h2 y hy, zero_mul, zero_mul]
            · simp only [if_neg hxB]
              have hxC : x ∈ C := (Finset.mem_union.1 hx).resolve_left hxB
              obtain ⟨h1, h2, h3, h4⟩ := hC x hxC
              refine ⟨h1, fun y hy => h2 y (fun hyB => hy (Finset.mem_union_right _ hyB)), h3, ?_⟩
              refine le_trans (le_of_eq ?_) h4
              congr 1
              apply Finset.sum_congr rfl
              intro y _
              by_cases hy : y ∈ C
              · rw [if_neg (Finset.disjoint_right.1 hdisj hy)]
              · rw [h2 y hy, zero_mul, zero_mul]
          have h1 := hBmax _ hgood
          rw [Finset.card_union_of_disjoint hdisj] at h1
          have := hCne.card_pos
          omega
      have L8 : ∀ (M : BorelCMP S A) (π : Policy M) (μ : Measure S) (hμ : IsProbabilityMeasure μ),
          IsProbabilityMeasure (pathLaw M π μ) ∧
        (∀ g : S → ℝ≥0∞, ∫⁻ ω, g (ω 0).1 ∂(pathLaw M π μ) = ∫⁻ x, g x ∂μ) ∧
        (∀ (g : S → ℝ≥0∞) (t : ℕ), ∫⁻ ω, g (ω (t+1)).1 ∂(pathLaw M π μ) =
          ∫⁻ ω, ∫⁻ y, g y ∂(M.P (ω t)) ∂(pathLaw M π μ)) ∧
        (∀ G : Set (S × A), MeasurableSet G → (∀ t hist, π.rule t hist {a | (hist.2, a) ∉ G} = 0) →
          ∀ t, ∀ᵐ ω ∂(pathLaw M π μ), ω t ∈ G) := by
        intro M π μ hμ
        have hgm : ∀ g : S → ℝ≥0∞, Measurable g := fun g => measurable_of_finite g
        have hK : IsMarkovKernel ((π.rule 0).comap (fun x : S => ((fun j : Fin 0 => j.elim0 : Fin 0 → S × A), x))
            (measurable_const.prodMk measurable_id)) := Kernel.IsMarkovKernel.comap _ _
        have hI : IsMarkovKernel (initKernel π) := by
          unfold initKernel; infer_instance
        have h0 : IsProbabilityMeasure (initKernel π ∘ₘ μ) := inferInstance
        have hP : IsProbabilityMeasure (pathLaw M π μ) := by
          unfold pathLaw; infer_instance
        have hlaw0 : (pathLaw M π μ).map (fun ω => ω 0) = initKernel π ∘ₘ μ := by
          have h1 : (pathLaw M π μ).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0) =
              (initKernel π ∘ₘ μ).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm := by
            unfold pathLaw Kernel.trajMeasure
            rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
              Measure.id_comp]
          have h2 : (pathLaw M π μ).map (fun ω => ω 0) =
              ((pathLaw M π μ).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) 0)).map
                (fun h => h ⟨0, Finset.mem_Iic.2 le_rfl⟩) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            rfl
          rw [h2, h1, Measure.map_map (by fun_prop) (by fun_prop)]
          have h3 : ((fun h : (Finset.Iic (0:ℕ)) → S × A => h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
              ⇑(MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).symm) = id := by
            funext x
            exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0:ℕ) => S × A)).apply_symm_apply x
          rw [h3, Measure.map_id]
        have hM0 : ∀ φ : S × A → ℝ≥0∞, Measurable φ → ∫⁻ ω, φ (ω 0) ∂(pathLaw M π μ) =
            ∫⁻ x, ∫⁻ a, φ (x, a) ∂(π.rule 0 ((fun j : Fin 0 => j.elim0 : Fin 0 → S × A), x)) ∂μ := by
          intro φ hφ
          rw [← lintegral_map (f := φ) (g := fun ω : ℕ → S × A => ω 0) hφ (by fun_prop), hlaw0,
            Measure.lintegral_bind (Kernel.aemeasurable _) hφ.aemeasurable]
          refine lintegral_congr (fun x => ?_)
          unfold initKernel
          rw [Kernel.lintegral_prod _ _ _ hφ, Kernel.lintegral_deterministic' ]
          · rfl
          · exact hφ.lintegral_prod_right'
        have hM1 : ∀ (t : ℕ) (φ : S × A → ℝ≥0∞), Measurable φ → ∫⁻ ω, φ (ω (t+1)) ∂(pathLaw M π μ) =
            ∫⁻ ω, ∫⁻ x, ∫⁻ a, φ (x, a) ∂(π.rule (t+1) (histFin t (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω), x))
              ∂(M.P (ω t)) ∂(pathLaw M π μ) := by
          intro t φ hφ
          have h1 : ((pathLaw M π μ).map (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t) ⊗ₘ (stepKernel M π t)) =
            (pathLaw M π μ).map (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1))) :=
            Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          have hφ2 : Measurable (fun q : (Finset.Iic t → S × A) × S × A => φ q.2) := hφ.comp measurable_snd
          have h2 : ∫⁻ ω, φ (ω (t+1)) ∂(pathLaw M π μ) = ∫⁻ q, φ q.2 ∂((pathLaw M π μ).map
              (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => S × A) t ω, ω (t+1)))) := by
            rw [lintegral_map hφ2 (by fun_prop)]
          rw [h2, ← h1, Measure.lintegral_compProd hφ2, lintegral_map _ (by fun_prop)]
          · refine lintegral_congr (fun ω => ?_)
            have k1 : IsMarkovKernel (M.P.comap (lastPair (S := S) (A := A) t) (measurable_pi_apply _)) :=
              Kernel.IsMarkovKernel.comap _ _
            have k2 : IsMarkovKernel ((π.rule (t + 1)).comap (fun p : (Π _ : Finset.Iic t, S × A) × S =>
                (histFin t p.1, p.2)) (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
              Kernel.IsMarkovKernel.comap _ _
            unfold stepKernel
            rw [Kernel.lintegral_compProd _ _ _ hφ]
            rfl
          · exact hφ2.lintegral_kernel_prod_right'
        refine ⟨hP, ?_, ?_, ?_⟩
        · intro g
          rw [hM0 (fun q => g q.1) ((hgm g).comp measurable_fst)]
          simp
        · intro g t
          rw [hM1 t (fun q => g q.1) ((hgm g).comp measurable_fst)]
          simp
        · intro G hG hrule t
          rw [ae_iff]
          have h1 : pathLaw M π μ {ω | ω t ∉ G} = ∫⁻ ω, Gᶜ.indicator 1 (ω t) ∂(pathLaw M π μ) := by
            rw [← lintegral_map (f := Gᶜ.indicator 1) (g := fun ω : ℕ → S × A => ω t)
              (measurable_one.indicator hG.compl) (by fun_prop), lintegral_indicator_one hG.compl,
              Measure.map_apply (by fun_prop) hG.compl]
            rfl
          rw [h1]
          have hz : ∀ t hist, ∫⁻ a, Gᶜ.indicator (1 : S × A → ℝ≥0∞) (hist.2, a) ∂(π.rule t hist) = 0 := by
            intro t hist
            rw [← hrule t hist]
            have hm : MeasurableSet {a | (hist.2, a) ∉ G} := measurable_prodMk_left hG.compl
            rw [← lintegral_indicator_one hm]
            rfl
          cases t with
          | zero =>
            rw [hM0 _ (measurable_one.indicator hG.compl)]
            simp only [hz 0 (_, _)]
            simp
          | succ t =>
            rw [hM1 t _ (measurable_one.indicator hG.compl)]
            simp only [hz (t+1) (_, _)]
            simp
      have L9 : ∀ (k m : ℕ → ℝ) (β C r Cn : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 ≤ r) (hK : ∀ N, ∑ t ∈ Finset.range N, k t ≤ N * r + C) (hm : ∀ t, m t ≤ (1 - β) * k t + β * m (t+1)) (hmC : ∀ t, m t ≤ Cn),
          m 0 ≤ (1 - β) * C + r := by
        intro k m β C r Cn hβ0 hβ1 hr hK hm hmC
        have c1 : ∀ N, m 0 ≤ (1-β) * ∑ t ∈ Finset.range N, β^t * k t + β^N * m N := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ]
            have := mul_le_mul_of_nonneg_left (hm N) (pow_pos hβ0 N).le
            rw [pow_succ]
            nlinarith
        have c2 : ∀ N, ∑ t ∈ Finset.range N, β^t * k t + β^N * (C + N * r - ∑ t ∈ Finset.range N, k t) ≤
            r * ∑ t ∈ Finset.range N, β^t + C := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            have h1 := hK (N+1)
            have h2 : β^(N+1) * (C + (N+1 : ℕ) * r - ∑ t ∈ Finset.range (N+1), k t) ≤
                β^N * (C + (N+1 : ℕ) * r - ∑ t ∈ Finset.range (N+1), k t) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ0.le hβ1.le (Nat.le_succ N)) (by linarith)
            rw [Finset.sum_range_succ, Finset.sum_range_succ (fun t => β^t)]
            have h3 : β^N * (C + (N+1 : ℕ) * r - ∑ t ∈ Finset.range (N+1), k t) =
                β^N * (C + N * r - ∑ t ∈ Finset.range N, k t) + β^N * r - β^N * k N := by
              rw [Finset.sum_range_succ]; push_cast; ring
            rw [h3] at h2
            linarith
        have c3 : ∀ N, m 0 ≤ (1-β) * C + r + β^N * Cn := by
          intro N
          have h1 := c1 N
          have h2 := c2 N
          have hp := (pow_pos hβ0 N).le
          have h3 : (1 - β) * ∑ t ∈ Finset.range N, β^t = 1 - β^N := mul_neg_geom_sum β N
          have h4 : 0 ≤ β^N * (C + N * r - ∑ t ∈ Finset.range N, k t) :=
            mul_nonneg hp (by linarith [hK N])
          have h5 := mul_le_mul_of_nonneg_left (by linarith : ∑ t ∈ Finset.range N, β^t * k t ≤
            r * ∑ t ∈ Finset.range N, β^t + C) (by linarith : 0 ≤ 1 - β)
          have h6 : (1-β) * (r * ∑ t ∈ Finset.range N, β^t + C) = r * (1 - β^N) + (1-β) * C := by
            rw [← h3]; ring
          have h7 := mul_le_mul_of_nonneg_left (hmC N) hp
          have h8 := mul_nonneg hr hp
          rw [h6] at h5
          linarith
        have hlim : Tendsto (fun N : ℕ => (1-β) * C + r + β^N * Cn) atTop (𝓝 ((1-β) * C + r + 0 * Cn)) :=
          tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul tendsto_const_nhds)
        have := ge_of_tendsto hlim (Eventually.of_forall c3)
        linarith
      obtain ⟨p, hp⟩ : ∃ p : S → A → S → ℝ, ∀ x a y, p x a y = (M.P (x, a)).real {y} := ⟨_, fun _ _ _ => rfl⟩
      have hp0 : ∀ x a y, 0 ≤ p x a y := fun x a y => by rw [hp]; exact measureReal_nonneg
      have hp1 : ∀ x a, ∑ y, p x a y = 1 := by
        intro x a
        simp only [hp]
        rw [sum_measureReal_singleton]
        simp
      have hin : ∀ x, Tendsto (fun a : A => ((x, a) : S × A)) ⊤ ⊤ := fun x => tendsto_top
      have hnh : ∀ x, ∀ a ∈ M.U x, Tendsto (fun a : A => ((x, a) : S × A)) (𝓝[M.U x] a) (𝓝[graphK M] (x, a)) := by
        intro x a ha
        apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous (fun a : A => ((x, a) : S × A)) := by fun_prop
          exact (this.tendsto a).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b hb
          exact hb
      have hpc : ∀ x y, ContinuousOn (fun a => p x a y) (M.U x) := by
        intro x y
        have h1 := h22 (Set.indicator {y} 1) continuous_of_discreteTopology ⟨1, fun z => by
          by_cases hz : z = y
          · simp [hz]
          · simp [hz]⟩
        intro a ha
        have h2 := (h1 (x, a) ha).tendsto.comp (hnh x a ha)
        have h3 : ∀ q : S × A, ∫ z, Set.indicator {y} (1 : S → ℝ) z ∂(M.P q) = (M.P q).real {y} := by
          intro q
          rw [integral_indicator_one (MeasurableSet.singleton y)]
        simp only [h3] at h2
        have h4 : (fun a => p x a y) = (fun q : S × A => (M.P q).real {y}) ∘ (fun a : A => ((x, a) : S × A)) := by
          funext b; simp [hp]
        show Tendsto (fun a => p x a y) _ (𝓝 (p x a y))
        rw [hp x a y, h4]
        exact h2
      have hcl : ∀ x, LowerSemicontinuousOn (fun a => M.c (x, a)) (M.U x) := by
        intro x a ha r hr
        exact (hnh x a ha).eventually (h23.2.1 (x, a) ha r hr)
      obtain ⟨w, β, Wn, hw0, hβ0, hβ1, hβt, hW0, hWle, hWt, hcert⟩ :=
        L7 M.U M.U_compact M.U_nonempty (fun x a => M.c (x, a)) p hp0 hp1 hpc hcl M.c_nonneg
      obtain ⟨f, g, h, hfU, hg0, hh0, hgw, hPg, hPh⟩ := hcert ε hε
      -- kernel integrals as sums
      have hker : ∀ (u : S → ℝ), (∀ y, 0 ≤ u y) → ∀ q : S × A,
          ∫⁻ y, ENNReal.ofReal (u y) ∂(M.P q) = ENNReal.ofReal (∑ y, p q.1 q.2 y * u y) := by
        intro u hu q
        rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hp0 _ _ _) (hu y))]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [ENNReal.ofReal_mul (hp0 _ _ _), hp, ofReal_measureReal, mul_comm]
      have hmS : ∀ (u : S → ℝ) (t : ℕ), Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (u (ω t).1)) := by
        intro u t
        exact (measurable_of_finite (fun x : S => ENNReal.ofReal (u x))).comp (measurable_fst.comp (measurable_pi_apply t))
      have hmc : ∀ t : ℕ, Measurable (fun ω : ℕ → S × A => ENNReal.ofReal (M.c (ω t))) := by
        intro t
        exact (M.c_meas.comp (measurable_pi_apply t)).ennreal_ofReal
      have hcost : ∀ (π : Policy M) (μ : Measure S) (N : ℕ), costNμ M π N μ =
          ∑ t ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂(pathLaw M π μ) := by
        intro π μ N
        unfold costNμ
        rw [lintegral_finsetSum _ (fun t _ => hmc t)]
      -- lower bound
      have hlow : ∀ (π : Policy M) (μ : Measure S), IsProbabilityMeasure μ →
          ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤ avgCostμ M π μ := by
        intro π μ hμ
        obtain ⟨hP, hX0, hX1, hae⟩ := L8 M π μ hμ
        by_contra hlt
        push Not at hlt
        obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
        obtain ⟨k, hk⟩ : ∃ k : ℕ → ℝ≥0∞, ∀ t, k t = ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂(pathLaw M π μ) := ⟨_, fun _ => rfl⟩
        have hev := eventually_lt_of_limsup_lt hr1
        obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
        have hcN : ∀ N, N0 ≤ N → ∑ t ∈ Finset.range N, k t ≤ N * r := by
          intro N hN
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · subst h0; simp
          have h1 := hN0 N hN
          rw [hcost] at h1
          simp only [← hk] at h1
          have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.ne'
          have h2 := mul_le_mul_right h1.le (N : ℝ≥0∞)
          rw [← mul_assoc, ENNReal.mul_inv_cancel hNne (ENNReal.natCast_ne_top N), one_mul] at h2
          exact h2
        have hkfin : ∀ t, k t ≠ ⊤ := by
          intro t
          have h1 := hcN (max N0 (t+1)) (le_max_left _ _)
          have h2 : k t ≤ ∑ t ∈ Finset.range (max N0 (t+1)), k t :=
            Finset.single_le_sum (f := k) (fun _ _ => zero_le) (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)))
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) (h2.trans h1)
        have hkr : ∀ N, N0 ≤ N → ∑ t ∈ Finset.range N, (k t).toReal ≤ N * r := by
          intro N hN
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) (hcN N hN)
          rw [ENNReal.toReal_sum (fun t _ => hkfin t)] at h1
          simpa using h1
        have hK : ∀ N : ℕ, ∑ t ∈ Finset.range N, (k t).toReal ≤ N * (r:ℝ) + ∑ t ∈ Finset.range N0, (k t).toReal := by
          intro N
          rcases le_total N0 N with hN | hN
          · have := hkr N hN
            have h2 : 0 ≤ ∑ t ∈ Finset.range N0, (k t).toReal := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
            linarith
          · have h1 : ∑ t ∈ Finset.range N, (k t).toReal ≤ ∑ t ∈ Finset.range N0, (k t).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ => ENNReal.toReal_nonneg)
            have h2 : 0 ≤ (N:ℝ) * (r:ℝ) := by positivity
            linarith
        have hbound : ∀ n, ∑ x, μ.real {x} * Wn n x ≤ (1 - β n) * ∑ t ∈ Finset.range N0, (k t).toReal + r := by
          intro n
          obtain ⟨Cn, hCn0, hCn⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Wn n x ≤ C :=
            ⟨∑ x, Wn n x, Finset.sum_nonneg (fun x _ => hW0 n x), fun x =>
              Finset.single_le_sum (f := fun x => Wn n x) (fun x _ => hW0 n x) (Finset.mem_univ x)⟩
          obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ≥0∞, ∀ t, m t = ∫⁻ ω, ENNReal.ofReal (Wn n (ω t).1) ∂(pathLaw M π μ) := ⟨_, fun _ => rfl⟩
          have hmle : ∀ t, m t ≤ ENNReal.ofReal Cn := by
            intro t
            rw [hm]
            calc _ ≤ ∫⁻ ω, ENNReal.ofReal Cn ∂(pathLaw M π μ) :=
                  lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hCn _))
              _ = ENNReal.ofReal Cn := by simp
          have hmfin : ∀ t, m t ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmle t)
          have hb := hβ1 n
          have hstep : ∀ t, m t ≤ ENNReal.ofReal (1 - β n) * k t + ENNReal.ofReal (β n) * m (t+1) := by
            intro t
            have hmP : Measurable (fun ω : ℕ → S × A => ∫⁻ y, ENNReal.ofReal (Wn n y) ∂(M.P (ω t))) :=
              (Measurable.lintegral_kernel (measurable_of_finite (fun y : S => ENNReal.ofReal (Wn n y)))).comp (measurable_pi_apply t)
            rw [hm, hk, hm, hX1 (fun y => ENNReal.ofReal (Wn n y)) t, ← lintegral_const_mul _ (hmc t), ← lintegral_const_mul _ hmP,
              ← lintegral_add_left ((hmc t).const_mul _)]
            apply lintegral_mono_ae
            filter_upwards [hae {q | q.2 ∈ M.U q.1} M.K_meas (fun t hist => π.adm t hist) t] with ω hω
            rw [hker _ (hW0 n), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (hβ0 n).le,
              ← ENNReal.ofReal_add (mul_nonneg (by linarith) (M.c_nonneg _ _ hω))
                (mul_nonneg (hβ0 n).le (Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 _ _ _) (hW0 n y))))]
            exact ENNReal.ofReal_le_ofReal (hWle n _ _ hω)
          have hfinal := L9 (fun t => (k t).toReal) (fun t => (m t).toReal) (β n) (∑ t ∈ Finset.range N0, (k t).toReal) r Cn
            (hβ0 n) hb r.2 hK (by
              intro t
              have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin t),
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmfin (t+1))⟩) (hstep t)
              rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkfin t))
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmfin (t+1))), ENNReal.toReal_mul, ENNReal.toReal_mul,
                ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (hβ0 n).le] at h1
              exact h1) (by
              intro t
              have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmle t)
              rwa [ENNReal.toReal_ofReal hCn0] at this)
          refine le_trans (le_of_eq ?_) hfinal
          rw [hm, hX0 (fun y => ENNReal.ofReal (Wn n y)), lintegral_fintype, ENNReal.toReal_sum (fun x _ =>
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 n x), mul_comm]
          rfl
        have hl1 : Tendsto (fun n => ∑ x, μ.real {x} * Wn n x) atTop (𝓝 (∑ x, μ.real {x} * w x)) :=
          tendsto_finsetSum _ (fun x _ => tendsto_const_nhds.mul (hWt x))
        have hl2 : Tendsto (fun n => (1 - β n) * ∑ t ∈ Finset.range N0, (k t).toReal + (r:ℝ)) atTop
            (𝓝 ((1 - 1) * ∑ t ∈ Finset.range N0, (k t).toReal + (r:ℝ))) :=
          ((tendsto_const_nhds.sub hβt).mul tendsto_const_nhds).add tendsto_const_nhds
        have hle := le_of_tendsto_of_tendsto hl1 hl2 (Eventually.of_forall hbound)
        rw [sub_self, zero_mul, zero_add] at hle
        have hI : ∫⁻ x, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal (∑ x, μ.real {x} * w x) := by
          rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg measureReal_nonneg (hw0 y))]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
        rw [hI] at hr2
        have := ENNReal.ofReal_le_ofReal hle
        rw [ENNReal.ofReal_coe_nnreal] at this
        exact absurd hr2 (not_lt.2 this)
      -- upper bound
      have hfm : Measurable f := measurable_of_finite f
      refine ⟨⟨f, hfm, hfU⟩, ?_⟩
      intro μ hμ
      set F : StationaryPolicy M := ⟨f, hfm, hfU⟩ with hF
      obtain ⟨hP, hX0, hX1, hae⟩ := L8 M F.toPolicy μ hμ
      have haeF : ∀ t, ∀ᵐ ω ∂(pathLaw M F.toPolicy μ), (ω t).2 = f (ω t).1 := by
        apply hae {q | q.2 = f q.1} (measurableSet_eq_fun measurable_snd (hfm.comp measurable_fst))
        intro t hist
        show Kernel.deterministic (fun h : (Fin t → S × A) × S => f h.2) (hfm.comp measurable_snd) hist _ = 0
        rw [Kernel.deterministic_apply' _ _ ?_]
        · simp
        · exact measurable_prodMk_left (measurableSet_eq_fun measurable_snd (hfm.comp measurable_fst)).compl
      obtain ⟨k, hk⟩ : ∃ k : ℕ → ℝ≥0∞, ∀ t, k t = ∫⁻ ω, ENNReal.ofReal (M.c (ω t)) ∂(pathLaw M F.toPolicy μ) := ⟨_, fun _ => rfl⟩
      obtain ⟨G, hG⟩ : ∃ m : ℕ → ℝ≥0∞, ∀ t, m t = ∫⁻ ω, ENNReal.ofReal (g (ω t).1) ∂(pathLaw M F.toPolicy μ) := ⟨_, fun _ => rfl⟩
      obtain ⟨H, hH⟩ : ∃ m : ℕ → ℝ≥0∞, ∀ t, m t = ∫⁻ ω, ENNReal.ofReal (h (ω t).1) ∂(pathLaw M F.toPolicy μ) := ⟨_, fun _ => rfl⟩
      have hGstep : ∀ t, G (t+1) ≤ G t := by
        intro t
        rw [hG, hG, hX1 (fun y => ENNReal.ofReal (g y)) t]
        apply lintegral_mono_ae
        filter_upwards [haeF t] with ω hω
        rw [hker _ hg0, hω]
        exact ENNReal.ofReal_le_ofReal (hPg _)
      have hG0 : ∀ t, G t ≤ G 0 := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih => exact (hGstep t).trans ih
      have hHstep : ∀ t, k t + H (t+1) ≤ G t + H t := by
        intro t
        rw [hk, hH, hG, hH, hX1 (fun y => ENNReal.ofReal (h y)) t, ← lintegral_add_left (hmc t), ← lintegral_add_left (hmS g t)]
        apply lintegral_mono_ae
        filter_upwards [haeF t] with ω hω
        have hωp : ω t = ((ω t).1, f (ω t).1) := Prod.ext rfl hω
        rw [hker _ hh0, ← ENNReal.ofReal_add (by rw [hωp]; exact M.c_nonneg _ _ (hfU _))
          (Finset.sum_nonneg (fun y _ => mul_nonneg (hp0 _ _ _) (hh0 y))), ← ENNReal.ofReal_add (hg0 _) (hh0 _)]
        apply ENNReal.ofReal_le_ofReal
        have := hPh (ω t).1
        rw [← hω] at this
        exact this
      have hsum : ∀ N : ℕ, ∑ t ∈ Finset.range N, k t + H N ≤ N * G 0 + H 0 := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          calc ∑ t ∈ Finset.range (N+1), k t + H (N+1) = ∑ t ∈ Finset.range N, k t + (k N + H (N+1)) := by
                rw [Finset.sum_range_succ, add_assoc]
            _ ≤ ∑ t ∈ Finset.range N, k t + (G N + H N) := add_le_add_right (hHstep N) _
            _ = (∑ t ∈ Finset.range N, k t + H N) + G N := by ring
            _ ≤ (N * G 0 + H 0) + G 0 := add_le_add ih (hG0 N)
            _ = ((N+1 : ℕ) : ℝ≥0∞) * G 0 + H 0 := by push_cast; ring
      have hH0 : H 0 ≠ ⊤ := by
        rw [hH, hX0 (fun y => ENNReal.ofReal (h y)), lintegral_fintype]
        exact ENNReal.sum_ne_top.2 (fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      have hup : avgCostμ M F.toPolicy μ ≤ G 0 := by
        unfold avgCostμ
        have h1 : Tendsto (fun N : ℕ => G 0 + (N : ℝ≥0∞)⁻¹ * H 0) atTop (𝓝 (G 0 + 0 * H 0)) :=
          tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hH0))
        rw [zero_mul, add_zero] at h1
        rw [← h1.limsup_eq]
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hNne : (N : ℝ≥0∞) ≠ 0 := by
            have : N ≠ 0 := by omega
            exact_mod_cast this
          rw [hcost]
          simp only [← hk]
          calc (N : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range N, k t ≤ (N : ℝ≥0∞)⁻¹ * (N * G 0 + H 0) := by
                gcongr
                exact le_self_add.trans (hsum N)
            _ = G 0 + (N : ℝ≥0∞)⁻¹ * H 0 := by
                rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hNne (ENNReal.natCast_ne_top N), one_mul]
      calc avgCostμ M F.toPolicy μ ≤ G 0 := hup
        _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by rw [hG, hX0 (fun y => ENNReal.ofReal (g y))]
        _ ≤ ∫⁻ x, (ENNReal.ofReal (w x) + ENNReal.ofReal ε) ∂μ := by
            apply lintegral_mono
            intro x
            show ENNReal.ofReal (g x) ≤ ENNReal.ofReal (w x) + ENNReal.ofReal ε
            rw [← ENNReal.ofReal_add (hw0 x) hε.le]
            exact ENNReal.ofReal_le_ofReal (hgw x)
        _ = ∫⁻ x, ENNReal.ofReal (w x) ∂μ + ENNReal.ofReal ε := by
            rw [lintegral_add_right _ measurable_const]; simp
        _ ≤ optAvgμ M μ + ENNReal.ofReal ε := by
            gcongr
            unfold optAvgμ
            exact le_iInf (fun π => hlow π μ hμ)
