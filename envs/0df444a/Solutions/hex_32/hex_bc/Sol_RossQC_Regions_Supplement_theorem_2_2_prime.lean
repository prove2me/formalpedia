-- Prove2me | solution 1 for RossQC.Regions.Supplement.theorem_2_2_prime
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:40.148477+00:00
-- url     : https://prove2.me/submissions/a5fb8257-9e1d-4efd-af6e-7b0453ad8596

import Mathlib
import Definitions.hex_b4.hex_7a.Def_RossQC_Regions_Model
import Definitions.hex_d9.hex_1a.Def_RossQC_Regions_Supplement_AverageCost

open RossQC
open RossQC.Regions
open RossQC.Regions.Supplement

/-- Ross, *Quality Control under Markovian Deterioration*, Management Science 17(9):587–596 (1971),
DOI 10.1287/mnsc.17.9.587, p. 590, Theorem 2.2′: "If `{f_β(P)}` is uniformly bounded and
equicontinuous then both the average-cost optimal inspect and revise regions are convex."

Under the standing hypotheses of §1–§2 (`Model.Valid`), for a reference belief `P⁰ ∈ S` such that
the relative values `f_b`, `b ∈ (0, 1)`, are uniformly bounded and equicontinuous on `S`, and for
every pair `(f, g)` with the properties (a)–(b) of the Theorem quoted on p. 589 (`IsAvgCostPair`:
`(f, g)` solves (2) on `S`, `g = lim_{β→1⁻} (1 − β)V_β(P)`, `f = lim_r f_{β_r}`), the average-cost
optimal inspect region and the average-cost optimal revise region are convex.

**Formalization Note.** The regions are subsets of `S`, defined from (2) as the base regions are
from (1) (proof of Theorem 2.2′). The statement holds for every pair the quoted Theorem can supply;
the existence of such a pair is that Theorem's content and is not asserted. Equicontinuity
uses the `ℓ¹` distance on `S`; boundedness of `f` on `S` follows from `hfam` and the
pointwise limit in `hfg`, rather than being an additional premise. -/
theorem solution {ι : Type*} [Countable ι] (M : Model ι) (hM : M.Valid)
    (P₀ : ι → ℝ) (hP₀ : P₀ ∈ M.simplex) (hfam : UnifBddEquicont M P₀)
    (f : (ι → ℝ) → ℝ) (g : ℝ) (hfg : IsAvgCostPair M P₀ f g) :
    Convex ℝ (acInspectRegion M f g) ∧ Convex ℝ (acReviseRegion M f g) := by
      classical
      open Filter Topology in
      -- general facts on the simplex
      have hconv : Convex ℝ M.simplex := by
        intro P hP Q hQ a c ha hc hac
        refine ⟨fun i => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hP.1 i)) (mul_nonneg hc (hQ.1 i))
        · have := (hP.2.mul_left a).add (hQ.2.mul_left c)
          simp only [mul_one, hac] at this
          have e : a • P + c • Q = fun b => a * P b + c * Q b := by
            funext i; simp
          rw [e]; exact this
      have hsumm : ∀ P ∈ M.simplex, ∀ (h : ι → ℝ) (K : ℝ), (∀ i, |h i| ≤ K) →
          Summable (fun i => P i * h i) := by
        intro P hP h K hh
        refine Summable.of_norm_bounded (g := fun i => P i * K) (hP.2.summable.mul_right K) ?_
        intro i
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.1 i)]
        exact mul_le_mul_of_nonneg_left (hh i) (hP.1 i)
      have hbd : ∀ P ∈ M.simplex, ∀ (h : ι → ℝ) (K : ℝ), (∀ i, |h i| ≤ K) →
          |∑' i, P i * h i| ≤ K := by
        intro P hP h K hh
        have hs := (hsumm P hP h K hh).hasSum
        rw [abs_le]
        constructor
        · have h1 := hP.2.mul_right (-K)
          rw [one_mul] at h1
          refine hasSum_le (fun i => ?_) h1 hs
          have := (abs_le.mp (hh i)).1
          nlinarith [hP.1 i]
        · have h1 := hP.2.mul_right K
          rw [one_mul] at h1
          refine hasSum_le (fun i => ?_) hs h1
          have := (abs_le.mp (hh i)).2
          nlinarith [hP.1 i]
      have hlin : ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex, ∀ (h : ι → ℝ) (K : ℝ), (∀ i, |h i| ≤ K) →
          ∀ a c : ℝ, ∑' i, (a • P + c • Q) i * h i = a * ∑' i, P i * h i + c * ∑' i, Q i * h i := by
        intro P hP Q hQ h K hh a c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show (fun i => (a * P i + c * Q i) * h i) = fun i => a * (P i * h i) + c * (Q i * h i)
          from funext fun i => by ring]
        rw [Summable.tsum_add ((hsumm P hP h K hh).mul_left a) ((hsumm Q hQ h K hh).mul_left c),
          tsum_mul_left, tsum_mul_left]
      have hmin3 : ∀ x y z K : ℝ, |x| ≤ K → |y| ≤ K → |z| ≤ K → |min x (min y z)| ≤ K := by
        intro x y z K hx hy hz
        rw [abs_le] at *
        constructor
        · exact le_min hx.1 (le_min hy.1 hz.1)
        · exact (min_le_left _ _).trans hx.2
      have hmind : ∀ x y z x' y' z' d : ℝ, |x - x'| ≤ d → |y - y'| ≤ d → |z - z'| ≤ d →
          |min x (min y z) - min x' (min y' z')| ≤ d := by
        intro x y z x' y' z' d hx hy hz
        have h1 := abs_min_sub_min_le_max x (min y z) x' (min y' z')
        have h2 := abs_min_sub_min_le_max y z y' z'
        exact h1.trans (max_le hx (h2.trans (max_le hy hz)))
      -- concavity of the discounted value function
      have key : ∀ N : Model ι, N.Valid → ConcaveOn ℝ M.simplex N.Vβ := by
        intro N hN
        obtain ⟨B, hB⟩ := hN.costs_bdd
        have hb0 := hN.β_pos
        have hb1 := hN.β_lt_one
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB N.i₀).1
        have hPm_le : ∀ j i, N.Pm j i ≤ 1 := fun j i =>
          le_hasSum (hN.Pm_row j) i (fun k _ => hN.Pm_nonneg j k)
        have hPm_abs : ∀ j i, |N.Pm j i| ≤ 1 := fun j i => by
          rw [abs_of_nonneg (hN.Pm_nonneg j i)]; exact hPm_le j i
        have he : ∀ i, N.e i ∈ M.simplex := fun i => ⟨hN.Pm_nonneg i, hN.Pm_row i⟩
        have hT : ∀ P ∈ M.simplex, N.T P ∈ M.simplex := by
          intro P hP
          refine ⟨fun i => tsum_nonneg (fun j => mul_nonneg (hP.1 j) (hN.Pm_nonneg j i)), ?_⟩
          let F : ι × ι → ℝ := fun p => P p.1 * N.Pm p.1 p.2
          have hF0 : 0 ≤ F := fun p => mul_nonneg (hP.1 _) (hN.Pm_nonneg _ _)
          have hfib : ∀ j, HasSum (fun i => F (j, i)) (P j) := by
            intro j
            have := (hN.Pm_row j).mul_left (P j)
            rw [mul_one] at this
            exact this
          have hF : Summable F := by
            refine (summable_prod_of_nonneg hF0).mpr ⟨fun j => (hfib j).summable, ?_⟩
            have : (fun x => ∑' y, F (x, y)) = P := funext fun j => (hfib j).tsum_eq
            rw [this]; exact hP.2.summable
          have htF : ∑' p, F p = 1 :=
            (HasSum.prod_fiberwise hF.hasSum hfib).unique hP.2
          have hF' : Summable (fun p : ι × ι => F p.swap) := hF.prod_symm
          have htF' : ∑' p : ι × ι, F p.swap = 1 := by
            rw [← htF]; exact Equiv.tsum_eq (Equiv.prodComm ι ι) F
          have := HasSum.prod_fiberwise (htF' ▸ hF'.hasSum)
            (fun i => (hF'.prod_factor i).hasSum)
          exact this
        have hTlin : ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex, ∀ a c : ℝ,
            N.T (a • P + c • Q) = a • N.T P + c • N.T Q := by
          intro P hP Q hQ a c
          funext i
          simp only [Model.T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have := hlin P hP Q hQ (fun j => N.Pm j i) 1 (fun j => hPm_abs j i) a c
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        set K : ℝ := B / (1 - N.β) with hKdef
        have hK0 : 0 ≤ K := div_nonneg hB0 (by linarith)
        have hK : B + N.β * K = K := by
          have hne : (1 - N.β) ≠ 0 := by linarith
          rw [hKdef]; field_simp; ring
        have hC : ∀ i, |N.C i| ≤ B := fun i => (hB i).1
        have hI : ∀ i, |N.I i| ≤ B := fun i => (hB i).2.1
        have hR : ∀ i, |N.R i| ≤ B := fun i => (hB i).2.2
        have hVbd : ∀ n, ∀ P ∈ M.simplex, |N.valueIter n P| ≤ K := by
          intro n
          induction n with
          | zero => intro P _; simp [Model.valueIter, hK0]
          | succ n ih =>
            intro P hP
            show |N.bellman (N.valueIter n) P| ≤ K
            apply hmin3
            · show |(∑' i, P i * N.C i) + N.β * N.valueIter n (N.T P)| ≤ K
              have h1 := hbd P hP N.C B hC
              have h2 := ih _ (hT P hP)
              calc _ ≤ |∑' i, P i * N.C i| + |N.β * N.valueIter n (N.T P)| := abs_add_le _ _
                _ ≤ B + N.β * K := by
                  rw [abs_mul, abs_of_pos hb0]
                  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hb0.le)
                _ = K := hK
            · show |(∑' i, P i * N.I i) + N.β * ∑' i, P i * N.valueIter n (N.e i)| ≤ K
              have h1 := hbd P hP N.I B hI
              have h2 := hbd P hP (fun i => N.valueIter n (N.e i)) K (fun i => ih _ (he i))
              calc _ ≤ |∑' i, P i * N.I i| + |N.β * ∑' i, P i * N.valueIter n (N.e i)| :=
                    abs_add_le _ _
                _ ≤ B + N.β * K := by
                  rw [abs_mul, abs_of_pos hb0]
                  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hb0.le)
                _ = K := hK
            · show |(∑' i, P i * N.R i) + N.β * N.valueIter n (N.e N.i₀)| ≤ K
              have h1 := hbd P hP N.R B hR
              have h2 := ih _ (he N.i₀)
              calc _ ≤ |∑' i, P i * N.R i| + |N.β * N.valueIter n (N.e N.i₀)| := abs_add_le _ _
                _ ≤ B + N.β * K := by
                  rw [abs_mul, abs_of_pos hb0]
                  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hb0.le)
                _ = K := hK
        have hcontr : ∀ n, ∀ P ∈ M.simplex,
            |N.valueIter (n + 1) P - N.valueIter n P| ≤ K * N.β ^ n := by
          intro n
          induction n with
          | zero =>
            intro P hP
            have := hVbd 1 P hP
            simpa [Model.valueIter] using this
          | succ n ih =>
            intro P hP
            show |N.bellman (N.valueIter (n + 1)) P - N.bellman (N.valueIter n) P| ≤ K * N.β ^ (n + 1)
            have hd : K * N.β ^ (n + 1) = N.β * (K * N.β ^ n) := by ring
            rw [hd]
            apply hmind
            · show |((∑' i, P i * N.C i) + N.β * N.valueIter (n + 1) (N.T P)) -
                  ((∑' i, P i * N.C i) + N.β * N.valueIter n (N.T P))| ≤ _
              rw [show ((∑' i, P i * N.C i) + N.β * N.valueIter (n + 1) (N.T P)) -
                  ((∑' i, P i * N.C i) + N.β * N.valueIter n (N.T P)) =
                  N.β * (N.valueIter (n + 1) (N.T P) - N.valueIter n (N.T P)) by ring,
                abs_mul, abs_of_pos hb0]
              exact mul_le_mul_of_nonneg_left (ih _ (hT P hP)) hb0.le
            · show |((∑' i, P i * N.I i) + N.β * ∑' i, P i * N.valueIter (n + 1) (N.e i)) -
                  ((∑' i, P i * N.I i) + N.β * ∑' i, P i * N.valueIter n (N.e i))| ≤ _
              have hs1 := hsumm P hP (fun i => N.valueIter (n + 1) (N.e i)) K
                (fun i => hVbd _ _ (he i))
              have hs2 := hsumm P hP (fun i => N.valueIter n (N.e i)) K
                (fun i => hVbd _ _ (he i))
              rw [show ((∑' i, P i * N.I i) + N.β * ∑' i, P i * N.valueIter (n + 1) (N.e i)) -
                  ((∑' i, P i * N.I i) + N.β * ∑' i, P i * N.valueIter n (N.e i)) =
                  N.β * ((∑' i, P i * N.valueIter (n + 1) (N.e i)) -
                    ∑' i, P i * N.valueIter n (N.e i)) by ring,
                ← Summable.tsum_sub hs1 hs2, abs_mul, abs_of_pos hb0]
              refine mul_le_mul_of_nonneg_left ?_ hb0.le
              have := hbd P hP (fun i => N.valueIter (n + 1) (N.e i) - N.valueIter n (N.e i))
                (K * N.β ^ n) (fun i => ih _ (he i))
              simpa only [mul_sub] using this
            · show |((∑' i, P i * N.R i) + N.β * N.valueIter (n + 1) (N.e N.i₀)) -
                  ((∑' i, P i * N.R i) + N.β * N.valueIter n (N.e N.i₀))| ≤ _
              rw [show ((∑' i, P i * N.R i) + N.β * N.valueIter (n + 1) (N.e N.i₀)) -
                  ((∑' i, P i * N.R i) + N.β * N.valueIter n (N.e N.i₀)) =
                  N.β * (N.valueIter (n + 1) (N.e N.i₀) - N.valueIter n (N.e N.i₀)) by ring,
                abs_mul, abs_of_pos hb0]
              exact mul_le_mul_of_nonneg_left (ih _ (he _)) hb0.le
        have hconc : ∀ n, ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
            a + c = 1 → a * N.valueIter n P + c * N.valueIter n Q ≤ N.valueIter n (a • P + c • Q) := by
          intro n
          induction n with
          | zero => intro P _ Q _ a c _ _ _; simp [Model.valueIter]
          | succ n ih =>
            intro P hP Q hQ a c ha hc hac
            have hRS := hconv hP hQ ha hc hac
            show a * N.bellman (N.valueIter n) P + c * N.bellman (N.valueIter n) Q ≤
              N.bellman (N.valueIter n) (a • P + c • Q)
            have hact : ∀ act, a * N.rhs (N.valueIter n) P act + c * N.rhs (N.valueIter n) Q act ≤
                N.rhs (N.valueIter n) (a • P + c • Q) act := by
              intro act
              cases act with
              | produce =>
                simp only [Model.rhs]
                rw [hlin P hP Q hQ N.C B hC a c, hTlin P hP Q hQ a c]
                have h1 := ih _ (hT P hP) _ (hT Q hQ) a c ha hc hac
                have h2 := mul_le_mul_of_nonneg_left h1 hb0.le
                nlinarith
              | inspect =>
                simp only [Model.rhs]
                rw [hlin P hP Q hQ N.I B hI a c,
                  hlin P hP Q hQ (fun i => N.valueIter n (N.e i)) K (fun i => hVbd _ _ (he i)) a c]
                apply le_of_eq; ring
              | revise =>
                simp only [Model.rhs]
                rw [hlin P hP Q hQ N.R B hR a c]
                apply le_of_eq
                linear_combination (N.β * N.valueIter n (N.e N.i₀)) * hac
            have hle : ∀ act, ∀ X, N.bellman (N.valueIter n) X ≤ N.rhs (N.valueIter n) X act := by
              intro act X
              cases act
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (min_le_left _ _)
              · exact (min_le_right _ _).trans (min_le_right _ _)
            have hcomb : ∀ act, a * N.bellman (N.valueIter n) P + c * N.bellman (N.valueIter n) Q ≤
                N.rhs (N.valueIter n) (a • P + c • Q) act := fun act =>
              (add_le_add (mul_le_mul_of_nonneg_left (hle act P) ha)
                (mul_le_mul_of_nonneg_left (hle act Q) hc)).trans (hact act)
            exact le_min (hcomb .produce) (le_min (hcomb .inspect) (hcomb .revise))
        have hlim : ∀ P ∈ M.simplex,
            Tendsto (fun n => N.valueIter n P) atTop (𝓝 (N.Vβ P)) := by
          intro P hP
          have hc : CauchySeq (fun n => N.valueIter n P) :=
            cauchySeq_of_le_geometric N.β K hb1 (fun n => by
              rw [Real.dist_eq, abs_sub_comm]; exact hcontr n P hP)
          exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
        refine ⟨hconv, fun P hP Q hQ a c ha hc hac => ?_⟩
        simp only [smul_eq_mul]
        exact le_of_tendsto_of_tendsto' (((hlim P hP).const_mul a).add ((hlim Q hQ).const_mul c))
          (hlim _ (hconv hP hQ ha hc hac)) (fun n => hconc n P hP Q hQ a c ha hc hac)
      obtain ⟨hbell, -, βs, hβs, -, hlimf⟩ := hfg
      obtain ⟨⟨Bf, hBf⟩, -⟩ := hfam
      have hVc : ∀ r, ConcaveOn ℝ M.simplex (withDiscount M (βs r)).Vβ := fun r =>
        key _ ⟨hM.Pm_nonneg, hM.Pm_row, hM.costs_bdd, (hβs r).1, (hβs r).2⟩
      have hfconc : ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a + c = 1 →
          a * f P + c * f Q ≤ f (a • P + c • Q) := by
        intro P hP Q hQ a c ha hc hac
        refine le_of_tendsto_of_tendsto' (((hlimf P hP).const_mul a).add ((hlimf Q hQ).const_mul c))
          (hlimf _ (hconv hP hQ ha hc hac)) (fun r => ?_)
        have := (hVc r).2 hP hQ ha hc hac
        simp only [smul_eq_mul] at this
        simp only [relValue]
        have e : a * ((withDiscount M (βs r)).Vβ P - (withDiscount M (βs r)).Vβ P₀) +
            c * ((withDiscount M (βs r)).Vβ Q - (withDiscount M (βs r)).Vβ P₀) =
            a * (withDiscount M (βs r)).Vβ P + c * (withDiscount M (βs r)).Vβ Q -
              (withDiscount M (βs r)).Vβ P₀ := by
          linear_combination (-(withDiscount M (βs r)).Vβ P₀) * hac
        rw [e]; linarith
      have hfbd : ∀ P ∈ M.simplex, |f P| ≤ Bf := fun P hP =>
        le_of_tendsto (hlimf P hP).abs (Eventually.of_forall fun r => hBf _ (hβs r) P hP)
      constructor
      · intro P hP Q hQ a c ha hc hac
        have hRS := hconv hP.1 hQ.1 ha hc hac
        refine ⟨hRS, le_antisymm ?_ ?_⟩
        · rw [hbell _ hRS]
          exact (min_le_right _ _).trans (min_le_left _ _)
        · have e1 := hP.2
          have e2 := hQ.2
          have h3 := hfconc P hP.1 Q hQ.1 a c ha hc hac
          simp only [Model.rhs, Model.e, withDiscount, one_mul] at e1 e2 ⊢
          rw [hlin P hP.1 Q hQ.1 M.I _ (fun i => ((hM.costs_bdd.choose_spec) i).2.1) a c,
            hlin P hP.1 Q hQ.1 (fun i => f (M.Pm i)) Bf (fun i => hfbd _ ⟨hM.Pm_nonneg i, hM.Pm_row i⟩) a c]
          linarith [congrArg (a * ·) e1, congrArg (c * ·) e2, congrArg (g * ·) hac]
      · intro P hP Q hQ a c ha hc hac
        have hRS := hconv hP.1 hQ.1 ha hc hac
        refine ⟨hRS, le_antisymm ?_ ?_⟩
        · rw [hbell _ hRS]
          exact (min_le_right _ _).trans (min_le_right _ _)
        · have e1 := hP.2
          have e2 := hQ.2
          have h3 := hfconc P hP.1 Q hQ.1 a c ha hc hac
          simp only [Model.rhs, Model.e, withDiscount, one_mul] at e1 e2 ⊢
          rw [hlin P hP.1 Q hQ.1 M.R _ (fun i => ((hM.costs_bdd.choose_spec) i).2.2) a c]
          linarith [congrArg (a * ·) e1, congrArg (c * ·) e2, congrArg (g * ·) hac,
            congrArg (f (M.Pm M.i₀) * ·) hac]
