-- Prove2me | solution 1 for RossQC.Regions.Supplement.lemma_2_1_prime
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:22.674939+00:00
-- url     : https://prove2.me/submissions/756a9dfa-fa7a-4821-83ce-ad18d30f22f6

import Mathlib
import Definitions.hex_b4.hex_7a.Def_RossQC_Regions_Model
import Definitions.hex_d9.hex_1a.Def_RossQC_Regions_Supplement_AverageCost

open RossQC
open RossQC.Regions
open RossQC.Regions.Supplement

/-- Ross, *Quality Control under Markovian Deterioration*, Management Science 17(9):587–596 (1971),
DOI 10.1287/mnsc.17.9.587, p. 589, Lemma 2.1′: "If `{f_β(P)}` is uniformly bounded and
equicontinuous then `f(P)` is a concave function of `P`."

Under the standing hypotheses of §1–§2 (`Model.Valid`), for a reference belief `P⁰ ∈ S` such that
the relative values `f_b = V_b − V_b(P⁰)`, `b ∈ (0, 1)`, are uniformly bounded and equicontinuous on
`S`, every `f` that is a pointwise limit on `S` of `f_{β_r}` along some sequence `β_r ∈ (0, 1)`,
`β_r → 1` (clause (b) of the quoted Theorem) is concave on `S`.

**Formalization Note.** `f` is any function with the property (b) the paper's `f` has, so the
statement covers the paper's `f` whichever pair the quoted Theorem supplies. `M.β` plays no role:
only the discounts `b ∈ (0, 1)` of `withDiscount M b` enter. Equicontinuity uses
the `ℓ¹` distance on `S`, a metric not specified by the paper. -/
theorem solution {ι : Type*} [Countable ι] (M : Model ι) (hM : M.Valid)
    (P₀ : ι → ℝ) (hP₀ : P₀ ∈ M.simplex) (hfam : UnifBddEquicont M P₀)
    (f : (ι → ℝ) → ℝ) (hf : IsRelValueLimit M P₀ f) :
    ConcaveOn ℝ M.simplex f := by
      classical
      have hconv : Convex ℝ M.simplex := by
        intro P hP Q hQ a c ha hc hac
        refine ⟨fun i => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hP.1 i)) (mul_nonneg hc (hQ.1 i))
        · have := (hP.2.mul_left a).add (hQ.2.mul_left c)
          rw [mul_one, mul_one, hac] at this
          exact this
      have summ : ∀ (c : ι → ℝ) (K : ℝ), (∀ i, |c i| ≤ K) → ∀ P ∈ M.simplex,
          Summable (fun i => P i * c i) := by
        intro c K hc P hP
        exact Summable.of_norm_bounded (hP.2.summable.mul_right K) (fun i => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.1 i)]
          exact mul_le_mul_of_nonneg_left (hc i) (hP.1 i))
      have bnd : ∀ (c : ι → ℝ) (K : ℝ), (∀ i, |c i| ≤ K) → ∀ P ∈ M.simplex,
          |∑' i, P i * c i| ≤ K := by
        intro c K hc P hP
        have hs := summ c K hc P hP
        rw [abs_le]
        constructor
        · have : ∑' i, P i * (-K) ≤ ∑' i, P i * c i :=
            Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hc i)) (hP.1 i))
              (hP.2.summable.mul_right _) hs
          rw [tsum_mul_right, hP.2.tsum_eq] at this
          linarith
        · have : ∑' i, P i * c i ≤ ∑' i, P i * K :=
            Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (le_of_abs_le (hc i)) (hP.1 i))
              hs (hP.2.summable.mul_right _)
          rw [tsum_mul_right, hP.2.tsum_eq] at this
          linarith
      have lin : ∀ (c : ι → ℝ) (K : ℝ), (∀ i, |c i| ≤ K) → ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex,
          ∀ a b' : ℝ, ∑' i, (a • P + b' • Q) i * c i = a * ∑' i, P i * c i + b' * ∑' i, Q i * c i := by
        intro c K hc P hP Q hQ a b'
        have h1 := summ c K hc P hP
        have h2 := summ c K hc Q hQ
        calc ∑' i, (a • P + b' • Q) i * c i = ∑' i, (a * (P i * c i) + b' * (Q i * c i)) := by
              congr 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          _ = _ := by rw [(h1.mul_left a).tsum_add (h2.mul_left b'), tsum_mul_left, tsum_mul_left]
      have Pm_le : ∀ j i, M.Pm j i ≤ 1 := fun j i =>
        le_hasSum (hM.Pm_row j) i (fun k _ => hM.Pm_nonneg j k)
      have Pm_abs : ∀ i j, |M.Pm j i| ≤ 1 := fun i j => by
        rw [abs_of_nonneg (hM.Pm_nonneg j i)]; exact Pm_le j i
      have e_mem : ∀ i, M.e i ∈ M.simplex := fun i => ⟨hM.Pm_nonneg i, hM.Pm_row i⟩
      have T_mem : ∀ P ∈ M.simplex, M.T P ∈ M.simplex := by
        intro P hP
        refine ⟨fun i => tsum_nonneg (fun j => mul_nonneg (hP.1 j) (hM.Pm_nonneg j i)), ?_⟩
        let F : ι × ι → ℝ := fun x => P x.1 * M.Pm x.1 x.2
        have hF0 : 0 ≤ F := fun x => mul_nonneg (hP.1 _) (hM.Pm_nonneg _ _)
        have hrow : ∀ j, ∑' i, F (j, i) = P j := fun j => by
          show ∑' i, P j * M.Pm j i = P j
          rw [tsum_mul_left, (hM.Pm_row j).tsum_eq, mul_one]
        have hFs : Summable F := (summable_prod_of_nonneg hF0).2
          ⟨fun j => (hM.Pm_row j).summable.mul_left (P j), by simp_rw [hrow]; exact hP.2.summable⟩
        have hF1 : HasSum F 1 := by
          have := hFs.hasSum
          rw [hFs.tsum_prod] at this
          simp_rw [hrow] at this
          rwa [hP.2.tsum_eq] at this
        have hG : HasSum (fun x : ι × ι => F x.swap) 1 :=
          (Equiv.prodComm ι ι).hasSum_iff.2 hF1
        exact hG.prod_fiberwise (fun i => (summ (fun j => M.Pm j i) 1 (Pm_abs i) P hP).hasSum)
      have T_lin : ∀ P ∈ M.simplex, ∀ Q ∈ M.simplex, ∀ a c : ℝ,
          M.T (a • P + c • Q) = a • M.T P + c • M.T Q := by
        intro P hP Q hQ a c
        funext i
        show ∑' j, (a • P + c • Q) j * M.Pm j i = a * M.T P i + c * M.T Q i
        exact lin (fun j => M.Pm j i) 1 (Pm_abs i) P hP Q hQ a c
      obtain ⟨B, hB⟩ := hM.costs_bdd
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB M.i₀).1
      have limconc : ∀ (g : ℕ → (ι → ℝ) → ℝ) (h : (ι → ℝ) → ℝ),
          (∀ n, ConcaveOn ℝ M.simplex (g n)) →
          (∀ P ∈ M.simplex, Filter.Tendsto (fun n => g n P) Filter.atTop (nhds (h P))) →
          ConcaveOn ℝ M.simplex h := by
        intro g h hg hlim
        refine ⟨hconv, fun P hP Q hQ a c ha hc hac => ?_⟩
        exact le_of_tendsto_of_tendsto' (((hlim P hP).const_smul a).add ((hlim Q hQ).const_smul c))
          (hlim _ (hconv hP hQ ha hc hac)) (fun n => (hg n).2 hP hQ ha hc hac)
      have min3 : ∀ x y z d : ℝ, |x| ≤ d → |y| ≤ d → |z| ≤ d → |min x (min y z)| ≤ d := by
        intro x y z d hx hy hz
        rw [abs_le] at *
        constructor
        · exact le_min hx.1 (le_min hy.1 hz.1)
        · exact (min_le_left _ _).trans hx.2
      have diff3 : ∀ x y z x' y' z' d : ℝ, |x - x'| ≤ d → |y - y'| ≤ d → |z - z'| ≤ d →
          |min x (min y z) - min x' (min y' z')| ≤ d := fun x y z x' y' z' d hx hy hz =>
        (abs_min_sub_min_le_max _ _ _ _).trans
          (max_le hx ((abs_min_sub_min_le_max _ _ _ _).trans (max_le hy hz)))
      have mincomb : ∀ a c x y z x' y' z' X Y Z : ℝ, 0 ≤ a → 0 ≤ c → a * x + c * x' ≤ X →
          a * y + c * y' ≤ Y → a * z + c * z' ≤ Z →
          a * min x (min y z) + c * min x' (min y' z') ≤ min X (min Y Z) := by
        intro a c x y z x' y' z' X Y Z ha hc h1 h2 h3
        have e1 := min_le_left x (min y z)
        have e2 : min x (min y z) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
        have e3 : min x (min y z) ≤ z := (min_le_right _ _).trans (min_le_right _ _)
        have f1 := min_le_left x' (min y' z')
        have f2 : min x' (min y' z') ≤ y' := (min_le_right _ _).trans (min_le_left _ _)
        have f3 : min x' (min y' z') ≤ z' := (min_le_right _ _).trans (min_le_right _ _)
        refine le_min ?_ (le_min ?_ ?_)
        · have := mul_le_mul_of_nonneg_left e1 ha
          have := mul_le_mul_of_nonneg_left f1 hc
          linarith
        · have := mul_le_mul_of_nonneg_left e2 ha
          have := mul_le_mul_of_nonneg_left f2 hc
          linarith
        · have := mul_le_mul_of_nonneg_left e3 ha
          have := mul_le_mul_of_nonneg_left f3 hc
          linarith
      have key : ∀ b : ℝ, 0 ≤ b → b < 1 → ConcaveOn ℝ M.simplex (withDiscount M b).Vβ := by
        intro b hb0 hb1
        set N := withDiscount M b with hN
        have unf : ∀ n P, N.valueIter (n+1) P =
            min ((∑' i, P i * M.C i) + b * N.valueIter n (M.T P))
              (min ((∑' i, P i * M.I i) + b * ∑' i, P i * N.valueIter n (M.e i))
                ((∑' i, P i * M.R i) + b * N.valueIter n (M.e M.i₀))) := fun n P => rfl
        have v0 : ∀ P, N.valueIter 0 P = 0 := fun P => rfl
        have vbnd : ∀ n : ℕ, ∀ P ∈ M.simplex, |N.valueIter n P| ≤ n * B := by
          intro n
          induction n with
          | zero => intro P _; simp [v0]
          | succ n ih =>
            intro P hP
            have comb : ∀ x y : ℝ, |x| ≤ B → |y| ≤ n * B → |x + b * y| ≤ ((n + 1 : ℕ) : ℝ) * B := by
              intro x y hx hy
              have h1 := abs_add_le x (b * y)
              rw [abs_mul, abs_of_nonneg hb0] at h1
              have : b * |y| ≤ n * B := by nlinarith [abs_nonneg y]
              push_cast
              linarith
            rw [unf]
            exact min3 _ _ _ _ (comb _ _ (bnd _ _ (fun i => (hB i).1) P hP) (ih _ (T_mem P hP)))
              (comb _ _ (bnd _ _ (fun i => (hB i).2.1) P hP) (bnd _ _ (fun i => ih _ (e_mem i)) P hP))
              (comb _ _ (bnd _ _ (fun i => (hB i).2.2) P hP) (ih _ (e_mem _)))
        have vdiff : ∀ n : ℕ, ∀ P ∈ M.simplex, |N.valueIter (n+1) P - N.valueIter n P| ≤ B * b ^ n := by
          intro n
          induction n with
          | zero =>
            intro P hP
            have := vbnd 1 P hP
            rw [v0, sub_zero, pow_zero, mul_one]
            simpa using this
          | succ n ih =>
            intro P hP
            have scal : ∀ c u u' : ℝ, |u - u'| ≤ B * b ^ n →
                |(c + b * u) - (c + b * u')| ≤ B * b ^ (n + 1) := by
              intro c u u' h
              have : (c + b * u) - (c + b * u') = b * (u - u') := by ring
              rw [this, abs_mul, abs_of_nonneg hb0]
              calc b * |u - u'| ≤ b * (B * b ^ n) := mul_le_mul_of_nonneg_left h hb0
                _ = B * b ^ (n + 1) := by ring
            have hs : ∑' i, P i * N.valueIter (n+1) (M.e i) - ∑' i, P i * N.valueIter n (M.e i) =
                ∑' i, P i * (N.valueIter (n+1) (M.e i) - N.valueIter n (M.e i)) := by
              rw [← Summable.tsum_sub (summ _ _ (fun i => vbnd (n+1) _ (e_mem i)) P hP)
                (summ _ _ (fun i => vbnd n _ (e_mem i)) P hP)]
              congr 1; funext i; ring
            rw [unf (n+1) P, unf n P]
            refine diff3 _ _ _ _ _ _ _ (scal _ _ _ (ih _ (T_mem P hP))) (scal _ _ _ ?_)
              (scal _ _ _ (ih _ (e_mem _)))
            rw [hs]
            exact bnd _ _ (fun i => ih _ (e_mem i)) P hP
        have vconc : ∀ n : ℕ, ConcaveOn ℝ M.simplex (N.valueIter n) := by
          intro n
          induction n with
          | zero => exact concaveOn_const (0 : ℝ) hconv
          | succ n ih =>
            refine ⟨hconv, ?_⟩
            intro P hP Q hQ a c ha hc hac
            simp only [smul_eq_mul]
            rw [unf n P, unf n Q, unf n (a • P + c • Q)]
            have hT := T_lin P hP Q hQ a c
            have hV := ih.2 (T_mem P hP) (T_mem Q hQ) ha hc hac
            simp only [smul_eq_mul] at hV
            have l1 := lin M.C B (fun i => (hB i).1) P hP Q hQ a c
            have l2 := lin M.I B (fun i => (hB i).2.1) P hP Q hQ a c
            have l3 := lin M.R B (fun i => (hB i).2.2) P hP Q hQ a c
            have l4 := lin (fun i => N.valueIter n (M.e i)) _ (fun i => vbnd n _ (e_mem i)) P hP Q hQ a c
            apply mincomb _ _ _ _ _ _ _ _ _ _ _ ha hc
            · rw [l1, hT]
              have := mul_le_mul_of_nonneg_left hV hb0
              nlinarith
            · rw [l2, l4]; ring_nf; exact le_rfl
            · rw [l3]
              have : a * (∑' i, P i * M.R i + b * N.valueIter n (M.e M.i₀)) +
                  c * (∑' i, Q i * M.R i + b * N.valueIter n (M.e M.i₀)) =
                  a * ∑' i, P i * M.R i + c * ∑' i, Q i * M.R i +
                    (a + c) * (b * N.valueIter n (M.e M.i₀)) := by ring
              rw [this, hac, one_mul]
        have vlim : ∀ P ∈ M.simplex,
            Filter.Tendsto (fun n => N.valueIter n P) Filter.atTop (nhds (N.Vβ P)) := by
          intro P hP
          have hc : CauchySeq (fun n => N.valueIter n P) :=
            cauchySeq_of_le_geometric b B hb1 (fun n => by
              rw [Real.dist_eq, abs_sub_comm]; exact vdiff n P hP)
          exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
        exact limconc _ _ vconc vlim
      obtain ⟨βs, hβ, -, hlim⟩ := hf
      refine limconc (fun r P => relValue M P₀ (βs r) P) f (fun r => ?_) hlim
      have hk := key (βs r) (hβ r).1.le (hβ r).2
      refine ⟨hconv, fun P hP Q hQ a c ha hc hac => ?_⟩
      have h := hk.2 hP hQ ha hc hac
      simp only [relValue, smul_eq_mul] at h ⊢
      have e : ∀ x y k : ℝ, a * (x - k) + c * (y - k) = a * x + c * y - (a + c) * k := by
        intro x y k; ring
      rw [e, hac]
      linarith
