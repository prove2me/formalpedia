-- Prove2me | solution 1 for ALAVI.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:38:01.38352+00:00
-- url     : https://prove2.me/submissions/fc266085-643b-4ec8-a0db-9ff464504562

import Mathlib
import Definitions.hex_e1.hex_be.Def_GoldenRatioVI_Fixed_solutionSet
import Definitions.hex_ff.hex_83.Def_CalamaiMore_Convergence_proj
import Definitions.hex_65.hex_91.Def_ALAVI_Standing
import Definitions.hex_f5.hex_bb.Def_ALAVI_Params
import Definitions.hex_3f.hex_b1.Def_ALAVI_IsALAVIRun
import Definitions.hex_15.hex_2f.Def_ALAVI_Supplement_Psi

open ALAVI
open ALAVI.Supplement

/-- **Theorem 3 (O(1/k) ergodic convergence rate).** Under the setting of Lemma 4.1
(Assumption A (H2)–(H5) and `(√5 - 1)/2 ≤ η < 1`, `0 < γ < 1/τ`,
`0 < α ≤ 1/(2(γτ² + L + τ)η)`), with `G` monotone on `U`, for a run `{(vᵏ, uᵏ, pᵏ)}` of ALAVI
started at `u¹ ∈ U ∩ dom J`, and the averages `ũ_t = (1/t) ∑_{k=1}^t uᵏ`,
`p̃_t = (1/t) ∑_{k=1}^t qᵏ`: for every radius `r > 0` there is `ρ̃ > 0` such that, for every
integer `t ≥ 1`, `ũ_t ∈ dom J` and
`ψ(ũ_t, p̃_t) = max_{(ζ, λ) ∈ (U ∩ B_u(r)) × (C* ∩ B_p(r))} Ψ(ũ_t, p̃_t, ζ, λ) ≤ ρ̃ / t`.

Zhao, Zhu & Zhang, arXiv:2306.01214v1, Theorem 3, p.22 (Ψ, ψ, ũ_t, p̃_t and r: §5.3, pp.20–21;
monotone: Definition 3, p.8).

Formalization Notes: the bound on `ψ` is stated pointwise, `Ψ(ũ_t, p̃_t, ζ, λ) ≤ ρ̃/t` for every
`ζ ∈ U ∩ dom J` with `‖ζ‖ ≤ r` and every `λ ∈ C*` with `‖λ‖ ≤ r` (closed balls centred at `0`),
which is equivalent to the bound on the maximum; points `ζ ∉ dom J` are omitted because
`Ψ = -∞` there. The paper's `r = (2γτ + 1)r̃` is one positive radius; the statement holds for
every `r > 0`, with `ρ̃` depending on `r` and on the run but not on `t`, `ζ` or `λ`.
`u¹ ∈ U ∩ dom J` is added: ALAVI's input allows any `u¹ ∈ ℝⁿ`, but `u¹` enters `ũ_t`, and for
`u¹ ∉ dom J` (or `u¹ ∉ U`) the averages can stay outside `dom J` for every `t`, so no `ρ̃`
exists. Monotonicity is the published `GoldenRatioVI.Fixed.IsMonotoneOperatorOn G U`,
`⟨G(u) - G(v), u - v⟩ ≥ 0` for `u, v ∈ U`. Assumption B is not assumed. The dual average uses
`qᵏ = Π(pᵏ + γΘ(uᵏ))`, as printed. -/
theorem solution {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set E) (C : ProperCone ℝ F) (G : E → E) (J : E → EReal) (Θ : E → F) (L τ η α γ : ℝ)
    (v u : ℕ → E) (p q : ℕ → F)
    (hA : Standing U C G J Θ L τ) (hP : Params η α γ L τ)
    (hrun : IsALAVIRun U C G J Θ η α γ v u p q)
    (hG : GoldenRatioVI.Fixed.IsMonotoneOperatorOn G U)
    (hu1 : u 1 ∈ U) (hu1J : u 1 ∈ GoldenRatioVI.Fixed.effDom J) :
    ∀ r : ℝ, 0 < r → ∃ ρt : ℝ, 0 < ρt ∧ ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, u k ∈ GoldenRatioVI.Fixed.effDom J ∧
      ∀ ζ ∈ U, ζ ∈ GoldenRatioVI.Fixed.effDom J → ‖ζ‖ ≤ r →
        ∀ b ∈ ProperCone.innerDual (C : Set F), ‖b‖ ≤ r →
          Psi G J Θ ((1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, u k)
              ((1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, q k) ζ b ≤ ρt / t := by
                set_option maxHeartbeats 4000000 in
                (
                  obtain ⟨hUc, hUconv, hL, hGL, ⟨hJbot, hJex, hJconv, hJlsc⟩, hΘc, hτ, hΘL⟩ := hA
                  obtain ⟨hη1, hη2, hγ, hγτ, hα, hαle⟩ := hP
                  set K : Set F := (ProperCone.innerDual (C : Set F) : Set F) with hKdef
                  have hKc : Convex ℝ K := (ProperCone.innerDual (C : Set F)).convex
                  have hKcl : IsClosed K := (ProperCone.innerDual (C : Set F)).isClosed
                  have hK0 : (0:F) ∈ K := (ProperCone.innerDual (C : Set F)).zero_mem
                  have hproj : ∀ x : F, CalamaiMore.Convergence.proj K x ∈ K ∧ ∀ b ∈ K,
                      inner ℝ (x - CalamaiMore.Convergence.proj K x) (b - CalamaiMore.Convergence.proj K x) ≤ 0 := by
                    intro x
                    have hbdd : BddBelow (Set.range fun w : K => ‖x - (w : F)‖) := ⟨0, by
                      rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
                    obtain ⟨z, hz, hzeq⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hK0⟩ hKcl.isComplete hKc x
                    have hex : ∃ z ∈ K, ∀ w ∈ K, ‖z - x‖ ≤ ‖w - x‖ := ⟨z, hz, fun w hw => by
                      rw [norm_sub_rev z x, norm_sub_rev w x, hzeq]; exact ciInf_le hbdd ⟨w, hw⟩⟩
                    have hdef : CalamaiMore.Convergence.proj K x = Classical.choose hex := by
                      unfold CalamaiMore.Convergence.proj CalamaiMore.Convergence.nearestPoint; rw [dif_pos hex]
                    obtain ⟨hy, hymin⟩ := Classical.choose_spec hex
                    rw [hdef]
                    refine ⟨hy, ?_⟩
                    have : ‖x - Classical.choose hex‖ = ⨅ w : K, ‖x - (w : F)‖ := by
                      apply le_antisymm
                      · apply le_ciInf; intro w; rw [norm_sub_rev, norm_sub_rev x]; exact hymin w w.2
                      · exact ciInf_le hbdd ⟨_, hy⟩
                    exact (norm_eq_iInf_iff_real_inner_le_zero hKc hy).1 this
                  have hnonexp : ∀ x y : F, ‖CalamaiMore.Convergence.proj K x - CalamaiMore.Convergence.proj K y‖ ≤ ‖x - y‖ := by
                    intro x y
                    obtain ⟨hx1, hx2⟩ := hproj x
                    obtain ⟨hy1, hy2⟩ := hproj y
                    have h1 := hx2 _ hy1
                    have h2 := hy2 _ hx1
                    set a := CalamaiMore.Convergence.proj K x
                    set b := CalamaiMore.Convergence.proj K y
                    have key : ‖a - b‖ ^ 2 ≤ inner ℝ (x - y) (a - b) := by
                      have e1 : inner ℝ (x - a) (b - a) + inner ℝ (y - b) (a - b) = inner ℝ (x - y) (b - a) + ‖a - b‖^2 := by
                        rw [← real_inner_self_eq_norm_sq]
                        simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
                      have e2 : inner ℝ (x - y) (b - a) = - inner ℝ (x - y) (a - b) := by
                        rw [← inner_neg_right, neg_sub]
                      linarith
                    have hc := real_inner_le_norm (x - y) (a - b)
                    rcases (norm_nonneg (a - b)).eq_or_lt with h | h
                    · rw [← h]; exact norm_nonneg _
                    · have hh : ‖a - b‖ * ‖a - b‖ ≤ ‖x - y‖ * ‖a - b‖ := by rw [← sq]; linarith
                      exact le_of_mul_le_mul_right hh h
                  have hJr : ∀ z ∈ GoldenRatioVI.Fixed.effDom J, J z = ((J z).toReal : EReal) :=
                    fun z hz => (EReal.coe_toReal hz (hJbot z)).symm
                  have hJcvx : ∀ x ∈ GoldenRatioVI.Fixed.effDom J, ∀ y ∈ GoldenRatioVI.Fixed.effDom J,
                      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s • x + (1 - s) • y) ∈ GoldenRatioVI.Fixed.effDom J ∧
                        (J (s • x + (1 - s) • y)).toReal ≤ s * (J x).toReal + (1 - s) * (J y).toReal := by
                    intro x hx y hy s hs0 hs1
                    have hmx : (x, (J x).toReal) ∈ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)} := by
                      show J x ≤ _; rw [← hJr x hx]
                    have hmy : (y, (J y).toReal) ∈ {p : E × ℝ | J p.1 ≤ (p.2 : EReal)} := by
                      show J y ≤ _; rw [← hJr y hy]
                    have hm := hJconv hmx hmy hs0 (by linarith : (0:ℝ) ≤ 1 - s) (by ring)
                    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
                      smul_eq_mul] at hm
                    have hdom : (s • x + (1 - s) • y) ∈ GoldenRatioVI.Fixed.effDom J := by
                      show J _ ≠ ⊤
                      intro htop; rw [htop] at hm; exact absurd hm (not_le.2 (EReal.coe_lt_top _))
                    refine ⟨hdom, ?_⟩
                    rw [hJr _ hdom] at hm
                    exact EReal.coe_le_coe_iff.1 hm
                  have hΘcvx : ∀ c ∈ K, ∀ x ∈ U, ∀ y ∈ U, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
                      inner ℝ c (Θ (s • x + (1 - s) • y)) ≤ s * inner ℝ c (Θ x) + (1 - s) * inner ℝ c (Θ y) := by
                    intro c hc x hx y hy s hs0 hs1
                    have h := hΘc x hx y hy s ⟨hs0, hs1⟩
                    have h2 : 0 ≤ inner ℝ (-(Θ (s • x + (1 - s) • y) - s • Θ x - (1 - s) • Θ y)) c :=
                      (ProperCone.mem_innerDual.1 hc) h
                    rw [inner_neg_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
                      real_inner_comm c, real_inner_comm c (Θ x), real_inner_comm c (Θ y)] at h2
                    linarith
                  have hsub : ∀ (g : E) (c : F) (vv x : E), c ∈ K → ALAVI.IsSubproblemSol U J Θ α g c vv x →
                      x ∈ U ∧ x ∈ GoldenRatioVI.Fixed.effDom J ∧ ∀ w ∈ U, w ∈ GoldenRatioVI.Fixed.effDom J →
                        inner ℝ g (x - w) + (J x).toReal - (J w).toReal + inner ℝ c (Θ x - Θ w) ≤
                          1 / α * inner ℝ (x - vv) (w - x) := by
                    intro g c vv x hc ⟨hxU, hxmin⟩
                    have hxJ : x ∈ GoldenRatioVI.Fixed.effDom J := by
                      show J x ≠ ⊤
                      intro htop
                      have h := hxmin (u 1) hu1
                      rw [htop, hJr _ hu1J, EReal.coe_add_top, ← EReal.coe_add] at h
                      exact absurd h (not_le.2 (EReal.coe_lt_top _))
                    refine ⟨hxU, hxJ, ?_⟩
                    intro w hwU hwJ
                    set D := inner ℝ g (x - w) + (J x).toReal - (J w).toReal + inner ℝ c (Θ x - Θ w) -
                          1 / α * inner ℝ (x - vv) (w - x) with hD
                    set N := ‖w - x‖ ^ 2 / (2 * α) with hN
                    have hN0 : 0 ≤ N := by positivity
                    have key : ∀ s : ℝ, 0 < s → s ≤ 1 → D ≤ s * N := by
                      intro s hs0 hs1
                      obtain ⟨hdom, hJs⟩ := hJcvx w hwJ x hxJ s hs0.le hs1
                      have hwsU : s • w + (1 - s) • x ∈ U :=
                        hUconv hwU hxU hs0.le (by linarith) (by ring)
                      have hΘs := hΘcvx c hc w hwU x hxU s hs0.le hs1
                      have hm := hxmin _ hwsU
                      rw [hJr _ hxJ, hJr _ hdom, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
                      have hvec : s • w + (1 - s) • x - vv = (x - vv) + s • (w - x) := by
                        simp only [smul_sub, sub_smul, one_smul]; abel
                      rw [hvec] at hm
                      have hn : ‖(x - vv) + s • (w - x)‖ ^ 2 = ‖x - vv‖ ^ 2 + 2 * s * inner ℝ (x - vv) (w - x) +
                          s ^ 2 * ‖w - x‖ ^ 2 := by
                        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
                      rw [hn] at hm
                      have hg : inner ℝ g (s • w + (1 - s) • x) = s * inner ℝ g w + (1 - s) * inner ℝ g x := by
                        rw [inner_add_right, inner_smul_right, inner_smul_right]
                      rw [hg] at hm
                      rw [inner_sub_right g, inner_sub_right c] at hD
                      have hα2 : 0 < 2 * α := by linarith
                      have e1 : (‖x - vv‖ ^ 2 + 2 * s * inner ℝ (x - vv) (w - x) + s ^ 2 * ‖w - x‖ ^ 2) / (2 * α)
                          = ‖x - vv‖ ^ 2 / (2 * α) + s * (1 / α * inner ℝ (x - vv) (w - x)) + s * (s * N) := by
                        rw [hN]; field_simp
                      rw [e1] at hm
                      have : s * D ≤ s * (s * N) := by
                        rw [hD]; linarith
                      exact le_of_mul_le_mul_left this hs0
                    by_contra hcon
                    push_neg at hcon
                    have hDN : 0 < D + N := by linarith
                    have h1 := key (D / (D + N)) (div_pos (by linarith) hDN) ((div_le_one hDN).2 (by linarith))
                    rw [div_mul_eq_mul_div, le_div_iff₀ hDN] at h1
                    have hD0 : 0 < D := by rw [hD]; linarith
                    linarith [mul_pos hD0 hD0]
                  have hqK : ∀ k, 1 ≤ k → q k ∈ K := by
                    intro k hk; rw [(hrun k hk).2.1]; exact (hproj _).1
                  have hpK : ∀ m, 1 ≤ m → p (m + 1) ∈ K := by
                    intro m hm; rw [(hrun m hm).2.2.2]; exact (hproj _).1
                  have huUJ : ∀ k, 1 ≤ k → u k ∈ U ∧ u k ∈ GoldenRatioVI.Fixed.effDom J := by
                    intro k hk
                    rcases Nat.lt_or_ge k 2 with h | h
                    · obtain rfl : k = 1 := by omega
                      exact ⟨hu1, hu1J⟩
                    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
                      obtain ⟨h1, h2, _⟩ := hsub _ _ _ _ (hqK j (by omega)) (hrun j (by omega)).2.2.1
                      exact ⟨h1, h2⟩
                  have hPk : ∀ k, 1 ≤ k → ∀ w ∈ U, w ∈ GoldenRatioVI.Fixed.effDom J →
                      inner ℝ (G (u k)) (u (k + 1) - w) + (J (u (k + 1))).toReal - (J w).toReal +
                        inner ℝ (q k) (Θ (u (k + 1)) - Θ w) ≤ 1 / α * inner ℝ (u (k + 1) - v k) (w - u (k + 1)) :=
                    fun k hk => (hsub _ _ _ _ (hqK k hk) (hrun k hk).2.2.1).2.2
                  have hvrec : ∀ m, v (m + 1) = (1 - η) • u (m + 1) + η • v m := by
                    intro m; have := (hrun (m + 1) (by omega)).1; simpa using this
                  have hgr : 0 ≤ η ^ 2 + η - 1 := by
                    have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
                    have h5' := Real.sqrt_nonneg 5
                    have hs : Real.sqrt 5 ≤ 2 * η + 1 := by linarith
                    have := mul_le_mul hs hs h5' (by linarith)
                    rw [← sq, h5] at this
                    linarith
                  have hη0 : 0 < η := by
                    have : (1:ℝ) < Real.sqrt 5 := by
                      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
                    linarith
                  have h1η : 0 < 1 - η := by linarith
                  have GR : ∀ w x y z0 : E,
                      1 / α * inner ℝ (x - ((1 - η) • y + η • z0)) (w - x) + 1 / α * inner ℝ (y - z0) (x - y) ≤
                        1 / (2 * α * (1 - η)) * (‖w - ((1 - η) • y + η • z0)‖ ^ 2 -
                          ‖w - ((1 - η) • x + η • ((1 - η) • y + η • z0))‖ ^ 2) - 1 / (2 * α * η) * ‖y - x‖ ^ 2 := by
                    intro w x y z0
                    set z := (1 - η) • y + η • z0 with hz
                    set z' := (1 - η) • x + η • z with hz'
                    have h1 : 2 * inner ℝ (x - z) (w - x) = ‖w - z‖ ^ 2 - ‖w - x‖ ^ 2 - ‖x - z‖ ^ 2 := by
                      rw [show w - z = (w - x) + (x - z) by abel, norm_add_sq_real, real_inner_comm]; ring
                    have h2 : η * inner ℝ (y - z0) (x - y) = inner ℝ (y - z) (x - y) := by
                      rw [show y - z = η • (y - z0) by rw [hz]; simp only [smul_sub, sub_smul, one_smul]; abel,
                        real_inner_smul_left]
                    have h3 : 2 * inner ℝ (y - z) (x - y) = ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖x - y‖ ^ 2 := by
                      rw [show x - z = (x - y) + (y - z) by abel, norm_add_sq_real, real_inner_comm]; ring
                    have h4 : ‖w - z'‖ ^ 2 = (1 - η) * ‖w - x‖ ^ 2 + η * ‖w - z‖ ^ 2 - η * (1 - η) * ‖x - z‖ ^ 2 := by
                      have e : w - z' = (1 - η) • (w - x) + η • (w - z) := by
                        rw [hz']; simp only [smul_sub, sub_smul, one_smul]; abel
                      have e2 : ‖x - z‖ ^ 2 = ‖w - x‖ ^ 2 - 2 * inner ℝ (w - x) (w - z) + ‖w - z‖ ^ 2 := by
                        rw [show x - z = (w - z) - (w - x) by abel, norm_sub_sq_real, real_inner_comm]; ring
                      rw [e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
                        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1η, abs_of_pos hη0, e2]
                      ring
                    have hyx : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
                    rw [hyx, h4]
                    have hI2 : inner ℝ (y - z0) (x - y) = (‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖x - y‖ ^ 2) / (2 * η) := by
                      field_simp; linarith
                    have hI1 : inner ℝ (x - z) (w - x) = (‖w - z‖ ^ 2 - ‖w - x‖ ^ 2 - ‖x - z‖ ^ 2) / 2 := by
                      linarith
                    rw [hI1, hI2]
                    have key : 1 / (2 * α * (1 - η)) * (‖w - z‖ ^ 2 - ((1 - η) * ‖w - x‖ ^ 2 + η * ‖w - z‖ ^ 2 -
                        η * (1 - η) * ‖x - z‖ ^ 2)) - 1 / (2 * α * η) * ‖x - y‖ ^ 2 -
                        (1 / α * ((‖w - z‖ ^ 2 - ‖w - x‖ ^ 2 - ‖x - z‖ ^ 2) / 2) +
                          1 / α * ((‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 - ‖x - y‖ ^ 2) / (2 * η))) =
                        ((η ^ 2 + η - 1) * ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * α * η) := by
                      field_simp; ring
                    have : 0 ≤ ((η ^ 2 + η - 1) * ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) / (2 * α * η) := by
                      apply div_nonneg _ (by positivity)
                      exact add_nonneg (mul_nonneg hgr (sq_nonneg _)) (sq_nonneg _)
                    linarith
                  obtain ⟨Λf, hΛf⟩ : ∃ Λf : ℕ → E → F → ℝ, ∀ m ζ b, Λf m ζ b =
                      1 / (2 * α * (1 - η)) * ‖ζ - v (m + 1)‖ ^ 2 + (γ * τ ^ 2 + L + τ) / 2 * ‖u m - u (m + 1)‖ ^ 2 +
                        1 / (2 * γ) * ‖b - p m‖ ^ 2 := ⟨_, fun _ _ _ => rfl⟩
                  have hΛ0 : ∀ m ζ b, 0 ≤ Λf m ζ b := by
                    intro m ζ b; rw [hΛf]; positivity
                  have step : ∀ m, 1 ≤ m → ∀ ζ ∈ U, ζ ∈ GoldenRatioVI.Fixed.effDom J → ∀ b ∈ K,
                      Psi G J Θ (u (m + 1)) (q (m + 1)) ζ b ≤ Λf m ζ b - Λf (m + 1) ζ b := by
                    intro m hm ζ hζU hζJ b hb
                    obtain ⟨hu0U, hu0J⟩ := huUJ m hm
                    obtain ⟨hu1U, hu1J'⟩ := huUJ (m + 1) (by omega)
                    obtain ⟨hu2U, hu2J⟩ := huUJ (m + 2) (by omega)
                    have hA := hPk (m + 1) (by omega) ζ hζU hζJ
                    have hB := hPk m hm (u (m + 2)) hu2U hu2J
                    have hmono : inner ℝ (G ζ) (u (m + 1) - ζ) ≤ inner ℝ (G (u (m + 1))) (u (m + 1) - ζ) := by
                      have := hG _ hu1U _ hζU
                      rw [inner_sub_left] at this; linarith
                    set U1 := ‖u m - u (m + 1)‖ with hU1
                    set U2 := ‖u (m + 1) - u (m + 2)‖ with hU2
                    set P := ‖p m - p (m + 1)‖ with hPdef
                    have hE1 : inner ℝ (G (u (m + 1)) - G (u m)) (u (m + 1) - u (m + 2)) ≤
                        L / 2 * U1 ^ 2 + L / 2 * U2 ^ 2 := by
                      have h1 := real_inner_le_norm (G (u (m + 1)) - G (u m)) (u (m + 1) - u (m + 2))
                      have h2 := hGL _ hu1U _ hu0U
                      rw [norm_sub_rev (u (m + 1)) (u m)] at h2
                      have h3 : ‖G (u (m + 1)) - G (u m)‖ * U2 ≤ L * U1 * U2 :=
                        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                      linarith [mul_nonneg hL (sq_nonneg (U1 - U2))]
                    have hE2 : inner ℝ (q (m + 1) - q m) (Θ (u (m + 1)) - Θ (u (m + 2))) ≤
                        τ / 2 * P ^ 2 + γ * τ ^ 2 / 2 * U1 ^ 2 + (γ * τ ^ 2 + τ) / 2 * U2 ^ 2 := by
                      have hq1 : ‖q (m + 1) - q m‖ ≤ P + γ * (τ * U1) := by
                        rw [(hrun (m + 1) (by omega)).2.1, (hrun m hm).2.1]
                        refine (hnonexp _ _).trans ?_
                        rw [show p (m + 1) + γ • Θ (u (m + 1)) - (p m + γ • Θ (u m)) =
                          (p (m + 1) - p m) + γ • (Θ (u (m + 1)) - Θ (u m)) by rw [smul_sub]; abel]
                        refine (norm_add_le _ _).trans ?_
                        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, norm_sub_rev (p (m + 1))]
                        have := hΘL _ hu1U _ hu0U
                        rw [norm_sub_rev (u (m + 1)) (u m)] at this
                        have := mul_le_mul_of_nonneg_left this hγ.le
                        linarith
                      have hΘ2 : ‖Θ (u (m + 1)) - Θ (u (m + 2))‖ ≤ τ * U2 := hΘL _ hu1U _ hu2U
                      have h1 := real_inner_le_norm (q (m + 1) - q m) (Θ (u (m + 1)) - Θ (u (m + 2)))
                      have h3 : ‖q (m + 1) - q m‖ * ‖Θ (u (m + 1)) - Θ (u (m + 2))‖ ≤ (P + γ * (τ * U1)) * (τ * U2) :=
                        mul_le_mul hq1 hΘ2 (norm_nonneg _) (by positivity)
                      have hP0 : 0 ≤ P := norm_nonneg _
                      have hU10 : 0 ≤ U1 := norm_nonneg _
                      have hU20 : 0 ≤ U2 := norm_nonneg _
                      linarith [mul_nonneg hτ.le (sq_nonneg (P - U2)),
                        mul_nonneg (mul_nonneg hγ.le (sq_nonneg τ)) (sq_nonneg (U1 - U2))]
                    have hDual : inner ℝ b (Θ (u (m + 1))) - inner ℝ (q (m + 1)) (Θ (u (m + 1))) ≤
                        1 / (2 * γ) * (‖b - p m‖ ^ 2 - ‖b - p (m + 1)‖ ^ 2) - 1 / (2 * γ) * P ^ 2 := by
                      have hD1 := (hproj (p m + γ • Θ (u (m + 1)))).2 b hb
                      rw [← (hrun m hm).2.2.2] at hD1
                      have hD2 := (hproj (p (m + 1) + γ • Θ (u (m + 1)))).2 _ (hpK m hm)
                      rw [← (hrun (m + 1) (by omega)).2.1] at hD2
                      have e1 : p m + γ • Θ (u (m + 1)) - p (m + 1) = (p m - p (m + 1)) + γ • Θ (u (m + 1)) := by abel
                      have e2 : p (m + 1) + γ • Θ (u (m + 1)) - q (m + 1) = (p (m + 1) - q (m + 1)) + γ • Θ (u (m + 1)) := by abel
                      rw [e1, inner_add_left, real_inner_smul_left] at hD1
                      rw [e2, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hD2
                      have hid : ‖b - p m‖ ^ 2 = ‖b - p (m + 1)‖ ^ 2 - 2 * inner ℝ (p m - p (m + 1)) (b - p (m + 1)) + P ^ 2 := by
                        rw [show b - p m = (b - p (m + 1)) - (p m - p (m + 1)) by abel, norm_sub_sq_real, real_inner_comm]
                      have hsplit : inner ℝ (Θ (u (m + 1))) (b - p (m + 1)) + inner ℝ (Θ (u (m + 1))) (p (m + 1) - q (m + 1)) =
                          inner ℝ b (Θ (u (m + 1))) - inner ℝ (q (m + 1)) (Θ (u (m + 1))) := by
                        rw [inner_sub_right, inner_sub_right, real_inner_comm b, real_inner_comm (q (m + 1))]; ring
                      have hX : γ * (inner ℝ b (Θ (u (m + 1))) - inner ℝ (q (m + 1)) (Θ (u (m + 1)))) ≤
                          (‖b - p m‖ ^ 2 - ‖b - p (m + 1)‖ ^ 2 - P ^ 2) / 2 := by
                        rw [← hsplit, mul_add]; linarith [sq_nonneg ‖p (m + 1) - q (m + 1)‖]
                      have : inner ℝ b (Θ (u (m + 1))) - inner ℝ (q (m + 1)) (Θ (u (m + 1))) ≤
                          (‖b - p m‖ ^ 2 - ‖b - p (m + 1)‖ ^ 2 - P ^ 2) / 2 / γ := by
                        rw [le_div_iff₀ hγ]; linarith
                      calc _ ≤ _ := this
                        _ = _ := by ring
                    have hGR := GR ζ (u (m + 2)) (u (m + 1)) (v m)
                    rw [← hvrec m, ← hvrec (m + 1)] at hGR
                    have hM : 0 < γ * τ ^ 2 + L + τ := by have := mul_pos hγ (pow_pos hτ 2); linarith
                    have hcX : (γ * τ ^ 2 + L + τ) * U2 ^ 2 ≤ 1 / (2 * α * η) * U2 ^ 2 := by
                      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                      rw [le_div_iff₀ (mul_pos (mul_pos two_pos hα) hη0)]
                      rw [le_div_iff₀ (mul_pos (mul_pos two_pos hM) hη0)] at hαle
                      linarith
                    have hcP : τ * P ^ 2 ≤ 1 / γ * P ^ 2 := by
                      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                      rw [le_div_iff₀ hγ]; linarith
                    have hcY : 0 ≤ τ * U1 ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
                    rw [hΛf, hΛf]
                    unfold Psi
                    simp only [inner_sub_left, inner_sub_right] at hA hB hE1 hE2 hmono hGR ⊢
                    have e3 : 1 / (2 * γ) * P ^ 2 = 1 / γ * P ^ 2 / 2 := by ring
                    linarith
                  have hdomc : Convex ℝ (GoldenRatioVI.Fixed.effDom J) := by
                    intro x hx y hy a c ha hc hac
                    obtain rfl : c = 1 - a := by linarith
                    exact (hJcvx x hx y hy a ha (by linarith)).1
                  intro r hr
                  have hu2 := huUJ 2 (by norm_num)
                  have hpos1 : 0 ≤ 1 / α * ‖u 2 - v 1‖ * (r + ‖u 2‖) :=
                    mul_nonneg (mul_nonneg (div_nonneg zero_le_one hα.le) (norm_nonneg _)) (by linarith [norm_nonneg (u 2)])
                  have hpos2 : 0 ≤ r * ‖Θ (u 1)‖ := mul_nonneg hr.le (norm_nonneg _)
                  have hpos3 : 0 ≤ 1 / (2 * α * (1 - η)) * (r + ‖v 2‖) ^ 2 :=
                    mul_nonneg (div_nonneg zero_le_one (mul_pos (mul_pos two_pos hα) h1η).le) (sq_nonneg _)
                  have hpos4 : 0 ≤ (γ * τ ^ 2 + L + τ) / 2 * ‖u 1 - u 2‖ ^ 2 :=
                    mul_nonneg (div_nonneg (by have := mul_pos hγ (pow_pos hτ 2); linarith) zero_le_two) (sq_nonneg _)
                  have hpos5 : 0 ≤ 1 / (2 * γ) * (r + ‖p 1‖) ^ 2 :=
                    mul_nonneg (div_nonneg zero_le_one (mul_pos two_pos hγ).le) (sq_nonneg _)
                  have hpos6 := abs_nonneg (inner ℝ (G (u 1)) (u 1 - u 2) + (J (u 1)).toReal - (J (u 2)).toReal -
                      inner ℝ (q 1) (Θ (u 2)))
                  refine ⟨1 + |inner ℝ (G (u 1)) (u 1 - u 2) + (J (u 1)).toReal - (J (u 2)).toReal -
                      inner ℝ (q 1) (Θ (u 2))| + 1 / α * ‖u 2 - v 1‖ * (r + ‖u 2‖) + r * ‖Θ (u 1)‖ +
                      (1 / (2 * α * (1 - η)) * (r + ‖v 2‖) ^ 2 + (γ * τ ^ 2 + L + τ) / 2 * ‖u 1 - u 2‖ ^ 2 +
                        1 / (2 * γ) * (r + ‖p 1‖) ^ 2), by linarith, ?_⟩
                  intro t ht
                  have htpos : (0:ℝ) < t := by exact_mod_cast ht
                  have hw0 : ∀ i ∈ Finset.Icc 1 t, (0:ℝ) ≤ 1 / (t:ℝ) := fun _ _ => by positivity
                  have hw1 : ∑ i ∈ Finset.Icc 1 t, (1 / (t:ℝ)) = 1 := by
                    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp only [Nat.add_sub_cancel]
                    field_simp
                  have hmemS : ∀ i ∈ Finset.Icc 1 t, u i ∈ U ∩ GoldenRatioVI.Fixed.effDom J := by
                    intro i hi; rw [Finset.mem_Icc] at hi; exact huUJ i hi.1
                  have havg : (1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, u k = ∑ k ∈ Finset.Icc 1 t, (1 / (t:ℝ)) • u k :=
                    Finset.smul_sum
                  have hmemavg := (hUconv.inter hdomc).sum_mem hw0 hw1 hmemS
                  rw [← havg] at hmemavg
                  refine ⟨hmemavg.2, ?_⟩
                  intro ζ hζU hζJ hζr b hb hbr
                  -- convexity of f
                  have hf : ConvexOn ℝ (U ∩ GoldenRatioVI.Fixed.effDom J)
                      (fun w => (J w).toReal + inner ℝ b (Θ w)) := by
                    refine ⟨hUconv.inter hdomc, ?_⟩
                    intro x hx y hy a c ha hc hac
                    obtain rfl : c = 1 - a := by linarith
                    have h1 := (hJcvx x hx.2 y hy.2 a ha (by linarith)).2
                    have h2 := hΘcvx b hb x hx.1 y hy.1 a ha (by linarith)
                    simp only [smul_eq_mul]; linarith
                  have hJen := hf.map_sum_le hw0 hw1 hmemS
                  rw [← havg] at hJen
                  simp only [smul_eq_mul, ← Finset.mul_sum] at hJen
                  set c0 := inner ℝ (G ζ) ζ + (J ζ).toReal with hc0
                  have hPsiEq : ∀ x y, Psi G J Θ x y ζ b =
                      inner ℝ (G ζ) x + ((J x).toReal + inner ℝ b (Θ x)) - inner ℝ y (Θ ζ) - c0 := by
                    intro x y; unfold Psi; rw [inner_sub_right, hc0]; ring
                  -- telescoping
                  have htel : ∀ n, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, Psi G J Θ (u k) (q k) ζ b ≤
                      Psi G J Θ (u 1) (q 1) ζ b + Λf 1 ζ b - Λf n ζ b := by
                    intro n hn
                    induction n, hn using Nat.le_induction with
                    | base => simp
                    | succ n hn ih =>
                      rw [Finset.sum_Icc_succ_top (by omega)]
                      have := step n hn ζ hζU hζJ b hb
                      linarith
                  have hT := htel t ht
                  have hΛt := hΛ0 t ζ b
                  -- bound on Psi_1
                  have hPsi1 : Psi G J Θ (u 1) (q 1) ζ b ≤ (inner ℝ (G (u 1)) (u 1 - u 2) + (J (u 1)).toReal -
                      (J (u 2)).toReal - inner ℝ (q 1) (Θ (u 2))) + 1 / α * ‖u 2 - v 1‖ * (r + ‖u 2‖) +
                      r * ‖Θ (u 1)‖ := by
                    have hA := hPk 1 le_rfl ζ hζU hζJ
                    have hmono : inner ℝ (G ζ) (u 1 - ζ) ≤ inner ℝ (G (u 1)) (u 1 - ζ) := by
                      have := hG _ hu1 _ hζU
                      rw [inner_sub_left] at this; linarith
                    have hb1 : inner ℝ b (Θ (u 1)) ≤ r * ‖Θ (u 1)‖ :=
                      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbr (norm_nonneg _))
                    have hi : inner ℝ (u 2 - v 1) (ζ - u 2) ≤ ‖u 2 - v 1‖ * (r + ‖u 2‖) := by
                      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
                      exact (norm_sub_le _ _).trans (by linarith)
                    have hi' : 1 / α * inner ℝ (u 2 - v 1) (ζ - u 2) ≤ 1 / α * ‖u 2 - v 1‖ * (r + ‖u 2‖) := by
                      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi (by positivity)
                    unfold Psi
                    simp only [one_add_one_eq_two] at hA
                    simp only [inner_sub_right] at hA hmono hi' ⊢
                    linarith
                  have hΛ1 : Λf 1 ζ b ≤ 1 / (2 * α * (1 - η)) * (r + ‖v 2‖) ^ 2 +
                      (γ * τ ^ 2 + L + τ) / 2 * ‖u 1 - u 2‖ ^ 2 + 1 / (2 * γ) * (r + ‖p 1‖) ^ 2 := by
                    rw [hΛf]
                    have e1 : ‖ζ - v (1 + 1)‖ ^ 2 ≤ (r + ‖v 2‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
                    have e2 : ‖b - p 1‖ ^ 2 ≤ (r + ‖p 1‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
                    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 / (2 * α * (1 - η)) by positivity)
                    have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 1 / (2 * γ) by positivity)
                    simp only [one_add_one_eq_two] at *
                    linarith
                  -- Jensen for Psi
                  have hsumEq : ∑ k ∈ Finset.Icc 1 t, Psi G J Θ (u k) (q k) ζ b =
                      inner ℝ (G ζ) (∑ k ∈ Finset.Icc 1 t, u k) +
                        ∑ k ∈ Finset.Icc 1 t, ((J (u k)).toReal + inner ℝ b (Θ (u k))) -
                        inner ℝ (∑ k ∈ Finset.Icc 1 t, q k) (Θ ζ) - t * c0 := by
                    simp only [hPsiEq, Finset.sum_sub_distrib, Finset.sum_add_distrib, inner_sum, sum_inner,
                      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                    simp
                  have hmain : Psi G J Θ ((1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, u k)
                      ((1 / (t : ℝ)) • ∑ k ∈ Finset.Icc 1 t, q k) ζ b ≤
                      1 / (t:ℝ) * ∑ k ∈ Finset.Icc 1 t, Psi G J Θ (u k) (q k) ζ b := by
                    rw [hPsiEq, hsumEq, inner_smul_right, inner_smul_left]
                    simp only [RCLike.conj_to_real]
                    have : 1 / (t:ℝ) * (t * c0) = c0 := by field_simp
                    have e5 : 1 / (t:ℝ) * (inner ℝ (G ζ) (∑ k ∈ Finset.Icc 1 t, u k) +
                        ∑ k ∈ Finset.Icc 1 t, ((J (u k)).toReal + inner ℝ b (Θ (u k))) -
                        inner ℝ (∑ k ∈ Finset.Icc 1 t, q k) (Θ ζ) - t * c0) =
                        1 / (t:ℝ) * inner ℝ (G ζ) (∑ k ∈ Finset.Icc 1 t, u k) +
                        1 / (t:ℝ) * ∑ k ∈ Finset.Icc 1 t, ((J (u k)).toReal + inner ℝ b (Θ (u k))) -
                        1 / (t:ℝ) * inner ℝ (∑ k ∈ Finset.Icc 1 t, q k) (Θ ζ) - 1 / (t:ℝ) * (t * c0) := by ring
                    rw [e5, this]
                    linarith
                  refine hmain.trans ?_
                  rw [le_div_iff₀ htpos]
                  have hcanc : (1 / (t:ℝ) * ∑ k ∈ Finset.Icc 1 t, Psi G J Θ (u k) (q k) ζ b) * t =
                      ∑ k ∈ Finset.Icc 1 t, Psi G J Θ (u k) (q k) ζ b := by field_simp
                  rw [hcanc]
                  have habs := le_abs_self (inner ℝ (G (u 1)) (u 1 - u 2) + (J (u 1)).toReal - (J (u 2)).toReal -
                      inner ℝ (q 1) (Θ (u 2)))
                  linarith)
