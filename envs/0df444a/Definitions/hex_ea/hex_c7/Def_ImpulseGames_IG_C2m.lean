-- Prove2me | Definitions.hex_ea.hex_c7.Def_ImpulseGames_IG_C2m
-- name    : ImpulseGames_IG_C2m
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:54:37.863858+00:00
-- url     : https://prove2.me/theorems/eac702ac-f0e0-54e9-84bb-e31333812c25
-- title:
--   Impulse games: mollification and local approximation of value functions
-- statement:
--   Approximation lemmas for the verification theorem of nonzero-sum impulse games (Aïd et al., Theorem 3.3), supporting the Itô/Dynkin step of the proof:
--
--   1. The continuation region $\\{x \\in S : \\mathcal M_i V_i(x) - V_i(x) < 0\\}$ is open when the intervention operator is continuous.
--   2. (Exact local approximation) On the open set where both players continue, a $C^2$ value function agrees near any compact $K$ with a compactly supported $C^2$ function $u$ whose generator satisfies the QVI equation $\\mathcal A u - \\rho u + f = 0$ on $K$.
--   3. (Supersolution approximation) Under the regularity assumptions of the theorem ($V_i$ is $C^2$ off the Lipschitz boundary of the other player's continuation region and $C^1$ across it), for every compact $K$ and $\\varepsilon>0$ there is a compactly supported $C^2$ function $u$, uniformly close to $V_i$ with close gradients on $K$, such that $\\mathcal A u - \\rho u + f \\le \\varepsilon$ on $K$. The proof shows that Lipschitz graphs are Lebesgue-null, that $\\nabla V_i$ is locally Lipschitz by a cone argument, and then mollifies.
--
--   **Formalization Note** Imports the part-1 infrastructure library Def_ImpulseGames_IG_C1.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, arXiv:1605.00039v4, Theorem 3.3 and its proof (Step 1, the generalized Itô formula across ∂D)

import Definitions.hex_bc.hex_a0.Def_ImpulseGames_IG_C1

section
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal Manifold Convolution
open ImpulseGames.Verification

namespace IG.Moll

variable {d k : ℕ}

theorem cutoff {K O : Set (State d)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : State d → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ y ∈ K, χ =ᶠ[𝓝 y] 1) ∧ ∀ x, χ x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨r, hr, hrO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨f, h1, h0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, State d)) (n := 2) hK.isClosed
    (t := thickening r K) (by rw [isOpen_thickening.interior_eq]; exact self_subset_thickening hr K)
  have hsupp : tsupport f ⊆ cthickening r K := by
    refine closure_minimal ?_ isClosed_cthickening
    intro x hx
    by_contra hx'
    exact hx (h0 x (fun h => hx' (thickening_subset_cthickening r K h)))
  refine ⟨f, ?_, ?_, hsupp.trans hrO, ?_, hf⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · exact IsCompact.of_isClosed_subset (hK.cthickening) (isClosed_tsupport _) hsupp
  · intro y hy
    have := h1.filter_mono (nhds_le_nhdsSet hy)
    exact this

theorem contRegion_isOpen' (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player) :
    IsOpen (contRegion G V δ i) := by
  have hS : IsOpen G.S := hG.2.1
  have hδc : ContinuousOn (δ i) G.S := (hV i).2.1
  have hδZ : ∀ y ∈ G.S, δ i y ∈ G.Z i := fun y hy => ((hV i).1.2 y hy).1
  have hVc : ContinuousOn (V i) (closure G.S) := (hV i).2.2.2.1.2.2.1
  have hpair : ContinuousOn (fun y => (y, δ i y)) G.S := continuousOn_id.prodMk hδc
  have hmaps : MapsTo (fun y => (y, δ i y)) G.S (G.S ×ˢ G.Z i) :=
    fun y hy => ⟨hy, hδZ y hy⟩
  have hΓ : ContinuousOn (fun y => G.Γ i y (δ i y)) G.S :=
    (hG.2.2.2.1 i).comp hpair hmaps
  have hcost : ContinuousOn (fun y => G.cost i y (δ i y)) G.S :=
    (hG.2.2.2.2.2.2.2.2.1 i).comp hpair hmaps
  have hVΓ : ContinuousOn (fun y => V i (G.Γ i y (δ i y))) G.S :=
    hVc.comp hΓ (fun y hy => subset_closure (hG.2.2.2.2.1 i y hy (δ i y) (hδZ y hy)))
  have hF : ContinuousOn (fun y => interventionOp G V δ i y - V i y) G.S := by
    unfold interventionOp
    exact (hVΓ.add hcost).sub (hVc.mono subset_closure)
  have := hF.isOpen_inter_preimage hS (isOpen_Iio (a := (0:ℝ)))
  convert this using 1
  ext y
  simp [contRegion, mem_inter_iff]

theorem generator_congr {b : State d → State d} {σ : State d → Matrix (Fin d) (Fin k) ℝ}
    {u v : State d → ℝ} {y : State d} (h : u =ᶠ[𝓝 y] v) :
    generator b σ u y = generator b σ v y := by
  have h1 : fderiv ℝ u y = fderiv ℝ v y := h.fderiv_eq
  have h2 : (fun z => fderiv ℝ u z) =ᶠ[𝓝 y] (fun z => fderiv ℝ v z) :=
    h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  have h3 : fderiv ℝ (fun z => fderiv ℝ u z) y = fderiv ℝ (fun z => fderiv ℝ v z) y :=
    h2.fderiv_eq
  simp only [generator, h1, h3]

theorem exact_local_approx' (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player)
    (K : Set (State d)) (hK : IsCompact K)
    (hKO : K ⊆ contRegion G V δ .one ∩ contRegion G V δ .two) :
    ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      ∀ y ∈ K, u y = V i y ∧ generator G.b G.σ u y - G.ρ i * u y + G.f i y = 0 := by
  have hDi : IsOpen (contRegion G V δ i) := contRegion_isOpen' G hG V δ hV i
  have hDo : IsOpen (contRegion G V δ i.other) := contRegion_isOpen' G hG V δ hV i.other
  set O := contRegion G V δ i ∩ contRegion G V δ i.other with hOdef
  have hOo : IsOpen O := hDi.inter hDo
  have hKj : ∀ j : Player, K ⊆ contRegion G V δ j := fun j y hy => by
    cases j
    exacts [(hKO hy).1, (hKO hy).2]
  have hKO' : K ⊆ O := fun y hy => ⟨hKj i hy, hKj _ hy⟩
  have hOsub : O ⊆ contRegion G V δ i.other \ frontier (contRegion G V δ i) := by
    intro y hy
    refine ⟨hy.2, fun hf => ?_⟩
    rw [hDi.frontier_eq] at hf
    exact hf.2 hy.1
  obtain ⟨χ, hχ, hχc, hχO, hχ1, -⟩ := cutoff hK hOo hKO'
  have hV2 : ContDiffOn ℝ 2 (V i) O := (hV i).2.2.2.1.1.mono hOsub
  refine ⟨fun y => χ y * V i y, ?_, hχc.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.mul
        (hV2.contDiffAt (hOo.mem_nhds (hχO hy)))
    · have : (fun y => χ y * V i y) =ᶠ[𝓝 y] fun _ => 0 := by
        have h0 : χ =ᶠ[𝓝 y] 0 := by
          rw [← notMem_tsupport_iff_eventuallyEq] ; exact hy
        exact h0.mono fun z hz => by simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro y hy
    have heq : (fun y => χ y * V i y) =ᶠ[𝓝 y] V i :=
      (hχ1 y hy).mono fun z hz => by simp [hz]
    refine ⟨heq.self_of_nhds, ?_⟩
    rw [generator_congr heq, heq.self_of_nhds]
    have hq := (hV i).2.2.1.2.2.2 y (hOsub (hKO' hy))
    have hneg : interventionOp G V δ i y - V i y < 0 := (hKO' hy).1.2
    rcases max_choice (generator G.b G.σ (V i) y - G.ρ i * V i y + G.f i y)
      (interventionOp G V δ i y - V i y) with h | h
    · rw [h] at hq; exact hq
    · rw [h] at hq; linarith

theorem seg_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F F' : ℝ → E) (C τ0 : ℝ) (hτ0 : τ0 ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn F (Icc 0 1))
    (hd : ∀ τ ∈ Icc (0:ℝ) 1, τ ≠ τ0 → HasDerivAt F (F' τ) τ ∧ ‖F' τ‖ ≤ C) :
    ‖F 1 - F 0‖ ≤ C := by
  have h1 : ‖F τ0 - F 0‖ ≤ C * (τ0 - 0) := by
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f' := F')
      (hF.mono (Icc_subset_Icc le_rfl hτ0.2)) (fun x hx => ?_) (fun x hx => ?_) τ0
      ⟨hτ0.1, le_rfl⟩
    · exact (hd x ⟨hx.1, hx.2.le.trans hτ0.2⟩ hx.2.ne).1.hasDerivWithinAt
    · exact (hd x ⟨hx.1, hx.2.le.trans hτ0.2⟩ hx.2.ne).2

  set G : ℝ → E := fun s => F (1 - s) with hG
  have h2 : ‖G (1 - τ0) - G 0‖ ≤ C * ((1 - τ0) - 0) := by
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f' := fun s => -F' (1 - s))
      ?_ (fun x hx => ?_) (fun x hx => ?_) (1 - τ0) ⟨by linarith [hτ0.2], le_rfl⟩
    · refine hF.comp (continuousOn_const.sub continuousOn_id) ?_
      intro s hs; exact ⟨by linarith [hs.2, hτ0.1], by linarith [hs.1]⟩
    · have hx' : 1 - x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2, hτ0.1], by linarith [hx.1]⟩
      have hne : 1 - x ≠ τ0 := by intro h; linarith [hx.2]
      have := (hd (1 - x) hx' hne).1
      have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1:ℝ)
      have := this.scomp x hc
      simpa [G, Function.comp_def] using this.hasDerivWithinAt
    · have hx' : 1 - x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2, hτ0.1], by linarith [hx.1]⟩
      have hne : 1 - x ≠ τ0 := by intro h; linarith [hx.2]
      simpa using (hd (1 - x) hx' hne).2
  simp only [G, sub_sub_cancel, sub_zero] at h2
  calc ‖F 1 - F 0‖ = ‖(F τ0 - F 0) - (F τ0 - F 1)‖ := by congr 1; abel
    _ ≤ ‖F τ0 - F 0‖ + ‖F τ0 - F 1‖ := norm_sub_le _ _
    _ ≤ C * (τ0 - 0) + C * (1 - τ0) := add_le_add h1 h2
    _ = C := by ring

theorem graph_ball_null (ν : State d) (hν : ‖ν‖ = 1) (g : State d → ℝ) (L : ℝ≥0)
    (hg : LipschitzWith L g) (hgν : ∀ (y : State d) (t : ℝ), g (y + t • ν) = g y)
    (p : State d) (R : ℝ) :
    volume ({y : State d | inner ℝ y ν = g y} ∩ ball p R) = 0 := by
  set A := {y : State d | inner ℝ y ν = g y} ∩ ball p R with hA
  have hAm : MeasurableSet A := by
    refine MeasurableSet.inter ?_ measurableSet_ball
    exact (isClosed_eq (continuous_id.inner continuous_const) hg.continuous).measurableSet
  have hνν : inner ℝ ν ν = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, hν]; norm_num

  let T : ℕ → Set (State d) := fun n => (fun x => x + (-(1 / ((n:ℝ) + 1))) • ν) ⁻¹' A
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    hAm.preimage (measurable_id.add_const _)
  have hTvol : ∀ n, volume (T n) = volume A := fun n =>
    measure_preimage_add_right volume _ A
  have hTdisj : Pairwise (fun m n => Disjoint (T m) (T n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    simp only [T, mem_preimage, hA, mem_inter_iff, mem_setOf_eq] at hxm hxn
    have e1 := hxm.1
    have e2 := hxn.1
    rw [hgν, inner_add_left, inner_smul_left, hνν] at e1 e2
    simp only [RCLike.conj_to_real, mul_one] at e1 e2
    have : (1 / ((m:ℝ) + 1)) = 1 / ((n:ℝ) + 1) := by linarith
    have hmn' : (m:ℝ) = n := by
      have h1 : (0:ℝ) < m + 1 := by positivity
      have h2 : (0:ℝ) < n + 1 := by positivity
      field_simp at this
      linarith
    exact hmn (by exact_mod_cast hmn')
  have hsub : (⋃ n, T n) ⊆ ball p (R + 1) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hb := hn.2
    rw [mem_ball] at hb ⊢
    have hn1 : ‖(-(1 / ((n:ℝ) + 1))) • ν‖ ≤ 1 := by
      rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc dist x p ≤ dist x (x + (-(1 / ((n:ℝ) + 1))) • ν) + dist (x + (-(1 / ((n:ℝ) + 1))) • ν) p :=
          dist_triangle _ _ _
      _ < 1 + R := by
          refine add_lt_add_of_le_of_lt ?_ hb
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hn1
      _ = R + 1 := by ring
  by_contra hne
  have htop : volume (⋃ n, T n) = ⊤ := by
    rw [measure_iUnion hTdisj hTm]
    simp only [hTvol]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hne
  have := (measure_mono hsub).trans_lt (measure_ball_lt_top (μ := volume) (x := p) (r := R + 1))
  rw [htop] at this
  exact lt_irrefl _ this

theorem lipschitzSurface_null {B : Set (State d)} (hB : IsLipschitzSurface B) :
    volume B = 0 := by
  refine measure_null_of_locally_null B fun p hp => ?_
  obtain ⟨U, hU, ν, hν, g, L, hg, hgν, hBU⟩ := hB p hp
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨B ∩ ball p R, inter_mem_nhdsWithin B (ball_mem_nhds p hR), ?_⟩
  refine measure_mono_null ?_ (graph_ball_null ν hν g L hg hgν p R)
  intro y hy
  have : y ∈ B ∩ U := ⟨hy.1, hRU hy.2⟩
  rw [hBU] at this
  exact ⟨this.2, hy.2⟩

theorem seg_steep (V : State d → ℝ) (O B U : Set (State d)) (hO : IsOpen O) (hB : IsClosed B)
    (hV1 : ContDiffOn ℝ 1 V O) (hV2 : ContDiffOn ℝ 2 V (O \ B))
    (ν : State d) (g : State d → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g)
    (hgν : ∀ (y : State d) (t : ℝ), g (y + t • ν) = g y)
    (hBU : B ∩ U = {y | y ∈ U ∧ inner ℝ y ν = g y})
    (P : Set (State d)) (hPU : P ⊆ U) (hPO : P ⊆ O) (M : ℝ)
    (hM : ∀ y ∈ P, y ∉ B → ‖fderiv ℝ (fun z => fderiv ℝ V z) y‖ ≤ M)
    (x0 w : State d) (hseg : ∀ τ ∈ Icc (0:ℝ) 1, x0 + τ • w ∈ P)
    (hsteep : (L:ℝ) * ‖w - (inner ℝ w ν) • ν‖ < |inner ℝ w ν|) :
    ‖fderiv ℝ V (x0 + w) - fderiv ℝ V x0‖ ≤ M * ‖w‖ := by
  set wp := w - (inner ℝ w ν) • ν with hwp
  set phi : ℝ → ℝ := fun τ => inner ℝ (x0 + τ • w) ν - g (x0 + τ • w) with hphi
  have hinj : ∀ τ τ' : ℝ, phi τ = phi τ' → τ = τ' := by
    intro τ τ' h
    by_contra hne
    have hgeq : g (x0 + τ' • w) = g ((x0 + τ • w) + (τ' - τ) • wp) := by
      have : x0 + τ' • w = ((x0 + τ • w) + (τ' - τ) • wp) + ((τ' - τ) * inner ℝ w ν) • ν := by
        simp only [hwp, smul_sub, smul_smul]; module
      rw [this, hgν]
    have hlip : |g ((x0 + τ • w) + (τ' - τ) • wp) - g (x0 + τ • w)| ≤ L * (|τ' - τ| * ‖wp‖) := by
      have := hg.dist_le_mul ((x0 + τ • w) + (τ' - τ) • wp) (x0 + τ • w)
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
      exact this
    have hlin : phi τ' - phi τ = (τ' - τ) * inner ℝ w ν
        - (g ((x0 + τ • w) + (τ' - τ) • wp) - g (x0 + τ • w)) := by
      simp only [hphi, hgeq, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [h, sub_self] at hlin
    have h1 : |τ' - τ| * |inner ℝ w ν| ≤ L * (|τ' - τ| * ‖wp‖) := by
      rw [← abs_mul]
      have : (τ' - τ) * inner ℝ w ν = g ((x0 + τ • w) + (τ' - τ) • wp) - g (x0 + τ • w) := by
        linarith
      rw [this]; exact hlip
    have hpos : 0 < |τ' - τ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have : |inner ℝ w ν| ≤ L * ‖wp‖ := by
      have := h1
      rw [mul_left_comm] at this
      exact le_of_mul_le_mul_left this hpos
    linarith

  have hex : ∃ τ0 ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1, τ ≠ τ0 → x0 + τ • w ∉ B := by
    by_cases h : ∃ τ ∈ Icc (0:ℝ) 1, x0 + τ • w ∈ B
    · obtain ⟨τ0, hτ0, hB0⟩ := h
      refine ⟨τ0, hτ0, fun τ hτ hne hBτ => hne (hinj τ τ0 ?_)⟩
      have e1 : x0 + τ • w ∈ B ∩ U := ⟨hBτ, hPU (hseg τ hτ)⟩
      have e2 : x0 + τ0 • w ∈ B ∩ U := ⟨hB0, hPU (hseg τ0 hτ0)⟩
      rw [hBU] at e1 e2
      simp only [hphi, e1.2, e2.2, sub_self]
    · push Not at h
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun τ hτ _ => h τ hτ⟩
  obtain ⟨τ0, hτ0, hoff⟩ := hex
  have hcont : ContinuousOn (fderiv ℝ V) O := hV1.continuousOn_fderiv_of_isOpen hO le_rfl
  have key := seg_mvt (fun τ => fderiv ℝ V (x0 + τ • w))
    (fun τ => fderiv ℝ (fun z => fderiv ℝ V z) (x0 + τ • w) w) (M * ‖w‖) τ0 hτ0 ?_ ?_
  · simpa using key
  · refine hcont.comp (by fun_prop) ?_
    intro τ hτ; exact hPO (hseg τ hτ)
  · intro τ hτ hne
    have hx : x0 + τ • w ∈ O \ B := ⟨hPO (hseg τ hτ), hoff τ hτ hne⟩
    have hopen : IsOpen (O \ B) := hO.sdiff hB
    have hca : ContDiffAt ℝ 2 V (x0 + τ • w) := hV2.contDiffAt (hopen.mem_nhds hx)
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ V) (x0 + τ • w) := hca.fderiv_right (by norm_num)
    have hdiff : HasFDerivAt (fun z => fderiv ℝ V z)
        (fderiv ℝ (fun z => fderiv ℝ V z) (x0 + τ • w)) (x0 + τ • w) :=
      (hc1.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ => x0 + τ • w) w τ := by
      simpa using ((hasDerivAt_id τ).smul_const w).const_add x0
    refine ⟨hdiff.comp_hasDerivAt τ hline, ?_⟩
    calc ‖fderiv ℝ (fun z => fderiv ℝ V z) (x0 + τ • w) w‖
        ≤ ‖fderiv ℝ (fun z => fderiv ℝ V z) (x0 + τ • w)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM _ (hseg τ hτ) hx.2) (norm_nonneg _)

theorem cone_lip (V : State d → ℝ) (O B U : Set (State d)) (hO : IsOpen O) (hB : IsClosed B)
    (hV1 : ContDiffOn ℝ 1 V O) (hV2 : ContDiffOn ℝ 2 V (O \ B))
    (ν : State d) (hν : ‖ν‖ = 1) (g : State d → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g)
    (hgν : ∀ (y : State d) (t : ℝ), g (y + t • ν) = g y)
    (hBU : B ∩ U = {y | y ∈ U ∧ inner ℝ y ν = g y})
    (p : State d) (R : ℝ) (hRU : ball p R ⊆ U) (hRO : ball p R ⊆ O) (M : ℝ)
    (hM : ∀ y ∈ ball p R, y ∉ B → ‖fderiv ℝ (fun z => fderiv ℝ V z) y‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal (2 * (2 * L + 5) * max M 0)) (fderiv ℝ V)
      (ball p (R / (4 * L + 11))) := by
  set r := R / (4 * (L:ℝ) + 11) with hr
  have hL0 : (0:ℝ) ≤ L := L.2
  have hden : (0:ℝ) < 4 * L + 11 := by linarith
  have hRr : R = (4 * L + 11) * r := by rw [hr]; field_simp
  set M' := max M 0 with hM'
  have hMM : M ≤ M' := le_max_left _ _
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hseg := seg_steep V O B U hO hB hV1 hV2 ν g L hg hgν hBU (ball p R) hRU hRO M hM
  refine LipschitzOnWith.of_dist_le' fun z hz y hy => ?_
  rw [mem_ball] at hz hy
  set s := ‖z - y‖ with hs
  rcases (norm_nonneg (z - y)).eq_or_lt with hs0 | hs0
  · have : z = y := by rw [← sub_eq_zero, ← norm_eq_zero]; exact hs0.symm
    subst this; simp
  set a := inner ℝ (z - y) ν with ha
  set v := (z - y) - a • ν with hv
  set T := |a| + 2 * (L + 1) * s with hT
  set w1 := v + T • ν with hw1
  set w2 := (a - T) • ν with hw2
  have hνν : inner ℝ ν ν = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hva : inner ℝ v ν = 0 := by
    simp only [hv, inner_sub_left, inner_smul_left, hνν, RCLike.conj_to_real, ha]; ring
  have has : |a| ≤ s := by
    have := abs_real_inner_le_norm (z - y) ν
    rw [hν, mul_one] at this; exact this
  have hvs : ‖v‖ ≤ 2 * s := by
    calc ‖v‖ ≤ ‖z - y‖ + ‖a • ν‖ := norm_sub_le _ _
      _ = s + |a| := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
      _ ≤ 2 * s := by linarith
  have hw1n : ‖w1‖ ≤ (2 * L + 5) * s := by
    calc ‖w1‖ ≤ ‖v‖ + ‖T • ν‖ := norm_add_le _ _
      _ = ‖v‖ + T := by
          rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (2 * L + 5) * s := by rw [hT]; nlinarith
  have hw2n : ‖w2‖ ≤ (2 * L + 5) * s := by
    rw [hw2, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonpos (by rw [hT]; nlinarith [le_abs_self a])]
    rw [hT]; nlinarith [neg_abs_le a]
  have hsum : y + w1 + w2 = z := by
    simp only [hw1, hw2, hv]; module

  have hst1 : (L:ℝ) * ‖w1 - (inner ℝ w1 ν) • ν‖ < |inner ℝ w1 ν| := by
    have e : inner ℝ w1 ν = T := by
      simp only [hw1, inner_add_left, inner_smul_left, hva, hνν, RCLike.conj_to_real]; ring
    rw [e, show w1 - T • ν = v by rw [hw1]; abel, abs_of_nonneg (by positivity)]
    have hs0' : 0 < s := hs0
    have := mul_le_mul_of_nonneg_left hvs hL0
    rw [hT]; nlinarith [abs_nonneg a]
  have hst2 : (L:ℝ) * ‖w2 - (inner ℝ w2 ν) • ν‖ < |inner ℝ w2 ν| := by
    have e : inner ℝ w2 ν = a - T := by
      simp only [hw2, inner_smul_left, hνν, RCLike.conj_to_real]; ring
    rw [e, show w2 - (a - T) • ν = 0 by rw [hw2]; abel, norm_zero, mul_zero, abs_pos]
    rw [hT]; nlinarith [le_abs_self a]

  have hc1 : ∀ τ ∈ Icc (0:ℝ) 1, y + τ • w1 ∈ ball p R := by
    intro τ hτ
    rw [mem_ball]
    calc dist (y + τ • w1) p ≤ dist y p + ‖τ • w1‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖y + τ • w1 - p‖ = ‖(y - p) + τ • w1‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < r + (2 * L + 5) * (2 * r) := by
          refine add_lt_add_of_lt_of_le hy ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
          have : s < 2 * r := by
            calc s = dist z y := (dist_eq_norm z y).symm
              _ ≤ dist z p + dist y p := dist_triangle_right _ _ _
              _ < 2 * r := by linarith
          calc τ * ‖w1‖ ≤ 1 * ‖w1‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
            _ ≤ (2 * L + 5) * s := by linarith
            _ ≤ (2 * L + 5) * (2 * r) := by nlinarith
      _ = R := by rw [hRr]; ring
  have hc2 : ∀ τ ∈ Icc (0:ℝ) 1, (y + w1) + τ • w2 ∈ ball p R := by
    intro τ hτ
    have e : (y + w1) + τ • w2 = z - (1 - τ) • w2 := by
      rw [← hsum]; module
    rw [e, mem_ball]
    calc dist (z - (1 - τ) • w2) p ≤ dist z p + ‖(1 - τ) • w2‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖z - (1 - τ) • w2 - p‖ = ‖(z - p) - (1 - τ) • w2‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
      _ < r + (2 * L + 5) * (2 * r) := by
          refine add_lt_add_of_lt_of_le hz ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
          have : s < 2 * r := by
            calc s = dist z y := (dist_eq_norm z y).symm
              _ ≤ dist z p + dist y p := dist_triangle_right _ _ _
              _ < 2 * r := by linarith
          calc (1 - τ) * ‖w2‖ ≤ 1 * ‖w2‖ :=
                mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg _)
            _ ≤ (2 * L + 5) * s := by linarith
            _ ≤ (2 * L + 5) * (2 * r) := by nlinarith
      _ = R := by rw [hRr]; ring
  have e1 := hseg y w1 hc1 hst1
  have e2 := hseg (y + w1) w2 hc2 hst2
  rw [hsum] at e2
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖fderiv ℝ V z - fderiv ℝ V y‖
      ≤ ‖fderiv ℝ V z - fderiv ℝ V (y + w1)‖ + ‖fderiv ℝ V (y + w1) - fderiv ℝ V y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * ‖w2‖ + M * ‖w1‖ := add_le_add e2 e1
    _ ≤ M' * ‖w2‖ + M' * ‖w1‖ := by
        gcongr
    _ ≤ M' * ((2 * L + 5) * s) + M' * ((2 * L + 5) * s) := by gcongr
    _ = 2 * (2 * L + 5) * M' * s := by ring

theorem local_lip (V : State d → ℝ) (O B : Set (State d)) (hO : IsOpen O) (hB : IsClosed B)
    (hV1 : ContDiffOn ℝ 1 V O) (hV2 : ContDiffOn ℝ 2 V (O \ B))
    (hsurf : IsLipschitzSurface B) (N : Set (State d)) (hN : IsOpen N) (hBN : B ⊆ N)
    (hNM : ∀ K ⊆ N, IsCompact K → ∃ M : ℝ, ∀ y ∈ K ∩ (O \ B),
      ‖fderiv ℝ V y‖ ≤ M ∧ ‖fderiv ℝ (fun z => fderiv ℝ V z) y‖ ≤ M)
    (p : State d) (hp : p ∈ O) :
    ∃ R > 0, ∃ C : ℝ≥0, ball p R ⊆ O ∧ LipschitzOnWith C (fderiv ℝ V) (ball p R) := by
  by_cases hpB : p ∈ B
  · obtain ⟨U, hU, ν, hν, g, L, hg, hgν, hBU⟩ := hsurf p hpB
    have hmem : U ∩ N ∩ O ∈ 𝓝 p :=
      inter_mem (inter_mem hU (hN.mem_nhds (hBN hpB))) (hO.mem_nhds hp)
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hmem
    have hcb : closedBall p (ε / 2) ⊆ U ∩ N ∩ O :=
      (closedBall_subset_ball (by linarith)).trans hεs
    obtain ⟨M, hM⟩ := hNM (closedBall p (ε / 2)) (fun x hx => (hcb hx).1.2)
      (isCompact_closedBall p _)
    have hL0 : (0:ℝ) ≤ L := L.2
    refine ⟨ε / 2 / (4 * L + 11), by positivity, _, ?_,
      cone_lip V O B U hO hB hV1 hV2 ν hν g L hg hgν hBU p (ε / 2)
        (fun x hx => (hcb (ball_subset_closedBall hx)).1.1)
        (fun x hx => (hcb (ball_subset_closedBall hx)).2) M
        (fun y hy hyB => (hM y ⟨ball_subset_closedBall hy,
          (hcb (ball_subset_closedBall hy)).2, hyB⟩).2)⟩
    refine (ball_subset_ball ?_).trans (fun x hx => (hcb (ball_subset_closedBall hx)).2)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hca : ContDiffAt ℝ 2 V p := hV2.contDiffAt ((hO.sdiff hB).mem_nhds ⟨hp, hpB⟩)
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ V) p := hca.fderiv_right (by norm_num)
    obtain ⟨C, t, ht, hlip⟩ := hc1.exists_lipschitzOnWith
    obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hO.mem_nhds hp))
    exact ⟨R, hR, C, fun x hx => (hRs hx).2, hlip.mono fun x hx => (hRs hx).1⟩

theorem unif_lip (V : State d → ℝ) (O : Set (State d))
    (hloc : ∀ p ∈ O, ∃ R > 0, ∃ C : ℝ≥0, ball p R ⊆ O ∧ LipschitzOnWith C (fderiv ℝ V) (ball p R))
    (K' : Set (State d)) (hK' : IsCompact K') (hK'O : K' ⊆ O) :
    ∃ ρ > 0, ∃ C : ℝ≥0, ∀ x ∈ K', ball x ρ ⊆ O ∧ LipschitzOnWith C (fderiv ℝ V) (ball x ρ) := by
  choose! R hR C hRO hlip using hloc
  obtain ⟨t, ht⟩ := hK'.elim_finite_subcover (fun p : K' => ball (p : State d) (R p))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hR x (hK'O hx))⟩)
  obtain ⟨ρ, hρ, hρc⟩ := lebesgue_number_lemma_of_metric (c := fun i : t => ball (i.1 : State d) (R i.1))
    hK' (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩)
  refine ⟨ρ, hρ, t.sup (fun i => C i.1), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hρc x hx
  refine ⟨hi.trans (hRO _ (hK'O i.1.2)), ((hlip _ (hK'O i.1.2)).mono hi).weaken ?_⟩
  exact Finset.le_sup (f := fun i : K' => C i.1) i.2

theorem gen_diff_bound (Db : State d →L[ℝ] ℝ) (D2 : State d →L[ℝ] State d →L[ℝ] ℝ)
    (b1 b2 : State d) (a1 a2 : Fin d → Fin d → ℝ) (f1 f2 Vz ρ M1 Cl ε1 : ℝ)
    (hDb : ‖Db‖ ≤ M1) (hD2 : ‖D2‖ ≤ Cl) (hb : ‖b1 - b2‖ ≤ ε1)
    (ha : ∀ p q, |a1 p q - a2 p q| ≤ ε1) (hf : |f1 - f2| ≤ ε1)
    (hA : Db b2 + (1 / 2) * ∑ p : Fin d, ∑ q : Fin d, a2 p q *
        D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) - ρ * Vz + f2 ≤ 0)
    (hε1 : 0 ≤ ε1) (hCl : 0 ≤ Cl) :
    Db b1 + (1 / 2) * ∑ p : Fin d, ∑ q : Fin d, a1 p q *
        D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) - ρ * Vz + f1
      ≤ ε1 * (M1 + d * d * Cl + 1) := by
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans hDb
  have e1 : Db b1 - Db b2 ≤ M1 * ε1 := by
    rw [← map_sub]
    calc Db (b1 - b2) ≤ ‖Db (b1 - b2)‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
      _ ≤ ‖Db‖ * ‖b1 - b2‖ := Db.le_opNorm _
      _ ≤ M1 * ε1 := mul_le_mul hDb hb (norm_nonneg _) hM1
  have hentry : ∀ p q : Fin d,
      |D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ Cl := by
    intro p q
    rw [← Real.norm_eq_abs]
    calc ‖D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)‖
        ≤ ‖D2 (EuclideanSpace.single p 1)‖ * ‖(EuclideanSpace.single q 1 : State d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D2‖ * ‖(EuclideanSpace.single p 1 : State d)‖) *
            ‖(EuclideanSpace.single q 1 : State d)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Cl := by simp [hD2]
  have e2 : ∑ p : Fin d, ∑ q : Fin d, a1 p q *
        D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
      - ∑ p : Fin d, ∑ q : Fin d, a2 p q *
        D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) ≤ d * d * (ε1 * Cl) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ p : Fin d, (∑ q : Fin d, a1 p q *
          D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
        - ∑ q : Fin d, a2 p q * D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        ≤ ∑ p : Fin d, (d * (ε1 * Cl)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← Finset.sum_sub_distrib]
          calc ∑ q : Fin d, (a1 p q * D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
                - a2 p q * D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
              ≤ ∑ q : Fin d, (ε1 * Cl) := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [← sub_mul]
                calc (a1 p q - a2 p q) * D2 (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
                    ≤ |(a1 p q - a2 p q) * D2 (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1)| := le_abs_self _
                  _ = |a1 p q - a2 p q| * |D2 (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1)| := abs_mul _ _
                  _ ≤ ε1 * Cl := mul_le_mul (ha p q) (hentry p q) (abs_nonneg _) hε1
            _ = d * (ε1 * Cl) := by simp
      _ = d * d * (ε1 * Cl) := by simp; ring
  have e3 : f1 - f2 ≤ ε1 := (le_abs_self _).trans hf
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have : 0 ≤ (d:ℝ) * d * (ε1 * Cl) := by positivity
  nlinarith

theorem moll_eq_conv (W : State d → ℝ) (φ : ContDiffBump (0 : State d)) :
    (fun x => ∫ t, φ.normed volume t * W (x - t))
      = (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) := by
  funext x
  simp [convolution_def]

theorem moll_hasFDerivAt (W : State d → ℝ) (hW1 : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (φ : ContDiffBump (0 : State d)) (x : State d) :
    HasFDerivAt (fun x => ∫ t, φ.normed volume t * W (x - t))
      (∫ t, φ.normed volume t • fderiv ℝ W (x - t)) x := by
  rw [moll_eq_conv]
  have := hWc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.integrable_normed (μ := volume)).locallyIntegrable hW1 x
  refine this.congr_fderiv ?_
  simp only [convolution_def]
  congr 1

set_option maxHeartbeats 800000 in
theorem moll_fderiv2 (W : State d → ℝ) (hW1 : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (φ : ContDiffBump (0 : State d)) (y : State d) (s : ℝ) (hs : 0 < s) (Cl : ℝ≥0)
    (hlip : ∀ t ∈ ball (0 : State d) φ.rOut, ∀ x ∈ ball y s, ∀ x' ∈ ball y s,
      ‖fderiv ℝ W (x - t) - fderiv ℝ W (x' - t)‖ ≤ Cl * ‖x - x'‖)
    (hdiff : ∀ᵐ t ∂volume, t ∈ ball (0 : State d) φ.rOut →
      DifferentiableAt ℝ (fderiv ℝ W) (y - t)) :
    (∀ v w : State d, Integrable (fun t =>
      φ.normed volume t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) v w)) ∧
    ∀ v w : State d,
      fderiv ℝ (fun z => fderiv ℝ (fun x => ∫ t, φ.normed volume t * W (x - t)) z) y v w
      = ∫ t, φ.normed volume t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) v w := by
  set φn := φ.normed volume with hφn
  have hfd : (fun z => fderiv ℝ (fun x => ∫ t, φn t * W (x - t)) z)
      = fun x => ∫ t, φn t • fderiv ℝ W (x - t) := by
    funext x; exact (moll_hasFDerivAt W hW1 hWc φ x).fderiv
  have hφc : Continuous φn := φ.contDiff_normed (n := 0) |>.continuous
  have hDWc : Continuous (fderiv ℝ W) := hW1.continuous_fderiv one_ne_zero
  have hsupp : ∀ t, φn t ≠ 0 → t ∈ ball (0 : State d) φ.rOut := by
    intro t ht
    have : t ∈ Function.support φn := ht
    rwa [hφn, φ.support_normed_eq] at this
  have hF'm : AEStronglyMeasurable
      (fun t => φn t • fderiv ℝ (fun z => fderiv ℝ W z) (y - t)) volume := by
    borelize (State d →L[ℝ] State d →L[ℝ] ℝ)
    exact hφc.aestronglyMeasurable.smul (((measurable_fderiv ℝ _).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun x t => φn t • fderiv ℝ W (x - t))
    (F' := fun t => φn t • fderiv ℝ (fun z => fderiv ℝ W z) (y - t))
    (bound := fun t => (Cl : ℝ) * φn t) (x₀ := y) (ball_mem_nhds y hs)
    (Eventually.of_forall fun x => (hφc.smul (hDWc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hφc.smul (hDWc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right))
    hF'm
    (Eventually.of_forall fun t => by
      rcases eq_or_ne (φn t) 0 with h0 | h0
      · simp only [h0, zero_smul]
        exact (LipschitzWith.const' (0 : State d →L[ℝ] ℝ)).lipschitzOnWith.weaken bot_le
      · have hφ0 : 0 ≤ φn t := φ.nonneg_normed t
        rw [Real.nnabs_of_nonneg (by positivity)]
        refine LipschitzOnWith.of_dist_le' fun x hx x' hx' => ?_
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]
        calc φn t * ‖fderiv ℝ W (x - t) - fderiv ℝ W (x' - t)‖ ≤ φn t * (Cl * ‖x - x'‖) :=
              mul_le_mul_of_nonneg_left (hlip t (hsupp t h0) x hx x' hx') hφ0
          _ = Cl * φn t * ‖x - x'‖ := by ring)
    ((φ.integrable_normed (μ := volume)).const_mul _)
    (hdiff.mono fun t ht => by
      rcases eq_or_ne (φn t) 0 with h0 | h0
      · simp only [h0, zero_smul]
        exact hasFDerivAt_const _ _
      · have hd := (ht (hsupp t h0)).hasFDerivAt
        have hsub : HasFDerivAt (fun x : State d => x - t) (ContinuousLinearMap.id ℝ _) y :=
          (hasFDerivAt_id y).sub_const t
        have h2 : HasFDerivAt (fun x => fderiv ℝ W (x - t))
            (fderiv ℝ (fun z => fderiv ℝ W z) (y - t)) y := by
          have := hd.comp y hsub
          rwa [ContinuousLinearMap.comp_id] at this
        exact h2.const_smul (φn t))
  have hI := key.1
  have hD := key.2.fderiv
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · simpa using (hI.apply_continuousLinearMap v).apply_continuousLinearMap w
  · rw [hfd, hD, ContinuousLinearMap.integral_apply hI,
      ContinuousLinearMap.integral_apply (hI.apply_continuousLinearMap v)]
    simp

theorem supersolution_approx' (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player)
    (K : Set (State d)) (hK : IsCompact K) (hKO : K ⊆ contRegion G V δ i.other)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      ∀ y ∈ K, |u y - V i y| ≤ ε ∧ generator G.b G.σ u y - G.ρ i * u y + G.f i y ≤ ε := by
  set O := contRegion G V δ i.other with hOdef
  set B := frontier (contRegion G V δ i) with hBdef
  have hO : IsOpen O := contRegion_isOpen' G hG V δ hV i.other
  have hB : IsClosed B := isClosed_frontier
  obtain ⟨hreg2, hreg1, hregc, -⟩ := (hV i).2.2.2.1
  obtain ⟨hsurf, N, hN, hBN, hNM⟩ := (hV i).2.2.2.2
  have hq := (hV i).2.2.1.2.2.2
  have hnull : volume B = 0 := lipschitzSurface_null hsurf
  have hloc := local_lip (V i) O B hO hB hreg1 hreg2 hsurf N hN hBN hNM
  have hOS : O ⊆ G.S := fun y hy => hy.1
  obtain ⟨r0, hr0, hr0O⟩ := hK.exists_cthickening_subset_open hO hKO
  set K3 := cthickening r0 K with hK3def
  have hK3 : IsCompact K3 := hK.cthickening
  obtain ⟨ρ0, hρ0, Cl, hCl⟩ := unif_lip (V i) O hloc K3 hK3 hr0O
  have hD2 : ∀ z ∈ K3, ‖fderiv ℝ (fun z => fderiv ℝ (V i) z) z‖ ≤ Cl := fun z hz =>
    norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds z hρ0) (hCl z hz).2
  have hcontD : ContinuousOn (fderiv ℝ (V i)) O := hreg1.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨M0, hM0⟩ := hK3.exists_bound_of_continuousOn (hcontD.mono hr0O)
  set M1 := max M0 0 with hM1def
  have hM1 : ∀ z ∈ K3, ‖fderiv ℝ (V i) z‖ ≤ M1 := fun z hz => (hM0 z hz).trans (le_max_left _ _)
  have hM10 : 0 ≤ M1 := le_max_right _ _

  obtain ⟨Kb, hb, hσ⟩ := hG.1
  set A : State d → Fin d → Fin d → ℝ := fun y p q => ∑ r : Fin k, G.σ y p r * G.σ y q r with hAdef
  set Θ : State d → State d × ((Fin d → Fin d → ℝ) × (ℝ × ℝ)) :=
    fun y => (G.b y, (A y, (G.f i y, V i y))) with hΘdef
  have hσc : ∀ p r, Continuous (fun y => G.σ y p r) := fun p r => (hσ p r).continuous
  have hAc : Continuous A := continuous_pi fun p => continuous_pi fun q =>
    continuous_finset_sum _ fun r _ => (hσc p r).mul (hσc q r)
  have hK3S : K3 ⊆ G.S := hr0O.trans hOS
  have hΘ : ContinuousOn Θ K3 :=
    hb.continuous.continuousOn.prodMk (hAc.continuousOn.prodMk
      (((hG.2.2.2.2.2.2.1 i).mono hK3S).prodMk (hregc.mono (hK3S.trans subset_closure))))
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hden : 0 < M1 + d * d * Cl + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg hM10 (mul_nonneg (mul_nonneg hd0 hd0) Cl.2)) one_pos
  set ε1 := ε / (M1 + d * d * Cl + 1) with hε1def
  have hε1 : 0 < ε1 := div_pos hε hden
  have hε1ε : ε1 ≤ ε := div_le_self hε.le
    (le_add_of_nonneg_left (add_nonneg hM10 (mul_nonneg (mul_nonneg hd0 hd0) Cl.2)))
  have hε1eq : ε1 * (M1 + d * d * Cl + 1) = ε := by rw [hε1def]; field_simp
  obtain ⟨η, hη, hUC⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK3.uniformContinuousOn_of_continuous hΘ) ε1 hε1
  have hUC' : ∀ x ∈ K3, ∀ y ∈ K3, dist x y < η →
      ‖G.b x - G.b y‖ ≤ ε1 ∧ (∀ p q, |A x p q - A y p q| ≤ ε1) ∧
        |G.f i x - G.f i y| ≤ ε1 ∧ |V i x - V i y| ≤ ε1 := by
    intro x hx y hy hxy
    have h := (hUC x hx y hy hxy).le
    simp only [hΘdef, Prod.dist_eq, max_le_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨by rwa [← dist_eq_norm], fun p q => ?_, by rwa [← Real.dist_eq], by rwa [← Real.dist_eq]⟩
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (A x p) (A y p) q).trans ((dist_le_pi_dist (A x) (A y) p).trans h2)

  set ρ := min (r0 / 2) (min η ρ0) / 2 with hρdef
  have hmin1 : min (r0 / 2) (min η ρ0) ≤ r0 / 2 := min_le_left _ _
  have hmin2 : min (r0 / 2) (min η ρ0) ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : min (r0 / 2) (min η ρ0) ≤ ρ0 := (min_le_right _ _).trans (min_le_right _ _)
  have hminpos : 0 < min (r0 / 2) (min η ρ0) := lt_min (by positivity) (lt_min hη hρ0)
  have hρ : 0 < ρ := by positivity
  have hρr0 : ρ ≤ r0 / 4 := by rw [hρdef]; linarith
  have hρη : ρ < η := by rw [hρdef]; linarith
  have hρρ0 : ρ < ρ0 := by rw [hρdef]; linarith
  let φ : ContDiffBump (0 : State d) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hφr : φ.rOut = ρ := rfl

  obtain ⟨χ, hχ, hχc, hχO, hχ1, -⟩ := cutoff hK3 hO hr0O
  set W : State d → ℝ := fun x => χ x * V i x with hWdef
  have hW1 : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ.contDiffAt.of_le (by norm_num)).mul
        (hreg1.contDiffAt (hO.mem_nhds (hχO hy)))
    · have : W =ᶠ[𝓝 y] fun _ => 0 := by
        have h0 : χ =ᶠ[𝓝 y] 0 := by
          rw [← notMem_tsupport_iff_eventuallyEq]; exact hy
        exact h0.mono fun z hz => by simp [hWdef, hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hWc : HasCompactSupport W := hχc.mul_right
  have hWcont : Continuous W := hW1.continuous
  have hWV : ∀ z ∈ K3, W =ᶠ[𝓝 z] V i := fun z hz =>
    (hχ1 z hz).mono fun x hx => by simp [hWdef, hx]
  have hDWV : ∀ z ∈ K3, fderiv ℝ W z = fderiv ℝ (V i) z := fun z hz => (hWV z hz).fderiv_eq
  have hDWV' : ∀ z ∈ K3, (fun x => fderiv ℝ W x) =ᶠ[𝓝 z] (fun x => fderiv ℝ (V i) x) :=
    fun z hz => (hWV z hz).eventuallyEq_nhds.mono fun x hx => hx.fderiv_eq
  have hD2WV : ∀ z ∈ K3, fderiv ℝ (fun x => fderiv ℝ W x) z
      = fderiv ℝ (fun x => fderiv ℝ (V i) x) z := fun z hz => (hDWV' z hz).fderiv_eq
  set φn := φ.normed volume with hφn
  set u : State d → ℝ := fun x => ∫ t, φn t * W (x - t) with hudef
  have hφc : Continuous φn := (φ.contDiff_normed (n := 0)).continuous
  have hφ0 : ∀ t, 0 ≤ φn t := φ.nonneg_normed
  have hφi : Integrable φn := φ.integrable_normed
  have hφ1 : ∫ t, φn t = 1 := φ.integral_normed
  have hsupp : ∀ t, φn t ≠ 0 → t ∈ ball (0 : State d) ρ := by
    intro t ht
    have : t ∈ Function.support φn := ht
    rwa [hφn, φ.support_normed_eq] at this
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [hudef, hφn, moll_eq_conv]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hWcont.locallyIntegrable
  · rw [hudef, hφn, moll_eq_conv]
    exact φ.hasCompactSupport_normed.convolution _ hWc
  intro y hy
  have hyK3 : y ∈ K3 := self_subset_cthickening K hy
  have hnear : ∀ x, dist x y < r0 → x ∈ K3 := fun x hx =>
    mem_cthickening_of_dist_le x y r0 K hy hx.le
  have hyt : ∀ t ∈ ball (0 : State d) ρ, y - t ∈ K3 ∧ dist y (y - t) < η := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht
    have hd : dist (y - t) y = ‖t‖ := by rw [dist_eq_norm]; simp
    refine ⟨hnear _ (by rw [hd]; linarith), ?_⟩
    rw [dist_comm, hd]; linarith
  constructor
  · 
    have hconv := φ.dist_normed_convolution_le (μ := volume) (g := W) (x₀ := y) (ε := ε)
      hWcont.aestronglyMeasurable (by
        intro x hx
        rw [hφr] at hx
        have hxK : x ∈ K3 := hnear x (by rw [mem_ball] at hx; linarith)
        rw [(hWV x hxK).self_of_nhds, (hWV y hyK3).self_of_nhds, Real.dist_eq]
        exact (hUC' x hxK y hyK3 (by rw [mem_ball] at hx; linarith)).2.2.2.trans hε1ε)
    have e : u y = (φn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) y := by
      rw [hudef, hφn, moll_eq_conv]
    rw [e, ← (hWV y hyK3).self_of_nhds, ← Real.dist_eq]
    exact hconv
  · 
    set s := min ρ0 (r0 / 2) / 2 with hsdef
    have hs : 0 < s := by positivity
    have hsρ0 : s < ρ0 := by
      have := min_le_left ρ0 (r0 / 2); rw [hsdef]; linarith
    have hsr0 : s ≤ r0 / 4 := by
      have := min_le_right ρ0 (r0 / 2); rw [hsdef]; linarith
    have hlip : ∀ t ∈ ball (0 : State d) φ.rOut, ∀ x ∈ ball y s, ∀ x' ∈ ball y s,
        ‖fderiv ℝ W (x - t) - fderiv ℝ W (x' - t)‖ ≤ Cl * ‖x - x'‖ := by
      intro t ht x hx x' hx'
      rw [hφr] at ht
      obtain ⟨hyt1, -⟩ := hyt t ht
      rw [mem_ball, dist_zero_right] at ht
      rw [mem_ball] at hx hx'
      have hxK : ∀ x'' : State d, dist x'' y < s → x'' - t ∈ K3 := by
        intro x'' h''
        refine hnear _ ?_
        calc dist (x'' - t) y ≤ dist (x'' - t) x'' + dist x'' y := dist_triangle _ _ _
          _ = ‖t‖ + dist x'' y := by rw [dist_eq_norm]; simp
          _ < r0 := by linarith
      have hb1 : ∀ x'' : State d, dist x'' y < s → x'' - t ∈ ball (y - t) ρ0 := by
        intro x'' h''
        rw [mem_ball, dist_eq_norm]
        calc ‖x'' - t - (y - t)‖ = dist x'' y := by rw [dist_eq_norm]; congr 1; abel
          _ < ρ0 := by linarith
      rw [hDWV _ (hxK x hx), hDWV _ (hxK x' hx'), ← dist_eq_norm]
      have := (hCl (y - t) hyt1).2.dist_le_mul (x - t) (hb1 x hx) (x' - t) (hb1 x' hx')
      calc dist (fderiv ℝ (V i) (x - t)) (fderiv ℝ (V i) (x' - t))
          ≤ Cl * dist (x - t) (x' - t) := this
        _ = Cl * ‖x - x'‖ := by rw [dist_eq_norm]; congr 2; abel
    have hae : ∀ᵐ t ∂volume, y - t ∉ B := by
      have h0 : volume ((fun t => y - t) ⁻¹' B) = 0 :=
        (volume.measurePreserving_sub_left y).quasiMeasurePreserving.preimage_null hnull
      exact (measure_eq_zero_iff_ae_notMem.mp h0).mono fun t ht => ht
    have hdiff : ∀ᵐ t ∂volume, t ∈ ball (0 : State d) φ.rOut →
        DifferentiableAt ℝ (fderiv ℝ W) (y - t) := by
      refine hae.mono fun t htB ht => ?_
      rw [hφr] at ht
      have hz := (hyt t ht).1
      have hzO : y - t ∈ O \ B := ⟨hr0O hz, htB⟩
      have hca : ContDiffAt ℝ 2 (V i) (y - t) := hreg2.contDiffAt ((hO.sdiff hB).mem_nhds hzO)
      have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (V i)) (y - t) := hca.fderiv_right (by norm_num)
      exact (hc1.differentiableAt one_ne_zero).congr_of_eventuallyEq (hDWV' _ hz)
    obtain ⟨hint0, hD2u0⟩ := moll_fderiv2 W hW1 hWc φ y s hs Cl hlip hdiff
    have hD2u : ∀ v w : State d, fderiv ℝ (fun z => fderiv ℝ u z) y v w
        = ∫ t, φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) v w := hD2u0
    have hDu : fderiv ℝ u y = ∫ t, φn t • fderiv ℝ W (y - t) :=
      (moll_hasFDerivAt W hW1 hWc φ y).fderiv
    have hDWc : Continuous (fderiv ℝ W) := hW1.continuous_fderiv one_ne_zero
    have hI1 : Integrable (fun t => φn t • fderiv ℝ W (y - t)) :=
      (hφc.smul (hDWc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.smul_right)
    have hIC : Integrable (fun t => φn t * W (y - t)) :=
      (hφc.mul (hWcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
    set e : Fin d → State d := fun p => EuclideanSpace.single p 1 with hedef
    have hIA : Integrable (fun t => φn t * fderiv ℝ W (y - t) (G.b y)) := by
      simpa using hI1.apply_continuousLinearMap (G.b y)
    have hID : ∀ p q, Integrable (fun t =>
        φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)) :=
      fun p q => hint0 (e p) (e q)

    have hgen : generator G.b G.σ u y - G.ρ i * u y + G.f i y
        = (∫ t, φn t * fderiv ℝ W (y - t) (G.b y))
          + (1 / 2) * ∑ p : Fin d, ∑ q : Fin d, A y p q *
              (∫ t, φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q))
          - G.ρ i * (∫ t, φn t * W (y - t)) + G.f i y * ∫ t, φn t := by
      rw [hφ1, mul_one]
      simp only [generator]
      rw [hDu, ContinuousLinearMap.integral_apply hI1,
        show u y = ∫ t, φn t * W (y - t) from rfl]
      simp only [hD2u, ContinuousLinearMap.smul_apply, smul_eq_mul, hedef, hAdef]

    set stuff : State d → ℝ := fun t => fderiv ℝ W (y - t) (G.b y)
        + (1 / 2) * ∑ p : Fin d, ∑ q : Fin d, A y p q *
            fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)
        - G.ρ i * W (y - t) + G.f i y with hstuff
    have hpt : ∀ t, φn t * stuff t = φn t * fderiv ℝ W (y - t) (G.b y)
        + (1 / 2) * (∑ p : Fin d, ∑ q : Fin d, A y p q *
            (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)))
        - G.ρ i * (φn t * W (y - t)) + G.f i y * φn t := by
      intro t
      have hsum : φn t * ∑ p : Fin d, ∑ q : Fin d, A y p q *
            fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)
          = ∑ p : Fin d, ∑ q : Fin d, A y p q *
            (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      simp only [hstuff]
      linear_combination (1 / 2 : ℝ) * hsum
    have hIS : Integrable (fun t => ∑ p : Fin d, ∑ q : Fin d, A y p q *
        (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q))) :=
      integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => (hID p q).const_mul _
    have hI_a : Integrable (fun t => φn t * fderiv ℝ W (y - t) (G.b y)
        + (1 / 2) * (∑ p : Fin d, ∑ q : Fin d, A y p q *
            (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)))) :=
      hIA.add (hIS.const_mul _)
    have hI_b : Integrable (fun t => φn t * fderiv ℝ W (y - t) (G.b y)
        + (1 / 2) * (∑ p : Fin d, ∑ q : Fin d, A y p q *
            (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q)))
        - G.ρ i * (φn t * W (y - t))) :=
      hI_a.sub (hIC.const_mul _)
    have hS : ∫ t, ∑ p : Fin d, ∑ q : Fin d, A y p q *
          (φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q))
        = ∑ p : Fin d, ∑ q : Fin d, A y p q *
          ∫ t, φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q) := by
      rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => (hID p q).const_mul _]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finset_sum _ fun q _ => (hID p q).const_mul _]
      exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _
    have hint_eq : ∫ t, φn t * stuff t
        = (∫ t, φn t * fderiv ℝ W (y - t) (G.b y))
          + (1 / 2) * ∑ p : Fin d, ∑ q : Fin d, A y p q *
              (∫ t, φn t * fderiv ℝ (fun z => fderiv ℝ W z) (y - t) (e p) (e q))
          - G.ρ i * (∫ t, φn t * W (y - t)) + G.f i y * ∫ t, φn t := by
      simp_rw [hpt]
      rw [integral_add hI_b (hφi.const_mul _), integral_sub hI_a (hIC.const_mul _),
        integral_add hIA (hIS.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, hS]

    have hbound : ∀ᵐ t ∂volume, φn t * stuff t ≤ ε * φn t := by
      refine hae.mono fun t htB => ?_
      rcases eq_or_ne (φn t) 0 with h0 | h0
      · rw [h0]; simp
      have ht := hsupp t h0
      obtain ⟨hz, hdist⟩ := hyt t ht
      have hzO : y - t ∈ O \ B := ⟨hr0O hz, htB⟩
      obtain ⟨hb', ha', hf', -⟩ := hUC' y hyK3 (y - t) hz hdist
      have hQ := hq (y - t) hzO
      have hA0 : generator G.b G.σ (V i) (y - t) - G.ρ i * V i (y - t) + G.f i (y - t) ≤ 0 := by
        exact (le_max_left _ _).trans hQ.le
      simp only [generator] at hA0
      have := gen_diff_bound (fderiv ℝ (V i) (y - t)) (fderiv ℝ (fun z => fderiv ℝ (V i) z) (y - t))
        (G.b y) (G.b (y - t)) (A y) (A (y - t)) (G.f i y) (G.f i (y - t)) (V i (y - t)) (G.ρ i)
        M1 Cl ε1 (hM1 _ hz) (hD2 _ hz) hb' ha' hf' hA0 hε1.le Cl.2
      rw [hε1eq] at this
      have hst : stuff t ≤ ε := by
        simp only [hstuff, hDWV _ hz, hD2WV _ hz, (hWV _ hz).self_of_nhds]
        exact this
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hst (hφ0 t)
    rw [hgen, ← hint_eq]
    calc ∫ t, φn t * stuff t ≤ ∫ t, ε * φn t := by
          refine integral_mono_ae ?_ (hφi.const_mul ε) hbound
          exact (hI_b.add (hφi.const_mul _)).congr (Eventually.of_forall fun t => (hpt t).symm)
      _ = ε := by rw [integral_const_mul, hφ1, mul_one]

end IG.Moll

namespace IG

variable {d k : ℕ}

theorem supersolution_approx (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player)
    (K : Set (State d)) (hK : IsCompact K) (hKO : K ⊆ contRegion G V δ i.other)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      ∀ y ∈ K, |u y - V i y| ≤ ε ∧ generator G.b G.σ u y - G.ρ i * u y + G.f i y ≤ ε :=
  IG.Moll.supersolution_approx' G hG V δ hV i K hK hKO ε hε

theorem exact_local_approx (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player)
    (K : Set (State d)) (hK : IsCompact K)
    (hKO : K ⊆ contRegion G V δ .one ∩ contRegion G V δ .two) :
    ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      ∀ y ∈ K, u y = V i y ∧ generator G.b G.σ u y - G.ρ i * u y + G.f i y = 0 :=
  IG.Moll.exact_local_approx' G hG V δ hV i K hK hKO

theorem contRegion_isOpen (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (i : Player) :
    IsOpen (contRegion G V δ i) :=
  IG.Moll.contRegion_isOpen' G hG V δ hV i

end IG
end


