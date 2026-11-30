-- Prove2me | solution 1 for ArapostathisAC.VanishingDiscount.Supplement.theorem_8_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:49.952485+00:00
-- url     : https://prove2.me/submissions/4e8b92cd-393f-449d-bf63-9962d53e5540

import Mathlib
import Definitions.hex_c4.hex_f6.Def_ArapostathisAC_VanishingDiscount_CMP
import Definitions.hex_d2.hex_fd.Def_ArapostathisAC_VanishingDiscount_StationaryChain
import Definitions.hex_42.hex_4e.Def_ArapostathisAC_VanishingDiscount_Supplement_Occupation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open ArapostathisAC.VanishingDiscount

open ArapostathisAC
open ArapostathisAC.VanishingDiscount
open ArapostathisAC.VanishingDiscount.Supplement

/-- Theorem 8.1 (p. 334), in the constrained model of §8 (`S = ℕ`, common compact metric `A`,
`U(i) = A`, irreducibility under every `f ∈ Π_SR`, Assumption 5.20). Let `g ∈ C_b(S × A)`,
`a ∈ ℝ`, and `H = I_R ∩ {ψ : ∫ g dψ ≤ a}`, assumed nonempty. Each extreme point of `H` is
`η̂(f)` for some `f ∈ Π_SR` such that `f(i)` is a Dirac measure for all but at most one `i`, and
at the remaining `i`, if any, `f(i)` is a convex combination of two Dirac measures. -/
theorem solution {A : Type*} [MetricSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (M : CMP A) (hstd : StandingConvex M) (h520 : Assumption520 M)
    (g : ℕ × A → ℝ) (hg : Continuous g) (hgb : ∃ C, ∀ p, |g p| ≤ C) (a : ℝ)
    (hH : (occR M ∩ {ψ | ∫ p, g p ∂ψ ≤ a}).Nonempty) :
    ∀ μ ∈ Set.extremePoints ℝ≥0∞ (occR M ∩ {ψ | ∫ p, g p ∂ψ ≤ a}),
      ∃ φ : RandRule M, IsStableR M φ ∧ ∃ η, IsInvariantProb M φ η ∧ μ = occ φ η ∧
        ∃ i₀ : ℕ, (∀ i, i ≠ i₀ → ∃ b : A, φ.rule i = Measure.dirac b) ∧
          ∃ (b₁ b₂ : A) (t : ℝ≥0∞), t ≤ 1 ∧
            φ.rule i₀ = t • Measure.dirac b₁ + (1 - t) • Measure.dirac b₂ := by
              classical
              obtain ⟨hU, hirr⟩ := hstd
              -- the one-step kernel on state-action pairs under a stationary randomized rule
              have hTm : ∀ T : Set ℕ, MeasurableSet (Prod.fst ⁻¹' Tᶜ : Set (ℕ × A)) :=
                fun T => (MeasurableSet.of_discrete (s := Tᶜ)).preimage measurable_fst
              -- F_path: forward recursion of the taboo-restricted marginals of the path measure
              have F_path : ∀ (φ : RandRule M) (T : Set ℕ) (k n : ℕ),
                  ((pathMeasure M φ.toPolicy k).restrict {ω | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ T}).map
                    (fun ω => ω n) =
                  (fun ν : Measure (ℕ × A) =>
                    (Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (hTm T)) ∘ₘ ν)^[n]
                    ((Measure.dirac k).prod (φ.rule k)) := by
                intro φ T k n
                have hφ : ∀ i, IsProbabilityMeasure (φ.rule i) := φ.isProb
                have hstep : ∀ t (h : Π _ : Finset.Iic t, ℕ × A), stepKernel M φ.toPolicy t h =
                    (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (lastPair t h) := by
                  intro t h
                  ext s hs
                  rw [Kernel.compProd_apply hs]
                  have i1 : IsMarkovKernel (M.P.comap (lastPair (A := A) t) (measurable_pi_apply _)) :=
                    Kernel.IsMarkovKernel.comap _ _
                  have i2 : IsMarkovKernel ((φ.toPolicy.rule (t + 1)).comap
                      (fun p : (Π _ : Finset.Iic t, ℕ × A) × ℕ => (histFin t p.1, p.2))
                      (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) :=
                    Kernel.IsMarkovKernel.comap _ _
                  exact Kernel.compProd_apply (κ := M.P.comap (lastPair t) (measurable_pi_apply _))
                    (η := (φ.toPolicy.rule (t + 1)).comap (fun p => (histFin t p.1, p.2))
                      (((measurable_histFin t).comp measurable_fst).prodMk measurable_snd)) hs h
                haveI : IsProbabilityMeasure (initMeasure φ.toPolicy k) :=
                  Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
                have h0 : (pathMeasure M φ.toPolicy k).map (fun ω => ω 0) =
                    (Measure.dirac k).prod (φ.rule k) := by
                  have e1 : (pathMeasure M φ.toPolicy k).map (Preorder.frestrictLe 0) =
                      (initMeasure φ.toPolicy k).map (MeasurableEquiv.piUnique _).symm := by
                    rw [pathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
                      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
                  have e2 : (fun ω : ℕ → ℕ × A => ω 0) =
                      (fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
                        Preorder.frestrictLe 0 := rfl
                  have hg : Measurable (fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
                    measurable_pi_apply _
                  rw [e2, ← Measure.map_map hg (Preorder.measurable_frestrictLe 0), e1,
                    Measure.map_map hg (MeasurableEquiv.measurable _)]
                  rw [Measure.dirac_prod]
                  have e3 : ((fun x : Π _ : Finset.Iic 0, ℕ × A => x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
                      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℕ × A)).symm) = id := by
                    funext x; rfl
                  rw [e3, Measure.map_id]
                  rfl
                induction n with
                | zero =>
                  have hS : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ 0 → (ω t).1 ∉ T} = Set.univ := by
                    ext ω
                    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                    intro t h1 h2
                    omega
                  rw [hS, Measure.restrict_univ, h0]
                  rfl
                | succ n ih =>
                  rw [Function.iterate_succ_apply', ← ih]
                  ext B hB
                  let H : Set (Π _ : Finset.Iic n, ℕ × A) := {h | ∀ t : Finset.Iic n, 1 ≤ t.1 → (h t).1 ∉ T}
                  have hH : MeasurableSet H := by
                    have : H = ⋂ t : Finset.Iic n, {h | 1 ≤ t.1 → (h t).1 ∉ T} := by
                      ext h
                      simp only [H, Set.mem_ofPred_eq, Set.mem_iInter]
                    rw [this]
                    refine MeasurableSet.iInter fun t => ?_
                    by_cases ht : 1 ≤ t.1
                    · simp only [ht, true_implies]
                      exact (hTm T).preimage (measurable_pi_apply t)
                    · simp only [ht, false_implies, Set.ofPred_true, MeasurableSet.univ]
                  have hSn : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ T} =
                      Preorder.frestrictLe n ⁻¹' H := by
                    ext ω
                    simp only [H, Set.mem_ofPred_eq, Set.mem_preimage, Preorder.frestrictLe_apply]
                    constructor
                    · intro h t ht
                      exact h t.1 ht (Finset.mem_Iic.1 t.2)
                    · intro h t h1 h2
                      exact h ⟨t, Finset.mem_Iic.2 h2⟩ h1
                  have hC : MeasurableSet (B ∩ Prod.fst ⁻¹' Tᶜ) := hB.inter (hTm T)
                  have hSn1 : (fun ω : ℕ → ℕ × A => ω (n + 1)) ⁻¹' B ∩
                      {ω | ∀ t, 1 ≤ t → t ≤ n + 1 → (ω t).1 ∉ T} =
                      (fun x => (Preorder.frestrictLe n x, x (n + 1))) ⁻¹' (H ×ˢ (B ∩ Prod.fst ⁻¹' Tᶜ)) := by
                    ext ω
                    simp only [H, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
                      Preorder.frestrictLe_apply, Set.mem_compl_iff]
                    constructor
                    · rintro ⟨hb, h⟩
                      exact ⟨fun t ht => h t.1 ht (Nat.le_succ_of_le (Finset.mem_Iic.1 t.2)), hb,
                        h (n + 1) (Nat.succ_pos n) le_rfl⟩
                    · rintro ⟨h, hb, hT⟩
                      refine ⟨hb, fun t h1 h2 => ?_⟩
                      rcases Nat.lt_or_ge t (n + 1) with h3 | h3
                      · exact h ⟨t, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 h3)⟩ h1
                      · have : t = n + 1 := le_antisymm h2 h3
                        subst this
                        exact hT
                  have hg : Measurable (fun x : ℕ → ℕ × A => (Preorder.frestrictLe n x, x (n + 1))) :=
                    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
                  have hm1 : Measurable (fun ω : ℕ → ℕ × A => ω (n + 1)) := measurable_pi_apply (n + 1)
                  have hmn : Measurable (fun ω : ℕ → ℕ × A => ω n) := measurable_pi_apply n
                  rw [Measure.map_apply hm1 hB, Measure.restrict_apply (hm1 hB), hSn1,
                    ← Measure.map_apply hg (hH.prod hC), pathMeasure,
                    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
                    Measure.compProd_apply_prod hH hC,
                    setLIntegral_map hH ((Kernel.measurable_coe _ hC)) (Preorder.measurable_frestrictLe n),
                    Measure.bind_apply hB (Kernel.aemeasurable _),
                    lintegral_map (Kernel.measurable_coe _ hB) hmn, ← hSn]
                  refine lintegral_congr fun ω => ?_
                  rw [hstep, Kernel.restrict_apply' _ _ _ hB]
                  rfl
              have F_one : ∀ (φ : RandRule M) (i j : ℕ),
                  pathMeasure M φ.toPolicy i {ω | (ω 1).1 = j} = ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i) := by
                intro φ i j
                have hφ : ∀ i, IsProbabilityMeasure (φ.rule i) := φ.isProb
                have h1 := F_path φ ∅ i 1
                have hS : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ 1 → (ω t).1 ∉ (∅ : Set ℕ)} = Set.univ := by
                  ext ω
                  simp only [Set.mem_ofPred_eq, Set.mem_univ, Set.notMem_empty, not_false_eq_true,
                    implies_true]
                rw [hS, Measure.restrict_univ, Function.iterate_one] at h1
                have hm1 : Measurable (fun ω : ℕ → ℕ × A => ω 1) := measurable_pi_apply 1
                have hj : MeasurableSet (Prod.fst ⁻¹' {j} : Set (ℕ × A)) :=
                  (MeasurableSet.singleton j).preimage measurable_fst
                have e : {ω : ℕ → ℕ × A | (ω 1).1 = j} = (fun ω => ω 1) ⁻¹' (Prod.fst ⁻¹' {j}) := rfl
                rw [e, ← Measure.map_apply hm1 hj, h1, Measure.bind_apply hj (Kernel.aemeasurable _),
                  Measure.dirac_prod, lintegral_map (Kernel.measurable_coe _ hj) measurable_prodMk_left]
                refine lintegral_congr fun a => ?_
                rw [Kernel.restrict_apply' _ _ _ hj, Set.compl_empty, Set.preimage_univ, Set.inter_univ]
                exact (Kernel.fst_apply' _ _ (MeasurableSet.singleton j)).symm.trans
                  (by rw [Kernel.fst_compProd])
              -- F_stable: Kac + positivity
              have F_stable : ∀ (φ : RandRule M) (μ : Measure (ℕ × A)), IsProbabilityMeasure μ →
                  (∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) →
                  (∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                    μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i)) →
                  IsStableR M φ ∧ (∀ i, 0 < μ ({i} ×ˢ Set.univ)) ∧
                  ∀ i, μ ({i} ×ˢ Set.univ) • Measure.sum (fun n => (fun ν : Measure (ℕ × A) =>
                    (Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd))
                      (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i))) ≤ μ := by
                clear F_one hU
                intro φ μ hμ hinv hstr
                have hSm : ∀ j : ℕ, MeasurableSet ({j} ×ˢ Set.univ : Set (ℕ × A)) :=
                  fun j => (MeasurableSet.singleton j).prod MeasurableSet.univ
                set K := M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd) with hK
                have hKapp : ∀ p B, MeasurableSet B →
                    K p B = ∑' j, M.P p {j} * φ.rule j (Prod.mk j ⁻¹' B) := by
                  intro p B hB
                  rw [hK, Kernel.compProd_apply hB, lintegral_countable']
                  congr 1; ext j
                  rw [Kernel.comap_apply, mul_comm]
                  rfl
                have hdp : ∀ (j : ℕ) B, MeasurableSet B →
                    ((Measure.dirac j).prod (φ.rule j)) B = φ.rule j (Prod.mk j ⁻¹' B) := by
                  intro j B hB
                  have := φ.isProb j
                  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB]
                have hμdec : ∀ B, MeasurableSet B →
                    μ B = ∑' j, μ ({j} ×ˢ Set.univ) * φ.rule j (Prod.mk j ⁻¹' B) := by
                  intro B hB
                  have hU : (⋃ j : ℕ, B ∩ ({j} ×ˢ Set.univ)) = B := by
                    ext p; simp
                  conv_lhs => rw [← hU]
                  rw [measure_iUnion]
                  · congr 1; ext j
                    rw [← Measure.restrict_apply hB, hstr j, Measure.smul_apply, hdp j B hB, smul_eq_mul]
                  · intro j k hjk
                    refine Set.disjoint_left.2 (fun p hp hq => hjk ?_)
                    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp hq
                    rw [← hp.2.1, ← hq.2.1]
                  · exact fun j => hB.inter (hSm j)
                have hKinv : K ∘ₘ μ = μ := by
                  ext B hB
                  rw [Measure.bind_apply hB (Kernel.aemeasurable _), hμdec B hB]
                  simp_rw [hKapp _ B hB]
                  rw [lintegral_tsum (fun j => ((Kernel.measurable_coe M.P
                    (MeasurableSet.singleton j)).mul_const _).aemeasurable)]
                  congr 1; ext j
                  rw [lintegral_mul_const _ (Kernel.measurable_coe M.P (MeasurableSet.singleton j)), hinv j]
                have hmono : ∀ (κ : Kernel (ℕ × A) (ℕ × A)) (ν ν' : Measure (ℕ × A)), ν ≤ ν' →
                    κ ∘ₘ ν ≤ κ ∘ₘ ν' := by
                  intro κ ν ν' h
                  refine Measure.le_iff.2 fun s hs => ?_
                  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
                  exact lintegral_mono' h le_rfl
                have hWle : ∀ (T : Set ℕ) (ν : Measure (ℕ × A)), (K.restrict (hTm T)) ∘ₘ ν ≤ K ∘ₘ ν := by
                  intro T ν
                  refine Measure.le_iff.2 fun s hs => ?_
                  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
                  refine lintegral_mono fun p => ?_
                  rw [Kernel.restrict_apply]
                  exact Measure.le_iff'.1 Measure.restrict_le_self s
                have hitmono : ∀ (T : Set ℕ) (n : ℕ) (ν ν' : Measure (ℕ × A)), ν ≤ ν' →
                    (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν ≤
                      (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν' := by
                  intro T n
                  induction n with
                  | zero => intro ν ν' h; exact h
                  | succ n ih =>
                    intro ν ν' h
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                    exact hmono _ _ _ (ih ν ν' h)
                have hitle : ∀ (T : Set ℕ) (n : ℕ), (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] μ ≤ μ := by
                  intro T n
                  induction n with
                  | zero => exact le_rfl
                  | succ n ih =>
                    rw [Function.iterate_succ_apply']
                    calc _ ≤ K ∘ₘ ((fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] μ) := hWle T _
                      _ ≤ K ∘ₘ μ := hmono _ _ _ ih
                      _ = μ := hKinv
                have hitsmul : ∀ (T : Set ℕ) (n : ℕ) (c : ℝ≥0∞) (ν : Measure (ℕ × A)),
                    (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] (c • ν) =
                      c • (fun ν => (K.restrict (hTm T)) ∘ₘ ν)^[n] ν := by
                  intro T n c ν
                  induction n with
                  | zero => rfl
                  | succ n ih =>
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Measure.comp_smul]
                have hpos : ∀ i, 0 < μ ({i} ×ˢ Set.univ) := by
                  intro i
                  by_contra h0
                  have h0 : μ ({i} ×ˢ Set.univ) = 0 := le_antisymm (not_lt.1 h0) bot_le
                  obtain ⟨k, hk⟩ : ∃ k, μ ({k} ×ˢ Set.univ) ≠ 0 := by
                    by_contra hall
                    push Not at hall
                    have := hμdec Set.univ MeasurableSet.univ
                    simp [hall] at this
                  obtain ⟨n, hn⟩ := hirr φ k i
                  have e := F_path φ ∅ k n
                  have hset : {ω : ℕ → ℕ × A | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ (∅ : Set ℕ)} = Set.univ :=
                    Set.eq_univ_of_forall fun ω t _ _ => Set.notMem_empty _
                  rw [hset, Measure.restrict_univ] at e
                  have h1 : pathMeasure M φ.toPolicy k {ω | (ω n).1 = i} =
                      ((fun ν => (K.restrict (hTm ∅)) ∘ₘ ν)^[n] ((Measure.dirac k).prod (φ.rule k)))
                        ({i} ×ˢ Set.univ) := by
                    rw [← e, Measure.map_apply (measurable_pi_apply n) (hSm i)]
                    congr 1; ext ω; simp
                  have h2 : μ ({k} ×ˢ Set.univ) • (Measure.dirac k).prod (φ.rule k) ≤ μ := by
                    rw [← hstr k]; exact Measure.restrict_le_self
                  have h3 := hitmono ∅ n _ _ h2
                  rw [hitsmul] at h3
                  have h4 := Measure.le_iff'.1 (h3.trans (hitle ∅ n)) ({i} ×ˢ Set.univ)
                  rw [Measure.smul_apply, smul_eq_mul, ← h1, h0] at h4
                  exact absurd (le_zero_iff.1 h4) (mul_ne_zero hk hn.ne')
                have hkac : ∀ i, μ ({i} ×ˢ Set.univ) • Measure.sum (fun n => (fun ν : Measure (ℕ × A) =>
                    (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i))) ≤ μ := by
                  intro i
                  have hWμ : (K.restrict (hTm {i})) ∘ₘ μ = μ.restrict (Prod.fst ⁻¹' {i}ᶜ) := by
                    ext B hB
                    rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.restrict_apply hB]
                    simp_rw [Kernel.restrict_apply' K (hTm {i}) _ hB]
                    rw [← Measure.bind_apply (hB.inter (hTm {i})) (Kernel.aemeasurable _), hKinv]
                  have hcompl : (Prod.fst ⁻¹' {i}ᶜ : Set (ℕ × A))ᶜ = {i} ×ˢ Set.univ := by
                    ext p; simp
                  have hbase : μ = (K.restrict (hTm {i})) ∘ₘ μ +
                      μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
                    rw [hWμ, ← hstr i, ← hcompl, Measure.restrict_add_restrict_compl (hTm {i})]
                  have hstep : ∀ n, (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] μ =
                      (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n + 1] μ + μ ({i} ×ˢ Set.univ) •
                        (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := by
                    intro n
                    induction n with
                    | zero => exact hbase
                    | succ n ih =>
                      rw [Function.iterate_succ_apply' _ n μ, ih, Measure.comp_add, Measure.comp_smul,
                        Function.iterate_succ_apply' _ (n + 1) μ,
                        Function.iterate_succ_apply' _ n ((Measure.dirac i).prod (φ.rule i))]
                  have hsum : ∀ N, μ = (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[N] μ + μ ({i} ×ˢ Set.univ) •
                      ∑ n ∈ Finset.range N,
                        (fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := by
                    intro N
                    induction N with
                    | zero => simp
                    | succ N ih =>
                      calc μ = _ := ih
                        _ = _ := by rw [hstep N, Finset.sum_range_succ, smul_add]; abel
                  refine Measure.le_iff.2 fun B hB => ?_
                  rw [Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul, ← ENNReal.tsum_mul_left]
                  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
                  have h := congrArg (fun m : Measure (ℕ × A) => m B) (hsum N)
                  simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
                    Finset.sum_apply, smul_eq_mul] at h
                  rw [h, Finset.mul_sum]
                  exact le_add_self
                refine ⟨?_, hpos, hkac⟩
                intro i
                set Av : ℕ → Set (ℕ → ℕ × A) :=
                  fun n => {ω | ∀ t, 1 ≤ t → t ≤ n → (ω t).1 ∉ ({i} : Set ℕ)} with hAv
                have hAvm : ∀ n, MeasurableSet (Av n) := by
                  intro n
                  have : Av n = ⋂ t, ⋂ (_ : 1 ≤ t), ⋂ (_ : t ≤ n),
                      (fun ω : ℕ → ℕ × A => (ω t).1) ⁻¹' ({i}ᶜ) := by
                    ext ω; simp [hAv]
                  rw [this]
                  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter
                    fun _ => (measurable_fst.comp (measurable_pi_apply t)) (MeasurableSet.singleton i).compl
                have hτ : ∀ ω, ((returnTime i ω : ℕ∞) : ℝ≥0∞) ≤ ∑' n, (Av n).indicator 1 ω := by
                  intro ω
                  by_cases h : ∀ N, ω ∈ Av N
                  · have : ∑' n, (Av n).indicator (1 : (ℕ → ℕ × A) → ℝ≥0∞) ω = ∑' _ : ℕ, (1 : ℝ≥0∞) := by
                      congr 1; ext n; exact Set.indicator_of_mem (h n) _
                    rw [this, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]; exact le_top
                  · push Not at h
                    obtain ⟨N, hN, hlt⟩ : ∃ N, ω ∉ Av N ∧ ∀ n < N, ω ∈ Av n :=
                      ⟨Nat.find h, Nat.find_spec h, fun n hn => by simpa using Nat.find_min h hn⟩
                    simp only [hAv, Set.mem_ofPred_eq, not_forall, Set.mem_singleton_iff, not_not] at hN
                    obtain ⟨t, ht1, htN, hti⟩ := hN
                    have h1 : (returnTime i ω : ℕ∞) ≤ (t : ℕ∞) :=
                      iInf_le (fun s : {t : ℕ // 1 ≤ t ∧ (ω t).1 = i} => (s.1 : ℕ∞)) ⟨t, ht1, hti⟩
                    have h2 : (returnTime i ω : ℕ∞) ≤ (N : ℕ∞) :=
                      h1.trans (by exact_mod_cast htN)
                    calc ((returnTime i ω : ℕ∞) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
                          rw [← ENat.toENNReal_coe]; exact ENat.toENNReal_le.2 h2
                      _ = ∑ n ∈ Finset.range N, (Av n).indicator 1 ω := by
                          rw [Finset.sum_congr rfl (fun n hn =>
                            Set.indicator_of_mem (hlt n (Finset.mem_range.1 hn)) _)]
                          simp
                      _ ≤ _ := ENNReal.sum_le_tsum _
                have hterm : ∀ n, ∫⁻ ω, (Av n).indicator 1 ω ∂(pathMeasure M φ.toPolicy i) =
                    ((fun ν => (K.restrict (hTm {i})) ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)))
                      Set.univ := by
                  intro n
                  rw [lintegral_indicator_one (hAvm n), ← F_path φ {i} i n,
                    Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
                    Set.preimage_univ, Measure.restrict_apply_univ]
                have hle := Measure.le_iff'.1 (hkac i) Set.univ
                rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul,
                  measure_univ] at hle
                refine ne_top_of_le_ne_top ?_ (lintegral_mono hτ)
                rw [lintegral_tsum (fun n => (measurable_one.indicator (hAvm n)).aemeasurable),
                  tsum_congr hterm]
                intro htop
                rw [htop, ENNReal.mul_top (hpos i).ne'] at hle
                exact absurd hle (by simp)
              -- characterizations
              have F_occ : (∀ (ψ : RandRule M) (η : ℕ → ℝ) (j : ℕ),
                    occ ψ η ({j} ×ˢ Set.univ) = ENNReal.ofReal (η j)) ∧
                  (∀ (ψ : RandRule M) (η : ℕ → ℝ) (j : ℕ), ∫⁻ p, M.P p {j} ∂(occ ψ η) =
                      ∑' i, ENNReal.ofReal (η i) * ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i)) ∧
                  (∀ (ψ : RandRule M) (i j : ℕ), ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i) ≠ ⊤) := by
                clear F_path F_one F_stable hirr hU
                refine ⟨fun ψ η j => ?_, fun ψ η j => ?_, fun ψ i j => ?_⟩
                · rw [occ, Measure.sum_apply _ ((MeasurableSet.singleton j).prod MeasurableSet.univ),
                    tsum_eq_single j]
                  · haveI := ψ.isProb j
                    rw [Measure.smul_apply, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton j),
                      measure_univ, one_mul, smul_eq_mul, mul_one]
                  · intro i hi
                    haveI := ψ.isProb i
                    rw [Measure.smul_apply, Measure.prod_prod,
                      Measure.dirac_apply' _ (MeasurableSet.singleton j),
                      Set.indicator_of_notMem (show i ∉ ({j} : Set ℕ) from hi), zero_mul, smul_zero]
                · rw [occ, lintegral_sum_measure]
                  congr 1; ext i
                  haveI := ψ.isProb i
                  rw [lintegral_smul_measure, Measure.dirac_prod,
                    lintegral_map (M.P.measurable_coe (MeasurableSet.singleton j)) measurable_prodMk_left,
                    smul_eq_mul]
                · haveI := ψ.isProb i
                  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
                  calc ∫⁻ a, M.P (i, a) {j} ∂(ψ.rule i) ≤ ∫⁻ _, 1 ∂(ψ.rule i) :=
                        lintegral_mono fun a => prob_le_one
                    _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
              have F_fwd : ∀ (ψ : RandRule M) (η : ℕ → ℝ), IsInvariantProb M ψ η →
                  IsProbabilityMeasure (occ ψ η) ∧
                  ∀ j, ∫⁻ p, M.P p {j} ∂(occ ψ η) = occ ψ η ({j} ×ˢ Set.univ) := by
                clear F_path F_stable hirr hU
                intro ψ η ⟨h0, h1, h2⟩
                refine ⟨⟨?_⟩, fun j => ?_⟩
                · rw [occ, Measure.sum_apply _ MeasurableSet.univ]
                  have : ∀ i, (ENNReal.ofReal (η i) • (Measure.dirac i).prod (ψ.rule i)) Set.univ =
                      ENNReal.ofReal (η i) := by
                    intro i
                    haveI := ψ.isProb i
                    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                  simp only [this]
                  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
                · rw [F_occ.2.1, F_occ.1, ← (h2 j).tsum_eq,
                    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (h0 i) ENNReal.toReal_nonneg)
                      (h2 j).summable]
                  congr 1; ext i
                  rw [ENNReal.ofReal_mul (h0 i), F_one, ENNReal.ofReal_toReal (F_occ.2.2 ψ i j)]
              have F_recon : ∀ (φ : RandRule M) (μ : Measure (ℕ × A)), IsProbabilityMeasure μ →
                  (∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) →
                  (∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                    μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i)) →
                  IsStableR M φ ∧ IsInvariantProb M φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) ∧
                    μ = occ φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) := by
                clear F_path F_fwd hirr hU
                intro φ μ hμ hμj hst
                have hsl : ∀ j : ℕ, MeasurableSet (({j} : Set ℕ) ×ˢ (Set.univ : Set A)) :=
                  fun j => (MeasurableSet.singleton j).prod MeasurableSet.univ
                have hTR : ∀ g : ℕ → ℝ≥0∞, ∑' i, g i ≠ ⊤ →
                    HasSum (fun i => (g i).toReal) (∑' i, g i).toReal := fun g hg => by
                  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hg)]
                  exact ENNReal.hasSum_toReal hg
                have hU1 : (⋃ i, ({i} : Set ℕ) ×ˢ (Set.univ : Set A)) = Set.univ := by
                  ext p; simp
                have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ => ({i} : Set ℕ) ×ˢ (Set.univ : Set A)) :=
                  fun i k hik => Set.disjoint_left.mpr fun p hp hq => hik ((Set.mem_singleton_iff.mp hp.1).symm.trans
                    (Set.mem_singleton_iff.mp hq.1))
                have heq : μ = occ φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) := by
                  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hU1, Measure.restrict_iUnion hdisj hsl]
                  rw [occ]; congr 1; ext1 i; rw [hst i, ENNReal.ofReal_toReal (measure_ne_top _ _)]
                refine ⟨(F_stable φ μ hμ hμj hst).1, ⟨fun j => ENNReal.toReal_nonneg, ?_, fun j => ?_⟩, heq⟩
                · have hsum : ∑' i, μ ({i} ×ˢ Set.univ) = 1 := by
                    rw [← measure_iUnion hdisj hsl, hU1, measure_univ]
                  have h2 := hTR (fun i => μ ({i} ×ˢ Set.univ)) (by rw [hsum]; exact ENNReal.one_ne_top)
                  rwa [hsum, ENNReal.toReal_one] at h2
                · have h : ∑' i, ENNReal.ofReal ((μ ({i} ×ˢ Set.univ)).toReal) *
                        ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i) =
                      ENNReal.ofReal ((μ ({j} ×ˢ Set.univ)).toReal) := by
                    rw [← F_occ.2.1, ← F_occ.1 φ (fun i => (μ ({i} ×ˢ Set.univ)).toReal) j, ← heq]
                    exact hμj j
                  have h2 := hTR _ (by rw [h]; exact ENNReal.ofReal_ne_top)
                  rw [h, ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h2
                  have hf : (fun i => (μ ({i} ×ˢ Set.univ)).toReal *
                        (pathMeasure M φ.toPolicy i {ω | (ω 1).1 = j}).toReal) =
                      fun i => (ENNReal.ofReal ((μ ({i} ×ˢ Set.univ)).toReal) *
                        ∫⁻ a, M.P (i, a) {j} ∂(φ.rule i)).toReal := by
                    funext i
                    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, F_one]
                  rw [hf]; exact h2
              have F_charR : ∀ μ : Measure (ℕ × A), μ ∈ occR M ↔
                  (IsProbabilityMeasure μ ∧ ∀ j, ∫⁻ p, M.P p {j} ∂μ = μ ({j} ×ˢ Set.univ)) := by
                clear F_path F_one F_stable F_occ hirr
                intro μ
                constructor
                · rintro ⟨φ, -, η, hη, rfl⟩
                  exact F_fwd φ η hη
                · rintro ⟨hμ, hμj⟩
                  obtain ⟨a0⟩ : Nonempty A := ⟨(M.U_nonempty 0).some⟩
                  let ρ : ℕ → Measure A := fun i => if μ ({i} ×ˢ Set.univ) = 0 then Measure.dirac a0 else
                    (μ ({i} ×ˢ Set.univ))⁻¹ • (μ.restrict ({i} ×ˢ Set.univ)).map Prod.snd
                  have hρ : ∀ i, IsProbabilityMeasure (ρ i) := by
                    intro i
                    by_cases h : μ ({i} ×ˢ Set.univ) = 0
                    · simp only [ρ, if_pos h]; infer_instance
                    · simp only [ρ, if_neg h]
                      constructor
                      rw [Measure.smul_apply, Measure.map_apply measurable_snd MeasurableSet.univ,
                        Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul,
                        ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
                  let φ : RandRule M := ⟨ρ, hρ, fun i => by rw [hU i, Set.compl_univ, measure_empty]⟩
                  have hst : ∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                      μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
                    intro i
                    haveI := hρ i
                    by_cases h : μ ({i} ×ˢ Set.univ) = 0
                    · rw [h, zero_smul]; exact Measure.restrict_eq_zero.mpr h
                    · ext S hS
                      rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
                      show _ = μ ({i} ×ˢ Set.univ) • ρ i _
                      simp only [ρ, if_neg h]
                      rw [Measure.smul_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hS),
                        smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _),
                        one_mul, Measure.restrict_apply hS,
                        Measure.restrict_apply (measurable_snd (measurable_prodMk_left hS))]
                      congr 1
                      ext ⟨k, b⟩
                      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
                        and_true, Set.mem_preimage]
                      constructor <;> rintro ⟨h1, rfl⟩ <;> exact ⟨h1, rfl⟩
                  obtain ⟨h1, h2, h3⟩ := F_recon φ μ hμ hμj hst
                  exact ⟨φ, h1, _, h2, h3⟩
              clear F_path F_one hirr h520 hH
              intro μ hμext
              have hμH := hμext.1
              have hμR : μ ∈ occR M := hμH.1
              obtain ⟨hprob, hinv⟩ := (F_charR μ).1 hμR
              obtain ⟨φ, hφst, η, hη, hμeq⟩ := hμR
              refine ⟨φ, hφst, η, hη, hμeq, ?_⟩
              have hφP : ∀ k, IsProbabilityMeasure (φ.rule k) := φ.isProb
              have hsl : ∀ (i : ℕ) (B : Set (ℕ × A)), MeasurableSet B →
                  μ (B ∩ {i} ×ˢ Set.univ) = ENNReal.ofReal (η i) * φ.rule i (Prod.mk i ⁻¹' B) := by
                intro i B hB
                have hB' : MeasurableSet (B ∩ {i} ×ˢ Set.univ) :=
                  hB.inter ((measurableSet_singleton i).prod MeasurableSet.univ)
                rw [hμeq, occ, Measure.sum_apply _ hB', tsum_eq_single i]
                · rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB',
                    smul_eq_mul]
                  congr 2
                  ext a; simp
                · intro k hk
                  rw [Measure.smul_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB']
                  have : Prod.mk k ⁻¹' (B ∩ {i} ×ˢ Set.univ) = (∅ : Set A) := by ext a; simp [hk]
                  rw [this, measure_empty, smul_zero]
              have hslice : ∀ i, μ ({i} ×ˢ Set.univ) = ENNReal.ofReal (η i) := by
                intro i
                have := hsl i Set.univ MeasurableSet.univ
                rw [Set.univ_inter, Set.preimage_univ, measure_univ, mul_one] at this
                exact this
              have hstr : ∀ i, μ.restrict ({i} ×ˢ Set.univ) =
                  μ ({i} ×ˢ Set.univ) • (Measure.dirac i).prod (φ.rule i) := by
                intro i
                ext B hB
                rw [Measure.restrict_apply hB, hsl i B hB, Measure.smul_apply, Measure.dirac_prod,
                  Measure.map_apply measurable_prodMk_left hB, hslice i, smul_eq_mul]
              obtain ⟨-, hpos, hkac⟩ := F_stable φ μ hprob hinv hstr
              have hsm : ∀ j : ℕ, MeasurableSet ({j} ×ˢ Set.univ : Set (ℕ × A)) :=
                fun j => (measurableSet_singleton j).prod MeasurableSet.univ
              -- the slice of μ over a set of actions
              have hμiS : ∀ (i : ℕ) (S : Set A), MeasurableSet S →
                  μ ({i} ×ˢ S) = μ ({i} ×ˢ Set.univ) * φ.rule i S := by
                intro i S hS
                have h1 := hsl i ({i} ×ˢ S) ((measurableSet_singleton i).prod hS)
                rw [Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ _))] at h1
                have h3 : Prod.mk i ⁻¹' ({i} ×ˢ S : Set (ℕ × A)) = S := by ext b; simp
                rw [h1, h3, hslice i]
              have hμpos : ∀ (i : ℕ) (S : Set A), MeasurableSet S → φ.rule i S ≠ 0 →
                  0 < (μ ({i} ×ˢ S)).toReal := by
                intro i S hS h0
                rw [hμiS i S hS]
                exact ENNReal.toReal_pos (mul_ne_zero (hpos i).ne' h0)
                  (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
              have SPLIT : ∀ (i : ℕ) (B : Set A), MeasurableSet B → ∃ ζ1 ζ2 : Measure (ℕ × A),
                  IsFiniteMeasure ζ1 ∧ IsFiniteMeasure ζ2 ∧ ζ1 + ζ2 = μ ∧
                  (∀ j, ∫⁻ p, M.P p {j} ∂ζ1 = ζ1 ({j} ×ˢ Set.univ)) ∧
                  (∀ j, ∫⁻ p, M.P p {j} ∂ζ2 = ζ2 ({j} ×ˢ Set.univ)) ∧
                  ζ1 ({i} ×ˢ Bᶜ) = 0 ∧ ζ2 ({i} ×ˢ B) = 0 ∧
                  (∀ k, k ≠ i → ∀ S : Set A, MeasurableSet S →
                    ζ1 ({k} ×ˢ S) = ζ1 ({k} ×ˢ Set.univ) * φ.rule k S) ∧
                  (∀ k, k ≠ i → ∀ S : Set A, MeasurableSet S →
                    ζ2 ({k} ×ˢ S) = ζ2 ({k} ×ˢ Set.univ) * φ.rule k S) := by
                intro i B hBm
                have hc0 : μ ({i} ×ˢ Set.univ) ≠ 0 := (hpos i).ne'
                have hcT : μ ({i} ×ˢ Set.univ) ≠ ⊤ := measure_ne_top _ _
                obtain ⟨W, hW⟩ : ∃ W : Kernel (ℕ × A) (ℕ × A),
                    W = Kernel.restrict (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) (hTm {i}) := ⟨_, rfl⟩
                have hKs : ∀ (p : ℕ × A) (j : ℕ),
                    (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) p ({j} ×ˢ Set.univ) = M.P p {j} := by
                  intro p j
                  rw [Kernel.compProd_apply_prod (measurableSet_singleton j) MeasurableSet.univ]
                  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
                have hKS : ∀ (p : ℕ × A) (k : ℕ) (S : Set A), MeasurableSet S →
                    (M.P ⊗ₖ (φ.kernel.comap Prod.snd measurable_snd)) p ({k} ×ˢ S) =
                      φ.rule k S * M.P p {k} := by
                  intro p k S hS
                  rw [Kernel.compProd_apply_prod (measurableSet_singleton k) hS, lintegral_singleton,
                    Kernel.comap_apply]
                  rfl
                have hW1 : ∀ (ν : Measure (ℕ × A)) (j : ℕ), (W ∘ₘ ν) ({j} ×ˢ Set.univ) =
                    if j = i then 0 else ∫⁻ p, M.P p {j} ∂ν := by
                  intro ν j
                  rw [Measure.bind_apply (hsm j) W.aemeasurable]
                  split_ifs with hj
                  · have : ({j} ×ˢ Set.univ : Set (ℕ × A)) ∩ Prod.fst ⁻¹' {i}ᶜ = ∅ := by
                      ext p; simp [hj]
                    simp_rw [hW, Kernel.restrict_apply' _ _ _ (hsm j), this, measure_empty, lintegral_zero]
                  · have : ({j} ×ˢ Set.univ : Set (ℕ × A)) ∩ Prod.fst ⁻¹' {i}ᶜ = {j} ×ˢ Set.univ := by
                      ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
                        and_true, Set.mem_preimage, Set.mem_compl_iff, and_iff_left_iff_imp]
                      intro h; rw [h]; exact hj
                    simp_rw [hW, Kernel.restrict_apply' _ _ _ (hsm j), this, hKs]
                have hW2 : ∀ (ν : Measure (ℕ × A)) (S : Set A), (W ∘ₘ ν) ({i} ×ˢ S) = 0 := fun ν S =>
                  measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ S)) (by rw [hW1, if_pos rfl])
                have hW3 : ∀ (ν : Measure (ℕ × A)) (k : ℕ), k ≠ i → ∀ S : Set A, MeasurableSet S →
                    (W ∘ₘ ν) ({k} ×ˢ S) = (W ∘ₘ ν) ({k} ×ˢ Set.univ) * φ.rule k S := by
                  intro ν k hk S hS
                  have hkS : MeasurableSet ({k} ×ˢ S : Set (ℕ × A)) := (measurableSet_singleton k).prod hS
                  rw [hW1, if_neg hk, Measure.bind_apply hkS W.aemeasurable]
                  have : ({k} ×ˢ S : Set (ℕ × A)) ∩ Prod.fst ⁻¹' {i}ᶜ = {k} ×ˢ S := by
                    ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
                      Set.mem_preimage, Set.mem_compl_iff, and_iff_left_iff_imp]
                    intro h; rw [h.1]; exact hk
                  simp_rw [hW, Kernel.restrict_apply' _ _ _ hkS, this, hKS _ k S hS]
                  rw [lintegral_const_mul _ (M.P.measurable_coe (measurableSet_singleton k)), mul_comm]
                obtain ⟨ρ2, hρ2⟩ : ∃ ρ : Measure A, ρ = (φ.rule i).restrict Bᶜ := ⟨_, rfl⟩
                have hρ2f : IsFiniteMeasure ρ2 := by rw [hρ2]; infer_instance
                obtain ⟨ν2, hν2⟩ : ∃ f : ℕ → Measure (ℕ × A), f = fun n =>
                  (fun ν : Measure (ℕ × A) => W ∘ₘ ν)^[n] ((Measure.dirac i).prod ρ2) := ⟨_, rfl⟩
                obtain ⟨νf, hνf⟩ : ∃ f : ℕ → Measure (ℕ × A), f = fun n =>
                  (fun ν : Measure (ℕ × A) => W ∘ₘ ν)^[n] ((Measure.dirac i).prod (φ.rule i)) := ⟨_, rfl⟩
                have hkac' : μ ({i} ×ˢ Set.univ) • Measure.sum νf ≤ μ := by
                  rw [hνf, hW]; exact hkac i
                obtain ⟨c, hc⟩ : ∃ c, c = μ ({i} ×ˢ Set.univ) := ⟨_, rfl⟩
                rw [← hc] at hkac' hc0 hcT
                have hsucc : ∀ n, ν2 (n + 1) = W ∘ₘ ν2 n := fun n => by
                  rw [hν2]; exact Function.iterate_succ_apply' _ n _
                have hsuccf : ∀ n, νf (n + 1) = W ∘ₘ νf n := fun n => by
                  rw [hνf]; exact Function.iterate_succ_apply' _ n _
                have hz2 : ν2 0 = (Measure.dirac i).prod ρ2 := by rw [hν2]; rfl
                have hzf : νf 0 = (Measure.dirac i).prod (φ.rule i) := by rw [hνf]; rfl
                have hmono : ∀ n, ν2 n ≤ νf n := by
                  intro n
                  induction n with
                  | zero =>
                    rw [hz2, hzf, Measure.dirac_prod, Measure.dirac_prod, hρ2]
                    exact Measure.map_mono Measure.restrict_le_self measurable_prodMk_left
                  | succ n ih =>
                    rw [hsucc, hsuccf]
                    refine Measure.le_iff.2 fun s hs => ?_
                    rw [Measure.bind_apply hs W.aemeasurable, Measure.bind_apply hs W.aemeasurable]
                    exact lintegral_mono' ih le_rfl
                have hm2le : Measure.sum ν2 ≤ Measure.sum νf := Measure.le_iff.2 fun s hs => by
                  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
                  exact ENNReal.tsum_le_tsum fun n => hmono n s
                have hmfin : Measure.sum νf Set.univ ≠ ⊤ := by
                  intro htop
                  have h1 := hkac' Set.univ
                  rw [Measure.smul_apply, smul_eq_mul, htop, ENNReal.mul_top hc0, measure_univ] at h1
                  exact absurd h1 (by simp)
                have hm2fin : Measure.sum ν2 Set.univ ≠ ⊤ := ne_top_of_le_ne_top hmfin (hm2le Set.univ)
                have h0s : ∀ S : Set (ℕ × A), MeasurableSet S → ν2 0 S = ρ2 (Prod.mk i ⁻¹' S) := by
                  intro S hS
                  rw [hz2, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
                have hm2s : ∀ j, j ≠ i → Measure.sum ν2 ({j} ×ˢ Set.univ) = ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) := by
                  intro j hj
                  rw [Measure.sum_apply _ (hsm j), lintegral_sum_measure, tsum_eq_zero_add' ENNReal.summable,
                    h0s _ (hsm j)]
                  have : Prod.mk i ⁻¹' ({j} ×ˢ Set.univ : Set (ℕ × A)) = ∅ := by
                    ext a; simp [Ne.symm hj]
                  rw [this, measure_empty, zero_add]
                  congr 1; ext n
                  rw [hsucc, hW1, if_neg hj]
                have hm2i : Measure.sum ν2 ({i} ×ˢ Set.univ) = φ.rule i Bᶜ := by
                  rw [Measure.sum_apply _ (hsm i), tsum_eq_zero_add' ENNReal.summable, h0s _ (hsm i)]
                  have : Prod.mk i ⁻¹' ({i} ×ˢ Set.univ : Set (ℕ × A)) = Set.univ := by ext a; simp
                  rw [this, hρ2, Measure.restrict_apply_univ]
                  have : ∀ n, ν2 (n + 1) ({i} ×ˢ Set.univ) = 0 := fun n => by rw [hsucc]; exact hW2 _ _
                  simp only [this, tsum_zero, add_zero]
                have hm2iB : Measure.sum ν2 ({i} ×ˢ B) = 0 := by
                  have hmB : MeasurableSet ({i} ×ˢ B : Set (ℕ × A)) := (measurableSet_singleton i).prod hBm
                  rw [Measure.sum_apply _ hmB, tsum_eq_zero_add' ENNReal.summable, h0s _ hmB]
                  have : Prod.mk i ⁻¹' ({i} ×ˢ B : Set (ℕ × A)) = B := by ext a; simp
                  rw [this, hρ2, Measure.restrict_apply hBm, Set.inter_compl_self, measure_empty, zero_add]
                  have : ∀ n, ν2 (n + 1) ({i} ×ˢ B) = 0 := fun n => by rw [hsucc]; exact hW2 _ _
                  simp only [this, tsum_zero]
                have hm2iBc : Measure.sum ν2 ({i} ×ˢ Bᶜ) = φ.rule i Bᶜ := by
                  have hmB : MeasurableSet ({i} ×ˢ Bᶜ : Set (ℕ × A)) :=
                    (measurableSet_singleton i).prod hBm.compl
                  rw [Measure.sum_apply _ hmB, tsum_eq_zero_add' ENNReal.summable, h0s _ hmB]
                  have : Prod.mk i ⁻¹' ({i} ×ˢ Bᶜ : Set (ℕ × A)) = Bᶜ := by ext a; simp
                  rw [this, hρ2, Measure.restrict_apply hBm.compl, Set.inter_self]
                  have : ∀ n, ν2 (n + 1) ({i} ×ˢ Bᶜ) = 0 := fun n => by rw [hsucc]; exact hW2 _ _
                  simp only [this, tsum_zero, add_zero]
                have hm2prop : ∀ k, k ≠ i → ∀ S : Set A, MeasurableSet S →
                    Measure.sum ν2 ({k} ×ˢ S) = Measure.sum ν2 ({k} ×ˢ Set.univ) * φ.rule k S := by
                  intro k hk S hS
                  have hkS : MeasurableSet ({k} ×ˢ S : Set (ℕ × A)) := (measurableSet_singleton k).prod hS
                  rw [Measure.sum_apply _ hkS, Measure.sum_apply _ (hsm k),
                    tsum_eq_zero_add' (f := fun n => ν2 n ({k} ×ˢ S)) ENNReal.summable,
                    tsum_eq_zero_add' (f := fun n => ν2 n ({k} ×ˢ Set.univ)) ENNReal.summable,
                    h0s _ hkS, h0s _ (hsm k)]
                  have e1 : Prod.mk i ⁻¹' ({k} ×ˢ S : Set (ℕ × A)) = ∅ := by
                    ext a; simp [Ne.symm hk]
                  have e2 : Prod.mk i ⁻¹' ({k} ×ˢ Set.univ : Set (ℕ × A)) = ∅ := by
                    ext a; simp [Ne.symm hk]
                  rw [e1, e2, measure_empty, zero_add, zero_add, ← ENNReal.tsum_mul_right]
                  congr 1; ext n
                  rw [hsucc]; exact hW3 _ k hk S hS
                have hunivS : (⋃ j : ℕ, ({j} ×ˢ Set.univ : Set (ℕ × A))) = Set.univ := by
                  ext p; simp
                have hdisjS : Pairwise (Function.onFun Disjoint fun j : ℕ => ({j} ×ˢ Set.univ : Set (ℕ × A))) :=
                  fun a b h => Set.disjoint_prod.2 (Or.inl (Set.disjoint_singleton.2 h))
                have hinv2 : ∀ j, ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) = Measure.sum ν2 ({j} ×ˢ Set.univ) := by
                  intro j
                  rcases eq_or_ne j i with hj | hj
                  · rw [hj]
                    have hF : ∑' j, ∫⁻ p, M.P p {j} ∂(Measure.sum ν2) = Measure.sum ν2 Set.univ := by
                      rw [← lintegral_tsum fun j => (M.P.measurable_coe (measurableSet_singleton j)).aemeasurable]
                      have : ∀ p : ℕ × A, ∑' j, M.P p {j} = 1 := by
                        intro p
                        rw [← measure_iUnion (fun a b h => Set.disjoint_singleton.2 h)
                          (fun j => measurableSet_singleton j), Set.iUnion_of_singleton, measure_univ]
                      simp_rw [this, lintegral_one]
                    have hG : ∑' j, Measure.sum ν2 ({j} ×ˢ Set.univ) = Measure.sum ν2 Set.univ := by
                      rw [← measure_iUnion hdisjS hsm, hunivS]
                    have hsplit : ∀ f : ℕ → ℝ≥0∞, ∑' j, f j = f i + ∑' j, if j = i then 0 else f j :=
                      fun f => by convert ENNReal.tsum_eq_add_tsum_ite (f := f) i
                    rw [hsplit] at hF hG
                    have hite : (∑' j, if j = i then 0 else ∫⁻ p, M.P p {j} ∂(Measure.sum ν2)) =
                        ∑' j, if j = i then 0 else Measure.sum ν2 ({j} ×ˢ Set.univ) := by
                      congr 1; ext j; split_ifs with h
                      · rfl
                      · exact (hm2s j h).symm
                    rw [hite] at hF
                    have hfin : (∑' j, if j = i then 0 else Measure.sum ν2 ({j} ×ˢ Set.univ)) ≠ ⊤ :=
                      ne_top_of_le_ne_top hm2fin (hG ▸ le_add_self)
                    exact (ENNReal.add_left_inj hfin).1 (hF.trans hG.symm)
                  · exact (hm2s j hj).symm
                obtain ⟨y', hy'⟩ : ∃ y : Measure (ℕ × A), y = c • Measure.sum ν2 := ⟨_, rfl⟩
                have hy'le : y' ≤ μ := by
                  intro s
                  have h1 := hkac' s
                  rw [Measure.smul_apply, smul_eq_mul] at h1
                  rw [hy', Measure.smul_apply, smul_eq_mul]
                  exact (mul_le_mul_right (hm2le s) c).trans h1
                have hy'fin : IsFiniteMeasure y' := ⟨by
                  rw [hy', Measure.smul_apply, smul_eq_mul]
                  exact ENNReal.mul_lt_top hcT.lt_top hm2fin.lt_top⟩
                have hy'inv : ∀ j, ∫⁻ p, M.P p {j} ∂y' = y' ({j} ×ˢ Set.univ) := by
                  intro j
                  rw [hy', lintegral_smul_measure, hinv2 j, Measure.smul_apply, smul_eq_mul]
                have hy'B : y' ({i} ×ˢ B) = 0 := by
                  rw [hy', Measure.smul_apply, hm2iB, smul_zero]
                have hy'Bc : y' ({i} ×ˢ Bᶜ) = μ ({i} ×ˢ Bᶜ) := by
                  rw [hy', Measure.smul_apply, hm2iBc, smul_eq_mul, hμiS i Bᶜ hBm.compl, hc]
                have hy'prop : ∀ k, k ≠ i → ∀ S : Set A, MeasurableSet S →
                    y' ({k} ×ˢ S) = y' ({k} ×ˢ Set.univ) * φ.rule k S := by
                  intro k hk S hS
                  rw [hy', Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
                    hm2prop k hk S hS, mul_assoc]
                obtain ⟨D, hD'⟩ : ∃ D : Measure (ℕ × A), D = μ - y' := ⟨_, rfl⟩
                have hD : D + y' = μ := by rw [hD']; exact Measure.sub_add_cancel_of_le hy'le
                have hDs : ∀ s, D s + y' s = μ s := fun s => by rw [← hD, Measure.add_apply]
                have hDfin : IsFiniteMeasure D := ⟨by
                  refine lt_of_le_of_lt ?_ (measure_lt_top μ Set.univ)
                  rw [← hDs]; exact le_self_add⟩
                have hDinv : ∀ j, ∫⁻ p, M.P p {j} ∂D = D ({j} ×ˢ Set.univ) := by
                  intro j
                  have h1 := hinv j
                  rw [← hD, lintegral_add_measure, hy'inv j, Measure.add_apply] at h1
                  exact (ENNReal.add_left_inj (measure_ne_top y' _)).1 h1
                have hDBc : D ({i} ×ˢ Bᶜ) = 0 := by
                  have h1 := hDs ({i} ×ˢ Bᶜ)
                  rw [hy'Bc] at h1
                  exact (ENNReal.add_left_inj (measure_ne_top μ _)).1 (h1.trans (zero_add _).symm)
                have hDprop : ∀ k, k ≠ i → ∀ S : Set A, MeasurableSet S →
                    D ({k} ×ˢ S) = D ({k} ×ˢ Set.univ) * φ.rule k S := by
                  intro k hk S hS
                  have h1 := hDs ({k} ×ˢ S)
                  have h2 := hDs ({k} ×ˢ Set.univ)
                  rw [hμiS k S hS, ← h2, add_mul, hy'prop k hk S hS] at h1
                  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (measure_ne_top y' _)
                    (measure_ne_top _ _))).1 h1
                exact ⟨D, y', hDfin, hy'fin, hD, hDinv, hy'inv, hDBc, hy'B, hDprop, hy'prop⟩
              have EXT : ∀ Z1 Z2 Z3 Z4 : Measure (ℕ × A), IsFiniteMeasure Z1 → IsFiniteMeasure Z2 →
                  IsFiniteMeasure Z3 → IsFiniteMeasure Z4 → Z1 + Z2 = μ → Z3 + Z4 = μ →
                  (∀ j, ∫⁻ p, M.P p {j} ∂Z1 = Z1 ({j} ×ˢ Set.univ)) →
                  (∀ j, ∫⁻ p, M.P p {j} ∂Z2 = Z2 ({j} ×ˢ Set.univ)) →
                  (∀ j, ∫⁻ p, M.P p {j} ∂Z3 = Z3 ({j} ×ˢ Set.univ)) →
                  (∀ j, ∫⁻ p, M.P p {j} ∂Z4 = Z4 ({j} ×ˢ Set.univ)) →
                  ∀ x1 x2 x3 : ℝ, x1 * (Z1 Set.univ).toReal + x2 * (Z2 Set.univ).toReal +
                      x3 * (Z3 Set.univ).toReal = 0 →
                    x1 * ∫ p, g p ∂Z1 + x2 * ∫ p, g p ∂Z2 + x3 * ∫ p, g p ∂Z3 = 0 →
                    ∀ S, MeasurableSet S →
                      x1 * (Z1 S).toReal + x2 * (Z2 S).toReal + x3 * (Z3 S).toReal = 0 := by
                clear F_stable F_occ F_fwd F_recon hkac hstr hsl hμiS hμpos hpos SPLIT hμeq hslice
                intro Z1 Z2 Z3 Z4 hf1 hf2 hf3 hf4 h12 h34 hi1 hi2 hi3 hi4 x1 x2 x3 hxm hxg S hS
                have hgi : ∀ ν : Measure (ℕ × A), IsFiniteMeasure ν → Integrable g ν := by
                  intro ν _
                  obtain ⟨C, hC⟩ := hgb
                  exact Integrable.of_bound hg.aestronglyMeasurable C
                    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC p)
                obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + |x1| + |x2| + |x3| := ⟨_, rfl⟩
                have hDpos : 0 < D := by rw [hD]; positivity
                obtain ⟨y1, hy1⟩ : ∃ y : ℝ, y = x1 / (4 * D) := ⟨_, rfl⟩
                obtain ⟨y2, hy2⟩ : ∃ y : ℝ, y = x2 / (4 * D) := ⟨_, rfl⟩
                obtain ⟨y3, hy3⟩ : ∃ y : ℝ, y = x3 / (4 * D) := ⟨_, rfl⟩
                have hyb : ∀ x : ℝ, |x| ≤ D → |x / (4 * D)| ≤ 1 / 4 := by
                  intro x hx
                  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 4 * D), div_le_iff₀ (by linarith : (0:ℝ) < 4 * D)]
                  linarith
                have hb1 : |y1| ≤ 1 / 4 := by
                  rw [hy1]; exact hyb x1 (by rw [hD]; linarith [abs_nonneg x2, abs_nonneg x3])
                have hb2 : |y2| ≤ 1 / 4 := by
                  rw [hy2]; exact hyb x2 (by rw [hD]; linarith [abs_nonneg x1, abs_nonneg x3])
                have hb3 : |y3| ≤ 1 / 4 := by
                  rw [hy3]; exact hyb x3 (by rw [hD]; linarith [abs_nonneg x2, abs_nonneg x1])
                have hcoef : ∀ s y : ℝ, |s| ≤ 1 → |y| ≤ 1 / 4 → 0 ≤ 1 / 2 + s * y := by
                  intro s y hs hy
                  have h1 : |s * y| ≤ 1 * (1 / 4) := by
                    rw [abs_mul]; exact mul_le_mul hs hy (abs_nonneg _) zero_le_one
                  have := neg_abs_le (s * y)
                  linarith
                obtain ⟨ν, hν⟩ : ∃ ν : ℝ → Measure (ℕ × A), ν = fun s =>
                    ENNReal.ofReal (1 / 2 + s * y1) • Z1 + ENNReal.ofReal (1 / 2 + s * y2) • Z2 +
                      ENNReal.ofReal (1 / 2 + s * y3) • Z3 + ENNReal.ofReal (1 / 2) • Z4 := ⟨_, rfl⟩
                have hval : ∀ s : ℝ, |s| ≤ 1 → ∀ T, (ν s T).toReal =
                    (1 / 2 + s * y1) * (Z1 T).toReal + (1 / 2 + s * y2) * (Z2 T).toReal +
                      (1 / 2 + s * y3) * (Z3 T).toReal + 1 / 2 * (Z4 T).toReal := by
                  intro s hs T
                  have c1 := hcoef s y1 hs hb1
                  have c2 := hcoef s y2 hs hb2
                  have c3 := hcoef s y3 hs hb3
                  rw [hν]
                  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
                  have f1 : ENNReal.ofReal (1 / 2 + s * y1) * Z1 T ≠ ⊤ :=
                    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
                  have f2 : ENNReal.ofReal (1 / 2 + s * y2) * Z2 T ≠ ⊤ :=
                    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
                  have f3 : ENNReal.ofReal (1 / 2 + s * y3) * Z3 T ≠ ⊤ :=
                    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
                  have f4 : ENNReal.ofReal (1 / 2) * Z4 T ≠ ⊤ :=
                    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
                  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2⟩, f3⟩) f4,
                    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2⟩) f3, ENNReal.toReal_add f1 f2]
                  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal c1, ENNReal.toReal_ofReal c2,
                    ENNReal.toReal_ofReal c3, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                have hS12 : ∀ T, (Z1 T).toReal + (Z2 T).toReal = (μ T).toReal := by
                  intro T
                  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.add_apply, h12]
                have hS34 : ∀ T, (Z3 T).toReal + (Z4 T).toReal = (μ T).toReal := by
                  intro T
                  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.add_apply, h34]
                have hym : y1 * (Z1 Set.univ).toReal + y2 * (Z2 Set.univ).toReal +
                    y3 * (Z3 Set.univ).toReal = 0 := by
                  have : y1 * (Z1 Set.univ).toReal + y2 * (Z2 Set.univ).toReal +
                      y3 * (Z3 Set.univ).toReal = (x1 * (Z1 Set.univ).toReal + x2 * (Z2 Set.univ).toReal +
                      x3 * (Z3 Set.univ).toReal) / (4 * D) := by
                    rw [hy1, hy2, hy3]; ring
                  rw [this, hxm, zero_div]
                have hyg : y1 * ∫ p, g p ∂Z1 + y2 * ∫ p, g p ∂Z2 + y3 * ∫ p, g p ∂Z3 = 0 := by
                  have : y1 * ∫ p, g p ∂Z1 + y2 * ∫ p, g p ∂Z2 + y3 * ∫ p, g p ∂Z3 =
                      (x1 * ∫ p, g p ∂Z1 + x2 * ∫ p, g p ∂Z2 + x3 * ∫ p, g p ∂Z3) / (4 * D) := by
                    rw [hy1, hy2, hy3]; ring
                  rw [this, hxg, zero_div]
                have hνP : ∀ s : ℝ, |s| ≤ 1 → IsProbabilityMeasure (ν s) := by
                  intro s hs
                  constructor
                  have h1 := hval s hs Set.univ
                  have h2 := hS12 Set.univ
                  have h3 := hS34 Set.univ
                  have hμ1 : (μ Set.univ).toReal = 1 := by rw [measure_univ, ENNReal.toReal_one]
                  rw [hμ1] at h2 h3
                  have h4 : (ν s Set.univ).toReal = 1 := by
                    rw [h1]; linear_combination (1 / 2) * h2 + (1 / 2) * h3 + s * hym
                  have hne : ν s Set.univ ≠ ⊤ := by
                    intro htop; rw [htop, ENNReal.toReal_top] at h4; exact zero_ne_one h4
                  rw [← ENNReal.ofReal_toReal hne, h4, ENNReal.ofReal_one]
                have hG12 : ∫ p, g p ∂Z1 + ∫ p, g p ∂Z2 = ∫ p, g p ∂μ := by
                  rw [← integral_add_measure (hgi Z1 hf1) (hgi Z2 hf2), h12]
                have hG34 : ∫ p, g p ∂Z3 + ∫ p, g p ∂Z4 = ∫ p, g p ∂μ := by
                  rw [← integral_add_measure (hgi Z3 hf3) (hgi Z4 hf4), h34]
                have hνH : ∀ s : ℝ, |s| ≤ 1 → ν s ∈ occR M ∩ {ψ | ∫ p, g p ∂ψ ≤ a} := by
                  intro s hs
                  have c1 := hcoef s y1 hs hb1
                  have c2 := hcoef s y2 hs hb2
                  have c3 := hcoef s y3 hs hb3
                  refine ⟨(F_charR _).2 ⟨hνP s hs, fun j => ?_⟩, ?_⟩
                  · rw [hν]
                    simp only [lintegral_add_measure, lintegral_smul_measure, Measure.add_apply,
                      Measure.smul_apply, smul_eq_mul, hi1 j, hi2 j, hi3 j, hi4 j]
                  · show ∫ p, g p ∂(ν s) ≤ a
                    have hI1 := (hgi Z1 hf1).smul_measure (ENNReal.ofReal_ne_top (r := 1 / 2 + s * y1))
                    have hI2 := (hgi Z2 hf2).smul_measure (ENNReal.ofReal_ne_top (r := 1 / 2 + s * y2))
                    have hI3 := (hgi Z3 hf3).smul_measure (ENNReal.ofReal_ne_top (r := 1 / 2 + s * y3))
                    have hI4 := (hgi Z4 hf4).smul_measure (ENNReal.ofReal_ne_top (r := 1 / 2))
                    have hμa : ∫ p, g p ∂μ ≤ a := hμH.2
                    rw [hν]
                    dsimp only
                    rw [integral_add_measure ((hI1.add_measure hI2).add_measure hI3) hI4,
                      integral_add_measure (hI1.add_measure hI2) hI3, integral_add_measure hI1 hI2]
                    simp only [integral_smul_measure, ENNReal.toReal_ofReal c1, ENNReal.toReal_ofReal c2,
                      ENNReal.toReal_ofReal c3, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
                      smul_eq_mul]
                    have : (1 / 2 + s * y1) * ∫ p, g p ∂Z1 + (1 / 2 + s * y2) * ∫ p, g p ∂Z2 +
                        (1 / 2 + s * y3) * ∫ p, g p ∂Z3 + 1 / 2 * ∫ p, g p ∂Z4 = ∫ p, g p ∂μ := by
                      linear_combination (1 / 2) * hG12 + (1 / 2) * hG34 + s * hyg
                    linarith
                have hs1 : |(1 : ℝ)| ≤ 1 := by norm_num
                have hs2 : |(-1 : ℝ)| ≤ 1 := by norm_num
                have hseg : μ ∈ openSegment ℝ≥0∞ (ν 1) (ν (-1)) := by
                  haveI := hνP 1 hs1
                  haveI := hνP (-1) hs2
                  refine ⟨2⁻¹, 2⁻¹, by simp, by simp, ENNReal.inv_two_add_inv_two, ?_⟩
                  ext T hT
                  have f1 : 2⁻¹ * ν 1 T ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
                  have f2 : 2⁻¹ * ν (-1) T ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
                  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
                  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨f1, f2⟩)
                    (measure_ne_top _ _)).1 ?_
                  rw [ENNReal.toReal_add f1 f2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
                    ENNReal.toReal_ofNat, hval 1 hs1, hval (-1) hs2]
                  linear_combination (1 / 2) * hS12 T + (1 / 2) * hS34 T
                have heq : ν 1 = μ := hμext.2 (hνH 1 hs1) (hνH (-1) hs2) hseg
                have h1 := hval 1 hs1 S
                rw [heq] at h1
                have hya : y1 * (Z1 S).toReal + y2 * (Z2 S).toReal + y3 * (Z3 S).toReal = 0 := by
                  linear_combination -h1 - (1 / 2) * hS12 S - (1 / 2) * hS34 S
                have : x1 * (Z1 S).toReal + x2 * (Z2 S).toReal + x3 * (Z3 S).toReal =
                    (4 * D) * (y1 * (Z1 S).toReal + y2 * (Z2 S).toReal + y3 * (Z3 S).toReal) := by
                  rw [hy1, hy2, hy3]; field_simp
                rw [this, hya, mul_zero]
              have SOLVE : ∀ m1 m2 m3 γ1 γ2 γ3 : ℝ, 0 < m1 → ∃ x1 x2 x3 : ℝ,
                  ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0) ∧ x1 * m1 + x2 * m2 + x3 * m3 = 0 ∧
                    x1 * γ1 + x2 * γ2 + x3 * γ3 = 0 := by
                intro m1 m2 m3 γ1 γ2 γ3 hm1
                by_cases h : m1 * γ2 - m2 * γ1 = 0
                · refine ⟨m2, -m1, 0, fun h' => hm1.ne' (by linarith [h'.2.1]), by ring, ?_⟩
                  linear_combination -h
                · refine ⟨m2 * γ3 - m3 * γ2, m3 * γ1 - m1 * γ3, m1 * γ2 - m2 * γ1,
                    fun h' => h h'.2.2, by ring, by ring⟩
              have DIRAC : ∀ ρ : Measure A, IsFiniteMeasure ρ → ρ Set.univ ≠ 0 →
                  (∀ C : Set A, MeasurableSet C → ρ C = 0 ∨ ρ Cᶜ = 0) →
                  ∃ b : A, ρ = ρ Set.univ • Measure.dirac b := by
                intro ρ hρf hρ0 hno
                have hball : ∀ n : ℕ, ∃ x : A, ρ (Metric.ball x (1 / ((n : ℝ) + 1)))ᶜ = 0 := by
                  intro n
                  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := A))
                    (Nat.one_div_pos_of_nat (n := n))
                  by_contra hx
                  push Not at hx
                  have h0 : ∀ x ∈ t, ρ (Metric.ball x (1 / ((n : ℝ) + 1))) = 0 := by
                    intro x _
                    rcases hno (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball.measurableSet with h | h
                    · exact h
                    · exact absurd h (hx x)
                  exact hρ0 (measure_mono_null hcov ((measure_biUnion_null_iff htf.countable).2 h0))
                choose x hx using hball
                set S := ⋂ n, Metric.ball (x n) (1 / ((n : ℝ) + 1)) with hS
                have hSc : ρ Sᶜ = 0 := by
                  rw [hS, Set.compl_iInter]; exact measure_iUnion_null hx
                obtain ⟨a, ha⟩ : S.Nonempty := by
                  by_contra hne
                  rw [Set.not_nonempty_iff_eq_empty] at hne
                  rw [hne, Set.compl_empty] at hSc
                  exact hρ0 hSc
                have hSa : S ⊆ {a} := by
                  intro b hbS
                  simp only [Set.mem_singleton_iff]
                  apply dist_le_zero.1
                  refine le_of_forall_pos_le_add fun ε hε => ?_
                  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
                  have h1 : dist b (x n) < 1 / ((n : ℝ) + 1) := Set.mem_iInter.1 hbS n
                  have h2 : dist a (x n) < 1 / ((n : ℝ) + 1) := Set.mem_iInter.1 ha n
                  have := dist_triangle_right b a (x n)
                  linarith
                have hac : ρ {a}ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hSa) hSc
                refine ⟨a, ?_⟩
                ext T hT
                rw [Measure.smul_apply, Measure.dirac_apply' _ hT, smul_eq_mul]
                by_cases haT : a ∈ T
                · rw [Set.indicator_of_mem haT, Pi.one_apply, mul_one]
                  have h1 : ρ Tᶜ = 0 := measure_mono_null (fun b hb => by
                    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                    rintro rfl; exact hb haT) hac
                  rw [← measure_add_measure_compl hT, h1, add_zero]
                · rw [Set.indicator_of_notMem haT, mul_zero]
                  exact measure_mono_null (fun b hb => by
                    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                    rintro rfl; exact haT hb) hac
              have CASEB : ∀ (i : ℕ) (B1 B2 B3 : Set A), MeasurableSet B1 → MeasurableSet B2 →
                  MeasurableSet B3 → Disjoint B1 B2 → Disjoint B1 B3 → Disjoint B2 B3 →
                  φ.rule i B1 ≠ 0 → φ.rule i B2 ≠ 0 → φ.rule i B3 ≠ 0 → False := by
                intro i B1 B2 B3 hB1 hB2 hB3 h12 h13 h23 hp1 hp2 hp3
                obtain ⟨ζ1, ζ2, hf1, hf2, hs12, hi1, hi2, hz1, hz2, -, -⟩ := SPLIT i B1 hB1
                obtain ⟨ξ1, ξ2, hg1, hg2, hs34, hj1, hj2, hw1, hw2, -, -⟩ := SPLIT i B2 hB2
                have hmS : ∀ S : Set A, MeasurableSet S → MeasurableSet (({i} : Set ℕ) ×ˢ S) :=
                  fun S hS => (measurableSet_singleton i).prod hS
                have hfill : ∀ Z Z' : Measure (ℕ × A), Z + Z' = μ → ∀ S, Z' S = 0 → Z S = μ S :=
                  fun Z Z' h S h0 => by rw [← h, Measure.add_apply, h0, add_zero]
                have hfill' : ∀ Z Z' : Measure (ℕ × A), Z + Z' = μ → ∀ S, Z S = 0 → Z' S = μ S :=
                  fun Z Z' h S h0 => by rw [← h, Measure.add_apply, h0, zero_add]
                have hsub : ∀ S T : Set A, Disjoint S T → (({i} : Set ℕ) ×ˢ S) ⊆ {i} ×ˢ Tᶜ :=
                  fun S T h => Set.prod_mono subset_rfl (fun x hx hxT => Set.disjoint_left.1 h hx hxT)
                have e11 : ζ1 ({i} ×ˢ B1) = μ ({i} ×ˢ B1) := hfill _ _ hs12 _ hz2
                have e31 : ξ1 ({i} ×ˢ B1) = 0 := measure_mono_null (hsub _ _ h12) hw1
                have e13 : ζ1 ({i} ×ˢ B3) = 0 := measure_mono_null (hsub _ _ h13.symm) hz1
                have e33 : ξ1 ({i} ×ˢ B3) = 0 := measure_mono_null (hsub _ _ h23.symm) hw1
                have e23 : ζ2 ({i} ×ˢ B3) = μ ({i} ×ˢ B3) := hfill' _ _ hs12 _ e13
                have e12 : ζ1 ({i} ×ˢ B2) = 0 := measure_mono_null (hsub _ _ h12.symm) hz1
                have e22 : ζ2 ({i} ×ˢ B2) = μ ({i} ×ˢ B2) := hfill' _ _ hs12 _ e12
                have e32 : ξ1 ({i} ×ˢ B2) = μ ({i} ×ˢ B2) := hfill _ _ hs34 _ hw2
                have hm1 : 0 < (ζ1 Set.univ).toReal := by
                  have h1 := hμpos i B1 hB1 hp1
                  rw [← e11] at h1
                  exact lt_of_lt_of_le h1 (ENNReal.toReal_mono (measure_ne_top _ _)
                    (measure_mono (Set.subset_univ _)))
                obtain ⟨x1, x2, x3, hx0, hxm, hxg⟩ := SOLVE _ _ _ (∫ p, g p ∂ζ1) (∫ p, g p ∂ζ2)
                  (∫ p, g p ∂ξ1) hm1
                have hE := EXT ζ1 ζ2 ξ1 ξ2 hf1 hf2 hg1 hg2 hs12 hs34 hi1 hi2 hj1 hj2 x1 x2 x3 hxm hxg
                have q1 := hE _ (hmS B1 hB1)
                have q2 := hE _ (hmS B2 hB2)
                have q3 := hE _ (hmS B3 hB3)
                rw [e11, hz2, e31] at q1
                rw [e12, e22, e32] at q2
                rw [e13, e23, e33] at q3
                simp only [ENNReal.toReal_zero, mul_zero, add_zero, zero_add] at q1 q2 q3
                have r1 : x1 = 0 := (mul_eq_zero.1 q1).resolve_right (hμpos i B1 hB1 hp1).ne'
                have r2 : x2 = 0 := (mul_eq_zero.1 q3).resolve_right (hμpos i B3 hB3 hp3).ne'
                have q2' : x3 * (μ ({i} ×ˢ B2)).toReal = 0 := by rw [r2] at q2; linarith
                have r3 : x3 = 0 := (mul_eq_zero.1 q2').resolve_right (hμpos i B2 hB2 hp2).ne'
                exact hx0 ⟨r1, r2, r3⟩
              have CASEA : ∀ (i j : ℕ) (B B' : Set A), i ≠ j → MeasurableSet B → MeasurableSet B' →
                  φ.rule i B ≠ 0 → φ.rule i Bᶜ ≠ 0 → φ.rule j B' ≠ 0 → φ.rule j B'ᶜ ≠ 0 → False := by
                intro i j B B' hij hB hB' hp1 hp2 hq1 hq2
                obtain ⟨ζ1, ζ2, hf1, hf2, hs12, hi1, hi2, hz1, hz2, hpr1, hpr2⟩ := SPLIT i B hB
                obtain ⟨ξ1, ξ2, hg1, hg2, hs34, hj1, hj2, hw1, hw2, -, -⟩ := SPLIT j B' hB'
                have hfill : ∀ Z Z' : Measure (ℕ × A), Z + Z' = μ → ∀ S, Z' S = 0 → Z S = μ S :=
                  fun Z Z' h S h0 => by rw [← h, Measure.add_apply, h0, add_zero]
                have hfill' : ∀ Z Z' : Measure (ℕ × A), Z + Z' = μ → ∀ S, Z S = 0 → Z' S = μ S :=
                  fun Z Z' h S h0 => by rw [← h, Measure.add_apply, h0, zero_add]
                have hji : j ≠ i := Ne.symm hij
                have hm1 : 0 < (ζ1 Set.univ).toReal := by
                  have h1 := hμpos i B hB hp1
                  rw [← hfill _ _ hs12 _ hz2] at h1
                  exact lt_of_lt_of_le h1 (ENNReal.toReal_mono (measure_ne_top _ _)
                    (measure_mono (Set.subset_univ _)))
                obtain ⟨x1, x2, x3, hx0, hxm, hxg⟩ := SOLVE _ _ _ (∫ p, g p ∂ζ1) (∫ p, g p ∂ζ2)
                  (∫ p, g p ∂ξ1) hm1
                have hE := EXT ζ1 ζ2 ξ1 ξ2 hf1 hf2 hg1 hg2 hs12 hs34 hi1 hi2 hj1 hj2 x1 x2 x3 hxm hxg
                have qT' := hE _ ((measurableSet_singleton j).prod hB'.compl)
                have qT := hE _ ((measurableSet_singleton j).prod hB')
                have qS := hE _ ((measurableSet_singleton i).prod hB)
                have qS' := hE _ ((measurableSet_singleton i).prod hB.compl)
                rw [hpr1 j hji _ hB'.compl, hpr2 j hji _ hB'.compl, hw1, ENNReal.toReal_mul,
                  ENNReal.toReal_mul] at qT'
                rw [hpr1 j hji _ hB', hpr2 j hji _ hB', hfill _ _ hs34 _ hw2, ENNReal.toReal_mul,
                  ENNReal.toReal_mul] at qT
                rw [hfill _ _ hs12 _ hz2, hz2] at qS
                rw [hz1, hfill' _ _ hs12 _ hz1] at qS'
                simp only [ENNReal.toReal_zero, mul_zero, add_zero, zero_add] at qT' qS qS'
                have hq : 0 < (φ.rule j B'ᶜ).toReal := ENNReal.toReal_pos hq2 (measure_ne_top _ _)
                have hw : x1 * (ζ1 ({j} ×ˢ Set.univ)).toReal + x2 * (ζ2 ({j} ×ˢ Set.univ)).toReal = 0 := by
                  have : (x1 * (ζ1 ({j} ×ˢ Set.univ)).toReal + x2 * (ζ2 ({j} ×ˢ Set.univ)).toReal) *
                      (φ.rule j B'ᶜ).toReal = 0 := by linear_combination qT'
                  exact (mul_eq_zero.1 this).resolve_right hq.ne'
                have h3 : x3 * (μ ({j} ×ˢ B')).toReal = 0 := by
                  linear_combination qT - (φ.rule j B').toReal * hw
                have r3 : x3 = 0 := (mul_eq_zero.1 h3).resolve_right (hμpos j B' hB' hq1).ne'
                rw [r3, zero_mul, add_zero] at qS qS'
                have r1 : x1 = 0 := (mul_eq_zero.1 qS).resolve_right (hμpos i B hB hp1).ne'
                have r2 : x2 = 0 := (mul_eq_zero.1 qS').resolve_right (hμpos i Bᶜ hB.compl hp2).ne'
                exact hx0 ⟨r1, r2, r3⟩
              have NDS : ∀ i, (¬∃ b, φ.rule i = Measure.dirac b) →
                  ∃ B, MeasurableSet B ∧ φ.rule i B ≠ 0 ∧ φ.rule i Bᶜ ≠ 0 := by
                intro i hnd
                by_contra hno
                push Not at hno
                obtain ⟨b, hb⟩ := DIRAC (φ.rule i) inferInstance (by simp) (fun C hC => by
                  by_cases h : φ.rule i C = 0
                  · exact Or.inl h
                  · exact Or.inr (hno C hC h))
                exact hnd ⟨b, by rw [measure_univ, one_smul] at hb; exact hb⟩
              have TWO : ∀ i, ∃ (b₁ b₂ : A) (t : ℝ≥0∞), t ≤ 1 ∧
                  φ.rule i = t • Measure.dirac b₁ + (1 - t) • Measure.dirac b₂ := by
                intro i
                by_contra hnot
                by_cases hD : ∃ b, φ.rule i = Measure.dirac b
                · obtain ⟨b, hb⟩ := hD
                  exact hnot ⟨b, b, 1, le_rfl, by rw [hb]; simp⟩
                obtain ⟨B, hBm, hB1, hB2⟩ := NDS i hD
                by_cases h1 : ∀ C : Set A, MeasurableSet C → (φ.rule i).restrict B C = 0 ∨
                    ((φ.rule i).restrict B) Cᶜ = 0
                · by_cases h2 : ∀ C : Set A, MeasurableSet C → (φ.rule i).restrict Bᶜ C = 0 ∨
                      ((φ.rule i).restrict Bᶜ) Cᶜ = 0
                  · obtain ⟨b1, hb1⟩ := DIRAC ((φ.rule i).restrict B) inferInstance
                      (by rw [Measure.restrict_apply_univ]; exact hB1) h1
                    obtain ⟨b2, hb2⟩ := DIRAC ((φ.rule i).restrict Bᶜ) inferInstance
                      (by rw [Measure.restrict_apply_univ]; exact hB2) h2
                    rw [Measure.restrict_apply_univ] at hb1 hb2
                    refine hnot ⟨b1, b2, φ.rule i B, prob_le_one, ?_⟩
                    rw [← prob_compl_eq_one_sub hBm, ← hb1, ← hb2, Measure.restrict_add_restrict_compl hBm]
                  · push Not at h2
                    obtain ⟨C, hC, hC1, hC2⟩ := h2
                    rw [Measure.restrict_apply hC] at hC1
                    rw [Measure.restrict_apply hC.compl] at hC2
                    exact CASEB i (C ∩ Bᶜ) (Cᶜ ∩ Bᶜ) B (hC.inter hBm.compl) (hC.compl.inter hBm.compl) hBm
                      (Set.disjoint_left.2 fun x h h' => h'.1 h.1)
                      (Set.disjoint_left.2 fun x h h' => h.2 h')
                      (Set.disjoint_left.2 fun x h h' => h.2 h') hC1 hC2 hB1
                · push Not at h1
                  obtain ⟨C, hC, hC1, hC2⟩ := h1
                  rw [Measure.restrict_apply hC] at hC1
                  rw [Measure.restrict_apply hC.compl] at hC2
                  exact CASEB i (C ∩ B) (Cᶜ ∩ B) Bᶜ (hC.inter hBm) (hC.compl.inter hBm) hBm.compl
                    (Set.disjoint_left.2 fun x h h' => h'.1 h.1)
                    (Set.disjoint_left.2 fun x h h' => h' h.2)
                    (Set.disjoint_left.2 fun x h h' => h' h.2) hC1 hC2 hB2
              have ONE : ∀ i j, i ≠ j → (∃ b, φ.rule i = Measure.dirac b) ∨ (∃ b, φ.rule j = Measure.dirac b) := by
                intro i j hij
                by_contra hc
                push Not at hc
                obtain ⟨B, hB, h1, h2⟩ := NDS i (fun ⟨b, hb⟩ => hc.1 b hb)
                obtain ⟨B', hB', h1', h2'⟩ := NDS j (fun ⟨b, hb⟩ => hc.2 b hb)
                exact CASEA i j B B' hij hB hB' h1 h2 h1' h2'
              by_cases hall : ∀ i, ∃ b, φ.rule i = Measure.dirac b
              · exact ⟨0, fun i _ => hall i, TWO 0⟩
              · push Not at hall
                obtain ⟨i₀, hi₀⟩ := hall
                refine ⟨i₀, fun i hi => ?_, TWO i₀⟩
                rcases ONE i i₀ hi with h | h
                · exact h
                · obtain ⟨b, hb⟩ := h
                  exact absurd hb (hi₀ b)
