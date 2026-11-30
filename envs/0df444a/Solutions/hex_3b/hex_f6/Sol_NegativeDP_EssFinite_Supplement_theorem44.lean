-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem44
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:47.705415+00:00
-- url     : https://prove2.me/submissions/58d9216e-7454-4b7c-9968-1f9fe0a0aea7

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 4.4 (p. 878), positive bounded case: for any policy `π`, any `ε > 0` and any
`p ∈ P(S)` there are a semi-Markov `τ` and a Markov `σ` with `I(τ) ≥ I(π) − ε` and
`pI(σ) ≥ pI(π) − ε`. -/
theorem solution (P : Pos.Problem S A) (π : Plan (S := S) (A := A)) (ε : ℝ) (hε : 0 < ε)
    (p : Measure S) [IsProbabilityMeasure p] :
    ∃ τ σ : Plan (S := S) (A := A), IsSemiMarkov τ ∧ IsMarkov σ ∧
      (∀ s, Pos.I P π s - ε ≤ Pos.I P τ s) ∧
      ∫ s, Pos.I P π s ∂p - ε ≤ ∫ s, Pos.I P σ s ∂p := by
        classical
        -- measurable choice of a support point
        have sel : ∀ (X : Type u_1) (Z : Type (max u_1 u_2)) [MeasurableSpace X] [TopologicalSpace Z]
            [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (μ : Kernel X Z) [IsFiniteKernel μ],
            (∀ x, μ x Set.univ ≠ 0) →
            ∃ z : X → Z, Measurable z ∧ ∀ x (F : Set Z), IsClosed F → μ x Fᶜ = 0 → z x ∈ F := by
          intro X Z _ _ _ _ _ μ _ hμ
          rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
          · exact ⟨fun x => (hX.false x).elim, measurable_of_empty _, fun x => (hX.false x).elim⟩
          have : Nonempty Z := by
            by_contra hne
            rw [not_nonempty_iff] at hne
            apply hμ x0
            rw [Set.univ_eq_empty_iff.2 hne, measure_empty]
          letI := TopologicalSpace.upgradeIsCompletelyMetrizable Z
          let Sg := {E : Set (X × Z) // MeasurableSet E ∧ ∀ x, μ x (Prod.mk x ⁻¹' E) ≠ 0}
          have step : ∀ (k : ℕ) (E : Sg), ∃ (E' : Sg) (f : X → Z), Measurable f ∧ E'.1 ⊆ E.1 ∧
              ∀ x z, (x, z) ∈ E'.1 → dist z (f x) < (1/2 : ℝ)^k := by
            rintro k ⟨E, hE, hEpos⟩
            let d := TopologicalSpace.denseSeq Z
            have hB : ∀ n, MeasurableSet {y : X × Z | y ∈ E ∧ dist y.2 (d n) < (1/2 : ℝ)^k} := by
              intro n
              refine hE.inter ?_
              exact measurableSet_lt (measurable_snd.dist measurable_const) measurable_const
            have hex : ∀ x, ∃ n, μ x (Prod.mk x ⁻¹' {y : X × Z | y ∈ E ∧ dist y.2 (d n) < (1/2 : ℝ)^k}) ≠ 0 := by
              intro x
              by_contra hcon
              push Not at hcon
              apply hEpos x
              refine measure_mono_null ?_ (measure_iUnion_null hcon)
              intro z hz
              obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Z).exists_dist_lt z
                (show (0:ℝ) < (1/2)^k by positivity)
              rw [Set.mem_iUnion]
              exact ⟨n, hz, hn⟩
            have hNm : Measurable (fun x => Nat.find (hex x)) := by
              apply measurable_find
              intro n
              have h1 := Kernel.measurable_kernel_prodMk_left (κ := μ) (hB n)
              exact (h1 (measurableSet_singleton 0)).compl
            refine ⟨⟨{y : X × Z | y ∈ E ∧ dist y.2 (d (Nat.find (hex y.1))) < (1/2 : ℝ)^k}, ?_, ?_⟩,
              fun x => d (Nat.find (hex x)), ?_, ?_, ?_⟩
            · refine hE.inter ?_
              exact measurableSet_lt (measurable_snd.dist
                ((measurable_from_nat (f := d)).comp (hNm.comp measurable_fst))) measurable_const
            · intro x
              exact Nat.find_spec (hex x)
            · exact (measurable_from_nat (f := d)).comp hNm
            · intro y hy
              exact hy.1
            · intro x z hz
              exact hz.2
          choose nx f hf hsub hdist using step
          let E0 : Sg := ⟨Set.univ, MeasurableSet.univ, fun x => by simpa using hμ x⟩
          let E : ℕ → Sg := fun k => Nat.rec E0 (fun k e => nx k e) k
          have hEs : ∀ k, E (k+1) = nx k (E k) := fun k => rfl
          let φ : ℕ → X → Z := fun k => f k (E k)
          have hφ : ∀ k x z, (x, z) ∈ (E (k+1)).1 → dist z (φ k x) < (1/2 : ℝ)^k := by
            intro k x z hz
            rw [hEs] at hz
            exact hdist k (E k) x z hz
          have hEsub : ∀ k, (E (k+1)).1 ⊆ (E k).1 := by
            intro k
            rw [hEs]
            exact hsub k (E k)
          have hcau : ∀ x, CauchySeq (fun k => φ k x) := by
            intro x
            refine cauchySeq_of_le_geometric (1/2 : ℝ) 2 (by norm_num) ?_
            intro k
            have hne : (Prod.mk x ⁻¹' (E (k+2)).1).Nonempty := by
              rw [Set.nonempty_iff_ne_empty]
              intro h0
              apply (E (k+2)).2.2 x
              rw [h0, measure_empty]
            obtain ⟨z, hz⟩ := hne
            have h1 := hφ (k+1) x z hz
            have h2 := hφ k x z (hEsub (k+1) hz)
            have h3 := dist_triangle_left (φ k x) (φ (k+1) x) z
            have h4 : (1/2:ℝ)^(k+1) ≤ (1/2:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          choose z hz using fun x => cauchySeq_tendsto_of_complete (hcau x)
          refine ⟨z, ?_, ?_⟩
          · refine measurable_of_tendsto_metrizable (fun k => hf k (E k)) ?_
            exact tendsto_pi_nhds.2 hz
          · intro x F hF h0
            by_contra hzF
            obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl (z x) hzF
            have e1 : ∀ᶠ k in atTop, dist (φ k x) (z x) < δ/2 :=
              (Metric.tendsto_nhds.1 (hz x)) (δ/2) (by positivity)
            have e2 : ∀ᶠ k : ℕ in atTop, (1/2:ℝ)^k < δ/2 :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
                (gt_mem_nhds (by positivity))
            obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
            apply (E (k+1)).2.2 x
            refine measure_mono_null ?_ h0
            intro y hy
            apply hball
            have h1 := hφ k x y hy
            have h3 := dist_triangle y (φ k x) (z x)
            rw [Metric.mem_ball]
            linarith
        -- Lemma 2.1
        have lem21 : ∀ (κ : Kernel (S × S) A) [IsMarkovKernel κ] (u : (S × S) × A → ℝ≥0∞),
            Measurable u → (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y, u y ≤ C) →
            ∃ g : S × S → A, Measurable g ∧ ∀ x, ∫⁻ a, u (x, a) ∂κ x ≤ u (x, g x) := by
          intro κ _ u hu hC
          obtain ⟨C, hCtop, hC⟩ := hC
          letI := upgradeStandardBorel S
          letI := upgradeStandardBorel A
          let B : Set ((S × S) × A) := {y | ∫⁻ a, u (y.1, a) ∂κ y.1 ≤ u y}
          have hBm : MeasurableSet B := by
            refine measurableSet_le ?_ hu
            exact (Measurable.lintegral_kernel_prod_right' (κ := κ) hu).comp measurable_fst
          have hmeq := BorelSpace.measurable_eq (α := (S × S) × A)
          have hcl0 : ∀ x : S × S, IsClosed (Prod.fst ⁻¹' {x} : Set ((S × S) × A)) :=
            fun x => isClosed_singleton.preimage continuous_fst
          have hcl0m : ∀ x : S × S, MeasurableSet (Prod.fst ⁻¹' {x} : Set ((S × S) × A)) :=
            fun x => (hcl0 x).measurableSet
          have hpol0 : PolishSpace ((S × S) × A) := inferInstance
          obtain ⟨t', ht'le, ht'pol, ht'cl, ht'op⟩ := hBm.isClopenable
          have hborel : @BorelSpace ((S × S) × A) t' _ := by
            refine @BorelSpace.mk _ t' _ ?_
            rw [hmeq]
            exact (borel_eq_borel_of_le ht'pol hpol0 ht'le).symm
          let μ : Kernel (S × S) ((S × S) × A) := (Kernel.id ×ₖ κ).restrict hBm
          have hμx : ∀ x (D : Set ((S × S) × A)), MeasurableSet D → μ x D = κ x {a | (x, a) ∈ D ∧ (x, a) ∈ B} := by
            intro x D hD
            have h1 : μ x D = (Kernel.id ×ₖ κ) x (D ∩ B) := by
              rw [Kernel.restrict_apply, Measure.restrict_apply hD]
            rw [h1, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
              Measure.map_apply (by fun_prop) (hD.inter hBm)]
            rfl
          have hfin : ∀ x, ∫⁻ a, u (x, a) ∂κ x ≠ ∞ := by
            intro x
            refine ne_top_of_le_ne_top hCtop ?_
            calc ∫⁻ a, u (x, a) ∂κ x ≤ ∫⁻ a, C ∂κ x := lintegral_mono (fun a => hC _)
              _ = C := by simp
          obtain ⟨z, hzm, hz⟩ := @sel (S × S) ((S × S) × A) _ t' ht'pol _ hborel μ inferInstance (by
            intro x
            rw [hμx x _ MeasurableSet.univ]
            have := measure_lintegral_le_pos (hfin x)
            refine ne_of_gt (lt_of_lt_of_le this (measure_mono ?_))
            intro a ha
            exact ⟨trivial, ha⟩)
          have hz1 : ∀ x, (z x) ∈ B := by
            intro x
            refine hz x B ht'cl ?_
            rw [hμx x _ hBm.compl]
            have : {a | (x, a) ∈ Bᶜ ∧ (x, a) ∈ B} = ∅ := by
              ext a; simp
            rw [this, measure_empty]
          have hz2 : ∀ x, (z x).1 = x := by
            intro x
            have := hz x (Prod.fst ⁻¹' {x}) ((hcl0 x).mono ht'le) (by
              rw [hμx x _ (hcl0m x).compl]
              have : {a : A | (x, a) ∈ (Prod.fst ⁻¹' {x} : Set ((S × S) × A))ᶜ ∧ (x, a) ∈ B} = ∅ := by
                ext a; simp
              rw [this, measure_empty])
            exact this
          refine ⟨fun x => (z x).2, measurable_snd.comp hzm, ?_⟩
          intro x
          have h1 := hz1 x
          have h2 := hz2 x
          have h3 : z x = (x, (z x).2) := by
            conv_lhs => rw [← Prod.mk.eta (p := z x), h2]
          rw [h3] at h1
          exact h1
        have hqM : IsMarkovKernel P.q := P.q_markov
        have hκM : ∀ (τ : Plan (S := S) (A := A)) n, IsMarkovKernel (τ.κ n) := fun τ n => τ.κ_markov n
        -- the one-step recursion
        let sn : (n : ℕ) → (Hist S A n × A) × S → Hist S A (n + 1) := fun n x =>
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                  (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)
        have hsn : ∀ n, Measurable (sn n) := by
          intro n
          have : Measurable
                (fun x : (Hist S A n × A) × S =>
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                      (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)) := by
              fun_prop
          exact this
        let H : Plan (S := S) (A := A) → S → (n : ℕ) → Measure (Hist S A n) :=
          fun τ s n => DiscountedDP.Stationary.historyLaw P.toDisc τ s n
        let h00 : S → Hist S A 0 := fun s => (fun i : Fin 0 => Fin.elim0 i, s)
        have hH0 : ∀ τ s, H τ s 0 = Measure.dirac (h00 s) := fun _ _ => rfl
        have hH0i : ∀ τ s (F : Hist S A 0 → ℝ≥0∞), Measurable F → ∫⁻ h, F h ∂H τ s 0 = F (h00 s) := by
          intro τ s F hF
          rw [hH0]
          exact lintegral_dirac' _ hF
        have hnkM : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P.toDisc n) := by
          intro n
          have : IsMarkovKernel P.toDisc.q := P.q_markov
          unfold DiscountedDP.Stationary.nextKernel
          infer_instance
        have hnk : ∀ n x, DiscountedDP.Stationary.nextKernel P.toDisc n x = P.q (x.1.2, x.2) := by
          intro n x
          unfold DiscountedDP.Stationary.nextKernel
          rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
          rfl
        have hHs : ∀ τ s n, H τ s (n + 1) =
            (Measure.compProd (Measure.compProd (H τ s n) (τ.κ n))
              (DiscountedDP.Stationary.nextKernel P.toDisc n)).map (sn n) := fun _ _ _ => rfl
        have hHprob : ∀ τ s n, IsProbabilityMeasure (H τ s n) := by
          intro τ s n
          induction n with
          | zero => rw [hH0]; infer_instance
          | succ n ih =>
            rw [hHs]
            exact Measure.isProbabilityMeasure_map (hsn n).aemeasurable
        have hSL : ∀ τ s n, DiscountedDP.Stationary.stageLaw P.toDisc τ s n =
            Measure.compProd (Measure.compProd (H τ s n) (τ.κ n))
              (DiscountedDP.Stationary.nextKernel P.toDisc n) := fun _ _ _ => rfl
        have hmin : ∀ n (τ : Plan (S := S) (A := A)) (F : (Hist S A n × A) × S → ℝ≥0∞), Measurable F → ∀ s,
            ∫⁻ x, F x ∂(Measure.compProd (Measure.compProd (H τ s n) (τ.κ n))
              (DiscountedDP.Stationary.nextKernel P.toDisc n)) =
            ∫⁻ h, ∫⁻ a, ∫⁻ t, F ((h, a), t) ∂P.q (h.2, a) ∂τ.κ n h ∂H τ s n := by
          intro n τ F hF s
          rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd]
          · simp only [hnk]
          · exact hF.lintegral_kernel_prod_right'
        have hstep : ∀ τ s n (F : Hist S A (n + 1) → ℝ≥0∞), Measurable F →
            ∫⁻ h, F h ∂H τ s (n + 1) =
            ∫⁻ h, ∫⁻ a, ∫⁻ t, F (sn n ((h, a), t)) ∂P.q (h.2, a) ∂τ.κ n h ∂H τ s n := by
          intro τ s n F hF
          rw [hHs, lintegral_map hF (hsn n), hmin n τ (fun x => F (sn n x)) (hF.comp (hsn n)) s]
        let ρ : S × A → ℝ≥0∞ := fun y => ∫⁻ t, ENNReal.ofReal (P.r (y.1, y.2, t)) ∂P.q y
        have hρm : Measurable ρ := by
          refine Measurable.lintegral_kernel_prod_right' (κ := P.q)
            (f := fun z : (S × A) × S => ENNReal.ofReal (P.r (z.1.1, z.1.2, z.2))) ?_
          exact (P.r_measurable.comp (by fun_prop)).ennreal_ofReal
        obtain ⟨C, hC⟩ := P.r_bounded
        have hρC : ∀ y, ρ y ≤ ENNReal.ofReal C := by
          intro y
          calc ρ y ≤ ∫⁻ t, ENNReal.ofReal C ∂P.q y :=
                lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hC _))
            _ = ENNReal.ofReal C := by simp
        have hgain : ∀ τ s n, P.stageGain τ s n = ∫⁻ h, ∫⁻ a, ρ (h.2, a) ∂τ.κ n h ∂H τ s n := by
          intro τ s n
          unfold Pos.Data.stageGain
          rw [hSL, hmin n τ (fun x => ENNReal.ofReal (P.r (x.1.1.2, x.1.2, x.2)))]
          exact (P.r_measurable.comp (g := P.r) (f := fun x : (Hist S A n × A) × S => (x.1.1.2, x.1.2, x.2)) (by
            have h1 : Measurable (fun x : (Hist S A n × A) × S => x.1.1.2) :=
              (measurable_snd (α := Fin n → S × A) (β := S)).comp (measurable_fst.comp measurable_fst)
            have h2 : Measurable (fun x : (Hist S A n × A) × S => x.1.2) :=
              measurable_snd.comp measurable_fst
            exact h1.prodMk (h2.prodMk measurable_snd))).ennreal_ofReal
        have hsndm : ∀ n, Measurable (fun h : Hist S A n => h.2) := fun n =>
          measurable_snd (α := Fin n → S × A) (β := S)
        have hsn2 : ∀ n x, (sn n x).2 = x.2 := fun n x => rfl
        -- measurability in the initial state
        have hmeas : ∀ τ n (F : S × Hist S A n → ℝ≥0∞), Measurable F →
            Measurable (fun s => ∫⁻ h, F (s, h) ∂H τ s n) := by
          intro τ n
          induction n with
          | zero =>
            intro F hF
            have h0 : Measurable h00 :=
              (measurable_const (α := Fin 0 → S × A) (a := fun i : Fin 0 => Fin.elim0 i)).prodMk measurable_id
            have : (fun s => ∫⁻ h, F (s, h) ∂H τ s 0) = fun s => F (s, h00 s) := by
              ext s
              exact hH0i τ s (fun h => F (s, h)) (hF.comp measurable_prodMk_left)
            rw [this]
            exact hF.comp (measurable_id.prodMk h0)
          | succ n ih =>
            intro F hF
            let G : S × Hist S A n → ℝ≥0∞ := fun y =>
              ∫⁻ a, ∫⁻ t, F (y.1, sn n ((y.2, a), t)) ∂P.q (y.2.2, a) ∂τ.κ n y.2
            have hG : Measurable G := by
              have hin : Measurable (fun z : (S × Hist S A n) × A =>
                  ∫⁻ t, F (z.1.1, sn n ((z.1.2, z.2), t)) ∂P.q (z.1.2.2, z.2)) := by
                have hm1 : Measurable (fun z : (S × Hist S A n) × A => (z.1.2.2, z.2)) :=
                  ((hsndm n).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
                refine Measurable.lintegral_kernel_prod_right' (κ := P.q.comap _ hm1)
                  (f := fun w : ((S × Hist S A n) × A) × S => F (w.1.1.1, sn n ((w.1.1.2, w.1.2), w.2))) ?_
                refine hF.comp (Measurable.prodMk (by fun_prop) ((hsn n).comp (by fun_prop)))
              exact Measurable.lintegral_kernel_prod_right' (κ := (τ.κ n).comap _ measurable_snd) hin
            have : (fun s => ∫⁻ h, F (s, h) ∂H τ s (n + 1)) = fun s => ∫⁻ h, G (s, h) ∂H τ s n := by
              ext s
              rw [hstep τ s n (fun h => F (s, h)) (hF.comp measurable_prodMk_left)]
            rw [this]
            exact ih G hG
        have hgainm : ∀ τ n, Measurable (fun s => P.stageGain τ s n) := by
          intro τ n
          have : (fun s => P.stageGain τ s n) = fun s =>
              ∫⁻ h, (fun y : S × Hist S A n => ∫⁻ a, ρ (y.2.2, a) ∂τ.κ n y.2) (s, h) ∂H τ s n := by
            ext s
            rw [hgain]
          rw [this]
          refine hmeas τ n (fun y : S × Hist S A n => ∫⁻ a, ρ (y.2.2, a) ∂τ.κ n y.2) ?_
          refine Measurable.lintegral_kernel_prod_right' (κ := (τ.κ n).comap _ measurable_snd)
            (f := fun z : (S × Hist S A n) × A => ρ (z.1.2.2, z.2)) ?_
          exact hρm.comp (((hsndm n).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
        have hIEm : ∀ τ, Measurable (fun s => P.IE τ s) := by
          intro τ
          unfold Pos.Data.IE
          exact Measurable.tsum (fun n => hgainm τ n)
        -- conditional distribution of the action
        have hdis : ∀ (ν : Kernel S S) [IsMarkovKernel ν] (n : ℕ), ∃ κ' : Kernel (S × S) A,
            IsMarkovKernel κ' ∧ ∀ θ (F : S × A → ℝ≥0∞), Measurable F →
              ∫⁻ s, ∫⁻ h, ∫⁻ a, F (h.2, a) ∂π.κ n h ∂H π s n ∂ν θ =
              ∫⁻ s, ∫⁻ h, ∫⁻ a, F (h.2, a) ∂κ' (θ, h.2) ∂H π s n ∂ν θ := by
          intro ν _ n
          let K : Kernel S (Hist S A n) := ⟨fun s => H π s n, by
            refine Measure.measurable_of_measurable_coe _ ?_
            intro B hB
            have h1 := hmeas π n (fun y => B.indicator 1 y.2)
              ((measurable_one.indicator hB).comp measurable_snd)
            simpa only [lintegral_indicator_one hB] using h1⟩
          have hKM : IsMarkovKernel K := ⟨fun s => hHprob π s n⟩
          let D : Kernel (Hist S A n) (S × A) := (Kernel.deterministic (fun h : Hist S A n => h.2) (hsndm n)) ×ₖ π.κ n
          let J : Kernel S (S × A) := D ∘ₖ (K ∘ₖ ν)
          have hJ : ∀ θ (F : S × A → ℝ≥0∞), Measurable F → ∫⁻ y, F y ∂J θ =
              ∫⁻ s, ∫⁻ h, ∫⁻ a, F (h.2, a) ∂π.κ n h ∂H π s n ∂ν θ := by
            intro θ F hF
            rw [Kernel.lintegral_comp _ _ _ hF, Kernel.lintegral_comp]
            · refine lintegral_congr (fun s => lintegral_congr (fun h => ?_))
              rw [Kernel.lintegral_prod _ _ _ hF, Kernel.deterministic_apply, lintegral_dirac']
              exact hF.lintegral_prod_right'
            · exact hF.lintegral_kernel
          refine ⟨J.condKernel, inferInstance, ?_⟩
          intro θ F hF
          have hdisJ : J.fst ⊗ₖ J.condKernel = J := J.disintegrate J.condKernel
          have hin : Measurable (fun s => ∫⁻ a, F (s, a) ∂J.condKernel (θ, s)) := by
            have := Measurable.lintegral_kernel_prod_right' (κ := J.condKernel)
              (f := fun z : (S × S) × A => F (z.1.2, z.2)) (hF.comp (by fun_prop))
            exact this.comp measurable_prodMk_left
          rw [← hJ θ F hF]
          conv_lhs => rw [← hdisJ]
          rw [Kernel.lintegral_compProd _ _ _ hF, Kernel.fst_apply, lintegral_map hin measurable_fst,
            hJ θ (fun y => ∫⁻ a, F (y.1, a) ∂J.condKernel (θ, y.1)) (hin.comp measurable_fst)]
          refine lintegral_congr (fun s => lintegral_congr (fun h => ?_))
          simp
        -- backward induction
        have hval : ∀ (m : ℕ) (κ' : ℕ → Kernel (S × S) A), (∀ n, IsMarkovKernel (κ' n)) →
            ∃ (g : ℕ → S × S → A) (v : ℕ → S × S → ℝ≥0∞), (∀ k, Measurable (g k)) ∧
              (∀ k, Measurable (v k)) ∧ (∀ x, v 0 x ≤ m * ENNReal.ofReal C) ∧ (∀ x, v m x = 0) ∧
              ∀ k < m, ∀ θ s, v k (θ, s) = ρ (s, g k (θ, s)) +
                  ∫⁻ t, v (k + 1) (θ, t) ∂P.q (s, g k (θ, s)) ∧
                ∫⁻ a, (ρ (s, a) + ∫⁻ t, v (k + 1) (θ, t) ∂P.q (s, a)) ∂κ' k (θ, s) ≤ v k (θ, s) := by
          intro m
          induction m with
          | zero =>
            intro κ' hκ'
            refine ⟨fun _ _ => Classical.arbitrary A, fun _ _ => 0, fun _ => measurable_const,
              fun _ => measurable_const, by simp, by simp, ?_⟩
            intro k hk
            omega
          | succ m ih =>
            intro κ' hκ'
            obtain ⟨g, v, hg, hv, hv0, hvm, hrec⟩ := ih (fun k => κ' (k + 1)) (fun k => hκ' (k + 1))
            let u : (S × S) × A → ℝ≥0∞ := fun y => ρ (y.1.2, y.2) + ∫⁻ t, v 0 (y.1.1, t) ∂P.q (y.1.2, y.2)
            have hum : Measurable u := by
              have hm1 : Measurable (fun y : (S × S) × A => (y.1.2, y.2)) := by fun_prop
              refine (hρm.comp hm1).add ?_
              refine Measurable.lintegral_kernel_prod_right' (κ := P.q.comap _ hm1)
                (f := fun w : ((S × S) × A) × S => v 0 (w.1.1.1, w.2)) ?_
              exact (hv 0).comp (by fun_prop)
            have huC : ∀ y, u y ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
              intro y
              have h1 : ∫⁻ t, v 0 (y.1.1, t) ∂P.q (y.1.2, y.2) ≤ m * ENNReal.ofReal C := by
                calc _ ≤ ∫⁻ t, m * ENNReal.ofReal C ∂P.q (y.1.2, y.2) := lintegral_mono (fun t => hv0 _)
                  _ = _ := by simp
              calc u y ≤ ENNReal.ofReal C + m * ENNReal.ofReal C := add_le_add (hρC _) h1
                _ = _ := by push_cast; ring
            obtain ⟨g0, hg0, hg0u⟩ := @lem21 (κ' 0) (hκ' 0) u hum ⟨_, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, huC⟩
            refine ⟨fun k => Nat.casesOn k g0 g, fun k => Nat.casesOn k (fun x => u (x, g0 x)) v, ?_, ?_, ?_, ?_, ?_⟩
            · rintro (_ | k)
              · exact hg0
              · exact hg k
            · rintro (_ | k)
              · exact hum.comp (measurable_id.prodMk hg0)
              · exact hv k
            · intro x
              exact huC _
            · exact hvm
            · rintro (_ | k) hk θ s
              · exact ⟨rfl, hg0u (θ, s)⟩
              · exact hrec k (by omega) θ s
        -- the original plan is dominated by the value
        have hdom : ∀ (ν : Kernel S S) [IsMarkovKernel ν] (m : ℕ), ∃ (g : ℕ → S × S → A) (v : ℕ → S × S → ℝ≥0∞),
            (∀ k, Measurable (g k)) ∧ (∀ k, Measurable (v k)) ∧ (∀ x, v m x = 0) ∧
            (∀ k < m, ∀ θ s, v k (θ, s) = ρ (s, g k (θ, s)) +
                  ∫⁻ t, v (k + 1) (θ, t) ∂P.q (s, g k (θ, s))) ∧
            ∀ θ, ∫⁻ s, ∑ n ∈ Finset.range m, P.stageGain π s n ∂ν θ ≤ ∫⁻ s, v 0 (θ, s) ∂ν θ := by
          intro ν _ m
          choose κ' hκ' hκ'eq using fun n => hdis ν n
          obtain ⟨g, v, hg, hv, hv0, hvm, hrec⟩ := hval m κ' hκ'
          refine ⟨g, v, hg, hv, hvm, fun k hk θ s => (hrec k hk θ s).1, ?_⟩
          intro θ
          have hvs : ∀ k, Measurable (fun t => v k (θ, t)) := fun k => (hv k).comp measurable_prodMk_left
          have key : ∀ k ≤ m, ∫⁻ s, ∑ n ∈ Finset.range k, P.stageGain π s n ∂ν θ +
              ∫⁻ s, ∫⁻ h, v k (θ, h.2) ∂H π s k ∂ν θ ≤ ∫⁻ s, v 0 (θ, s) ∂ν θ := by
            intro k
            induction k with
            | zero =>
              intro _
              simp only [Finset.range_zero, Finset.sum_empty, lintegral_zero, zero_add]
              refine lintegral_mono (fun s => ?_)
              exact (hH0i π s (fun h => v 0 (θ, h.2)) ((hvs 0).comp (hsndm 0))).le
            | succ k ih =>
              intro hk
              refine le_trans ?_ (ih (by omega))
              simp only [Finset.sum_range_succ]
              rw [lintegral_add_right _ (hgainm π k), add_assoc]
              gcongr
              have hQm : Measurable (fun y : S × A => ∫⁻ t, v (k + 1) (θ, t) ∂P.q y) :=
                (hvs (k+1)).lintegral_kernel
              have hbody : ∀ s, P.stageGain π s k + ∫⁻ h, v (k + 1) (θ, h.2) ∂H π s (k + 1) =
                  ∫⁻ h, ∫⁻ a, (fun y : S × A => ρ y + ∫⁻ t, v (k + 1) (θ, t) ∂P.q y) (h.2, a) ∂π.κ k h ∂H π s k := by
                intro s
                rw [hgain, hstep π s k (fun h => v (k + 1) (θ, h.2)) ((hvs _).comp (hsndm _))]
                rw [← lintegral_add_left]
                · refine lintegral_congr (fun h => ?_)
                  rw [← lintegral_add_left]
                  exact hρm.comp measurable_prodMk_left
                · exact Measurable.lintegral_kernel_prod_right' (κ := π.κ k)
                    (f := fun z : Hist S A k × A => ρ (z.1.2, z.2))
                    (hρm.comp (((hsndm k).comp measurable_fst).prodMk measurable_snd))
              rw [← lintegral_add_left (hgainm π k)]
              simp only [hbody]
              refine (hκ'eq k θ (fun y : S × A => ρ y + ∫⁻ t, v (k + 1) (θ, t) ∂P.q y) (hρm.add hQm)).le.trans ?_
              refine lintegral_mono (fun s => lintegral_mono (fun h => ?_))
              exact (hrec k (by omega) θ h.2).2
          have := key m le_rfl
          exact le_trans (le_add_right le_rfl) this
        -- the constructed plan attains the value
        have hatt : ∀ (m : ℕ) (g : ℕ → S × S → A) (v : ℕ → S × S → ℝ≥0∞),
            (∀ k, Measurable (v k)) → (∀ x, v m x = 0) →
            (∀ k < m, ∀ θ s, v k (θ, s) = ρ (s, g k (θ, s)) +
                  ∫⁻ t, v (k + 1) (θ, t) ∂P.q (s, g k (θ, s))) →
            ∀ (τ : Plan (S := S) (A := A)) (θ s : S),
              (∀ k, ∀ᵐ h ∂H τ s k, τ.κ k h = Measure.dirac (g k (θ, h.2))) →
              v 0 (θ, s) ≤ P.IE τ s := by
          intro m g v hv hvm hrec τ θ s hτ
          have hvs : ∀ k, Measurable (fun t => v k (θ, t)) := fun k => (hv k).comp measurable_prodMk_left
          have key : ∀ k ≤ m, v 0 (θ, s) = ∑ n ∈ Finset.range k, P.stageGain τ s n +
              ∫⁻ h, v k (θ, h.2) ∂H τ s k := by
            intro k
            induction k with
            | zero =>
              intro _
              simp only [Finset.range_zero, Finset.sum_empty, zero_add]
              exact (hH0i τ s (fun h => v 0 (θ, h.2)) ((hvs 0).comp (hsndm 0))).symm
            | succ k ih =>
              intro hk
              rw [ih (by omega), Finset.sum_range_succ, add_assoc]
              congr 1
              have hQm : Measurable (fun y : S × A => ∫⁻ t, v (k + 1) (θ, t) ∂P.q y) :=
                (hvs (k+1)).lintegral_kernel
              rw [hgain, hstep τ s k (fun h => v (k + 1) (θ, h.2)) ((hvs _).comp (hsndm _))]
              rw [← lintegral_add_left]
              · refine lintegral_congr_ae ?_
                filter_upwards [hτ k] with h hh
                rw [hh]
                have e1 : ∫⁻ a, ρ (h.2, a) ∂(Measure.dirac (g k (θ, h.2))) = ρ (h.2, g k (θ, h.2)) :=
                  lintegral_dirac' _ (hρm.comp measurable_prodMk_left)
                have e2 : ∫⁻ a, (∫⁻ t, v (k + 1) (θ, t) ∂P.q (h.2, a)) ∂(Measure.dirac (g k (θ, h.2))) =
                    ∫⁻ t, v (k + 1) (θ, t) ∂P.q (h.2, g k (θ, h.2)) :=
                  lintegral_dirac' _ (hQm.comp (f := fun a => (h.2, a)) measurable_prodMk_left)
                refine (hrec k (by omega) θ h.2).trans ?_
                rw [← e1, ← e2]
              · exact Measurable.lintegral_kernel_prod_right' (κ := τ.κ k)
                    (f := fun z : Hist S A k × A => ρ (z.1.2, z.2))
                    (hρm.comp (((hsndm k).comp measurable_fst).prodMk measurable_snd))
          have h1 := key m le_rfl
          simp only [hvm, lintegral_zero, add_zero] at h1
          rw [h1]
          exact ENNReal.sum_le_tsum _
        obtain ⟨R, hR, hRb⟩ := P.return_bounded
        have hIEtop : ∀ τ s, P.IE τ s ≠ ∞ := fun τ s =>
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hRb τ s)
        -- initial state along the history
        have hinit : ∀ τ s k, ∀ᵐ h ∂H τ s k, NegativeDP.Stationary.Hist.init h = s := by
          intro τ s k
          have him : ∀ k, Measurable (fun h : Hist S A k => NegativeDP.Stationary.Hist.init h) :=
            fun k => NegativeDP.Stationary.Hist.measurable_init k
          have hset : ∀ k, MeasurableSet {h : Hist S A k | NegativeDP.Stationary.Hist.init h ≠ s} := by
            intro k
            exact ((him k) (measurableSet_singleton s)).compl
          have hsninit : ∀ k x, NegativeDP.Stationary.Hist.init (sn k x) = NegativeDP.Stationary.Hist.init x.1.1 := by
            intro k x
            cases k with
            | zero => rfl
            | succ k => rfl
          rw [ae_iff]
          induction k with
          | zero =>
            rw [hH0, Measure.dirac_apply' _ (hset 0)]
            refine Set.indicator_of_notMem (fun hmem => ?_) _
            exact hmem rfl
          | succ k ih =>
            rw [← lintegral_indicator_one (hset (k+1)), hstep τ s k _ (measurable_one.indicator (hset (k+1)))]
            refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
            have ih' : ∀ᵐ h ∂H τ s k, NegativeDP.Stationary.Hist.init h = s := ae_iff.2 ih
            filter_upwards [ih'] with h hh
            have : ∀ a t, Set.indicator {h : Hist S A (k+1) | NegativeDP.Stationary.Hist.init h ≠ s}
                (1 : Hist S A (k+1) → ℝ≥0∞) (sn k ((h, a), t)) = 0 := by
              intro a t
              rw [Set.indicator_of_notMem]
              simp only [Set.mem_ofPred_eq, not_not]
              rw [hsninit]
              exact hh
            simp [this]
        have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
        -- semi-Markov part
        have partA : ∃ τ : Plan (S := S) (A := A), IsSemiMarkov τ ∧ ∀ s, Pos.I P π s - ε ≤ Pos.I P τ s := by
          choose g v hg hv hvm hrec hle using fun m => hdom Kernel.id m
          have hex : ∀ s, ∃ m, P.IE π s ≤ ∑ n ∈ Finset.range m, P.stageGain π s n + ENNReal.ofReal ε := by
            intro s
            have h1 : Tendsto (fun m => ∑ n ∈ Finset.range m, P.stageGain π s n + ENNReal.ofReal ε) atTop
                (𝓝 (P.IE π s + ENNReal.ofReal ε)) :=
              (ENNReal.tendsto_nat_tsum _).add tendsto_const_nhds
            obtain ⟨m, hm⟩ := (h1.eventually (lt_mem_nhds (ENNReal.lt_add_right (hIEtop π s) hε'))).exists
            exact ⟨m, hm.le⟩
          let M : S → ℕ := fun s => Nat.find (hex s)
          have hM : Measurable M := by
            apply measurable_find
            intro m
            exact measurableSet_le (hIEm π)
              ((Finset.measurable_sum _ (fun n _ => hgainm π n)).add measurable_const)
          let G : ℕ → S × S → A := fun k x => g (M x.1) k x
          have hG : ∀ k, Measurable (G k) := by
            intro k
            have h1 : Measurable (fun y : ℕ × (S × S) => g y.1 k y.2) :=
              measurable_from_prod_countable_right (fun m => hg m k)
            exact h1.comp ((hM.comp measurable_fst).prodMk measurable_id)
          have hGm : ∀ n, Measurable (fun h : Hist S A n => G n (NegativeDP.Stationary.Hist.init h, h.2)) :=
            fun n => (hG n).comp ((NegativeDP.Stationary.Hist.measurable_init n).prodMk (hsndm n))
          let τ : Plan (S := S) (A := A) :=
            { κ := fun n => Kernel.deterministic (fun h : Hist S A n => G n (NegativeDP.Stationary.Hist.init h, h.2)) (hGm n)
              κ_markov := fun n => inferInstance }
          have hτ : ∀ n h, τ.κ n h = Measure.dirac (G n (NegativeDP.Stationary.Hist.init h, h.2)) :=
            fun n h => Kernel.deterministic_apply (hGm n) h
          refine ⟨τ, ⟨G, hG, hτ⟩, ?_⟩
          intro s
          have h1 : ∑ n ∈ Finset.range (M s), P.stageGain π s n ≤ v (M s) 0 (s, s) := by
            have h2 := hle (M s) s
            rw [Kernel.id_apply, lintegral_dirac' _ (Finset.measurable_sum _ (fun n _ => hgainm π n))] at h2
            have e1 : ∫⁻ t, v (M s) 0 (s, t) ∂(Measure.dirac s) = v (M s) 0 (s, s) :=
              lintegral_dirac' _ ((hv (M s) 0).comp measurable_prodMk_left)
            exact h2.trans e1.le
          have h2 : v (M s) 0 (s, s) ≤ P.IE τ s := by
            refine hatt (M s) (g (M s)) (v (M s)) (hv _) (hvm _) (hrec _) τ s s ?_
            intro k
            filter_upwards [hinit τ s k] with h hh
            rw [hτ, hh]
          have h3 : P.IE π s ≤ P.IE τ s + ENNReal.ofReal ε :=
            (Nat.find_spec (hex s)).trans (add_le_add (h1.trans h2) le_rfl)
          have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hIEtop τ s, ENNReal.ofReal_ne_top⟩) h3
          rw [ENNReal.toReal_add (hIEtop τ s) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h4
          unfold Pos.I
          linarith
        have partB : ∃ σ : Plan (S := S) (A := A), IsMarkov σ ∧
            ∫ s, Pos.I P π s ∂p - ε ≤ ∫ s, Pos.I P σ s ∂p := by
          have hbnd : ∀ τ, ∫⁻ s, P.IE τ s ∂p ≠ ∞ := by
            intro τ
            refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) ?_
            calc _ ≤ ∫⁻ s, ENNReal.ofReal R ∂p := lintegral_mono (fun s => hRb τ s)
              _ = _ := by simp
          have hint : ∀ τ, ∫ s, Pos.I P τ s ∂p = (∫⁻ s, P.IE τ s ∂p).toReal := by
            intro τ
            unfold Pos.I
            exact integral_toReal (hIEm τ).aemeasurable (Eventually.of_forall (fun s => (hIEtop τ s).lt_top))
          let θ0 : S := Classical.arbitrary S
          obtain ⟨m, hm⟩ : ∃ m, ∫⁻ s, P.IE π s ∂p ≤
              ∫⁻ s, ∑ n ∈ Finset.range m, P.stageGain π s n ∂p + ENNReal.ofReal ε := by
            have h0 : ∫⁻ s, P.IE π s ∂p = ∑' n, ∫⁻ s, P.stageGain π s n ∂p := by
              unfold Pos.Data.IE
              exact lintegral_tsum (fun n => (hgainm π n).aemeasurable)
            have h1 : Tendsto (fun m => ∑ n ∈ Finset.range m, ∫⁻ s, P.stageGain π s n ∂p + ENNReal.ofReal ε) atTop
                (𝓝 (∫⁻ s, P.IE π s ∂p + ENNReal.ofReal ε)) := by
              rw [h0]
              exact (ENNReal.tendsto_nat_tsum _).add tendsto_const_nhds
            obtain ⟨m, hm⟩ := (h1.eventually (lt_mem_nhds (ENNReal.lt_add_right (hbnd π) hε'))).exists
            refine ⟨m, ?_⟩
            rw [lintegral_finsetSum _ (fun n _ => hgainm π n)]
            exact hm.le
          obtain ⟨g, v, hg, hv, hvm, hrec, hle⟩ := hdom (Kernel.const S p) m
          let mp : MarkovPlan S A := fun n => ⟨fun s => g n (θ0, s), (hg n).comp measurable_prodMk_left⟩
          refine ⟨mp.toPlan, ⟨mp, rfl⟩, ?_⟩
          have h1 := hle θ0
          rw [Kernel.const_apply] at h1
          have h2 : ∫⁻ s, v 0 (θ0, s) ∂p ≤ ∫⁻ s, P.IE mp.toPlan s ∂p := by
            refine lintegral_mono (fun s => ?_)
            refine hatt m g v hv hvm hrec mp.toPlan θ0 s ?_
            intro k
            refine Eventually.of_forall (fun h => ?_)
            exact Kernel.deterministic_apply ((mp k).2.comp (hsndm k)) h
          have h3 := hm.trans (add_le_add (h1.trans h2) le_rfl)
          have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hbnd mp.toPlan, ENNReal.ofReal_ne_top⟩) h3
          rw [ENNReal.toReal_add (hbnd _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h4
          rw [hint, hint]
          linarith
        obtain ⟨τ, hτ1, hτ2⟩ := partA
        obtain ⟨σ, hσ1, hσ2⟩ := partB
        exact ⟨τ, σ, hτ1, hσ1, hτ2, hσ2⟩
