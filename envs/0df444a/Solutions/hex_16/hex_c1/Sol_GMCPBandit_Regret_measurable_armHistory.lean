-- Prove2me | solution 1 for GMCPBandit.Regret.measurable_armHistory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:38:24.848156+00:00
-- url     : https://prove2.me/submissions/dbd26639-51e3-4b13-b15c-e348a94293ca

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma mh_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma mh_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := mh_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

/-- piecewise definition over countably many measurable cases -/
private lemma mh_cases {α ι γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [Countable ι]
    (c : α → ι) (hc : ∀ i, MeasurableSet {a | c a = i}) (G : ι → α → γ)
    (hG : ∀ i, Measurable (G i)) : Measurable (fun a => G (c a) a) := by
  intro B hB
  have : (fun a => G (c a) a) ⁻¹' B = ⋃ i, {a | c a = i} ∩ G i ⁻¹' B := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨c a, rfl, h⟩
    · rintro ⟨i, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun i => (hc i).inter (hG i hB)

private lemma mh_filter_eq {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] (F : Finset ι)
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)] (hP : ∀ s, MeasurableSet {a | P a s})
    (S : Finset ι) : MeasurableSet {a | F.filter (P a) = S} := by
  have : {a | F.filter (P a) = S} = {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} ∩ {_a | S ⊆ F} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [← h, Finset.mem_filter]; exact ⟨fun hp => ⟨hs, hp⟩, fun hp => hp.2⟩
      · rw [← h]; exact Finset.filter_subset _ _
    · rintro ⟨h1, h2⟩
      ext s
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hp⟩; exact (h1 s hs).mp hp
      · intro hs; exact ⟨h2 hs, (h1 s (h2 hs)).mpr hs⟩
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have : {a | ∀ s ∈ F, (P a s ↔ s ∈ S)} = ⋂ s ∈ F, {a | P a s ↔ s ∈ S} := by
    ext a; simp
  rw [this]
  refine Finset.measurableSet_biInter F fun s _ => ?_
  by_cases hs : s ∈ S
  · simpa [hs] using hP s
  · have : {a | P a s ↔ s ∈ S} = {a | P a s}ᶜ := by ext a; simp [hs]
    rw [this]; exact (hP s).compl

private lemma mh_twoStepEst {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (n : ℕ) : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => twoStepEst sel lam a n D) := by
  classical
  have h1 : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam)) :=
    (hsel n).comp (measurable_id.prodMk measurable_const)
  have hw : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => fun j : Fin d =>
      if sel n D (fun _ => lam) j ≠ 0 then mcpDeriv lam a |sel n D (fun _ => lam) j| else lam) := by
    refine measurable_pi_lambda _ fun j => ?_
    have hj : Measurable (fun D : Fin n → (Fin d → ℝ) × ℝ => sel n D (fun _ => lam) j) :=
      (measurable_pi_apply j).comp h1
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton (0 : ℝ)).compl.preimage hj
    · unfold mcpDeriv
      exact measurable_const.max (measurable_const.sub (hj.abs.div_const _))
  unfold twoStepEst
  exact (hsel n).comp (measurable_id.prodMk hw)

private lemma mh_estOn {d : ℕ} (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (lam a : ℝ) (S : Finset ℕ) :
    Measurable (fun p : (ℕ → Fin d → ℝ) × (ℕ → ℝ) => estOn sel lam a S p.1 p.2) := by
  unfold estOn
  split_ifs with hS
  · exact measurable_const
  · refine (mh_twoStepEst sel hsel lam a S.card).comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)

private lemma mh_dot {α : Type*} [MeasurableSpace α] {d : ℕ} {f g : α → Fin d → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun a => f a ⬝ᵥ g a) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul
    ((measurable_pi_apply i).comp hg)

/-- inputs of a round: covariates, observed rewards, coins, draws, past decisions -/
abbrev RoundIn (d K : ℕ) := (ℕ → Fin d → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) × (ℕ → Fin K)

private lemma mh_banditStep {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (sel : WLSelector d) (hsel : ∀ n : ℕ,
    Measurable (fun p : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) => sel n p.1 p.2))
    (tb : ArgmaxRule K) (htb : ∀ S : Finset (Fin K), Measurable (fun s : Fin K → ℝ => tb s S))
    (θ : AlgParams) (t : ℕ) :
    Measurable (fun q : RoundIn d K =>
      banditStep ν g sel tb θ t q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  classical
  have hmf := mh_measurable_meanFn hglm
  have hxt : Measurable (fun q : RoundIn d K => q.1 t) := (measurable_pi_apply t).comp measurable_fst
  have hvs : ∀ s, Measurable (fun q : RoundIn d K => q.2.2.1 s) := fun s =>
    (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hus : ∀ s, Measurable (fun q : RoundIn d K => q.2.2.2.1 s) := fun s =>
    (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have hps : ∀ s, Measurable (fun q : RoundIn d K => q.2.2.2.2 s) := fun s =>
    (measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have hxy : Measurable (fun q : RoundIn d K => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  -- random-sample estimates
  have hR : ∀ k S, MeasurableSet {q : RoundIn d K |
      randomSet θ.t0 q.2.2.1 q.2.2.2.1 k (t - 1) = S} := by
    intro k S
    unfold randomSet
    refine mh_filter_eq _ (fun (q : RoundIn d K) s => explore θ.t0 q.2.2.1 s ∧ q.2.2.2.1 s = k)
      (fun s => ?_) S
    unfold explore
    exact (measurableSet_le (hvs s) measurable_const).inter
      ((hus s) (measurableSet_singleton k))
  have hβr : ∀ k, Measurable (fun q : RoundIn d K =>
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 q.2.2.1 q.2.2.2.1 k (t - 1)) q.1 q.2.1) :=
    fun k => mh_cases (fun q : RoundIn d K => randomSet θ.t0 q.2.2.1 q.2.2.2.1 k (t - 1)) (hR k)
      (fun S q => estOn sel (lam1 θ.lam10 d (t - 1)) θ.a S q.1 q.2.1)
      (fun S => (mh_estOn sel hsel _ _ S).comp hxy)
  have hW : ∀ k S, MeasurableSet {q : RoundIn d K | wholeSet q.2.2.2.2 k (t - 1) = S} := by
    intro k S
    unfold wholeSet
    exact mh_filter_eq _ (fun (q : RoundIn d K) s => q.2.2.2.2 s = k)
      (fun s => (hps s) (measurableSet_singleton k)) S
  have hβw : ∀ k, Measurable (fun q : RoundIn d K =>
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet q.2.2.2.2 k (t - 1)) q.1 q.2.1) :=
    fun k => mh_cases (fun q : RoundIn d K => wholeSet q.2.2.2.2 k (t - 1)) (hW k)
      (fun S q => estOn sel (lam2 θ.lam20 d (t - 1)) θ.a S q.1 q.2.1)
      (fun S => (mh_estOn sel hsel _ _ S).comp hxy)
  have hmr : ∀ k, Measurable (fun q : RoundIn d K => meanFn ν g (q.1 t ⬝ᵥ
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 q.2.2.1 q.2.2.2.1 k (t - 1)) q.1 q.2.1)) :=
    fun k => hmf.comp (mh_dot hxt (hβr k))
  have hmw : ∀ k, Measurable (fun q : RoundIn d K => meanFn ν g (q.1 t ⬝ᵥ
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet q.2.2.2.2 k (t - 1)) q.1 q.2.1)) :=
    fun k => hmf.comp (mh_dot hxt (hβw k))
  have hsup := Measurable.iSup fun j => hmr j
  have hSL : ∀ S : Finset (Fin K), MeasurableSet {q : RoundIn d K | Finset.univ.filter (fun i =>
      (⨆ j, meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 q.2.2.1 q.2.2.2.1 j (t - 1)) q.1 q.2.1)) - θ.h / 2 ≤
      meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 q.2.2.1 q.2.2.2.1 i (t - 1)) q.1 q.2.1)) = S} := fun S =>
    mh_filter_eq _ _ (fun i => measurableSet_le (hsup.sub_const _) (hmr i)) S
  have htbm : Measurable (fun q : RoundIn d K =>
      tb (fun k => meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam2 θ.lam20 d (t - 1)) θ.a
        (wholeSet q.2.2.2.2 k (t - 1)) q.1 q.2.1))
      (Finset.univ.filter (fun i =>
      (⨆ j, meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 q.2.2.1 q.2.2.2.1 j (t - 1)) q.1 q.2.1)) - θ.h / 2 ≤
      meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 q.2.2.1 q.2.2.2.1 i (t - 1)) q.1 q.2.1)))) :=
    mh_cases _ hSL (fun S q => tb (fun k => meanFn ν g (q.1 t ⬝ᵥ estOn sel (lam2 θ.lam20 d (t - 1))
        θ.a (wholeSet q.2.2.2.2 k (t - 1)) q.1 q.2.1)) S)
      (fun S => (htb S).comp (measurable_pi_lambda _ hmw))
  unfold banditStep
  refine Measurable.ite ?_ (hus t) htbm
  unfold explore
  exact measurableSet_le (hvs t) measurable_const

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel)
    (tb : ArgmaxRule K) (htb : IsArgmaxRule tb) (θ : AlgParams) (t : ℕ) :
    Measurable (fun q : (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) =>
      armHistory ν g sel tb θ q.1 q.2.1 q.2.2.1 q.2.2.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [armHistory.eq_2]
    have hy : Measurable (fun q : (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) =>
        fun s => q.2.1 s (armHistory ν g sel tb θ q.1 q.2.1 q.2.2.1 q.2.2.2 t s)) := by
      refine measurable_pi_lambda _ fun s => ?_
      refine mh_cases (fun q : (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) =>
        armHistory ν g sel tb θ q.1 q.2.1 q.2.2.1 q.2.2.2 t s) (fun k => ?_)
        (fun k q => q.2.1 s k) (fun k => ?_)
      · exact ((measurable_pi_apply s).comp ih) (measurableSet_singleton k)
      · exact (measurable_pi_apply k).comp ((measurable_pi_apply s).comp
          (measurable_fst.comp measurable_snd))
    have hstep := (mh_banditStep ν g Rmax hglm sel hsel.2 tb htb.2 θ (t + 1)).comp
      (measurable_fst.prodMk (hy.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk ih))))
    refine measurable_pi_lambda _ fun s => ?_
    by_cases hs : s = t + 1
    · subst hs
      simp only [Function.update_self]
      exact hstep
    · simp only [Function.update_of_ne hs]
      exact (measurable_pi_apply s).comp ih

