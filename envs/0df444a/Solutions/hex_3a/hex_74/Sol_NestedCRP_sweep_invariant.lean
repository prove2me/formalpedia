-- Prove2me | solution 1 for NestedCRP.sweep_invariant
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:03:07.008061+00:00
-- url     : https://prove2.me/submissions/18de4458-0efc-45c5-a3fc-0aa80553c2d7

import Mathlib
import Definitions.hex_41.hex_2c.Def_mm_countable
import Definitions.hex_4f.hex_ae.Def_NestedCRP_posterior
import Definitions.hex_7f.hex_a6.Def_NestedCRP_sweep
import Theorems.hex_c9.hex_f5.Thm_NestedCRP_ncrp_hasSum_one
import Theorems.hex_d3.hex_91.Thm_NestedCRP_level_prior
import Theorems.hex_94.hex_27.Thm_NestedCRP_word_predictive
import Theorems.hex_41.hex_48.Thm_NestedCRP_level_conditional
import Theorems.hex_3a.hex_1b.Thm_NestedCRP_path_conditional

open MeasureTheory ProbabilityTheory MarkovMixing NestedCRP

namespace NestedCRPSolM12

open Classical

lemma hasSum_sigma_of_nonneg {α : Type*} {β : α → Type*} {f : (Σ a, β a) → ℝ}
    {g : α → ℝ} {s : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : HasSum g s)
    (hfib : ∀ a, HasSum (fun b => f ⟨a, b⟩) (g a)) :
    HasSum f s := by
  have hnn : ∀ a, 0 ≤ g a := fun a => (hfib a).nonneg fun b => hf ⟨a, b⟩
  have hsum : Summable f := by
    apply summable_of_sum_le (c := s) hf
    intro F
    have h1 : ∑ p ∈ F, f p = ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) f).symm
    rw [h1]
    calc ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p
        ≤ ∑ a ∈ F.image Sigma.fst, g a := by
          apply Finset.sum_le_sum
          intro a _
          let Fa := F.filter (fun p => p.1 = a)
          let φ : {p // p ∈ Fa} → β a := fun p =>
            Eq.rec (motive := fun x _ => β x) p.1.2 (Finset.mem_filter.mp p.2).2
          have hφ_inj : Set.InjOn φ (Fa.attach : Set {p // p ∈ Fa}) := by
            intro ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨⟨a₂, b₂⟩, h₂⟩ _ heq
            have ha1 : a₁ = a := (Finset.mem_filter.mp h₁).2
            have ha2 : a₂ = a := (Finset.mem_filter.mp h₂).2
            subst ha1; subst ha2
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
          have hsum_eq : ∑ b ∈ Fa.attach.image φ, f ⟨a, b⟩ = ∑ p ∈ Fa, f p := by
            rw [Finset.sum_image hφ_inj, ← Finset.sum_attach Fa f]
            apply Finset.sum_congr rfl
            rintro ⟨⟨a', b'⟩, hp⟩ _
            have ha' : a' = a := (Finset.mem_filter.mp hp).2
            subst ha'; rfl
          rw [← hsum_eq]
          exact sum_le_hasSum (Fa.attach.image φ) (fun b _ => hf ⟨a, b⟩) (hfib a)
      _ ≤ s := sum_le_hasSum (F.image Sigma.fst) (fun a _ => hnn a) hg
  exact HasSum.sigma_of_hasSum hg hfib hsum

lemma isProbabilityMeasure_gemLaw (H : Hyper) : IsProbabilityMeasure (gemLaw H.m H.pi) := by
  unfold gemLaw
  have : ∀ _ : ℕ, IsProbabilityMeasure (betaMeasure (H.m * H.pi) ((1 - H.m) * H.pi)) :=
    fun _ => isProbabilityMeasureBeta (mul_pos H.m_pos H.pi_pos)
      (mul_pos (sub_pos.mpr H.m_lt_one) H.pi_pos)
  infer_instance

lemma isProbabilityMeasure_dirichlet_gen {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) : IsProbabilityMeasure (dirichletMeasure α) := by
  unfold dirichletMeasure
  have : ∀ i : ι, IsProbabilityMeasure (gammaMeasure (α i) 1) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) zero_lt_one
  have : IsProbabilityMeasure (Measure.pi fun i => gammaMeasure (α i) 1) := inferInstance
  have hm : Measurable (fun x : ι → ℝ => fun i : ι => x i / ∑ j, x j) :=
    measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

lemma isProbabilityMeasure_topicLaw {V D : ℕ} [NeZero V] (H : Hyper) :
    IsProbabilityMeasure (topicLaw H.eta V D) := by
  unfold topicLaw
  have : ∀ _ : Node D, IsProbabilityMeasure (dirichletMeasure (fun _ : Fin V => H.eta)) :=
    fun _ => isProbabilityMeasure_dirichlet_gen (fun _ : Fin V => H.eta) (fun _ => H.eta_pos)
  infer_instance

lemma levelPrior_pos (H : Hyper) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → ℕ) (n : ι) (k : ℕ) : 0 < levelPrior H.m H.pi ζ n k := by
  unfold levelPrior
  have hm1 : 0 < 1 - H.m := sub_pos.mpr H.m_lt_one
  have hmp : 0 < H.m * H.pi := mul_pos H.m_pos H.pi_pos
  have h1mp : 0 < (1 - H.m) * H.pi := mul_pos hm1 H.pi_pos
  have hpi : 0 < H.pi := H.pi_pos
  apply mul_pos
  · exact div_pos (by positivity) (by positivity)
  · exact Finset.prod_pos fun j _ => div_pos (by positivity) (by positivity)

lemma stickMass_pos_and_hasSum_one (H : Hyper) :
    ∀ n : ℕ, (∀ ζ : Fin n → ℕ, 0 < stickMass H.m H.pi ζ) ∧
      HasSum (stickMass H.m H.pi : (Fin n → ℕ) → ℝ) 1 := by
  intro n
  induction n with
  | zero =>
    have h1 : ∀ ζ : Fin 0 → ℕ, stickMass H.m H.pi ζ = 1 := by
      intro ζ
      unfold stickMass
      have : IsProbabilityMeasure (gemLaw H.m H.pi) := isProbabilityMeasure_gemLaw H
      simp
    refine ⟨fun ζ => by rw [h1]; norm_num, ?_⟩
    convert hasSum_unique (f := (stickMass H.m H.pi : (Fin 0 → ℕ) → ℝ))
    exact (h1 default).symm
  | succ n ih =>
    let e : (Fin (n + 1) → ℕ) ≃ Σ (_ : Fin n → ℕ), ℕ :=
      { toFun := fun ζ => ⟨fun i => ζ i.castSucc, ζ (Fin.last n)⟩
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ζ => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc]
          · intro j; simp [Fin.snoc]
        right_inv := fun ⟨ζ', k⟩ => by
          refine Sigma.ext ?_ ?_
          · funext i; simp [Fin.snoc]
          · simp [Fin.snoc] }
    have hfactor : ∀ (ζ' : Fin n → ℕ) (k : ℕ),
        stickMass H.m H.pi (Fin.snoc (α := fun _ => ℕ) ζ' k) =
          levelPrior H.m H.pi (Fin.snoc (α := fun _ => ℕ) ζ' 0) (Fin.last n) k * stickMass H.m H.pi ζ' := by
      intro ζ' k
      have hupd : Fin.snoc (α := fun _ => ℕ) ζ' k =
          Function.update (Fin.snoc (α := fun _ => ℕ) ζ' 0) (Fin.last n) k := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro j; simp [Fin.snoc, Fin.castSucc_ne_last]
      rw [hupd, (level_prior H (Fin.snoc (α := fun _ => ℕ) ζ' 0) (Fin.last n)).1 k]
      congr 1
      unfold stickMass
      congr 1; funext U
      let eqv : {i : Fin (n + 1) // i ≠ Fin.last n} ≃ Fin n :=
        { toFun := fun i => i.1.castPred i.2
          invFun := fun j => ⟨j.castSucc, Fin.castSucc_ne_last j⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.castSucc_castPred i hi)
          right_inv := fun j => Fin.castPred_castSucc }
      refine Fintype.prod_equiv eqv _ _ fun ⟨i, hi⟩ => ?_
      have hsnoc : Fin.snoc (α := fun _ => ℕ) ζ' 0 i = ζ' (i.castPred hi) := by
        have h := Fin.castSucc_castPred i hi
        conv_lhs => rw [← h]
        exact Fin.snoc_castSucc _ _ _
      simp [eqv, hsnoc]
    have hpos : ∀ ζ : Fin (n + 1) → ℕ, 0 < stickMass H.m H.pi ζ := by
      intro ζ
      have hEq : ζ = Fin.snoc (α := fun _ => ℕ) (fun i => ζ i.castSucc) (ζ (Fin.last n)) :=
        (e.left_inv ζ).symm
      rw [hEq, hfactor]
      exact mul_pos (levelPrior_pos H _ _ _) (ih.1 _)
    refine ⟨hpos, ?_⟩
    rw [← e.symm.hasSum_iff]
    refine hasSum_sigma_of_nonneg (fun p => (hpos (e.symm p)).le) ih.2 fun ζ' => ?_
    have hlp := (level_prior H (Fin.snoc (α := fun _ => ℕ) ζ' 0) (Fin.last n)).2.mul_right
      (stickMass H.m H.pi ζ')
    rw [one_mul] at hlp
    refine hlp.congr_fun fun k => ?_
    exact hfactor ζ' k

lemma prod_stickMass_hasSum_one (H : Hyper) :
    ∀ {D : ℕ} (N : Fin D → ℕ),
      (∀ z : ∀ d : Fin D, Fin (N d) → ℕ, 0 < ∏ d, stickMass H.m H.pi (z d)) ∧
      HasSum (fun z : ∀ d : Fin D, Fin (N d) → ℕ => ∏ d, stickMass H.m H.pi (z d)) 1 := by
  intro D
  induction D with
  | zero =>
    intro N
    have h1 : ∀ z : ∀ d : Fin 0, Fin (N d) → ℕ, ∏ d, stickMass H.m H.pi (z d) = 1 :=
      fun _ => by simp
    refine ⟨fun z => by rw [h1]; norm_num, ?_⟩
    convert hasSum_unique (f := fun z : ∀ d : Fin 0, Fin (N d) → ℕ => ∏ d, stickMass H.m H.pi (z d))
    exact (h1 default).symm
  | succ D ih =>
    intro N
    let N' : Fin D → ℕ := fun i => N i.castSucc
    let e : (∀ d : Fin (D + 1), Fin (N d) → ℕ) ≃
        Σ (_ : ∀ i : Fin D, Fin (N' i) → ℕ), (Fin (N (Fin.last D)) → ℕ) :=
      { toFun := fun z => ⟨fun i => z i.castSucc, z (Fin.last D)⟩
        invFun := fun p d => Fin.lastCases p.2 p.1 d
        left_inv := fun z => by
          funext d
          refine Fin.lastCases ?_ ?_ d
          · simp
          · intro j; simp
        right_inv := fun ⟨z', zlast⟩ => by
          refine Sigma.ext ?_ ?_
          · funext i; simp
          · simp }
    have hpos : ∀ z : ∀ d : Fin (D + 1), Fin (N d) → ℕ,
        0 < ∏ d, stickMass H.m H.pi (z d) := fun z =>
      Finset.prod_pos fun d _ => (stickMass_pos_and_hasSum_one H (N d)).1 (z d)
    refine ⟨hpos, ?_⟩
    rw [← e.symm.hasSum_iff]
    refine hasSum_sigma_of_nonneg (fun p => (hpos (e.symm p)).le) (ih N').2 fun z' => ?_
    have hlast := (stickMass_pos_and_hasSum_one H (N (Fin.last D))).2.mul_left
      (∏ i : Fin D, stickMass H.m H.pi (z' i))
    rw [mul_one] at hlast
    refine hlast.congr_fun fun zlast => ?_
    change (∏ d : Fin (D + 1), stickMass H.m H.pi
        (Fin.lastCases (motive := fun d => Fin (N d) → ℕ) zlast z' d)) =
      (∏ i : Fin D, stickMass H.m H.pi (z' i)) * stickMass H.m H.pi zlast
    rw [Fin.prod_univ_castSucc]
    simp

lemma levelLik_pos_and_le_one {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D)
    (x : C.State) (s₀ : C.Site) (k : ℕ) :
    0 < levelLik H.eta C x s₀ k ∧ levelLik H.eta C x s₀ k ≤ 1 := by
  unfold levelLik
  have hV : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr (NeZero.pos V)
  have hη : 0 < H.eta := H.eta_pos
  have hsum_nn : 0 ≤ ∑ v : Fin V, (siteCount C x s₀ k v : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hden_pos : 0 < (∑ v : Fin V, (siteCount C x s₀ k v : ℝ)) + (V : ℝ) * H.eta := by
    have : 0 < (V : ℝ) * H.eta := mul_pos (by linarith) hη
    linarith
  have hle : (siteCount C x s₀ k (C.word s₀) : ℝ) ≤ ∑ v : Fin V, (siteCount C x s₀ k v : ℝ) :=
    Finset.single_le_sum (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ _)
  refine ⟨div_pos (by positivity) hden_pos, ?_⟩
  rw [div_le_one hden_pos]
  nlinarith

lemma topicMass_pos_and_le_one_aux {V D : ℕ} [NeZero V] (H : Hyper) :
    ∀ M (C : Corpus V D) (T : NestedCRP.Tree D) (z : C.Levels),
      ∑ d : Fin D, C.N d = M →
      0 < topicMass H.eta C T z ∧ topicMass H.eta C T z ≤ 1 := by
  intro M
  induction M with
  | zero =>
    intro C T z hM
    have hN0 : ∀ d : Fin D, C.N d = 0 := fun d =>
      Finset.sum_eq_zero_iff.mp hM d (Finset.mem_univ d)
    have hempty : (Finset.univ : Finset C.Site) = ∅ := by
      ext ⟨d, n⟩
      have hnd : C.N d = 0 := hN0 d
      have hn : n.1 < C.N d := n.2
      omega
    have h1 : topicMass H.eta C T z = 1 := by
      unfold topicMass topicMassOn
      rw [hempty]
      have : IsProbabilityMeasure (topicLaw H.eta V D) := isProbabilityMeasure_topicLaw H
      simp
    rw [h1]; norm_num
  | succ M ih =>
    intro C T z hM
    have hex : ∃ d₀ : Fin D, 0 < C.N d₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ d : Fin D, C.N d = 0 :=
        Finset.sum_eq_zero fun d _ => Nat.eq_zero_of_le_zero (hall d)
      omega
    obtain ⟨d₀, hd₀⟩ := hex
    let m := C.N d₀ - 1
    have hNd₀ : C.N d₀ = m + 1 := by omega
    let s₀ : C.Site := ⟨d₀, ⟨m, by omega⟩⟩
    have hwp := word_predictive H C T z s₀ (z s₀.1 s₀.2)
    have hset : C.setLevel z s₀ (z s₀.1 s₀.2) = z := by
      funext d n
      unfold Corpus.setLevel
      split_ifs with h
      · exact congrArg (fun s : C.Site => z s.1 s.2) h.symm
      · rfl
    rw [hset] at hwp
    -- Build smaller corpus `C'` dropping the last word of document `d₀`
    let N' : Fin D → ℕ := fun d => if d = d₀ then m else C.N d
    let emb : ∀ d, Fin (N' d) → Fin (C.N d) := fun d n =>
      if h : d = d₀ then ⟨n.1, by
        have hn : n.1 < N' d := n.2
        simp only [N', h, ↓reduceIte] at hn
        have hNd : C.N d = C.N d₀ := congrArg C.N h
        omega⟩
      else ⟨n.1, by
        have hn : n.1 < N' d := n.2
        simp only [N', h, ↓reduceIte] at hn
        exact hn⟩
    let C' : Corpus V D :=
      { N := N'
        w := fun d n => C.w d (emb d n) }
    let z' : C'.Levels := fun d n => z d (emb d n)
    have hM' : ∑ d : Fin D, C'.N d = M := by
      have h1 := (Finset.add_sum_erase Finset.univ C.N (Finset.mem_univ d₀)).symm
      have h2 := (Finset.add_sum_erase Finset.univ C'.N (Finset.mem_univ d₀)).symm
      have hrest : ∑ d ∈ Finset.univ.erase d₀, C'.N d = ∑ d ∈ Finset.univ.erase d₀, C.N d := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [C', N', (Finset.mem_erase.mp hd).1]
      rw [h2, hrest]
      have hC'd : C'.N d₀ = m := by simp [C', N']
      rw [hC'd]
      rw [h1] at hM
      omega
    have htopic_eq : topicMassOn H.eta C T z (Finset.univ.erase s₀) = topicMass H.eta C' T z' := by
      unfold topicMass topicMassOn
      congr 1; funext β
      symm
      refine Finset.prod_bij (fun s _ => (⟨s.1, emb s.1 s.2⟩ : C.Site)) ?_ ?_ ?_ ?_
      · intro ⟨d, n⟩ _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hd : d = d₀ := congrArg Sigma.fst heq
        subst hd
        have hn1 : (emb d n).1 = n.1 := by simp [emb]
        have hn2 : (emb d n).1 = m := by
          have := congrArg (fun x : C.Site => x.2.1) heq
          simpa [s₀] using this
        have hnlt : n.1 < m := by simpa [C', N'] using n.2
        omega
      · intro ⟨d₁, n₁⟩ _ ⟨d₂, n₂⟩ _ heq
        have hd : d₁ = d₂ := congrArg Sigma.fst heq
        subst hd
        have hv : (emb d₁ n₁).1 = (emb d₁ n₂).1 := congrArg (fun x : C.Site => x.2.1) heq
        have h1 : (emb d₁ n₁).1 = n₁.1 := by unfold emb; split_ifs <;> rfl
        have h2 : (emb d₁ n₂).1 = n₂.1 := by unfold emb; split_ifs <;> rfl
        have hn : n₁ = n₂ := Fin.ext (by omega)
        subst hn; rfl
      · intro ⟨d, n⟩ hs
        have hne : (⟨d, n⟩ : C.Site) ≠ s₀ := (Finset.mem_erase.mp hs).1
        have hn' : n.1 < C'.N d := by
          by_cases hd : d = d₀
          · subst hd
            have hnm : n.1 ≠ m := by
              intro hEq
              apply hne
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hEq))
            have := n.2
            simp only [C', N', ↓reduceIte]
            omega
          · simp only [C', N', hd, ↓reduceIte]
            exact n.2
        refine ⟨⟨d, ⟨n.1, hn'⟩⟩, Finset.mem_univ _, ?_⟩
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        simp [emb]
      · intro ⟨d, n⟩ _
        rfl
    have hih := ih C' T z' hM'
    have hlik := levelLik_pos_and_le_one H C (T, z) s₀ (z s₀.1 s₀.2)
    rw [hwp, htopic_eq]
    refine ⟨mul_pos hlik.1 hih.1, ?_⟩
    nlinarith [hlik.1, hih.1]

lemma posterior_props {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) :
    (∀ x : C.State, 0 < joint H C x) ∧
    Summable (joint H C) ∧
    0 < ∑' y : C.State, joint H C y ∧
    (∀ x : C.State, 0 ≤ posterior H C x) ∧
    HasSum (posterior H C) 1 := by
  have hncrp := ncrp_hasSum_one (D := D) H.gamma_pos
  have hstick := prod_stickMass_hasSum_one H C.N
  have htopic : ∀ x : C.State, 0 < topicMass H.eta C x.1 x.2 ∧ topicMass H.eta C x.1 x.2 ≤ 1 :=
    fun x => topicMass_pos_and_le_one_aux H _ C x.1 x.2 rfl
  have hjpos : ∀ x : C.State, 0 < joint H C x := fun x => by
    unfold joint
    exact mul_pos (mul_pos (hncrp.1 x.1) (hstick.1 x.2)) (htopic x).1
  have hprior_sum : HasSum (fun x : C.State =>
      ncrpMass H.gamma x.1 * ∏ d, stickMass H.m H.pi (x.2 d)) 1 := by
    have hs : HasSum (fun p : Σ _ : NestedCRP.Tree D, C.Levels =>
        ncrpMass H.gamma p.1 * ∏ d, stickMass H.m H.pi (p.2 d)) 1 := by
      refine hasSum_sigma_of_nonneg (fun p => mul_nonneg (hncrp.1 p.1).le (hstick.1 p.2).le)
        hncrp.2.1 fun T => ?_
      have h := hstick.2.mul_left (ncrpMass H.gamma T)
      rwa [mul_one] at h
    exact (Equiv.sigmaEquivProd (NestedCRP.Tree D) C.Levels).hasSum_iff.mp hs
  have hjsumm : Summable (joint H C) := by
    refine Summable.of_nonneg_of_le (fun x => (hjpos x).le) (fun x => ?_) hprior_sum.summable
    unfold joint
    have h1 := mul_pos (hncrp.1 x.1) (hstick.1 x.2)
    nlinarith [(htopic x).2]
  let T₀ : NestedCRP.Tree D :=
    { part := fun ℓ => if ℓ = 0 then ⊤ else ⊥
      root := by simp
      antitone := by
        intro a b hab
        by_cases ha : a = 0
        · subst ha; simp
        · have hb : b ≠ 0 := by omega
          simp [ha, hb]
      separated := ⟨1, by simp⟩ }
  have hZpos : 0 < ∑' y : C.State, joint H C y :=
    lt_of_lt_of_le (hjpos (T₀, fun _ _ => 0)) (hjsumm.le_tsum (T₀, fun _ _ => 0) fun y _ => (hjpos y).le)
  have hpost_nn : ∀ x : C.State, 0 ≤ posterior H C x := fun x =>
    div_nonneg (hjpos x).le hZpos.le
  have hpost_sum : HasSum (posterior H C) 1 := by
    have h := hjsumm.hasSum.div_const (∑' y : C.State, joint H C y)
    rwa [div_self hZpos.ne'] at h
  exact ⟨hjpos, hjsumm, hZpos, hpost_nn, hpost_sum⟩

lemma stationary_of_detailed_balance {S : Type*} [Countable S] [DecidableEq S]
    {P : S → S → ℝ} {π : S → ℝ}
    (hP : IsStochasticC P) (hπ_nn : ∀ x, 0 ≤ π x) (hπ_sum : HasSum π 1)
    (hdb : ∀ x y, π x * P x y = π y * P y x) :
    IsStationaryC P π := by
  refine ⟨hπ_nn, hπ_sum, fun y => ?_⟩
  have h := (hP.2 y).mul_left (π y)
  rw [mul_one] at h
  exact h.congr_fun fun x => hdb x y

lemma agreesOff_symm {D : ℕ} {d : Fin D} {T₁ T₂ : NestedCRP.Tree D}
    (h : T₁.AgreesOff d T₂) : T₂.AgreesOff d T₁ :=
  fun ℓ a b ha hb => (h ℓ a b ha hb).symm

lemma agreesOff_trans {D : ℕ} {d : Fin D} {T₁ T₂ T₃ : NestedCRP.Tree D}
    (h1 : T₁.AgreesOff d T₂) (h2 : T₂.AgreesOff d T₃) : T₁.AgreesOff d T₃ :=
  fun ℓ a b ha hb => (h1 ℓ a b ha hb).trans (h2 ℓ a b ha hb)

lemma pathKernel_stochastic_and_stationary {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D)
    (d : Fin D) :
    IsStochasticC (pathKernel H C d) ∧ IsStationaryC (pathKernel H C d) (posterior H C) := by
  have hpp := posterior_props H C
  have hstoch : IsStochasticC (pathKernel H C d) := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · unfold pathKernel
      split_ifs
      · have hpc := path_conditional H C x.2 d x.1
        exact div_nonneg (hpc.1 y.1).le hpc.2.2.1.le
      · exact le_rfl
    · have hpc := path_conditional H C x.2 d x.1
      let g : {T' : NestedCRP.Tree D // x.1.AgreesOff d T'} → C.State := fun T' => (T'.1, x.2)
      have hginj : Function.Injective g := fun ⟨T₁, _⟩ ⟨T₂, _⟩ h =>
        Subtype.ext (congrArg Prod.fst h)
      have hsub : HasSum (fun T' : {T' : NestedCRP.Tree D // x.1.AgreesOff d T'} =>
          pathKernel H C d x (g T')) 1 := by
        have h1 := hpc.2.1.hasSum.div_const
          (∑' T' : {T' : NestedCRP.Tree D // x.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1)
        rw [div_self hpc.2.2.1.ne'] at h1
        refine h1.congr_fun fun T' => ?_
        unfold pathKernel
        simp [g, T'.2]
      have hzero : ∀ y ∉ Set.range g, pathKernel H C d x y = 0 := by
        intro y hy
        unfold pathKernel
        rw [if_neg]
        rintro ⟨hy2, hAg⟩
        apply hy
        refine ⟨⟨y.1, hAg⟩, Prod.ext rfl hy2.symm⟩
      exact (hasSum_subtype_iff_of_support_subset (fun y hy => by
        by_contra hnr; exact hy (hzero y hnr))).mp
        ((Equiv.ofInjective g hginj).hasSum_iff.mp hsub)
  refine ⟨hstoch, stationary_of_detailed_balance hstoch hpp.2.2.2.1 hpp.2.2.2.2 fun x y => ?_⟩
  by_cases hcond : y.2 = x.2 ∧ x.1.AgreesOff d y.1
  · rcases hcond with ⟨h2, hAg⟩
    have hcond' : x.2 = y.2 ∧ y.1.AgreesOff d x.1 := ⟨h2.symm, agreesOff_symm hAg⟩
    unfold NestedCRP.posterior pathKernel
    rw [if_pos ⟨h2, hAg⟩, if_pos hcond']
    have hZ_eq : (∑' T' : {T' : NestedCRP.Tree D // x.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1) =
        ∑' T' : {T' : NestedCRP.Tree D // y.1.AgreesOff d T'}, pathWeight H C y.2 d T'.1 := by
      let eqv : {T' : NestedCRP.Tree D // x.1.AgreesOff d T'} ≃
          {T' : NestedCRP.Tree D // y.1.AgreesOff d T'} :=
        { toFun := fun T' => ⟨T'.1, agreesOff_trans (agreesOff_symm hAg) T'.2⟩
          invFun := fun T' => ⟨T'.1, agreesOff_trans hAg T'.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eqv.tsum_eq]
      congr 1; funext T'
      simp [eqv, h2]
    rw [hZ_eq]
    have hpc := (path_conditional H C x.2 d x.1).2.2.2 x.1 y.1 hAg
    have hx : (x.1, x.2) = x := rfl
    have hy : (y.1, x.2) = y := Prod.ext rfl h2.symm
    rw [hx, hy] at hpc
    rw [h2]
    calc joint H C x / (∑' w, joint H C w) *
          (pathWeight H C x.2 d y.1 / ∑' T' : {T' // y.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1)
        = (joint H C x * pathWeight H C x.2 d y.1) /
          ((∑' w, joint H C w) * ∑' T' : {T' // y.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1) := by ring
      _ = (joint H C y * pathWeight H C x.2 d x.1) /
          ((∑' w, joint H C w) * ∑' T' : {T' // y.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1) := by
            rw [hpc]
      _ = joint H C y / (∑' w, joint H C w) *
          (pathWeight H C x.2 d x.1 / ∑' T' : {T' // y.1.AgreesOff d T'}, pathWeight H C x.2 d T'.1) := by ring
  · have hcond' : ¬ (x.2 = y.2 ∧ y.1.AgreesOff d x.1) := fun ⟨h2, hAg⟩ =>
      hcond ⟨h2.symm, agreesOff_symm hAg⟩
    unfold pathKernel
    rw [if_neg hcond, if_neg hcond', mul_zero, mul_zero]

lemma levelWeight_congr_off {V D : ℕ} (H : Hyper) (C : Corpus V D) (s₀ : C.Site)
    {x y : C.State} (h1 : y.1 = x.1)
    (h2 : ∀ s : C.Site, s ≠ s₀ → y.2 s.1 s.2 = x.2 s.1 s.2) (k : ℕ) :
    levelWeight H C y s₀ k = levelWeight H C x s₀ k := by
  unfold levelWeight levelPrior levelLik siteCount
  have hdoc : ∀ i ∈ Finset.univ.erase s₀.2, y.2 s₀.1 i = x.2 s₀.1 i := by
    intro i hi
    have hne : (⟨s₀.1, i⟩ : C.Site) ≠ s₀ := by
      intro heq
      apply (Finset.mem_erase.mp hi).1
      rcases s₀ with ⟨d₀, n₀⟩
      exact eq_of_heq (Sigma.mk.inj heq).2
    exact h2 ⟨s₀.1, i⟩ hne
  have hf1 : (Finset.univ.erase s₀.2).filter (fun i => y.2 s₀.1 i = k) =
      (Finset.univ.erase s₀.2).filter (fun i => x.2 s₀.1 i = k) :=
    Finset.filter_congr fun i hi => by rw [hdoc i hi]
  have hf2 : (Finset.univ.erase s₀.2).filter (fun i => k ≤ y.2 s₀.1 i) =
      (Finset.univ.erase s₀.2).filter (fun i => k ≤ x.2 s₀.1 i) :=
    Finset.filter_congr fun i hi => by rw [hdoc i hi]
  have hf3 : ∀ j, (Finset.univ.erase s₀.2).filter (fun i => j < y.2 s₀.1 i) =
      (Finset.univ.erase s₀.2).filter (fun i => j < x.2 s₀.1 i) := fun j =>
    Finset.filter_congr fun i hi => by rw [hdoc i hi]
  have hf4 : ∀ j, (Finset.univ.erase s₀.2).filter (fun i => j ≤ y.2 s₀.1 i) =
      (Finset.univ.erase s₀.2).filter (fun i => j ≤ x.2 s₀.1 i) := fun j =>
    Finset.filter_congr fun i hi => by rw [hdoc i hi]
  have hsc : ∀ v : Fin V,
      (Finset.univ.filter fun s : C.Site =>
        s ≠ s₀ ∧ y.2 s.1 s.2 = k ∧ y.1.Rel k s.1 s₀.1 ∧ C.word s = v) =
      Finset.univ.filter fun s : C.Site =>
        s ≠ s₀ ∧ x.2 s.1 s.2 = k ∧ x.1.Rel k s.1 s₀.1 ∧ C.word s = v := fun v => by
    apply Finset.filter_congr
    intro s _
    by_cases hs : s = s₀
    · simp [hs]
    · simp [hs, h1, h2 s hs]
  simp only [hf1, hf2, hf3, hf4, hsc]

lemma levelKernel_stochastic_and_stationary {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D)
    (s₀ : C.Site) :
    IsStochasticC (levelKernel H C s₀) ∧ IsStationaryC (levelKernel H C s₀) (posterior H C) := by
  have hpp := posterior_props H C
  have hstoch : IsStochasticC (levelKernel H C s₀) := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · unfold levelKernel
      split_ifs
      · have hlc := level_conditional H C x s₀
        exact div_nonneg (hlc.1 _).le hlc.2.2.1.le
      · exact le_rfl
    · have hlc := level_conditional H C x s₀
      let g : ℕ → C.State := fun k => (x.1, C.setLevel x.2 s₀ k)
      have hginj : Function.Injective g := fun k₁ k₂ h => by
        have h2 := congrArg (fun st : C.State => st.2 s₀.1 s₀.2) h
        simpa [g, Corpus.setLevel] using h2
      have hsub : HasSum (fun k : ℕ => levelKernel H C s₀ x (g k)) 1 := by
        have h1 := hlc.2.1.hasSum.div_const (∑' k, levelWeight H C x s₀ k)
        rw [div_self hlc.2.2.1.ne'] at h1
        refine h1.congr_fun fun k => ?_
        unfold levelKernel
        have hcond : (g k).1 = x.1 ∧ ∀ s : C.Site, s ≠ s₀ → (g k).2 s.1 s.2 = x.2 s.1 s.2 :=
          ⟨rfl, fun s hs => by simp [g, Corpus.setLevel, hs]⟩
        rw [if_pos hcond]
        simp [g, Corpus.setLevel]
      have hzero : ∀ y ∉ Set.range g, levelKernel H C s₀ x y = 0 := by
        intro y hy
        unfold levelKernel
        rw [if_neg]
        rintro ⟨hy1, hy2⟩
        apply hy
        refine ⟨y.2 s₀.1 s₀.2, Prod.ext hy1.symm ?_⟩
        funext d n
        dsimp only [g]
        unfold Corpus.setLevel
        by_cases hs : (⟨d, n⟩ : C.Site) = s₀
        · rw [if_pos hs]; exact congrArg (fun s : C.Site => y.2 s.1 s.2) hs.symm
        · rw [if_neg hs]; exact (hy2 ⟨d, n⟩ hs).symm
      exact (hasSum_subtype_iff_of_support_subset (fun y hy => by
        by_contra hnr; exact hy (hzero y hnr))).mp
        ((Equiv.ofInjective g hginj).hasSum_iff.mp hsub)
  refine ⟨hstoch, stationary_of_detailed_balance hstoch hpp.2.2.2.1 hpp.2.2.2.2 fun x y => ?_⟩
  by_cases hcond : y.1 = x.1 ∧ ∀ s : C.Site, s ≠ s₀ → y.2 s.1 s.2 = x.2 s.1 s.2
  · rcases hcond with ⟨h1, h2⟩
    have hcond' : x.1 = y.1 ∧ ∀ s : C.Site, s ≠ s₀ → x.2 s.1 s.2 = y.2 s.1 s.2 :=
      ⟨h1.symm, fun s hs => (h2 s hs).symm⟩
    unfold NestedCRP.posterior levelKernel
    rw [if_pos ⟨h1, h2⟩, if_pos hcond']
    have hw_eq : levelWeight H C y s₀ = levelWeight H C x s₀ :=
      funext fun k => levelWeight_congr_off H C s₀ h1 h2 k
    rw [hw_eq]
    have hlc := (level_conditional H C x s₀).2.2.2 (x.2 s₀.1 s₀.2) (y.2 s₀.1 s₀.2)
    have hx_eq : (x.1, C.setLevel x.2 s₀ (x.2 s₀.1 s₀.2)) = x := by
      refine Prod.ext rfl ?_
      funext d n
      dsimp only [Corpus.setLevel]
      split_ifs with h
      · exact congrArg (fun s : C.Site => x.2 s.1 s.2) h.symm
      · rfl
    have hy_eq : (x.1, C.setLevel x.2 s₀ (y.2 s₀.1 s₀.2)) = y := by
      refine Prod.ext h1.symm ?_
      funext d n
      dsimp only [Corpus.setLevel]
      split_ifs with h
      · exact congrArg (fun s : C.Site => y.2 s.1 s.2) h.symm
      · exact (h2 ⟨d, n⟩ h).symm
    rw [hx_eq, hy_eq] at hlc
    calc joint H C x / (∑' w, joint H C w) *
          (levelWeight H C x s₀ (y.2 s₀.1 s₀.2) / ∑' k, levelWeight H C x s₀ k)
        = (joint H C x * levelWeight H C x s₀ (y.2 s₀.1 s₀.2)) /
          ((∑' w, joint H C w) * ∑' k, levelWeight H C x s₀ k) := by ring
      _ = (joint H C y * levelWeight H C x s₀ (x.2 s₀.1 s₀.2)) /
          ((∑' w, joint H C w) * ∑' k, levelWeight H C x s₀ k) := by rw [hlc]
      _ = joint H C y / (∑' w, joint H C w) *
          (levelWeight H C x s₀ (x.2 s₀.1 s₀.2) / ∑' k, levelWeight H C x s₀ k) := by ring
  · have hcond' : ¬ (x.1 = y.1 ∧ ∀ s : C.Site, s ≠ s₀ → x.2 s.1 s.2 = y.2 s.1 s.2) :=
      fun ⟨h1, h2⟩ => hcond ⟨h1.symm, fun s hs => (h2 s hs).symm⟩
    unfold levelKernel
    rw [if_neg hcond, if_neg hcond', mul_zero, mul_zero]

lemma stochastic_le_one {S : Type*} [Countable S] [DecidableEq S] {P : S → S → ℝ}
    (hP : IsStochasticC P) (x y : S) : P x y ≤ 1 := by
  have h1 := (hP.2 x).summable.le_tsum y (fun z _ => hP.1 x z)
  rwa [(hP.2 x).tsum_eq] at h1

lemma compK_summable {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q) (x y : S) :
    Summable (fun z => P x z * Q z y) := by
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (hP.1 x z) (hQ.1 z y)) (fun z => ?_)
    (hP.2 x).summable
  have hle := stochastic_le_one hQ z y
  nlinarith [hP.1 x z]

lemma compK_stochastic {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q) : IsStochasticC (compK P Q) := by
  refine ⟨fun x y => tsum_nonneg fun z => mul_nonneg (hP.1 x z) (hQ.1 z y), fun x => ?_⟩
  have hprod : HasSum (fun p : S × S => P x p.1 * Q p.1 p.2) 1 := by
    have hs : HasSum (fun p : Σ _ : S, S => P x p.1 * Q p.1 p.2) 1 := by
      refine hasSum_sigma_of_nonneg (fun p => mul_nonneg (hP.1 x p.1) (hQ.1 p.1 p.2)) (hP.2 x) ?_
      intro z
      have h := (hQ.2 z).mul_left (P x z)
      rwa [mul_one] at h
    exact (Equiv.sigmaEquivProd S S).hasSum_iff.mp hs
  have hswap : HasSum (fun p : Σ _ : S, S => P x p.2 * Q p.2 p.1) 1 := by
    let e : (Σ _ : S, S) ≃ (S × S) :=
      { toFun := fun p => (p.2, p.1)
        invFun := fun p => ⟨p.2, p.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact (e.hasSum_iff).mpr hprod
  exact hswap.sigma fun y => (compK_summable hP hQ x y).hasSum

lemma compK_stationary {S : Type*} [Countable S] [DecidableEq S] {P Q : S → S → ℝ} {π : S → ℝ}
    (hP : IsStochasticC P) (hQ : IsStochasticC Q)
    (hπP : IsStationaryC P π) (hπQ : IsStationaryC Q π) :
    IsStationaryC (compK P Q) π := by
  refine ⟨hπP.1, hπP.2.1, fun y => ?_⟩
  have hprod : HasSum (fun p : Σ _ : S, S => π p.2 * P p.2 p.1 * Q p.1 y) (π y) := by
    refine hasSum_sigma_of_nonneg
      (fun p => mul_nonneg (mul_nonneg (hπP.1 p.2) (hP.1 p.2 p.1)) (hQ.1 p.1 y))
      (hπQ.2.2 y) fun z => ?_
    exact (hπP.2.2 z).mul_right (Q z y)
  have hswap : HasSum (fun p : Σ _ : S, S => π p.1 * P p.1 p.2 * Q p.2 y) (π y) := by
    let e : (Σ _ : S, S) ≃ (Σ _ : S, S) :=
      { toFun := fun p => ⟨p.2, p.1⟩
        invFun := fun p => ⟨p.2, p.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact (e.hasSum_iff).mpr hprod
  refine hswap.sigma fun x => ?_
  have hs := ((compK_summable hP hQ x y).hasSum).mul_left (π x)
  exact hs.congr_fun fun z => mul_assoc (π x) (P x z) (Q z y)

lemma idK_stochastic_and_stationary {S : Type*} [Countable S] [DecidableEq S] {π : S → ℝ}
    (hπ_nn : ∀ x, 0 ≤ π x) (hπ_sum : HasSum π 1) :
    IsStochasticC (idK : S → S → ℝ) ∧ IsStationaryC (idK : S → S → ℝ) π := by
  refine ⟨⟨fun x y => by unfold idK; split_ifs <;> norm_num, fun x => ?_⟩,
    ⟨hπ_nn, hπ_sum, fun y => ?_⟩⟩
  · unfold idK
    convert hasSum_ite_eq x (1 : ℝ) using 1
    funext y; split_ifs <;> rfl
  · unfold idK
    convert hasSum_ite_eq y (π y) using 1
    funext x
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']

lemma foldl_compK_invariant {S : Type*} [Countable S] [DecidableEq S] {α : Type*} {π : S → ℝ}
    (step : α → S → S → ℝ)
    (hstep : ∀ a, IsStochasticC (step a) ∧ IsStationaryC (step a) π)
    (l : List α) (K₀ : S → S → ℝ)
    (hK₀ : IsStochasticC K₀ ∧ IsStationaryC K₀ π) :
    IsStochasticC (l.foldl (fun K a => compK K (step a)) K₀) ∧
    IsStationaryC (l.foldl (fun K a => compK K (step a)) K₀) π := by
  induction l using List.reverseRecOn with
  | nil => exact hK₀
  | append_singleton l a ih =>
    rw [List.foldl_concat]
    exact ⟨compK_stochastic ih.1 (hstep a).1,
      compK_stationary ih.1 (hstep a).1 ih.2 (hstep a).2⟩

end NestedCRPSolM12

theorem solution {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) :
    (∀ d, IsStochasticC (pathKernel H C d) ∧ IsStationaryC (pathKernel H C d) (posterior H C)) ∧
      (∀ s, IsStochasticC (levelKernel H C s) ∧
        IsStationaryC (levelKernel H C s) (posterior H C)) ∧
      IsStochasticC (sweep H C) ∧ IsStationaryC (sweep H C) (posterior H C) := by
  have hpath : ∀ d, IsStochasticC (pathKernel H C d) ∧
      IsStationaryC (pathKernel H C d) (posterior H C) :=
    fun d => NestedCRPSolM12.pathKernel_stochastic_and_stationary H C d
  have hlev : ∀ s, IsStochasticC (levelKernel H C s) ∧
      IsStationaryC (levelKernel H C s) (posterior H C) :=
    fun s => NestedCRPSolM12.levelKernel_stochastic_and_stationary H C s
  have hdoc : ∀ d, IsStochasticC (docKernel H C d) ∧
      IsStationaryC (docKernel H C d) (posterior H C) := fun d =>
    NestedCRPSolM12.foldl_compK_invariant (fun n => levelKernel H C ⟨d, n⟩)
      (fun n => hlev ⟨d, n⟩) (List.finRange (C.N d)) (pathKernel H C d) (hpath d)
  have hpp := NestedCRPSolM12.posterior_props H C
  have hsweep := NestedCRPSolM12.foldl_compK_invariant (docKernel H C) hdoc
    (List.finRange D) idK (NestedCRPSolM12.idK_stochastic_and_stationary hpp.2.2.2.1 hpp.2.2.2.2)
  exact ⟨hpath, hlev, hsweep.1, hsweep.2⟩
