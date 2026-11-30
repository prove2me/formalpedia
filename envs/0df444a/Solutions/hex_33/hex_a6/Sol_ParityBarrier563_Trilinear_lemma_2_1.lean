-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:29:00.722335+00:00
-- url     : https://prove2.me/submissions/71912412-32fd-4b4a-ac39-53ad17c406da

import Mathlib
import Definitions.hex_e7.hex_6e.Def_HypercliqueAC0_FixedDepth_Switching
import Definitions.hex_9e.hex_63.Def_ParityBarrier563_Trilinear_CNF
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

noncomputable section
namespace ParityBarrier563.Trilinear.L21Aux
open HypercliqueAC0.FixedDepth
attribute [local instance] Classical.propDecidable Classical.decEq

variable {X : Type}

def setTo (ρ : X → Option Bool) (S : Finset X) (g : X → Bool) : X → Option Bool :=
  fun e => if e ∈ S then some (g e) else ρ e

def unset (ρ : X → Option Bool) (S : Finset X) : X → Option Bool :=
  fun e => if e ∈ S then none else ρ e

def cons (T : Finset (X × Bool)) : Prop := ∀ e, ¬ ((e, true) ∈ T ∧ (e, false) ∈ T)
def sig (T : Finset (X × Bool)) : X → Bool := fun e => decide ((e, true) ∈ T)
def vars (T : Finset (X × Bool)) : Finset X := T.image Prod.fst
def fals (T : Finset (X × Bool)) (ρ : X → Option Bool) : Prop := ∃ l ∈ T, ρ l.1 = some (!l.2)
def stars (T : Finset (X × Bool)) (ρ : X → Option Bool) : Finset X :=
  (vars T).filter (fun e => ρ e = none)
def pz (T : Finset (X × Bool)) (ρ : X → Option Bool) : Finset X :=
  (stars T ρ).filter (fun e => sig T e = true)

def cd : List (Finset (X × Bool)) → (X → Option Bool) → ℕ
  | [], _ => 0
  | T :: L, ρ =>
    if ¬ cons T then cd L ρ
    else if fals T ρ then cd L ρ
    else if stars T ρ = ∅ then 0
    else (stars T ρ).card + ((stars T ρ).powerset.erase (pz T ρ)).sup
      (fun P => cd L (setTo ρ (stars T ρ) (fun e => decide (e ∈ P))))

def dnfB (L : List (Finset (X × Bool))) (x : X → Bool) : Bool :=
  decide (∃ T ∈ L, termValue T x = true)

lemma sig_eq {T : Finset (X × Bool)} (hc : cons T) {l : X × Bool} (hl : l ∈ T) :
    sig T l.1 = l.2 := by
  obtain ⟨e, b⟩ := l
  cases b
  · simp only [sig, decide_eq_false_iff_not]
    intro h; exact hc e ⟨h, hl⟩
  · simpa [sig] using hl

lemma dt_mono {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    ∀ {t'}, t ≤ t' → DTDepthLE t' f := by
  induction h with
  | const t b => intro t' _; exact DTDepthLE.const t' b
  | query t i f h0 h1 ih0 ih1 =>
    intro t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    exact DTDepthLE.query t'' i f (ih0 (by omega)) (ih1 (by omega))

lemma dt_const {t : ℕ} {f : (X → Bool) → Bool} (b : Bool) (h : ∀ x, f x = b) :
    DTDepthLE t f := by
  have : f = fun _ => b := funext h
  rw [this]; exact DTDepthLE.const t b

lemma dt_not {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    DTDepthLE t (fun x => !f x) := by
  induction h with
  | const t b => exact DTDepthLE.const t (!b)
  | query t i f h0 h1 ih0 ih1 => exact DTDepthLE.query t i _ ih0 ih1

lemma dt_query (f : (X → Bool) → Bool) (d : ℕ) (S : Finset X) :
    ∀ (ρ : X → Option Bool), (∀ e ∈ S, ρ e = none) →
      (∀ g : X → Bool, DTDepthLE d (restrictFn (setTo ρ S g) f)) →
      DTDepthLE (S.card + d) (restrictFn ρ f) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ρ _ h
    have := h (fun _ => true)
    have e : setTo ρ ∅ (fun _ => true) = ρ := by funext e; simp [setTo]
    rw [e] at this; simpa using this
  | insert i S hi ih =>
    intro ρ hρ h
    have hc : (insert i S).card + d = (S.card + d) + 1 := by
      rw [Finset.card_insert_of_notMem hi]; omega
    rw [hc]
    have key : ∀ b : Bool, DTDepthLE (S.card + d)
        (fun x => restrictFn ρ f (Function.update x i b)) := by
      intro b
      have e1 : (fun x => restrictFn ρ f (Function.update x i b)) =
          restrictFn (Function.update ρ i (some b)) f := by
        funext x
        simp only [restrictFn]
        congr 1
        funext e
        by_cases he : e = i
        · subst he; simp [hρ e (Finset.mem_insert_self _ _)]
        · simp [he]
      rw [e1]
      apply ih
      · intro e he
        have hne : e ≠ i := fun h => hi (h ▸ he)
        simp [hne, hρ e (Finset.mem_insert_of_mem he)]
      · intro g
        have e2 : setTo (Function.update ρ i (some b)) S g =
            setTo ρ (insert i S) (Function.update g i b) := by
          funext e
          by_cases he : e = i
          · subst he; simp [setTo, hi]
          · by_cases hS : e ∈ S <;> simp [setTo, he, hS]
        rw [e2]; exact h _
    exact DTDepthLE.query _ i _ (key false) (key true)

lemma fals_restrict {T : Finset (X × Bool)} {L : List (Finset (X × Bool))}
    {ρ : X → Option Bool} (h : fals T ρ) :
    restrictFn ρ (dnfB (T :: L)) = restrictFn ρ (dnfB L) := by
  funext x
  obtain ⟨l, hl, hρ⟩ := h
  have : termValue T (fun e => (ρ e).getD (x e)) = false := by
    simp only [termValue, decide_eq_false_iff_not, not_forall]
    exact ⟨l, hl, by simp [hρ]⟩
  simp [restrictFn, dnfB, this]

lemma dt_cd (L : List (Finset (X × Bool))) :
    ∀ ρ, DTDepthLE (cd L ρ) (restrictFn ρ (dnfB L)) := by
  induction L with
  | nil =>
    intro ρ
    exact dt_const false (fun x => by simp [restrictFn, dnfB])
  | cons T L ih =>
    intro ρ
    by_cases hc : cons T
    swap
    · have e : restrictFn ρ (dnfB (T :: L)) = restrictFn ρ (dnfB L) := by
        funext x
        have : termValue T (fun e => (ρ e).getD (x e)) = false := by
          simp only [termValue, decide_eq_false_iff_not]
          intro hall
          simp only [cons, not_forall, not_not] at hc
          obtain ⟨e, h1, h2⟩ := hc
          have a1 := hall _ h1
          have a2 := hall _ h2
          simp at a1 a2; rw [a1] at a2; exact Bool.noConfusion a2
        simp [restrictFn, dnfB, this]
      simp only [cd, hc, not_false_eq_true, if_true]
      rw [e]; exact ih ρ
    by_cases hf : fals T ρ
    · simp only [cd, hc, hf, not_true_eq_false, if_false, if_true]
      rw [fals_restrict hf]; exact ih ρ
    have hfix : ∀ l ∈ T, ρ l.1 ≠ none → ρ l.1 = some l.2 := by
      intro l hl hn
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
      rw [hb]
      by_cases hbl : b = l.2
      · rw [hbl]
      · exfalso; apply hf; refine ⟨l, hl, ?_⟩; rw [hb]; congr 1
        cases b <;> cases h2 : l.2 <;> simp_all
    by_cases hS : stars T ρ = ∅
    · simp only [cd, hc, hf, hS, not_true_eq_false, if_false, if_true]
      apply dt_const true
      intro x
      have : termValue T (fun e => (ρ e).getD (x e)) = true := by
        simp only [termValue, decide_eq_true_eq]
        intro l hl
        have hn : ρ l.1 ≠ none := by
          intro hn
          have : l.1 ∈ stars T ρ := by
            simp only [stars, vars, Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨l, hl, rfl⟩, hn⟩
          rw [hS] at this; simp at this
        simp [hfix l hl hn]
      simp only [restrictFn, dnfB, decide_eq_true_eq]
      exact ⟨T, List.mem_cons_self, this⟩
    simp only [cd, hc, hf, hS, not_true_eq_false, if_false]
    set S := stars T ρ with hSdef
    apply dt_query _ _ S ρ
    · intro e he
      simp only [hSdef, stars, Finset.mem_filter] at he
      exact he.2
    intro g
    by_cases hg : ∀ e ∈ S, g e = sig T e
    · apply dt_const true
      intro x
      have : termValue T (fun e => (setTo ρ S g e).getD (x e)) = true := by
        simp only [termValue, decide_eq_true_eq]
        intro l hl
        by_cases hlS : l.1 ∈ S
        · simp [setTo, hlS, hg _ hlS, sig_eq hc hl]
        · have hn : ρ l.1 ≠ none := by
            intro hn; apply hlS
            simp only [hSdef, stars, vars, Finset.mem_filter, Finset.mem_image]
            exact ⟨⟨l, hl, rfl⟩, hn⟩
          simp [setTo, hlS, hfix l hl hn]
      simp only [restrictFn, dnfB, decide_eq_true_eq]
      exact ⟨T, List.mem_cons_self, this⟩
    · push Not at hg
      obtain ⟨e, heS, hge⟩ := hg
      have hfg : fals T (setTo ρ S g) := by
        have : e ∈ vars T := by
          simp only [hSdef, stars, Finset.mem_filter] at heS; exact heS.1
        simp only [vars, Finset.mem_image] at this
        obtain ⟨l, hl, rfl⟩ := this
        refine ⟨l, hl, ?_⟩
        have := sig_eq hc hl
        simp only [setTo, heS, if_true]
        congr 1
        rw [this] at hge
        cases h1 : g l.1 <;> cases h2 : l.2 <;> simp_all
      rw [fals_restrict hfg]
      apply dt_mono (ih _)
      have e3 : setTo ρ S g = setTo ρ S (fun e => decide (e ∈ S.filter (fun e => g e = true))) := by
        funext e
        by_cases he : e ∈ S <;> simp [setTo, he]
      rw [e3]
      apply Finset.le_sup (f := fun P => cd L (setTo ρ S (fun e => decide (e ∈ P))))
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      intro heq
      have h1 := congrArg (fun A => e ∈ A) heq
      simp only [pz, ← hSdef, Finset.mem_filter, heS, true_and, eq_iff_iff] at h1
      apply hge
      cases h3 : g e <;> cases h4 : sig T e <;> simp_all

lemma cd_zero_of_vars (L : List (Finset (X × Bool))) (hL : ∀ T ∈ L, vars T = ∅) :
    ∀ ρ, cd L ρ = 0 := by
  induction L with
  | nil => intro ρ; rfl
  | cons T L ih =>
    intro ρ
    have ih' := ih (fun T' h => hL T' (List.mem_cons_of_mem _ h))
    have hs : stars T ρ = ∅ := by
      simp [stars, hL T List.mem_cons_self]
    simp only [cd, hs]
    split_ifs <;> simp [ih']

def UpC (U : (X → Option Bool) → Prop) : Prop :=
  ∀ ρ ρ', U ρ → (∀ e, ρ e ≠ none → ρ' e = ρ e) → U ρ'

section counting
variable [Fintype X]

lemma sw_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) : 0 ≤ starWeight p o := by
  cases o <;> simp [starWeight] <;> linarith

lemma wt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : X → Option Bool) :
    0 ≤ HypercliqueAC0.FixedDepth.restrictionWeight p ρ :=
  Finset.prod_nonneg (fun _ _ => sw_nonneg hp hp1 _)

lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (X → Option Bool) → Prop) :
    0 ≤ restrictionProb p E :=
  Finset.sum_nonneg (fun ρ _ => by split_ifs; exact wt_nonneg hp hp1 ρ; exact le_rfl)

lemma prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {E E' : (X → Option Bool) → Prop}
    (h : ∀ ρ, E ρ → E' ρ) : restrictionProb p E ≤ restrictionProb p E' := by
  unfold restrictionProb
  apply Finset.sum_le_sum
  intro ρ _
  by_cases h1 : E ρ
  · simp [h1, h ρ h1]
  · simp only [h1, if_false]; split_ifs; exact wt_nonneg hp hp1 ρ; exact le_rfl

lemma prob_congr {p : ℝ} {E E' : (X → Option Bool) → Prop}
    (h : ∀ ρ, E ρ ↔ E' ρ) : restrictionProb p E = restrictionProb p E' := by
  unfold restrictionProb
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [h ρ]

lemma prob_split (p : ℝ) (E Q : (X → Option Bool) → Prop) :
    restrictionProb p E = restrictionProb p (fun ρ => E ρ ∧ Q ρ) +
      restrictionProb p (fun ρ => E ρ ∧ ¬ Q ρ) := by
  unfold restrictionProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h1 : E ρ <;> by_cases h2 : Q ρ <;> simp [h1, h2]

lemma prob_total {p : ℝ} : restrictionProb p (fun _ : X → Option Bool => True) = 1 := by
  unfold restrictionProb HypercliqueAC0.FixedDepth.restrictionWeight
  simp only [if_true]
  rw [← Fintype.prod_sum (fun (_ : X) (o : Option Bool) => starWeight p o)]
  have : ∑ o : Option Bool, starWeight p o = 1 := by
    simp [Fintype.sum_option, starWeight]; ring
  simp [this]

lemma prob_union {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type} (I : Finset ι)
    (E : (X → Option Bool) → Prop) (A : ι → (X → Option Bool) → Prop)
    (h : ∀ ρ, E ρ → ∃ i ∈ I, A i ρ) :
    restrictionProb p E ≤ ∑ i ∈ I, restrictionProb p (A i) := by
  unfold restrictionProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ρ _
  have hw := wt_nonneg hp hp1 ρ
  by_cases hE : E ρ
  · obtain ⟨i, hi, hA⟩ := h ρ hE
    simp only [hE, if_true]
    calc HypercliqueAC0.FixedDepth.restrictionWeight p ρ = (if A i ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0) := by simp [hA]
      _ ≤ ∑ j ∈ I, (if A j ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0) :=
        Finset.single_le_sum (f := fun j => if A j ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0)
          (fun j _ => by split_ifs <;> simp [hw]) hi
  · simp only [hE, if_false]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hw])

lemma prob_eq_filter (p : ℝ) (E : (X → Option Bool) → Prop) :
    restrictionProb p E = ∑ ρ ∈ Finset.univ.filter E, HypercliqueAC0.FixedDepth.restrictionWeight p ρ := by
  unfold restrictionProb; rw [Finset.sum_filter]

lemma wt_setTo {p : ℝ} (hp : 0 < p) (ρ : X → Option Bool) (S : Finset X) (g : X → Bool)
    (hS : ∀ e ∈ S, ρ e = none) :
    HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ S g) = ((1 - p) / (2 * p)) ^ S.card * HypercliqueAC0.FixedDepth.restrictionWeight p ρ := by
  unfold HypercliqueAC0.FixedDepth.restrictionWeight
  have : ∀ e, starWeight p (setTo ρ S g e) =
      (if e ∈ S then (1 - p) / (2 * p) else 1) * starWeight p (ρ e) := by
    intro e
    by_cases he : e ∈ S
    · simp only [he, if_true, setTo, hS e he, starWeight]
      field_simp
    · simp [he, setTo]
  rw [Finset.prod_congr rfl (fun e _ => this e), Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

lemma inj_sum (P Q : (X → Option Bool) → Prop) (f : (X → Option Bool) → (X → Option Bool))
    (g : (X → Option Bool) → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hinj : ∀ a b, P a → P b → f a = f b → a = b) (hmap : ∀ a, P a → Q (f a)) :
    (∑ a, if P a then g (f a) else 0) ≤ ∑ a, if Q a then g a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  rw [← Finset.sum_image (g := f) (f := g)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      obtain ⟨a, ha, rfl⟩ := hb
      exact hmap a ha
    · intro i _ _; exact hg i
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact hinj a b ha hb hab

lemma stars_sub (T : Finset (X × Bool)) (ρ : X → Option Bool) : stars T ρ ⊆ vars T :=
  Finset.filter_subset _ _

lemma cube_gen {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (T : Finset (X × Bool)) (hc : cons T)
    (U : (X → Option Bool) → Prop) (hU : UpC U) (S : Finset X)
    (E B : (X → Option Bool) → Prop)
    (hEi : ∀ ρ, E ρ ↔ U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S)
    (hBi : ∀ ρ, B ρ ↔ U ρ ∧ ¬ fals T ρ) :
    restrictionProb p E ≤ (2 * p / (1 + p)) ^ S.card * restrictionProb p B := by
  have hp0 : 0 ≤ p := hp.le
  set r : ℝ := (1 - p) / (2 * p) with hr
  have hstar : ∀ ρ, E ρ → ∀ e ∈ S, ρ e = none := by
    intro ρ hρ e he
    rw [← ((hEi ρ).1 hρ).2.2] at he
    simp only [stars, Finset.mem_filter] at he
    exact he.2
  have hsum : ∀ ρ, E ρ → (1 + r) ^ S.card * HypercliqueAC0.FixedDepth.restrictionWeight p ρ =
      ∑ τ ∈ S.powerset, HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ τ (sig T)) := by
    intro ρ hρ
    have : ∀ τ ∈ S.powerset, HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ τ (sig T)) =
        r ^ τ.card * 1 ^ (S.card - τ.card) * HypercliqueAC0.FixedDepth.restrictionWeight p ρ := by
      intro τ hτ
      rw [wt_setTo hp ρ τ _ (fun e he => hstar ρ hρ e (Finset.mem_powerset.mp hτ he)), ← hr]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, add_comm]
  have hmain : (1 + r) ^ S.card * restrictionProb p E ≤ restrictionProb p B := by
    rw [prob_eq_filter, prob_eq_filter, Finset.mul_sum]
    calc _ = ∑ ρ ∈ Finset.univ.filter E, ∑ τ ∈ S.powerset, HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ τ (sig T)) := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          exact hsum ρ (Finset.mem_filter.mp hρ).2
      _ = ∑ x ∈ (Finset.univ.filter E) ×ˢ S.powerset,
            HypercliqueAC0.FixedDepth.restrictionWeight p (setTo x.1 x.2 (sig T)) := by
          rw [Finset.sum_product]
      _ = ∑ y ∈ ((Finset.univ.filter E) ×ˢ S.powerset).image (fun x => setTo x.1 x.2 (sig T)),
            HypercliqueAC0.FixedDepth.restrictionWeight p y := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ,
            true_and, Finset.mem_coe, Finset.mem_powerset] at hx hy
          have h2 : x.2 = y.2 := by
            ext e
            have := congrFun hxy e
            by_cases hx2 : e ∈ x.2 <;> by_cases hy2 : e ∈ y.2
            · simp [hx2, hy2]
            · simp only [setTo, hx2, hy2, if_true, if_false] at this
              rw [hstar y.1 hy.1 e (hx.2 hx2)] at this; cases this
            · simp only [setTo, hx2, hy2, if_true, if_false] at this
              rw [hstar x.1 hx.1 e (hy.2 hy2)] at this; cases this
            · simp [hx2, hy2]
          have h1 : x.1 = y.1 := by
            funext e
            have := congrFun hxy e
            by_cases hx2 : e ∈ x.2
            · have hy2 : e ∈ y.2 := by rw [← h2]; exact hx2
              rw [hstar x.1 hx.1 e (hx.2 hx2), hstar y.1 hy.1 e (hy.2 hy2)]
            · have hy2 : e ∉ y.2 := by rw [← h2]; exact hx2
              simpa [setTo, hx2, hy2] using this
          exact Prod.ext h1 h2
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_powerset] at hy ⊢
            obtain ⟨⟨ρ, τ⟩, ⟨hρ, hτ⟩, rfl⟩ := hy
            have hρ' := (hEi ρ).1 hρ
            rw [hBi]
            refine ⟨hU ρ _ hρ'.1 ?_, ?_⟩
            · intro e he
              have : e ∉ τ := fun h => he (hstar ρ hρ e (hτ h))
              simp [setTo, this]
            · rintro ⟨l, hl, hfl⟩
              by_cases hlt : l.1 ∈ τ
              · simp only [setTo, hlt, if_true, sig_eq hc hl, Option.some.injEq] at hfl
                cases h : l.2 <;> simp [h] at hfl
              · simp only [setTo, hlt, if_false] at hfl
                exact hρ'.2.1 ⟨l, hl, hfl⟩
          · intro i _ _; exact wt_nonneg hp0 hp1 i
  have h1r : (1 + r) * (2 * p / (1 + p)) = 1 := by
    rw [hr]; field_simp; ring
  have hc0 : 0 ≤ 2 * p / (1 + p) := by positivity
  calc restrictionProb p E = ((2 * p / (1 + p)) ^ S.card * (1 + r) ^ S.card) * restrictionProb p E := by
        rw [← mul_pow, mul_comm (2 * p / (1 + p)), h1r, one_pow, one_mul]
    _ = (2 * p / (1 + p)) ^ S.card * ((1 + r) ^ S.card * restrictionProb p E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (pow_nonneg hc0 _)

lemma cube {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (T : Finset (X × Bool)) (hc : cons T)
    (U : (X → Option Bool) → Prop) (hU : UpC U) (S : Finset X) :
    restrictionProb p (fun ρ => U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S) ≤
      (2 * p / (1 + p)) ^ S.card * restrictionProb p (fun ρ => U ρ ∧ ¬ fals T ρ) :=
  cube_gen hp hp1 T hc U hU S _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)

lemma agree_vars {T : Finset (X × Bool)} {ρ ρ' : X → Option Bool}
    (h : ∀ e ∈ vars T, ρ e = ρ' e) : (fals T ρ ↔ fals T ρ') ∧ stars T ρ = stars T ρ' := by
  have hl : ∀ l ∈ T, ρ l.1 = ρ' l.1 := fun l hl =>
    h l.1 (by simp only [vars, Finset.mem_image]; exact ⟨l, hl, rfl⟩)
  refine ⟨⟨fun ⟨l, hlT, hf⟩ => ⟨l, hlT, by rw [← hl l hlT]; exact hf⟩,
    fun ⟨l, hlT, hf⟩ => ⟨l, hlT, by rw [hl l hlT]; exact hf⟩⟩, ?_⟩
  ext e
  simp only [stars, Finset.mem_filter]
  constructor
  · rintro ⟨he, hn⟩; exact ⟨he, by rw [← h e he]; exact hn⟩
  · rintro ⟨he, hn⟩; exact ⟨he, by rw [h e he]; exact hn⟩

lemma step_gen {p μ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hμ : 0 ≤ μ) (L : List (Finset (X × Bool)))
    (ih : ∀ (t : ℕ) (U : (X → Option Bool) → Prop), UpC U →
      restrictionProb p (fun ρ => U ρ ∧ t ≤ cd L ρ) ≤ μ ^ t * restrictionProb p U)
    (T : Finset (X × Bool)) (S : Finset X) (g : X → Bool)
    (U : (X → Option Bool) → Prop) (hU : UpC U) (t' : ℕ)
    (E E0 : (X → Option Bool) → Prop)
    (hE : ∀ ρ, E ρ ↔ E0 ρ ∧ t' ≤ cd L (setTo ρ S g))
    (hE0 : ∀ ρ, E0 ρ ↔ U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S) :
    restrictionProb p E ≤ μ ^ t' * restrictionProb p E0 := by
  have hp0 : 0 ≤ p := hp.le
  have hp1' : p ≤ 1 := hp1.le
  set r : ℝ := (1 - p) / (2 * p) with hr
  have hrpos : 0 < r := div_pos (by linarith) (by linarith)
  have hstar : ∀ ρ, E0 ρ → ∀ e ∈ S, ρ e = none := by
    intro ρ hρ e he
    rw [← ((hE0 ρ).1 hρ).2.2] at he
    simp only [stars, Finset.mem_filter] at he
    exact he.2
  obtain ⟨U', hU'⟩ : ∃ U' : (X → Option Bool) → Prop, U' = fun ρ' =>
    (∀ e ∈ S, ρ' e = some (g e)) ∧ E0 (unset ρ' S) := ⟨_, rfl⟩
  have hU'i : ∀ ρ', U' ρ' ↔ (∀ e ∈ S, ρ' e = some (g e)) ∧ E0 (unset ρ' S) := by
    intro ρ'; rw [hU']
  have hunset_set : ∀ ρ, (∀ e ∈ S, ρ e = none) → unset (setTo ρ S g) S = ρ := by
    intro ρ h; funext e; by_cases he : e ∈ S
    · simp [unset, he, h e he]
    · simp [unset, setTo, he]
  have hset_unset : ∀ ρ', (∀ e ∈ S, ρ' e = some (g e)) → setTo (unset ρ' S) S g = ρ' := by
    intro ρ' h; funext e; by_cases he : e ∈ S
    · simp [setTo, he, h e he]
    · simp [unset, setTo, he]
  have hU'up : UpC U' := by
    intro ρ ρ' h hr'
    obtain ⟨hS, h0⟩ := (hU'i ρ).1 h
    have h0' := (hE0 _).1 h0
    rw [hU'i]
    refine ⟨fun e he => by rw [hr' e (by simp [hS e he]), hS e he], ?_⟩
    have hext : ∀ e, unset ρ S e ≠ none → unset ρ' S e = unset ρ S e := by
      intro e he
      by_cases heS : e ∈ S
      · simp [unset, heS] at he
      · simp only [unset, heS, if_false] at he ⊢; exact hr' e he
    have hagree : ∀ e ∈ vars T, unset ρ S e = unset ρ' S e := by
      intro e he
      by_cases heS : e ∈ S
      · simp [unset, heS]
      · have : unset ρ S e ≠ none := by
          intro hn; apply heS; rw [← h0'.2.2]
          simp only [stars, Finset.mem_filter]; exact ⟨he, hn⟩
        exact (hext e this).symm
    obtain ⟨hf, hs⟩ := agree_vars hagree
    rw [hE0]
    exact ⟨hU _ _ h0'.1 hext, fun h => h0'.2.1 (hf.2 h), hs ▸ h0'.2.2⟩
  have h1 : r ^ S.card * restrictionProb p E =
      ∑ ρ, if E ρ then HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ S g) else 0 := by
    unfold restrictionProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    split_ifs with h
    · rw [wt_setTo hp ρ S g (hstar ρ ((hE ρ).1 h).1), ← hr]
    · simp
  have h2 : (∑ ρ, if E ρ then HypercliqueAC0.FixedDepth.restrictionWeight p (setTo ρ S g) else 0) ≤
      restrictionProb p (fun ρ => U' ρ ∧ t' ≤ cd L ρ) := by
    unfold restrictionProb
    apply inj_sum E _ (fun ρ => setTo ρ S g) _ (wt_nonneg hp0 hp1')
    · intro a b ha hb hab
      rw [← hunset_set a (hstar a ((hE a).1 ha).1), ← hunset_set b (hstar b ((hE b).1 hb).1)]
      exact congrArg (fun x => unset x S) hab
    · intro ρ hρ
      have hρ' := (hE ρ).1 hρ
      refine ⟨(hU'i _).2 ⟨fun e he => by simp [setTo, he], ?_⟩, hρ'.2⟩
      rw [hunset_set ρ (hstar ρ hρ'.1)]; exact hρ'.1
  have h3 := ih t' U' hU'up
  have h4 : restrictionProb p U' ≤ r ^ S.card * restrictionProb p E0 := by
    have e1 : restrictionProb p U' =
        ∑ ρ, if U' ρ then r ^ S.card * HypercliqueAC0.FixedDepth.restrictionWeight p (unset ρ S) else 0 := by
      unfold restrictionProb
      apply Finset.sum_congr rfl
      intro ρ _
      split_ifs with h
      · conv_lhs => rw [← hset_unset ρ ((hU'i ρ).1 h).1]
        rw [wt_setTo hp _ S g (fun e he => by simp [unset, he]), ← hr]
      · rfl
    rw [e1]
    unfold restrictionProb
    rw [Finset.mul_sum]
    have e2 : ∀ ρ, (r ^ S.card * if E0 ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0) =
        (if E0 ρ then (fun x => r ^ S.card * HypercliqueAC0.FixedDepth.restrictionWeight p x) ρ else 0) := by
      intro ρ; split_ifs <;> simp
    simp only [e2]
    apply inj_sum U' E0 (fun ρ => unset ρ S) (fun x => r ^ S.card * HypercliqueAC0.FixedDepth.restrictionWeight p x)
      (fun x => mul_nonneg (pow_nonneg hrpos.le _) (wt_nonneg hp0 hp1' x))
    · intro a b ha hb hab
      rw [← hset_unset a ((hU'i a).1 ha).1, ← hset_unset b ((hU'i b).1 hb).1]
      exact congrArg (fun x => setTo x S g) hab
    · intro ρ hρ; exact ((hU'i ρ).1 hρ).2
  have hfin : r ^ S.card * restrictionProb p E ≤ r ^ S.card * (μ ^ t' * restrictionProb p E0) := by
    calc r ^ S.card * restrictionProb p E ≤ μ ^ t' * restrictionProb p U' := by
          rw [h1]; exact h2.trans h3
      _ ≤ μ ^ t' * (r ^ S.card * restrictionProb p E0) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg hμ _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfin (pow_pos hrpos _)

lemma prob_empty {p : ℝ} (E : (X → Option Bool) → Prop) (h : ∀ ρ, ¬ E ρ) :
    restrictionProb p E = 0 := by
  unfold restrictionProb
  exact Finset.sum_eq_zero (fun ρ _ => by simp [h ρ])

lemma main_ind {p μ c : ℝ} {k : ℕ} (hp : 0 < p) (hp1 : p < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hc : c = 2 * p / (1 + p))
    (hnum : ∀ A : Finset X, A.card ≤ k →
      ∑ S ∈ A.powerset, ((2 : ℝ) ^ S.card - 1) * (c / μ) ^ S.card ≤ 1)
    (L : List (Finset (X × Bool))) (hL : ∀ T ∈ L, (vars T).card ≤ k) :
    ∀ (t : ℕ) (U : (X → Option Bool) → Prop), UpC U →
      restrictionProb p (fun ρ => U ρ ∧ t ≤ cd L ρ) ≤ μ ^ t * restrictionProb p U := by
  have hp0 : 0 ≤ p := hp.le
  have hp1' : p ≤ 1 := hp1.le
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have zero_case : ∀ (L : List (Finset (X × Bool))) (U : (X → Option Bool) → Prop),
      restrictionProb p (fun ρ => U ρ ∧ 0 ≤ cd L ρ) ≤ μ ^ 0 * restrictionProb p U := by
    intro L U
    rw [pow_zero, one_mul]
    exact prob_mono hp0 hp1' (fun ρ h => h.1)
  induction L with
  | nil =>
    intro t U _
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact zero_case [] U
    · rw [prob_empty _ (fun ρ h => by simp [cd] at h; omega)]
      exact mul_nonneg (pow_nonneg hμ0.le _) (prob_nonneg hp0 hp1' _)
  | cons T L ih =>
    have ih := ih (fun T hT => hL T (List.mem_cons_of_mem _ hT))
    intro t U hU
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact zero_case _ U
    by_cases hcT : cons T
    swap
    · rw [prob_congr (E' := fun ρ => U ρ ∧ t ≤ cd L ρ)
        (fun ρ => by simp only [cd, hcT, not_false_eq_true, if_true])]
      exact ih t U hU
    have hTk : (vars T).card ≤ k := hL T List.mem_cons_self
    rw [prob_split p _ (fals T)]
    have hupf : UpC (fun ρ => U ρ ∧ fals T ρ) := by
      intro ρ ρ' h hr
      refine ⟨hU ρ ρ' h.1 hr, ?_⟩
      obtain ⟨l, hl, hf⟩ := h.2
      exact ⟨l, hl, by rw [hr _ (by simp [hf]), hf]⟩
    have h1 : restrictionProb p (fun ρ => (U ρ ∧ t ≤ cd (T :: L) ρ) ∧ fals T ρ) ≤
        μ ^ t * restrictionProb p (fun ρ => U ρ ∧ fals T ρ) := by
      rw [prob_congr (E' := fun ρ => (U ρ ∧ fals T ρ) ∧ t ≤ cd L ρ)]
      · exact ih t _ hupf
      · intro ρ
        by_cases hf : fals T ρ
        · simp only [cd, hcT, hf, not_true_eq_false, if_false, if_true]; tauto
        · simp [hf]
    set B := restrictionProb p (fun ρ => U ρ ∧ ¬ fals T ρ) with hB
    have hB0 : 0 ≤ B := prob_nonneg hp0 hp1' _
    have hterm : ∀ S ∈ (vars T).powerset,
        restrictionProb p (fun ρ => U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S ∧ t ≤ cd (T :: L) ρ) ≤
          ((2 : ℝ) ^ S.card - 1) * (c / μ) ^ S.card * μ ^ t * B := by
      intro S _
      set m := S.card with hm
      have hcube := cube hp hp1' T hcT U hU S
      rw [← hc] at hcube
      by_cases hS : S = ∅
      · rw [prob_empty]
        · subst hS; simp [hm]
        · intro ρ ⟨_, hf, hs, htc⟩
          simp only [cd, hcT, hf, hs, hS, not_true_eq_false, if_false, if_true] at htc
          omega
      have hm1 : 1 ≤ m := by
        rw [hm]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have h2m : (1 : ℝ) ≤ 2 ^ m - 1 := by
        have : (2 : ℝ) ≤ 2 ^ m := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1
        linarith
      have hcm : (c / μ) ^ m * μ ^ m = c ^ m := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0.ne')]
      by_cases hmt : t ≤ m
      · calc _ ≤ restrictionProb p (fun ρ => U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S) :=
              prob_mono hp0 hp1' (fun ρ h => ⟨h.1, h.2.1, h.2.2.1⟩)
          _ ≤ c ^ m * B := hcube
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hB0
            have hμm : μ ^ m ≤ μ ^ t := pow_le_pow_of_le_one hμ0.le hμ1 hmt
            calc c ^ m = 1 * ((c / μ) ^ m * μ ^ m) := by rw [hcm, one_mul]
              _ ≤ (2 ^ m - 1) * ((c / μ) ^ m * μ ^ t) := by
                apply mul_le_mul h2m _ (by positivity) (by linarith)
                exact mul_le_mul_of_nonneg_left hμm (by positivity)
              _ = _ := by ring
      · push Not at hmt
        set P0 := S.filter (fun e => sig T e = true) with hP0
        have hP0m : P0 ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        calc _ ≤ ∑ P ∈ S.powerset.erase P0, restrictionProb p (fun ρ =>
                (U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S) ∧
                  t - m ≤ cd L (setTo ρ S (fun e => decide (e ∈ P)))) := by
              apply prob_union hp0 hp1'
              intro ρ ⟨hUρ, hf, hs, htc⟩
              have hpz : pz T ρ = P0 := by simp only [pz, hs, hP0]
              simp only [cd, hcT, hf, hs, hS, hpz, not_true_eq_false, if_false] at htc
              have hne : (S.powerset.erase P0).Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                rw [hemp, Finset.sup_empty] at htc
                simp only [bot_eq_zero, add_zero] at htc
                omega
              obtain ⟨P, hP, hsup⟩ := Finset.exists_mem_eq_sup _ hne
                (fun P => cd L (setTo ρ S (fun e => decide (e ∈ P))))
              refine ⟨P, hP, ⟨hUρ, hf, hs⟩, ?_⟩
              rw [hsup] at htc
              omega
          _ ≤ ∑ P ∈ S.powerset.erase P0, μ ^ (t - m) * (c ^ m * B) := by
              apply Finset.sum_le_sum
              intro P _
              refine (step_gen hp hp1 hμ0.le L ih T S _ U hU (t - m) _ _
                (fun ρ => Iff.rfl) (fun ρ => Iff.rfl)).trans ?_
              exact mul_le_mul_of_nonneg_left hcube (pow_nonneg hμ0.le _)
          _ = _ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hP0m, Finset.card_powerset,
                nsmul_eq_mul]
              have hpow : μ ^ t = μ ^ (t - m) * μ ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow, ← hcm]
              push_cast [Nat.one_le_two_pow]
              ring
    have h2 : restrictionProb p (fun ρ => (U ρ ∧ t ≤ cd (T :: L) ρ) ∧ ¬ fals T ρ) ≤ μ ^ t * B := by
      calc _ ≤ ∑ S ∈ (vars T).powerset, restrictionProb p
              (fun ρ => U ρ ∧ ¬ fals T ρ ∧ stars T ρ = S ∧ t ≤ cd (T :: L) ρ) := by
            apply prob_union hp0 hp1'
            intro ρ ⟨⟨hUρ, htc⟩, hf⟩
            exact ⟨stars T ρ, Finset.mem_powerset.mpr (stars_sub T ρ), hUρ, hf, rfl, htc⟩
        _ ≤ ∑ S ∈ (vars T).powerset, ((2 : ℝ) ^ S.card - 1) * (c / μ) ^ S.card * μ ^ t * B :=
            Finset.sum_le_sum hterm
        _ = (∑ S ∈ (vars T).powerset, ((2 : ℝ) ^ S.card - 1) * (c / μ) ^ S.card) * (μ ^ t * B) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro S _; ring
        _ ≤ 1 * (μ ^ t * B) :=
            mul_le_mul_of_nonneg_right (hnum _ hTk) (mul_nonneg (pow_nonneg hμ0.le _) hB0)
        _ = μ ^ t * B := one_mul _
    calc _ ≤ μ ^ t * restrictionProb p (fun ρ => U ρ ∧ fals T ρ) + μ ^ t * B := add_le_add h1 h2
      _ = μ ^ t * restrictionProb p U := by
          rw [← mul_add, hB, ← prob_split]

end counting

end ParityBarrier563.Trilinear.L21Aux

namespace ParityBarrier563.Trilinear.L21Tr
open ParityBarrier563.Trilinear
open HypercliqueAC0.FixedDepth

theorem dt_mono' {X : Type} {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    ∀ {t'}, t ≤ t' → DTDepthLE t' f := by
  induction h with
  | const t b => intro t' _; exact DTDepthLE.const t' b
  | query t i f h0 h1 ih0 ih1 =>
    intro t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    exact DTDepthLE.query t'' i f (ih0 (by omega)) (ih1 (by omega))

theorem dt_const' {X : Type} {t : ℕ} {f : (X → Bool) → Bool} (b : Bool) (h : ∀ x, f x = b) :
    DTDepthLE t f := by
  have : f = fun _ => b := funext h
  rw [this]; exact DTDepthLE.const t b

def ext {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) : V → Bool :=
  fun v => if h : ρ v = none then z ⟨v, h⟩ else false

section ClassicalSub
attribute [local instance] Classical.propDecidable Classical.decEq

theorem upd_self' {α β : Type} [DecidableEq α] (g : α → β) (i : α) (c : β) (h : g i = c) :
    Function.update g i c = g := by subst h; exact Function.update_eq_self _ _

def GoodSub {X W : Type} (e : (W → Bool) → (X → Bool)) : Prop :=
  ∀ i : X, (∃ c : Bool, ∀ z, e z i = c) ∨
    (∃ j : W, (∀ z, e z i = z j) ∧ ∀ z b, e (Function.update z j b) = Function.update (e z) i b)

theorem dt_sub {X W : Type} (e : (W → Bool) → (X → Bool))
    (he : GoodSub e) {t : ℕ} {f : (X → Bool) → Bool} (h : DTDepthLE t f) :
    DTDepthLE t (fun z => f (e z)) := by
  induction h with
  | const t b => exact DTDepthLE.const t b
  | query t i f h0 h1 ih0 ih1 =>
    rcases he i with ⟨c, hc⟩ | ⟨j, hj1, hj2⟩
    · have hf : ∀ z, f (e z) = f (Function.update (e z) i c) := by
        intro z
        rw [upd_self' (e z) i c (hc z)]
      cases c
      · have h := dt_mono' ih0 (Nat.le_succ t)
        simp only [← hf] at h
        exact h
      · have h := dt_mono' ih1 (Nat.le_succ t)
        simp only [← hf] at h
        exact h
    · refine DTDepthLE.query t j _ ?_ ?_
      · simp only [hj2]; exact ih0
      · simp only [hj2]; exact ih1

theorem ext_good {V : Type} (ρ : Restriction V) : GoodSub (ext ρ) := by
  intro i
  unfold ext
  by_cases hi : ρ i = none
  · right
    refine ⟨⟨i, hi⟩, fun z => by simp [hi], ?_⟩
    intro z b
    funext v
    by_cases hv : v = i
    · subst hv; simp [hi]
    · have hne : ∀ h : ρ v = none, (⟨v, h⟩ : Live ρ) ≠ ⟨i, hi⟩ := by
        intro h hh; exact hv (congrArg Subtype.val hh)
      simp only [Function.update_of_ne hv]
      split_ifs with h
      · unfold Function.update; rw [dif_neg (hne h)]
      · rfl
  · left
    exact ⟨false, fun z => by simp [hi]⟩

end ClassicalSub

theorem fill_of_none {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill
  split
  · rfl
  · next c hc => rw [h] at hc; cases hc

theorem fill_of_some {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (c : Bool)
    (h : ρ v = some c) : fill ρ z v = c := by
  unfold fill
  split
  · next hc => rw [h] at hc; cases hc
  · next c' hc => rw [h] at hc; cases hc; rfl

theorem restrictFn_ext {V : Type} (ρ : Restriction V) (f : (V → Bool) → Bool) (z : Live ρ → Bool) :
    restrictFn ρ f (ext ρ z) = restrict ρ f z := by
  unfold restrictFn restrict
  congr 1
  funext v
  cases h : ρ v with
  | none => rw [fill_of_none ρ z v h]; simp [ext, h]
  | some c => rw [fill_of_some ρ z v c h]; simp [h]

theorem dt_restrict {V : Type} (ρ : Restriction V) {t : ℕ}
    {f : (V → Bool) → Bool} (h : DTDepthLE t (restrictFn ρ f)) :
    DTDepthLE t (restrict ρ f) := by
  have := dt_sub (ext ρ) (ext_good ρ) h
  simpa only [restrictFn_ext] using this

theorem dt_coord {X : Type} (v : X) (g : Bool → Bool) : DTDepthLE 1 (fun x => g (x v)) := by
  refine DTDepthLE.query 0 v _ ?_ ?_
  · exact dt_const' (g false) (fun x => by simp)
  · exact dt_const' (g true) (fun x => by simp)

theorem dt_restrictFn_coord {V : Type} (ρ : Restriction V) (v : V) (g : Bool → Bool) {t : ℕ}
    (ht : 1 ≤ t) : DTDepthLE t (restrictFn ρ (fun x => g (x v))) := by
  have e : restrictFn ρ (fun x => g (x v)) = fun x => g ((ρ v).getD (x v)) := rfl
  rw [e]
  cases h : ρ v with
  | none => exact dt_mono' (dt_coord v g) ht
  | some c => exact dt_const' (g c) (fun x => by simp)

theorem width_insert {W : Type} [DecidableEq W] (l : Literal W) (π : LitSet W) :
    width (insert l π) ≤ width π + 1 := by
  unfold width
  rw [Finset.image_insert]
  exact Finset.card_insert_le _ _

theorem dt_dnf {W : Type} [DecidableEq W] {t : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f) :
    ∃ D : Finset (LitSet W), D.card ≤ 2 ^ t ∧ (∀ π ∈ D, width π ≤ t) ∧
      ∀ x, (f x = true ↔ ∃ π ∈ D, TermSat π x) := by
  induction h with
  | const t b =>
    cases b
    · exact ⟨∅, by simp, by simp, by simp⟩
    · refine ⟨{∅}, by simp [Nat.one_le_two_pow], by simp [width], ?_⟩
      intro x; simp [TermSat]
  | query t i f h0 h1 ih0 ih1 =>
    obtain ⟨D0, c0, w0, s0⟩ := ih0
    obtain ⟨D1, c1, w1, s1⟩ := ih1
    beta_reduce at s0 s1
    have s0 : ∀ x, f (Function.update x i false) = true ↔ ∃ π ∈ D0, TermSat π x := by
      intro x; convert s0 x
    have s1 : ∀ x, f (Function.update x i true) = true ↔ ∃ π ∈ D1, TermSat π x := by
      intro x; convert s1 x
    refine ⟨D0.image (insert (i, false)) ∪ D1.image (insert (i, true)), ?_, ?_, ?_⟩
    · calc _ ≤ (D0.image (insert (i, false))).card + (D1.image (insert (i, true))).card :=
            Finset.card_union_le _ _
        _ ≤ D0.card + D1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
    · intro π hπ
      rcases Finset.mem_union.1 hπ with hπ | hπ
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w0 π' hπ'; omega)
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w1 π' hπ'; omega)
    · intro x
      have hts : ∀ (b : Bool) (π : LitSet W), TermSat (insert (i, b) π) x ↔ x i = b ∧ TermSat π x := by
        intro b π; simp [TermSat]
      cases hx : x i
      · have : f x = f (Function.update x i false) := by rw [← hx, Function.update_eq_self]
        rw [this, s0]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨π, hπ, hs⟩
          exact ⟨_, Or.inl ⟨π, hπ, rfl⟩, (hts _ _).2 ⟨hx, hs⟩⟩
        · rintro ⟨_, (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩), hs⟩
          · exact ⟨π, hπ, ((hts _ _).1 hs).2⟩
          · exact absurd ((hts _ _).1 hs).1 (by simp [hx])
      · have : f x = f (Function.update x i true) := by rw [← hx, Function.update_eq_self]
        rw [this, s1]
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨π, hπ, hs⟩
          exact ⟨_, Or.inr ⟨π, hπ, rfl⟩, (hts _ _).2 ⟨hx, hs⟩⟩
        · rintro ⟨_, (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩), hs⟩
          · exact absurd ((hts _ _).1 hs).1 (by simp [hx])
          · exact ⟨π, hπ, ((hts _ _).1 hs).2⟩

theorem dt_cnf {W : Type} [DecidableEq W] {t : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f) :
    IsCNF t f := by
  induction h with
  | const t b =>
    cases b
    · refine ⟨{∅}, le_top, by simp [width], ?_⟩
      intro x; simp [ClauseSat]
    · exact ⟨∅, le_top, by simp, by simp⟩
  | query t i f h0 h1 ih0 ih1 =>
    obtain ⟨D0, _, w0, s0⟩ := ih0
    obtain ⟨D1, _, w1, s1⟩ := ih1
    beta_reduce at s0 s1
    have s0 : ∀ x, f (Function.update x i false) = true ↔ ∀ C ∈ D0, ClauseSat C x := by
      intro x; convert s0 x
    have s1 : ∀ x, f (Function.update x i true) = true ↔ ∀ C ∈ D1, ClauseSat C x := by
      intro x; convert s1 x
    refine ⟨D0.image (insert (i, true)) ∪ D1.image (insert (i, false)), le_top, ?_, ?_⟩
    · intro π hπ
      rcases Finset.mem_union.1 hπ with hπ | hπ
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w0 π' hπ'; omega)
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w1 π' hπ'; omega)
    · intro x
      have hcs : ∀ (b : Bool) (C : LitSet W), ClauseSat (insert (i, b) C) x ↔ x i = b ∨ ClauseSat C x := by
        intro b C; simp [ClauseSat]
      simp only [Finset.mem_union, Finset.mem_image]
      cases hx : x i
      · have : f x = f (Function.update x i false) := by rw [← hx, Function.update_eq_self]
        rw [this, s0]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
          · exact (hcs _ _).2 (Or.inl hx)
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inl ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h
      · have : f x = f (Function.update x i true) := by rw [← hx, Function.update_eq_self]
        rw [this, s1]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inl hx)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inr ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h

theorem dt_cnfw {W : Type} [DecidableEq W] {t : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f) :
    ∃ D : Finset (LitSet W), D.card ≤ 2 ^ t ∧ (∀ π ∈ D, width π ≤ t) ∧
      ∀ x, (f x = true ↔ ∀ C ∈ D, ClauseSat C x) := by
  induction h with
  | const t b =>
    cases b
    · refine ⟨{∅}, by simp [Nat.one_le_two_pow], by simp [width], ?_⟩
      intro x; simp [ClauseSat]
    · exact ⟨∅, by simp, by simp, by simp⟩
  | query t i f h0 h1 ih0 ih1 =>
    obtain ⟨D0, c0, w0, s0⟩ := ih0
    obtain ⟨D1, c1, w1, s1⟩ := ih1
    beta_reduce at s0 s1
    have s0 : ∀ x, f (Function.update x i false) = true ↔ ∀ C ∈ D0, ClauseSat C x := by
      intro x; convert s0 x
    have s1 : ∀ x, f (Function.update x i true) = true ↔ ∀ C ∈ D1, ClauseSat C x := by
      intro x; convert s1 x
    refine ⟨D0.image (insert (i, true)) ∪ D1.image (insert (i, false)), ?_, ?_, ?_⟩
    · calc _ ≤ (D0.image (insert (i, true))).card + (D1.image (insert (i, false))).card :=
            Finset.card_union_le _ _
        _ ≤ D0.card + D1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
    · intro π hπ
      rcases Finset.mem_union.1 hπ with hπ | hπ
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w0 π' hπ'; omega)
      · obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hπ
        exact (width_insert _ _).trans (by have := w1 π' hπ'; omega)
    · intro x
      have hcs : ∀ (b : Bool) (C : LitSet W), ClauseSat (insert (i, b) C) x ↔ x i = b ∨ ClauseSat C x := by
        intro b C; simp [ClauseSat]
      simp only [Finset.mem_union, Finset.mem_image]
      cases hx : x i
      · have : f x = f (Function.update x i false) := by rw [← hx, Function.update_eq_self]
        rw [this, s0]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
          · exact (hcs _ _).2 (Or.inl hx)
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inl ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h
      · have : f x = f (Function.update x i true) := by rw [← hx, Function.update_eq_self]
        rw [this, s1]
        constructor
        · rintro hall _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (hcs _ _).2 (Or.inl hx)
          · exact (hcs _ _).2 (Or.inr (hall C hC))
        · intro hall C hC
          have := (hcs _ _).1 (hall _ (Or.inr ⟨C, hC, rfl⟩))
          rcases this with h | h
          · simp [hx] at h
          · exact h

theorem dt_both {W : Type} [DecidableEq W] {t t' : ℕ} {f : (W → Bool) → Bool} (h : DTDepthLE t f)
    (htt : t ≤ t') : IsCNFWith t' ((2 ^ t' : ℕ) : ℕ∞) f ∧ IsDNFWith t' ((2 ^ t' : ℕ) : ℕ∞) f := by
  have h2 : 2 ^ t ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) htt
  obtain ⟨D, c, w, s⟩ := dt_cnfw h
  obtain ⟨D', c', w', s'⟩ := dt_dnf h
  exact ⟨⟨D, by exact_mod_cast c.trans h2, fun C hC => (w C hC).trans htt, s⟩,
    ⟨D', by exact_mod_cast c'.trans h2, fun C hC => (w' C hC).trans htt, s'⟩⟩

section Prob
variable {V : Type} [Fintype V] [DecidableEq V]

theorem restrProb_eq_hc (p : ℝ) (E : Restriction V → Prop) :
    restrProb p E = HypercliqueAC0.FixedDepth.restrictionProb p E := by
  classical
  unfold restrProb restrExpect HypercliqueAC0.FixedDepth.restrictionProb
  have hw : ∀ ρ : Restriction V, restrictionWeight p ρ =
      HypercliqueAC0.FixedDepth.restrictionWeight p ρ := by
    intro ρ
    unfold restrictionWeight HypercliqueAC0.FixedDepth.restrictionWeight
    apply Finset.prod_congr rfl
    intro v _
    cases ρ v <;> rfl
  convert (Finset.sum_congr rfl (fun ρ (_ : ρ ∈ Finset.univ) => (show
    restrictionWeight p ρ * (if E ρ then (1:ℝ) else 0) =
      (if E ρ then HypercliqueAC0.FixedDepth.restrictionWeight p ρ else 0) by
        rw [hw ρ]; split_ifs <;> simp))) using 2
  exact congrArg (@Finset.univ (Restriction V)) (Subsingleton.elim _ _)

end Prob

end ParityBarrier563.Trilinear.L21Tr

namespace ParityBarrier563.Trilinear.L21Num

theorem exp_part (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 2 / 5) : Real.exp (2 * a) - Real.exp a ≤ 1 := by
  have h1 : Real.exp (1 / 5) ≤ 5 / 4 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 5) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 1 / 5) = 5 / 4 by norm_num]
  have h2 : Real.exp a ≤ 25 / 16 := by
    calc Real.exp a ≤ Real.exp (1 / 5 + 1 / 5) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 5) * Real.exp (1 / 5) := Real.exp_add _ _
      _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)
      _ = 25 / 16 := by norm_num
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [two_mul, Real.exp_add]
  rw [this]
  nlinarith

theorem num_bound (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (ha : (n : ℝ) * x ≤ 2 / 5) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (((2 : ℝ) ^ m - 1) * x ^ m) ≤ 1 := by
  set a := (n : ℝ) * x with hadef
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hx
  set f : ℕ → ℝ := fun m => (2 * a) ^ m / (m.factorial : ℝ) - a ^ m / (m.factorial : ℝ) with hf
  have hsum : HasSum f (Real.exp (2 * a) - Real.exp a) := by
    have e1 := NormedSpace.expSeries_div_hasSum_exp (2 * a)
    have e2 := NormedSpace.expSeries_div_hasSum_exp a
    rw [← Real.exp_eq_exp_ℝ] at e1 e2
    exact e1.sub e2
  have hf0 : ∀ m, 0 ≤ f m := by
    intro m
    simp only [hf]
    rw [sub_nonneg]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ ha0 (by linarith) m
  have hterm : ∀ m, (n.choose m : ℝ) * (((2 : ℝ) ^ m - 1) * x ^ m) ≤ f m := by
    intro m
    have hc : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m n
    have h2m : 0 ≤ (2 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      linarith
    have hfm : f m = ((2 : ℝ) ^ m - 1) * ((n : ℝ) ^ m / (m.factorial : ℝ)) * x ^ m := by
      simp only [hf, hadef, mul_pow]
      ring
    rw [hfm]
    calc (n.choose m : ℝ) * (((2 : ℝ) ^ m - 1) * x ^ m)
        = ((2 : ℝ) ^ m - 1) * (n.choose m : ℝ) * x ^ m := by ring
      _ ≤ ((2 : ℝ) ^ m - 1) * ((n : ℝ) ^ m / (m.factorial : ℝ)) * x ^ m := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
        exact mul_le_mul_of_nonneg_left hc h2m
  calc _ ≤ ∑ m ∈ Finset.range (n + 1), f m := Finset.sum_le_sum (fun m _ => hterm m)
    _ ≤ Real.exp (2 * a) - Real.exp a := sum_le_hasSum _ (fun m _ => hf0 m) hsum
    _ ≤ 1 := exp_part a ha0 ha

end ParityBarrier563.Trilinear.L21Num

namespace ParityBarrier563.Trilinear.L21Aux
open HypercliqueAC0.FixedDepth
attribute [local instance] Classical.propDecidable Classical.decEq

theorem hnum_of {X : Type} {p μ c : ℝ} {k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) (hμ : μ = 5 * p * k)
    (hc : c = 2 * p / (1 + p)) :
    ∀ A : Finset X, A.card ≤ k →
      ∑ S ∈ A.powerset, ((2 : ℝ) ^ S.card - 1) * (c / μ) ^ S.card ≤ 1 := by
  intro A hA
  rw [Finset.sum_powerset_apply_card (fun m => ((2 : ℝ) ^ m - 1) * (c / μ) ^ m)]
  simp only [nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hx : 0 ≤ c / μ := div_nonneg (by rw [hc]; positivity) hμ0.le
  apply ParityBarrier563.Trilinear.L21Num.num_bound _ _ hx
  have hcle : c ≤ 2 * p := by
    rw [hc, div_le_iff₀ (by linarith)]; nlinarith
  have hA' : (A.card : ℝ) ≤ k := by exact_mod_cast hA
  calc (A.card : ℝ) * (c / μ) ≤ k * (2 * p / μ) := by
        apply mul_le_mul hA' (div_le_div_of_nonneg_right hcle hμ0.le) hx (by linarith)
    _ = 2 / 5 := by rw [hμ]; field_simp

theorem prob_dnf_le {X : Type} [Fintype X] {p : ℝ} {k : ℕ} (hp : 0 < p) (hk : 1 ≤ k)
    (h5 : 5 * p * k ≤ 1) (L : List (Finset (X × Bool))) (hL : ∀ T ∈ L, (vars T).card ≤ k)
    (t : ℕ) :
    restrictionProb p (fun ρ => t ≤ cd L ρ) ≤ (5 * p * k) ^ t := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp1 : p < 1 := by nlinarith
  have hμ0 : 0 < 5 * p * (k : ℝ) := by positivity
  have := main_ind (c := 2 * p / (1 + p)) hp hp1 hμ0 h5 rfl
    (hnum_of hp hk rfl rfl) L hL t (fun _ => True) (fun _ _ _ _ => trivial)
  rw [prob_total, mul_one] at this
  refine le_trans (le_of_eq ?_) this
  exact prob_congr (fun ρ => by simp)

end ParityBarrier563.Trilinear.L21Aux

open ParityBarrier563.Trilinear in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (k k' : ℕ) (p : ℝ) (H : BoolFn V)
    (hk' : 1 ≤ k') (hp0 : 0 < p) (hp1 : p ≤ 1) (hH : IsCNF k H ∨ IsDNF k H) :
    restrProb p (fun ρ => ¬ (IsCNFWith k' ((2 ^ k' : ℕ) : ℕ∞) (restrict ρ H) ∧
        IsDNFWith k' ((2 ^ k' : ℕ) : ℕ∞) (restrict ρ H))) ≤
      (5 * p * k) ^ k' := by
  classical
  open ParityBarrier563.Trilinear.L21Aux ParityBarrier563.Trilinear.L21Tr HypercliqueAC0.FixedDepth in

  have hvars : ∀ T : LitSet V, (vars T).card = width T := by
    intro T; unfold vars width; congr 1; ext a; simp
  obtain ⟨L, hL, hdt⟩ : ∃ L : List (Finset (V × Bool)), (∀ T ∈ L, (vars T).card ≤ k) ∧
      ∀ ρ, DTDepthLE (cd L ρ) (restrictFn ρ H) := by
    rcases hH with ⟨F, _, hw, hs⟩ | ⟨F, _, hw, hs⟩
    · let neg : LitSet V → LitSet V := fun C => C.image (fun l => (l.1, !l.2))
      refine ⟨(F.image neg).toList, ?_, ?_⟩
      · intro T hT
        rw [Finset.mem_toList, Finset.mem_image] at hT
        obtain ⟨C, hC, rfl⟩ := hT
        rw [hvars]
        have : width (neg C) = width C := by
          unfold width; congr 1; ext v; simp [neg, or_comm]
        rw [this]; exact hw C hC
      · intro ρ
        have he : restrictFn ρ H = fun x => !(restrictFn ρ (dnfB (F.image neg).toList) x) := by
          funext x
          simp only [restrictFn]
          set y := fun e => (ρ e).getD (x e)
          have key : ∀ C : LitSet V, termValue (neg C) y = true ↔ ¬ ClauseSat C y := by
            intro C
            simp only [termValue, decide_eq_true_eq, ClauseSat, neg, Finset.mem_image, not_exists,
              not_and, forall_exists_index, and_imp]
            constructor
            · intro h l hl hly
              have := h _ l hl rfl
              simp [hly] at this
            · intro h _ l hl hll
              subst hll
              have := h l hl
              cases hb : y l.1 <;> cases hl2 : l.2 <;> simp_all
          have hd : dnfB (F.image neg).toList y = true ↔ ¬ H y = true := by
            rw [hs y]
            simp only [dnfB, decide_eq_true_eq, Finset.mem_toList, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨C, hC, rfl⟩, hv⟩ hall; exact (key C).1 hv (hall C hC)
            · intro h; push Not at h; obtain ⟨C, hC, hn⟩ := h; exact ⟨_, ⟨C, hC, rfl⟩, (key C).2 hn⟩
          revert hd
          cases H y <;> cases dnfB (F.image neg).toList y <;> simp
        rw [he]; exact dt_not (dt_cd _ ρ)
    · refine ⟨F.toList, ?_, ?_⟩
      · intro T hT; rw [hvars]; exact hw T (Finset.mem_toList.mp hT)
      · intro ρ
        have he : H = dnfB F.toList := by
          funext x
          apply Bool.eq_iff_iff.mpr
          rw [hs x]
          simp [dnfB, termValue, TermSat]
        rw [he]; exact dt_cd _ ρ
  have hbad : ∀ ρ : Restriction V, ¬ (IsCNFWith k' ((2 ^ k' : ℕ) : ℕ∞) (restrict ρ H) ∧
      IsDNFWith k' ((2 ^ k' : ℕ) : ℕ∞) (restrict ρ H)) → k' ≤ cd L ρ := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    exact hρ (dt_both (dt_restrict ρ (dt_mono' (hdt ρ) hlt.le)) le_rfl)
  rw [restrProb_eq_hc]
  have hmono : restrictionProb p (fun ρ : Restriction V => ¬ (IsCNFWith k' ((2 ^ k' : ℕ) : ℕ∞)
      (restrict ρ H) ∧ IsDNFWith k' ((2 ^ k' : ℕ) : ℕ∞) (restrict ρ H))) ≤
      restrictionProb p (fun ρ => k' ≤ cd L ρ) := prob_mono hp0.le hp1 hbad
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    have hz : ∀ ρ, cd L ρ = 0 := cd_zero_of_vars L (fun T hT => by
      have := hL T hT; exact Finset.card_eq_zero.mp (by omega))
    refine hmono.trans (le_of_eq ?_)
    rw [prob_empty _ (fun ρ h => by rw [hz ρ] at h; omega)]
    simp only [Nat.cast_zero, mul_zero]
    rw [zero_pow (by omega)]
  by_cases h5 : 5 * p * k ≤ 1
  · exact hmono.trans (prob_dnf_le hp0 hk0 h5 L hL k')
  · push Not at h5
    calc _ ≤ restrictionProb p (fun _ : Restriction V => True) := prob_mono hp0.le hp1 (fun _ _ => trivial)
      _ = 1 := prob_total
      _ ≤ _ := one_le_pow₀ h5.le
