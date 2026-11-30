-- Prove2me | Definitions.hex_a5.hex_6d.Def_TFIMPhaseDiagram_Classical_M11L_SB0_1
-- name    : TFIMPhaseDiagram_Classical_M11L_SB0_1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:33:44.909536+00:00
-- url     : https://prove2.me/theorems/a56d1d67-7632-4c2d-aef7-ea7b72cb0d95
-- title:
--   Theorem 11 program verification, module SB0_1
-- statement:
--   Library module `SB0_1` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15
open MatMulTimeLP
attribute [local instance] Classical.propDecidable

lemma unif_lt (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : MatMulTimeLP.uniform01 {u | u < c} = ENNReal.ofReal c := by
  unfold MatMulTimeLP.uniform01
  rw [Measure.restrict_apply (measurableSet_lt measurable_id measurable_const : MeasurableSet {u : ℝ | u < c})]
  have : {u : ℝ | u < c} ∩ Set.Icc 0 1 = Set.Ico 0 c := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
  rw [this, Real.volume_Ico, sub_zero]

lemma unif_ge (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : MatMulTimeLP.uniform01 {u | c ≤ u} = ENNReal.ofReal (1 - c) := by
  unfold MatMulTimeLP.uniform01
  rw [Measure.restrict_apply (measurableSet_le measurable_const measurable_id : MeasurableSet {u : ℝ | c ≤ u})]
  have : {u : ℝ | c ≤ u} ∩ Set.Icc 0 1 = Set.Icc c 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

def Ival (b : Bool) (c : ℝ) : Set ℝ := if b then {u | u < c} else {u | c ≤ u}

lemma Ival_meas (b : Bool) (c : ℝ) : MeasurableSet (Ival b c) := by
  unfold Ival; cases b
  · exact measurableSet_Ici
  · exact measurableSet_Iio

lemma decide_iff (u c : ℝ) (b : Bool) : decide (u - c < 0) = b ↔ u ∈ Ival b c := by
  unfold Ival
  cases b <;> simp [sub_neg]

def pval (b : Bool) (c : ℝ) : ℝ := if b then c else 1 - c

lemma unif_Ival (b : Bool) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    MatMulTimeLP.uniform01 (Ival b c) = ENNReal.ofReal (pval b c) := by
  unfold Ival pval; cases b
  · exact unif_ge c h0 h1
  · exact unif_lt c h0 h1

lemma tape_box (M : ℕ) (t : Fin M → ℕ) (ht : Function.Injective t) (I : Fin M → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) :
    tapeLaw {ω : Tape | ∀ k, (ω (t k)).2 ∈ I k} = ∏ k, MatMulTimeLP.uniform01 (I k) := by
  classical
  set T : ℕ → Set (ℝ × ℝ) := fun j => {p | ∀ k, t k = j → p.2 ∈ I k} with hT
  have hset : {ω : Tape | ∀ k, (ω (t k)).2 ∈ I k} = Set.pi (↑(Finset.univ.image t)) T := by
    ext ω
    constructor
    · intro h j hj
      intro k hk
      rw [← hk]; exact h k
    · intro h k
      have hj : t k ∈ (↑(Finset.univ.image t) : Set ℕ) := by simp
      exact h (t k) hj k rfl
  have hTk : ∀ k, T (t k) = Set.univ ×ˢ I k := by
    intro k; ext p
    simp only [hT, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · intro h; exact h k rfl
    · intro h k' hk'; rw [ht hk']; exact h
  have hTm : ∀ j ∈ Finset.univ.image t, MeasurableSet (T j) := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    rw [hTk]; exact MeasurableSet.univ.prod (hI k)
  have h := Measure.infinitePi_pi (μ := fun _ : ℕ => (gaussianReal 0 1).prod MatMulTimeLP.uniform01) hTm
  rw [hset, tapeLaw]
  erw [h]
  rw [Finset.prod_image (fun a _ b _ h => ht h)]
  apply Finset.prod_congr rfl
  intro k _
  rw [hTk, Measure.prod_prod, measure_univ, one_mul]

section Chain
variable {M : ℕ}

def mrg (w : Spins M → ℝ) (j : ℕ) (s : Spins M) : ℝ :=
  ∑ s' : Spins M, if (∀ i : Fin M, i.val < j → s' i = s i) then w s' else 0

def setAt (s : Spins M) (k : Fin M) (b : Bool) : Spins M := Function.update s k b

lemma mrg_zero (w : Spins M → ℝ) (s : Spins M) : mrg w 0 s = ∑ s', w s' := by
  unfold mrg; simp

lemma mrg_full (w : Spins M → ℝ) (s : Spins M) : mrg w M s = w s := by
  unfold mrg
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [if_neg]
    intro h; exact hs' (funext fun i => h i i.isLt)
  · simp

lemma mrg_nonneg (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (j : ℕ) (s : Spins M) : 0 ≤ mrg w j s :=
  Finset.sum_nonneg fun s' _ => by split_ifs <;> simp [hw]

lemma mrg_split (w : Spins M → ℝ) (k : Fin M) (s : Spins M) :
    mrg w k.val s = mrg w (k.val + 1) (setAt s k true) + mrg w (k.val + 1) (setAt s k false) := by
  unfold mrg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s' _
  by_cases hp : ∀ i : Fin M, i.val < k.val → s' i = s i
  · rw [if_pos hp]
    cases hk : s' k
    · rw [if_neg, if_pos, zero_add]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [setAt, Function.update_of_ne (fun e => by rw [e] at h; exact lt_irrefl _ h)]; exact hp i h
        · have : i = k := Fin.ext h
          subst this; simp [setAt, hk]
      · intro h
        have := h k (Nat.lt_succ_self _)
        simp [setAt, hk] at this
    · rw [if_pos, if_neg, add_zero]
      · intro h
        have := h k (Nat.lt_succ_self _)
        simp [setAt, hk] at this
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [setAt, Function.update_of_ne (fun e => by rw [e] at h; exact lt_irrefl _ h)]; exact hp i h
        · have : i = k := Fin.ext h
          subst this; simp [setAt, hk]
  · rw [if_neg hp, if_neg, if_neg, add_zero]
    · intro h; apply hp; intro i hi
      have := h i (Nat.lt_succ_of_lt hi)
      rwa [setAt, Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi)] at this
    · intro h; apply hp; intro i hi
      have := h i (Nat.lt_succ_of_lt hi)
      rwa [setAt, Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi)] at this

lemma mrg_setAt_self (w : Spins M → ℝ) (k : Fin M) (s : Spins M) :
    mrg w (k.val + 1) (setAt s k (s k)) = mrg w (k.val + 1) s := by
  simp [setAt]

lemma mrg_congr (w : Spins M → ℝ) (j : ℕ) (s t : Spins M) (h : ∀ i : Fin M, i.val < j → s i = t i) :
    mrg w j s = mrg w j t := by
  unfold mrg
  apply Finset.sum_congr rfl
  intro s' _
  congr 1
  apply propext
  constructor
  · intro h' i hi; rw [h' i hi, h i hi]
  · intro h' i hi; rw [h' i hi, ← h i hi]

lemma mrg_mono (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (k : Fin M) (s : Spins M) :
    mrg w (k.val + 1) s ≤ mrg w k.val s := by
  rw [mrg_split w k s]
  cases h : s k
  · have : setAt s k false = s := by rw [← h]; simp [setAt]
    rw [this]; linarith [mrg_nonneg w hw (k.val+1) (setAt s k true)]
  · have : setAt s k true = s := by rw [← h]; simp [setAt]
    rw [this]; linarith [mrg_nonneg w hw (k.val+1) (setAt s k false)]

def cond (w : Spins M → ℝ) (k : Fin M) (s : Spins M) : ℝ :=
  mrg w (k.val + 1) (setAt s k true) / mrg w k.val s

lemma chain_prod (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (hZ : 0 < ∑ s, w s)
    (c : Fin M → Spins M → ℝ) (hc : ∀ k s, 0 < mrg w k.val s → c k s = cond w k s) (s : Spins M) :
    ∏ k, pval (s k) (c k s) = w s / ∑ s', w s' := by
  
  have key : ∀ j : ℕ, j ≤ M →
      ∏ k ∈ Finset.univ.filter (fun k : Fin M => k.val < j), pval (s k) (c k s) = mrg w j s / ∑ s', w s' := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [mrg_zero, hZ.ne']
    | succ j ih =>
      intro hj
      set k : Fin M := ⟨j, hj⟩ with hk
      have hfil : Finset.univ.filter (fun i : Fin M => i.val < j + 1) =
          insert k (Finset.univ.filter (fun i : Fin M => i.val < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hk]
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (h | h)
          · rw [h]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt h
      rw [hfil, Finset.prod_insert (by simp [hk]), ih (Nat.le_of_succ_le hj)]
      have hsplit := mrg_split w k s
      have hpos := mrg_nonneg w hw j s
      rcases hpos.lt_or_eq with hpos | hzero
      · rw [hc k s hpos]
        unfold cond pval
        have hkj : k.val = j := rfl
        rw [hkj] at hsplit ⊢
        cases h : s k
        · have : setAt s k false = s := by rw [← h]; simp [setAt]
          rw [this] at hsplit
          simp only [Bool.false_eq_true, if_false]
          field_simp
          linarith
        · have : setAt s k true = s := by rw [← h]; simp [setAt]
          rw [this]
          simp only [if_true]
          field_simp
      · have h1 : mrg w (j+1) s = 0 := by
          have := mrg_mono w hw k s
          have h0 := mrg_nonneg w hw (j+1) s
          simp only [hk] at this
          linarith
        rw [← hzero, h1]; simp
  have := key M le_rfl
  rw [mrg_full] at this
  rw [← this]
  congr 1
  ext k; simp [k.isLt]

end Chain

section Law
variable {M : ℕ}

lemma pval_nonneg (b : Bool) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ pval b c := by
  unfold pval; split_ifs <;> linarith

lemma finiteLaw_single (q : Spins M → ℝ) (s : Spins M) :
    finiteLaw q {s} = ENNReal.ofReal (q s) := by
  unfold finiteLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro x _ hx
    simp [Measure.dirac_apply' _ (measurableSet_singleton s)]
    right; exact Pi.single_eq_of_ne hx _
  · simp

lemma preimage_eq (t : Fin M → ℕ) (c : Fin M → Spins M → ℝ)
    (hpre : ∀ k s s', (∀ j : Fin M, j.val < k.val → s j = s' j) → c k s = c k s')
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - c k (out ω) < 0))
    (s : Spins M) :
    out ⁻¹' {s} = {ω : Tape | ∀ k, (ω (t k)).2 ∈ Ival (s k) (c k s)} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro h k
    rw [← decide_iff, ← h]
    exact (hout ω k).symm
  · intro h
    have key : ∀ n : ℕ, ∀ k : Fin M, k.val = n → out ω k = s k := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k hk
        have hpref : ∀ j : Fin M, j.val < k.val → out ω j = s j := fun j hj =>
          ih j.val (hk ▸ hj) j rfl
        rw [hout ω k, hpre k (out ω) s hpref, decide_iff]
        exact h k
    funext k
    exact key k.val k rfl

end Law

section Law2
variable {M : ℕ}

lemma law_of_seq (t : Fin M → ℕ) (ht : Function.Injective t) (c : Fin M → Spins M → ℝ)
    (hc0 : ∀ k s, 0 ≤ c k s) (hc1 : ∀ k s, c k s ≤ 1)
    (hpre : ∀ k s s', (∀ j : Fin M, j.val < k.val → s j = s' j) → c k s = c k s')
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - c k (out ω) < 0))
    (hm : Measurable out) :
    tapeLaw.map out = finiteLaw (fun s => ∏ k, pval (s k) (c k s)) := by
  apply Measure.ext_iff_singleton.2
  intro s
  rw [Measure.map_apply hm (measurableSet_singleton s), finiteLaw_single,
    preimage_eq t c hpre out hout s, tape_box M t ht _ (fun k => Ival_meas _ _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => pval_nonneg _ _ (hc0 k s) (hc1 k s))]
  apply Finset.prod_congr rfl
  intro k _
  exact unif_Ival _ _ (hc0 k s) (hc1 k s)

end Law2

section Hidden
variable {M : ℕ}

def sp (s : Spins M) (k : ℕ) : Bool := if h : k < M then s ⟨k, h⟩ else false

variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

def hid (s : Spins M) : ℕ → Bool
  | 0 => x0 (sp s 0)
  | k + 1 => g k (hid s k) (sp s k) (sp s (k + 1))

def beta (M : ℕ) (k : ℕ) (a x : Bool) : ℝ :=
  if h : k + 1 < M then ∑ b : Bool, F k x a b * beta M (k + 1) b (g k x a b) else Lst a x
termination_by M - k

def wgt (s : Spins M) : ℝ :=
  (∏ k ∈ Finset.range (M - 1), F k (hid x0 g s k) (sp s k) (sp s (k + 1))) *
    Lst (sp s (M - 1)) (hid x0 g s (M - 1))

def pre (s : Spins M) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k - 1), F j (hid x0 g s j) (sp s j) (sp s (j + 1))

lemma hid_congr (s s' : Spins M) (j : ℕ) (h : ∀ i ≤ j, sp s i = sp s' i) :
    hid x0 g s j = hid x0 g s' j := by
  induction j with
  | zero => simp [hid, h 0 le_rfl]
  | succ j ih =>
    simp only [hid]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h j (Nat.le_succ j), h (j+1) le_rfl]

lemma sp_setAt_ne (s : Spins M) (k : Fin M) (b : Bool) (i : ℕ) (hi : i ≠ k.val) :
    sp (setAt s k b) i = sp s i := by
  unfold sp setAt
  split_ifs with h
  · rw [Function.update_of_ne]; intro e; apply hi; rw [← e]
  · rfl

lemma sp_setAt_eq (s : Spins M) (k : Fin M) (b : Bool) : sp (setAt s k b) k.val = b := by
  unfold sp setAt; simp

lemma beta_last (a x : Bool) (hM : 1 ≤ M) : beta F Lst g M (M - 1) a x = Lst a x := by
  rw [beta]; rw [dif_neg (by omega)]

lemma beta_step (k : ℕ) (hk : k + 1 < M) (a x : Bool) :
    beta F Lst g M k a x = ∑ b : Bool, F k x a b * beta F Lst g M (k + 1) b (g k x a b) := by
  rw [beta]; rw [dif_pos hk]

lemma mrg_msg (hM : 1 ≤ M) (s : Spins M) : ∀ k : ℕ, 1 ≤ k → k ≤ M →
    mrg (wgt F Lst x0 g) k s = pre F x0 g s k * beta F Lst g M (k - 1) (sp s (k - 1)) (hid x0 g s (k - 1)) := by
  intro k hk1 hkM
  
  obtain ⟨d, rfl⟩ : ∃ d, k = M - d := ⟨M - k, by omega⟩
  induction d generalizing s with
  | zero =>
    rw [Nat.sub_zero, mrg_full, beta_last F Lst g _ _ hM]
    rfl
  | succ d ih =>
    have hkM' : M - (d + 1) < M := by omega
    set k := M - (d + 1) with hk
    have hk1' : k + 1 = M - d := by omega
    set kk : Fin M := ⟨k, hkM'⟩
    rw [show k = kk.val from rfl, mrg_split]
    have e : ∀ b : Bool, mrg (wgt F Lst x0 g) (kk.val + 1) (setAt s kk b) =
        pre F x0 g s k * (F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b *
          beta F Lst g M k b (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b)) := by
      intro b
      have h1 := ih (setAt s kk b) (by omega) (by omega)
      rw [← hk1'] at h1
      simp only [show kk.val = k from rfl]
      rw [h1, show k + 1 - 1 = k by omega]
      have hk1'' : 1 ≤ k := by omega
      have hpref : ∀ i ≤ k - 1, sp (setAt s kk b) i = sp s i := by
        intro i hi
        apply sp_setAt_ne
        show i ≠ k
        omega
      have hk0 : k = (k - 1) + 1 := by omega
      have hsb : sp (setAt s kk b) k = b := sp_setAt_eq s kk b
      have hhid : hid x0 g (setAt s kk b) k = g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b := by
        conv_lhs => rw [hk0]
        simp only [hid]
        rw [hid_congr x0 g _ s (k-1) hpref, hpref (k-1) le_rfl, ← hk0, hsb]
      rw [hsb, hhid]
      
      have hpre : pre F x0 g (setAt s kk b) (k + 1) =
          pre F x0 g s k * F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b := by
        unfold pre
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Finset.prod_range_succ]
        congr 1
        · apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hid_congr x0 g _ s j (fun i hi => hpref i (by omega)), hpref j (by omega),
            hpref (j+1) (by omega)]
        · rw [hid_congr x0 g _ s (k-1) hpref, hpref (k-1) le_rfl, ← hk0, hsb]
      rw [hpre]; ring
    rw [e true, e false]
    have hstep := beta_step (M := M) F Lst g (k - 1) (by omega) (sp s (k - 1)) (hid x0 g s (k - 1))
    rw [show k - 1 + 1 = k by omega] at hstep
    rw [hstep, Fintype.sum_bool]
    ring

lemma mrg_zero_msg (hM : 1 ≤ M) (s : Spins M) :
    mrg (wgt F Lst x0 g) 0 s = ∑ b : Bool, beta F Lst g M 0 b (x0 b) := by
  have h0 : 0 < M := hM
  set kk : Fin M := ⟨0, h0⟩
  rw [show (0:ℕ) = kk.val from rfl, mrg_split, Fintype.sum_bool]
  have e : ∀ b, mrg (wgt F Lst x0 g) (kk.val + 1) (setAt s kk b) = beta F Lst g M 0 b (x0 b) := by
    intro b
    rw [mrg_msg F Lst x0 g hM _ (kk.val + 1) (by simp) (by show 0 + 1 ≤ M; omega)]
    have hsb : sp (setAt s kk b) 0 = b := sp_setAt_eq s kk b
    show pre F x0 g (setAt s kk b) (0 + 1) * beta F Lst g M 0 (sp (setAt s kk b) 0)
      (hid x0 g (setAt s kk b) 0) = _
    simp only [pre, Nat.add_sub_cancel, Finset.range_zero, Finset.prod_empty, one_mul, hid]
    rw [hsb]
  rw [e, e]

end Hidden

section Hidden2
variable {M : ℕ}
variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

lemma pref_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    ∀ i ≤ kk.val - 1, sp (setAt s kk b) i = sp s i := by
  intro i hi; apply sp_setAt_ne; omega

lemma hid_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    hid x0 g (setAt s kk b) kk.val =
      g (kk.val - 1) (hid x0 g s (kk.val - 1)) (sp s (kk.val - 1)) b := by
  have hpref := pref_setAt s kk b hk
  have hk0 : kk.val = (kk.val - 1) + 1 := by omega
  have hsb : sp (setAt s kk b) kk.val = b := sp_setAt_eq s kk b
  conv_lhs => rw [hk0]
  simp only [hid]
  rw [hid_congr x0 g _ s (kk.val-1) hpref, hpref (kk.val-1) le_rfl, ← hk0, hsb]

lemma pre_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    pre F x0 g (setAt s kk b) (kk.val + 1) =
      pre F x0 g s kk.val * F (kk.val - 1) (hid x0 g s (kk.val - 1)) (sp s (kk.val - 1)) b := by
  have hpref := pref_setAt s kk b hk
  have hk0 : kk.val = (kk.val - 1) + 1 := by omega
  have hsb : sp (setAt s kk b) kk.val = b := sp_setAt_eq s kk b
  unfold pre
  rw [show kk.val + 1 - 1 = (kk.val - 1) + 1 by omega, Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hid_congr x0 g _ s j (fun i hi => hpref i (by omega)), hpref j (by omega),
      hpref (j+1) (by omega)]
  · rw [hid_congr x0 g _ s (kk.val-1) hpref, hpref (kk.val-1) le_rfl, ← hk0, hsb]

def cab (M : ℕ) (k : ℕ) (s : Spins M) : ℝ :=
  if k = 0 then beta F Lst g M 0 true (x0 true) /
      (beta F Lst g M 0 true (x0 true) + beta F Lst g M 0 false (x0 false))
  else F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true *
      beta F Lst g M k true (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true) /
    (F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true *
      beta F Lst g M k true (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true) +
     F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) false *
      beta F Lst g M k false (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) false))

lemma cond_eq_cab (hM : 1 ≤ M) (kk : Fin M) (s : Spins M)
    (hpos : 0 < mrg (wgt F Lst x0 g) kk.val s) :
    cond (wgt F Lst x0 g) kk s = cab F Lst x0 g M kk.val s := by
  unfold cond cab
  by_cases hk : kk.val = 0
  · rw [if_pos hk]
    have e1 := mrg_msg F Lst x0 g hM (setAt s kk true) (kk.val + 1) (by omega) (by omega)
    rw [hk] at hpos e1 ⊢
    rw [mrg_zero_msg F Lst x0 g hM, Fintype.sum_bool]
    rw [e1]
    have hsb : sp (setAt s kk true) 0 = true := by rw [← hk]; exact sp_setAt_eq s kk true
    simp only [pre, Nat.add_sub_cancel, Finset.range_zero, Finset.prod_empty, one_mul, hid, hsb]
  · rw [if_neg hk]
    have hk1 : 1 ≤ kk.val := by omega
    have e1 := mrg_msg F Lst x0 g hM (setAt s kk true) (kk.val + 1) (by omega) (by omega)
    have e2 := mrg_msg F Lst x0 g hM s kk.val hk1 kk.isLt.le
    rw [e1, e2, Nat.add_sub_cancel, sp_setAt_eq, hid_setAt x0 g s kk true hk1,
      pre_setAt F x0 g s kk true hk1]
    rw [e2] at hpos
    have hstep := beta_step (M := M) F Lst g (kk.val - 1) (by omega) (sp s (kk.val - 1))
      (hid x0 g s (kk.val - 1))
    rw [show kk.val - 1 + 1 = kk.val by omega] at hstep
    rw [hstep, Fintype.sum_bool] at hpos ⊢
    have hpre0 : pre F x0 g s kk.val ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    rw [mul_assoc, mul_div_mul_left _ _ hpre0]

end Hidden2

section Glue
variable {M : ℕ}
variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

lemma beta_nonneg (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x) :
    ∀ k a x, 0 ≤ beta F Lst g M k a x := by
  have key : ∀ d k a x, M - k = d → 0 ≤ beta F Lst g M k a x := by
    intro d
    induction d with
    | zero => intro k a x hd; rw [beta, dif_neg (by omega)]; exact hL a x
    | succ d ih =>
      intro k a x hd
      rw [beta]
      split_ifs with h
      · exact Finset.sum_nonneg fun b _ => mul_nonneg (hF _ _ _ _) (ih (k+1) _ _ (by omega))
      · exact hL a x
  exact fun k a x => key (M - k) k a x rfl

lemma div_add_le_one (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p / (p + q) ∧ p / (p + q) ≤ 1 := by
  constructor
  · positivity
  · rcases (add_nonneg hp hq).lt_or_eq with h | h
    · rw [div_le_one h]; linarith
    · rw [← h, div_zero]; norm_num

lemma cab_bounds (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x) (k : ℕ) (s : Spins M) :
    0 ≤ cab F Lst x0 g M k s ∧ cab F Lst x0 g M k s ≤ 1 := by
  have hb := beta_nonneg (M := M) F Lst g hF hL
  unfold cab
  split_ifs
  · exact div_add_le_one _ _ (hb _ _ _) (hb _ _ _)
  · exact div_add_le_one _ _ (mul_nonneg (hF _ _ _ _) (hb _ _ _)) (mul_nonneg (hF _ _ _ _) (hb _ _ _))

lemma cab_prefix (k : Fin M) (s s' : Spins M) (h : ∀ j : Fin M, j.val < k.val → s j = s' j) :
    cab F Lst x0 g M k.val s = cab F Lst x0 g M k.val s' := by
  unfold cab
  split_ifs with hk
  · rfl
  · have hsp : ∀ i ≤ k.val - 1, sp s i = sp s' i := by
      intro i hi
      unfold sp
      have hiM : i < M := by omega
      rw [dif_pos hiM, dif_pos hiM]
      exact h ⟨i, hiM⟩ (by simp; omega)
    rw [hid_congr x0 g s s' (k.val - 1) hsp, hsp (k.val - 1) le_rfl]

theorem sampler_law (hM : 1 ≤ M) (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x)
    (hZ : 0 < ∑ s : Spins M, wgt F Lst x0 g s)
    (t : Fin M → ℕ) (ht : Function.Injective t) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - cab F Lst x0 g M k.val (out ω) < 0))
    (hm : Measurable out) :
    tapeLaw.map out = finiteLaw (normalize (wgt F Lst x0 g)) := by
  have hw : ∀ s : Spins M, 0 ≤ wgt F Lst x0 g s := by
    intro s; unfold wgt
    exact mul_nonneg (Finset.prod_nonneg fun k _ => hF _ _ _ _) (hL _ _)
  rw [law_of_seq t ht (fun k s => cab F Lst x0 g M k.val s)
    (fun k s => (cab_bounds F Lst x0 g hF hL k s).1) (fun k s => (cab_bounds F Lst x0 g hF hL k s).2)
    (fun k s s' h => cab_prefix F Lst x0 g k s s' h) out hout hm]
  congr 1
  funext s
  rw [chain_prod (wgt F Lst x0 g) hw hZ (fun k s => cab F Lst x0 g M k.val s)
    (fun k s hpos => (cond_eq_cab F Lst x0 g hM k s hpos).symm) s]
  rfl

end Glue

section Weights
variable {M : ℕ}

def ff : Field → Bool → ℝ
  | .finite v, a => Real.exp (v * spin a)
  | .plus, a => if a then 0 else 1
  | .minus, a => if a then 1 else 0

lemma ff_nonneg (f : Field) (a : Bool) : 0 ≤ ff f a := by
  cases f <;> cases a <;> simp [ff, (Real.exp_pos _).le]

def fterm (f : Field) (a : Bool) : ℝ := match f with | .finite v => v * spin a | _ => 0

lemma prod_ff (w : Fin M → Field) (s : Spins M) :
    ∏ k, ff (w k) (s k) = if compatible w s then Real.exp (fieldEnergy w s) else 0 := by
  split_ifs with hc
  · unfold fieldEnergy
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    have hk := hc k
    cases hw : w k with
    | finite v => simp [ff]
    | plus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
    | minus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
  · unfold compatible at hc
    push_neg at hc
    obtain ⟨k, hk⟩ := hc
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    cases hw : w k with
    | finite v => rw [hw] at hk; simp at hk
    | plus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
    | minus =>
      rw [hw] at hk; simp only at hk
      simp [ff]; simpa using hk

def phiF (w : Fin M → Field) (k : ℕ) (a : Bool) : ℝ := if h : k < M then ff (w ⟨k, h⟩) a else 0
def Eab (Es Ed : ℕ → ℝ) (k : ℕ) (a b : Bool) : ℝ := if a = b then Es k else Ed k

def Fc (w : Fin M → Field) (Es Ed : ℕ → ℝ) (k : ℕ) (_x a b : Bool) : ℝ := phiF w k a * Eab Es Ed k a b
def Lc (w : Fin M → Field) (Es Ed : ℕ → ℝ) (a x : Bool) : ℝ := phiF w (M - 1) a * Eab Es Ed (M - 1) a x
def x0c : Bool → Bool := id
def gc : ℕ → Bool → Bool → Bool → Bool := fun _ x _ _ => x

def Fj (w : Fin M → Field) (k : ℕ) (x a b : Bool) : ℝ :=
  phiF w k a * (if x = false ∨ a = b then 1 else 0)
def Lj (w : Fin M → Field) (a _x : Bool) : ℝ := phiF w (M - 1) a
def x0j : Bool → Bool := fun _ => false
def gj : ℕ → Bool → Bool → Bool → Bool := fun _ x a b => x || (a != b)

lemma sp_fin (s : Spins M) (k : Fin M) : sp s k.val = s k := by
  unfold sp; rw [dif_pos k.isLt]

lemma prod_range_fin (f : ℕ → ℝ) : ∏ k ∈ Finset.range M, f k = ∏ k : Fin M, f k.val :=
  (Fin.prod_univ_eq_prod_range f M).symm

lemma cyc_prod (hM : 1 ≤ M) (G : ℕ → Bool → Bool → ℝ) (s : Spins M) :
    (∏ k ∈ Finset.range (M - 1), G k (sp s k) (sp s (k + 1))) * G (M - 1) (sp s (M - 1)) (sp s 0) =
      ∏ k : Fin M, G k.val (s k) (s (next k)) := by
  have hR : ∏ k : Fin M, G k.val (s k) (s (next k)) =
      ∏ k ∈ Finset.range M, G k (sp s k) (sp s ((k + 1) % M)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => G k (sp s k) (sp s ((k + 1) % M)))]
    apply Finset.prod_congr rfl
    intro k _
    rw [sp_fin]
    congr 1
    unfold sp next
    rw [dif_pos (Nat.mod_lt _ k.pos)]
  rw [hR]
  have hsucc := Finset.prod_range_succ (fun k => G k (sp s k) (sp s ((k + 1) % M))) (M - 1)
  rw [show M - 1 + 1 = M by omega] at hsucc
  rw [hsucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_self]

end Weights

section Weights2
variable {M : ℕ}

lemma hid_cyc (s : Spins M) (k : ℕ) : hid x0c gc s k = sp s 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hid, gc]; exact ih

lemma phiF_fin (w : Fin M → Field) (k : Fin M) (a : Bool) : phiF w k.val a = ff (w k) a := by
  unfold phiF; rw [dif_pos k.isLt]

lemma wgt_cyc (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed : ℕ → ℝ) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s =
      (∏ k, ff (w k) (s k)) * ∏ k : Fin M, Eab Es Ed k.val (s k) (s (next k)) := by
  unfold wgt
  simp only [hid_cyc, Fc, Lc]
  have := cyc_prod hM (fun k a b => phiF w k a * Eab Es Ed k a b) s
  beta_reduce at this
  rw [this, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _; rw [phiF_fin]

lemma eab_exp (Kn : ℕ → ℝ) (k : ℕ) (a b : Bool) :
    Eab (fun k => Real.exp (Kn k)) (fun k => Real.exp (-Kn k)) k a b =
      Real.exp (Kn k * spin a * spin b) := by
  unfold Eab spin
  cases a <;> cases b <;> simp

lemma wgt_cycleWeight (hM : 1 ≤ M) (K : Fin M → ℝ) (w : Fin M → Field) (s : Spins M) :
    cycleWeight K w s = wgt (Fc w (fun k => Real.exp (if h : k < M then K ⟨k, h⟩ else 0))
      (fun k => Real.exp (-(if h : k < M then K ⟨k, h⟩ else 0))) ) (Lc w (fun k => Real.exp (if h : k < M then K ⟨k, h⟩ else 0))
      (fun k => Real.exp (-(if h : k < M then K ⟨k, h⟩ else 0)))) x0c gc s := by
  rw [wgt_cyc hM, prod_ff]
  simp only [eab_exp]
  rw [← Real.exp_sum]
  unfold cycleWeight cycleEnergy
  split_ifs with hc
  · rw [← Real.exp_add, add_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro k _; rw [dif_pos k.isLt]
  · simp

lemma const_iff (hM : 1 ≤ M) (s : Spins M) :
    (∀ k : Fin M, s k = s (next k)) ↔ ∃ u, s = fun _ => u := by
  constructor
  · intro h
    refine ⟨s ⟨0, hM⟩, funext fun k => ?_⟩
    have key : ∀ n (hn : n < M), s ⟨n, hn⟩ = s ⟨0, hM⟩ := by
      intro n
      induction n with
      | zero => intro hn; rfl
      | succ n ih =>
        intro hn
        have := h ⟨n, by omega⟩
        unfold next at this
        simp only [Nat.mod_eq_of_lt hn] at this
        rw [← this, ih]
    exact key k.val k.isLt
  · rintro ⟨u, rfl⟩ k; rfl

lemma wgt_zero_false (hM : 1 ≤ M) (w : Fin M → Field) (s : Spins M) :
    pathCycleWeight 0 false w s = 1 / 2 * wgt (Fc w (fun _ => 1) (fun _ => 0))
      (Lc w (fun _ => 1) (fun _ => 0)) x0c gc s := by
  rw [wgt_cyc hM, prod_ff]
  have hE : ∏ k : Fin M, Eab (fun _ => (1:ℝ)) (fun _ => 0) k.val (s k) (s (next k)) =
      if ∃ u, s = fun _ => u then 1 else 0 := by
    split_ifs with h
    · obtain ⟨u, rfl⟩ := h
      apply Finset.prod_eq_one; intro k _; simp [Eab]
    · rw [← const_iff hM] at h
      push_neg at h
      obtain ⟨k, hk⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [Eab, hk]
  rw [hE]
  unfold pathCycleWeight zeroCycleBase
  simp only [if_true, Bool.false_eq_true, if_false]
  have hsum : (∑ u : Bool, if s = (fun _ => u) then (1:ℝ) else 0) = if ∃ u, s = fun _ => u then 1 else 0 := by
    split_ifs with h
    · obtain ⟨u, rfl⟩ := h
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro e
        have := congrFun e ⟨0, hM⟩
        exact hb this.symm
      · simp
    · push_neg at h
      exact Finset.sum_eq_zero fun u _ => if_neg (h u)
  rw [hsum]
  split_ifs <;> ring

end Weights2

section Jump
variable {M : ℕ}

lemma hid_jump (s : Spins M) (k : ℕ) :
    hid x0j gj s k = true ↔ ∃ j < k, sp s j ≠ sp s (j + 1) := by
  induction k with
  | zero => simp [hid, x0j]
  | succ k ih =>
    simp only [hid, gj, Bool.or_eq_true, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact Or.inl ⟨j, hj, h⟩
      · subst hj; exact Or.inr h

def jumpOK (s : Spins M) : Prop :=
  ∀ k, k + 1 < M → (hid x0j gj s k = false ∨ sp s k = sp s (k + 1))

lemma oneJump_sp (u : Bool) (r : Fin M) (k : ℕ) (hk : k < M) :
    sp (oneJump u r) k = if k < r.val + 1 then u else !u := by
  unfold sp oneJump; rw [dif_pos hk]

lemma jumpOK_oneJump (u : Bool) (r : Fin M) : jumpOK (oneJump u r) := by
  intro k hk
  by_cases hkr : k < r.val
  · right
    rw [oneJump_sp u r k (by omega), oneJump_sp u r (k+1) hk, if_pos (by omega), if_pos (by omega)]
  · by_cases hkr' : k = r.val
    · left
      rw [Bool.eq_false_iff]
      intro h
      rw [hid_jump] at h
      obtain ⟨j, hj, hne⟩ := h
      apply hne
      rw [oneJump_sp u r j (by omega), oneJump_sp u r (j+1) (by omega), if_pos (by omega), if_pos (by omega)]
    · right
      rw [oneJump_sp u r k (by omega), oneJump_sp u r (k+1) hk, if_neg (by omega), if_neg (by omega)]

lemma oneJump_inj (hM : 1 ≤ M) (u u' : Bool) (r r' : Fin M) (h : oneJump u r = oneJump u' r') :
    u = u' ∧ r = r' := by
  have h0 := congrFun h ⟨0, hM⟩
  simp only [oneJump, show (0:ℕ) < r.val + 1 by omega, show (0:ℕ) < r'.val + 1 by omega,
    if_true] at h0
  refine ⟨h0, ?_⟩
  subst h0
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := congrFun h ⟨r.val + 1, by omega⟩
    simp only [oneJump, lt_irrefl, if_false, show r.val + 1 < r'.val + 1 by omega, if_true] at this
    cases u <;> simp at this
  · have := congrFun h ⟨r'.val + 1, by omega⟩
    simp only [oneJump, lt_irrefl, if_false, show r'.val + 1 < r.val + 1 by omega, if_true] at this
    cases u <;> simp at this

lemma exists_oneJump (hM : 1 ≤ M) (s : Spins M) (hs : jumpOK s) : ∃ u r, s = oneJump u r := by
  classical
  by_cases hj : ∃ j, j + 1 < M ∧ sp s j ≠ sp s (j + 1)
  · let r := Nat.find hj
    have hr := Nat.find_spec hj
    have hmin : ∀ j < r, ¬ (j + 1 < M ∧ sp s j ≠ sp s (j + 1)) := fun j hj' => Nat.find_min hj hj'
    have hrM : r < M := by omega
    refine ⟨sp s 0, ⟨r, hrM⟩, ?_⟩
    
    have hb : ∀ k ≤ r, sp s k = sp s 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have := hmin k (by omega)
        push_neg at this
        rw [← this (by omega), ih (by omega)]
    
    have ha : ∀ k, r < k → k < M → sp s k = sp s (r + 1) := by
      intro k hk hkM
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
        · rw [← ih hk' (by omega)]
          rcases hs k hkM with h | h
          · exfalso
            rw [Bool.eq_false_iff, Ne, hid_jump] at h
            exact h ⟨r, hk', hr.2⟩
          · exact h.symm
        · rw [hk']
    funext k
    rw [← sp_fin s k]
    unfold oneJump
    simp only
    split_ifs with hk
    · exact hb k.val (by omega)
    · rw [ha k.val (by omega) k.isLt, ← hb r le_rfl]
      have := hr.2
      revert this
      cases sp s r <;> cases sp s (r + 1) <;> simp
  · push_neg at hj
    refine ⟨sp s 0, ⟨M - 1, by omega⟩, ?_⟩
    have hb : ∀ k < M, sp s k = sp s 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← hj k hk, ih (by omega)]
    funext k
    rw [← sp_fin s k]
    unfold oneJump
    rw [if_pos (by simp; omega)]
    exact hb k.val k.isLt

lemma jump_prod (hM : 1 ≤ M) (s : Spins M) :
    (∏ k ∈ Finset.range (M - 1), (if hid x0j gj s k = false ∨ sp s k = sp s (k + 1) then (1:ℝ) else 0)) =
      ∑ u : Bool, ∑ r : Fin M, (if s = oneJump u r then (1:ℝ) else 0) := by
  classical
  by_cases hs : jumpOK s
  · obtain ⟨u, r, rfl⟩ := exists_oneJump hM s hs
    rw [Finset.prod_eq_one (fun k hk => if_pos (hs k (by rw [Finset.mem_range] at hk; omega)))]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      rw [if_neg]; intro h; exact hr' (oneJump_inj hM _ _ _ _ h).2.symm
    · simp
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro r' _
      rw [if_neg]; intro h; exact hu' (oneJump_inj hM _ _ _ _ h).1.symm
    · simp
  · unfold jumpOK at hs
    push_neg at hs
    obtain ⟨k, hk, h1, h2⟩ := hs
    rw [Finset.prod_eq_zero (i := k) (by rw [Finset.mem_range]; omega) (by rw [if_neg]; push_neg; exact ⟨h1, h2⟩)]
    symm
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro r _
    rw [if_neg]
    rintro rfl
    rcases jumpOK_oneJump u r k hk with h | h
    · exact h1 h
    · exact h2 h

end Jump

section Jump2
variable {M : ℕ}

lemma wgt_zero_true (hM : 1 ≤ M) (w : Fin M → Field) (s : Spins M) :
    pathCycleWeight 0 true w s = 1 / (2 * M) * wgt (Fj w) (Lj w) x0j gj s := by
  have hw : wgt (Fj w) (Lj w) x0j gj s = (∏ k, ff (w k) (s k)) *
      ∏ k ∈ Finset.range (M - 1), (if hid x0j gj s k = false ∨ sp s k = sp s (k + 1) then (1:ℝ) else 0) := by
    unfold wgt Fj Lj
    rw [Finset.prod_mul_distrib]
    have hsucc := Finset.prod_range_succ (fun k => phiF w k (sp s k)) (M - 1)
    rw [show M - 1 + 1 = M by omega] at hsucc
    have hfin : ∏ k, ff (w k) (s k) = ∏ k ∈ Finset.range M, phiF w k (sp s k) := by
      rw [prod_range_fin]; apply Finset.prod_congr rfl; intro k _; rw [phiF_fin, sp_fin]
    rw [hfin, hsucc]; ring
  rw [hw, jump_prod hM, prod_ff]
  unfold pathCycleWeight zeroCycleBase
  simp only [if_true]
  split_ifs <;> ring

end Jump2

end TFIMPhaseDiagram.Classical.S15


