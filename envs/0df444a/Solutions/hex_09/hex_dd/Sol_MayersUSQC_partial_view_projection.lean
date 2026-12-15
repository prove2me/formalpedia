-- Prove2me | solution 1 for MayersUSQC.partial_view_projection
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:51:15.133393+00:00
-- url     : https://prove2.me/submissions/5f39f5f6-7c75-477e-bf2a-3da3a2fc56cb

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

open MayersUSQC Matrix
open scoped ComplexOrder

private abbrev Word (N : ℕ) := Fin N → ZMod 2
private abbrev Basis (N : ℕ) := Fin N → Bool
private abbrev Op (N : ℕ) := Matrix (Word N) (Word N) ℂ
variable {N : ℕ}

private lemma qubitOrtho (b c : ZMod 2) (a : Bool) :
    ∑ y, star (qubitState b a y) * qubitState c a y = if b = c then 1 else 0 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  rw [show (ZMod.finEquiv 2).toEquiv 0 = 0 from rfl,
    show (ZMod.finEquiv 2).toEquiv 1 = 1 from rfl]
  have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases2 b with rfl|rfl <;> rcases cases2 c with rfl|rfl <;> cases a <;>
    simp [qubitState] <;> field_simp <;> ring_nf <;> simp [hs]

private lemma qubitComplete (b c : ZMod 2) (a : Bool) :
    ∑ y, qubitState y a b * star (qubitState y a c) = if c = b then 1 else 0 := by
  rw [← qubitOrtho c b a]
  refine Finset.sum_congr rfl fun y _ => ?_
  have sym (i j : ZMod 2) : qubitState i a j = qubitState j a i := by
    simp [qubitState, and_comm, eq_comm]
  rw [sym y b, sym y c, mul_comm]

private lemma ortho (b c : Word N) (a : Basis N) :
    star (bb84 b a) ⬝ᵥ bb84 c a = if b = c then 1 else 0 := by
  unfold dotProduct bb84
  simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => star (qubitState (b i) (a i) y) * qubitState (c i) (a i) y)]
  simp only [qubitOrtho, Finset.prod_boole, Finset.mem_univ, forall_const, funext_iff]

private lemma fiberState (T : Finset (Fin N)) (a bt : Basis N)
    (ha : ∀ i ∈ T, a i = bt i) (u : T → ZMod 2) :
    ∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u), pureState (bb84 g a) =
    ∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u), pureState (bb84 g bt) := by
  classical
  ext i j
  let f (b : Basis N) (l : Fin N) (x : ZMod 2) :=
    if ∀ h : l ∈ T, x = u ⟨l,h⟩ then qubitState x (b l) (i l) * star (qubitState x (b l) (j l)) else 0
  have he (b : Basis N) :
      (∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u),
        pureState (bb84 g b)) i j = ∏ l, ∑ x, f b l x := by
    rw [Matrix.sum_apply, Finset.sum_filter, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold f
    rw [Fintype.prod_ite_zero]
    have hh : (fun i : T => g i) = u ↔ ∀ l, ∀ h : l ∈ T, g l = u ⟨l,h⟩ := by
      simp [funext_iff, Subtype.forall]
    simp only [hh, pureState, vecMulVec_apply, Pi.star_apply, bb84, star_prod,
      Finset.prod_mul_distrib]
  rw [he, he]
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l ∈ T
  · simp only [f, ha l hl]
  · simp only [f, hl, IsEmpty.forall_iff, if_true, qubitComplete]

private lemma projectedState (E : Finset (Fin N)) (bt : Basis N) (h : Outcome N)
    (d : ℤ) (x : Word N) :
    piZero E bt h d *ᵥ bb84 x bt =
      if d ≤ (distOn E x h : ℤ) then bb84 x bt else 0 := by
  rw [piZero, Matrix.sum_mulVec]
  have he (y : Word N) : pureState (bb84 y bt) *ᵥ bb84 x bt =
      if y = x then bb84 x bt else 0 := by
    rw [pureState, vecMulVec_mulVec, ortho]
    by_cases hh : y = x <;> simp [hh]
  simp_rw [he]
  simp

private lemma quad (Q M : Op N) (hQ : Qᴴ = Q) (ψ : Word N → ℂ) :
    trace (M * Q * pureState ψ * Q) = expectation (Q *ᵥ ψ) M := by
  rw [pureState, mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
    expectation, star_mulVec, hQ, mulVec_mulVec]

private lemma herm (E : Finset (Fin N)) (bt : Basis N) (h : Outcome N) (d : ℤ) :
    (piZero E bt h d)ᴴ = piZero E bt h d := by
  simp only [piZero, conjTranspose_sum, pureState, conjTranspose_vecMulVec, star_star]

private lemma swapBasis (T : Finset (Fin N)) (a bt : Basis N)
    (ha : ∀ i ∈ T, a i = bt i) (Q M : Op N) (hQ : Qᴴ = Q)
    (test : Word N → Prop) [DecidablePred test]
    (ht : ∀ x y, (∀ i ∈ T, x i = y i) → (test x ↔ test y)) :
    ∑ g, (if test g then (expectation (Q *ᵥ bb84 g a) M).re else 0) =
    ∑ g, (if test g then (expectation (Q *ᵥ bb84 g bt) M).re else 0) := by
  let r := fun g : Word N => fun i : T => g i.val
  rw [← Finset.sum_fiberwise Finset.univ r, ← Finset.sum_fiberwise Finset.univ r
    (fun g => if test g then (expectation (Q *ᵥ bb84 g bt) M).re else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  let x : Word N := fun i => if hi : i ∈ T then u ⟨i,hi⟩ else 0
  have hx (g : Word N) (hg : g ∈ Finset.univ.filter (fun g => r g = u)) :
      test g ↔ test x := by
    apply ht
    intro i hi
    simpa only [r, x, dif_pos hi] using congrFun (Finset.mem_filter.mp hg).2 ⟨i,hi⟩
  by_cases h : test x
  · have eval (b : Basis N) :
        ∑ g ∈ Finset.univ.filter (fun g => r g = u),
          (if test g then (expectation (Q *ᵥ bb84 g b) M).re else 0) =
        (trace (M * Q * (∑ g ∈ Finset.univ.filter (fun g => r g = u), pureState (bb84 g b)) * Q)).re := by
      rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [if_pos ((hx g hg).mpr h), quad Q M hQ]
    rw [eval, eval, fiberState T a bt ha u]
  · apply Finset.sum_congr rfl
    intro g hg
    simp only [if_neg ((hx g hg).not.mpr h)]

variable {rule : CodeRule N} {J : Type} [Fintype J]

private lemma supported (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v) :
    ∀ i ∈ v.1.1.toPub.keySet, v.1.1.gEbar i = none := by
  classical
  intro i hi
  by_contra hne
  have hz : probView (modLaw P rule A) v = 0 := by
    unfold probView modLaw
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun bt _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun R _ =>
      Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ =>
      Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => ?_
    apply if_neg
    intro e
    have he : modPre bt a R g h = v.1.1 := congrArg (fun y => y.1.1.1) e
    rw [← he] at hi hne
    apply hne
    change (if i ∈ (modPre bt a R g h).toPub.keySet then none else some (g i)) = _
    rw [if_pos hi]
  exact hv.ne' hz

private def fits (rule : CodeRule N) (v : ModView N rule J) (g : Word N) : Prop :=
  (∀ i, i ∉ v.1.1.toPub.keySet → v.1.1.gEbar i = some (g i)) ∧
    rule.F v.1.1.toPub *ᵥ (fun i : v.1.1.toPub.keySet => g i.1) = v.1.2.1

private noncomputable def factor (P : Params) (rule : CodeRule N) (q : ModPre N) : ℝ :=
  tapePrior P.pT q.R * ((2:ℝ)^(rule.m0 q.toPub * q.toPub.nE))⁻¹

open Classical in
private lemma expand (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (Q : Op N) (hQ : Qᴴ = Q) (a : Basis N) (ha : v.1.1.a = a) :
    (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re =
    ∑ g : Word N, if fits rule v g then factor P rule v.1.1 *
      (expectation (Q *ᵥ bb84 g a) (A.M v.1 v.2)).re else 0 := by
  unfold rhoCQMod
  dsimp only
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : fits rule v g
  · rw [if_pos h]
    unfold fits at h
    rw [if_pos h, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      quad Q _ hQ, ha, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  · rw [if_neg h]
    unfold fits at h
    rw [if_neg h]

private lemma marginalBound (P : Params) (hp : 0 ≤ P.pT) (hp' : P.pT ≤ 1)
    (A : EveBobAttack N rule J) (q : ModPre N) (g : Word N) (ψ : Word N → ℂ)
    (U : Finset (ModView N rule J))
    (hu : ∀ v ∈ U, v.1.1 = q ∧ fits rule v g) :
    ∑ v ∈ U, factor P rule v.1.1 * (expectation ψ (A.M v.1 v.2)).re ≤
      tapePrior P.pT q.R * (expectation ψ (A.Mh q.bt q.h)).re := by
  classical
  let p := q.toPub
  let L := Matrix (Fin (rule.m0 p)) p.keySet (ZMod 2)
  let s := rule.F p *ᵥ (fun i : p.keySet => g i.val)
  let mk : L × J → ModView N rule J := fun y => (⟨q,s,y.1⟩,y.2)
  have sub : U ⊆ Finset.univ.image mk := by
    rintro ⟨⟨q',s',K⟩,j⟩ hv
    obtain ⟨he,hf⟩ := hu _ hv
    change q' = q at he
    subst q'
    have hs : s = s' := hf.2
    subst s'
    exact Finset.mem_image.mpr ⟨(K,j),Finset.mem_univ _,rfl⟩
  have inj : Function.Injective mk := by
    rintro ⟨K,j⟩ ⟨K',j'⟩ h
    have hh := congrArg Prod.fst h
    have ek : K = K' := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj hh).2)
    have ej : j = j' := congrArg (fun v : ModView N rule J => v.2) h
    exact Prod.ext ek ej
  have hp0 : 0 ≤ 1-P.pT := sub_nonneg.mpr hp'
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_) ?_
  · intro v _ _
    exact mul_nonneg (by unfold factor tapePrior; positivity)
      ((A.M_psd v.1 v.2).dotProduct_mulVec_nonneg ψ).1
  rw [Finset.sum_image inj.injOn, Fintype.sum_prod_type]
  have he (K : L) : ∑ j : J, factor P rule (mk (K,j)).1.1 *
      (expectation ψ (A.M (mk (K,j)).1 (mk (K,j)).2)).re =
      factor P rule q * (expectation ψ (A.Mh q.bt q.h)).re := by
    change ∑ j, factor P rule q * (expectation ψ (A.M ⟨q,s,K⟩ j)).re = _
    unfold expectation
    rw [← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, A.marginal]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card L : ℝ) = 2^(rule.m0 p * p.nE) := by
    change (Fintype.card (Fin (rule.m0 p) → p.keySet → ZMod 2) : ℝ) = _
    simp [ZMod.card, PubPre.nE, ← pow_mul, Nat.mul_comm]
  rw [hc]
  unfold factor
  change (2:ℝ)^(rule.m0 p * p.nE) * (tapePrior P.pT q.R * ((2:ℝ)^(rule.m0 p * p.nE))⁻¹ * _) ≤ _
  rw [← mul_assoc, mul_left_comm _ (tapePrior _ _), mul_inv_cancel₀ (by positivity), mul_one]

private lemma canonical (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v) (g : Word N) (hf : fits rule v g) :
    v.1.1 = modPre v.1.1.bt v.1.1.a v.1.1.R g v.1.1.h := by
  have he : v.1.1.gEbar = (modPre v.1.1.bt v.1.1.a v.1.1.R g v.1.1.h).gEbar := by
    funext i
    change v.1.1.gEbar i = if i ∈ v.1.1.toPub.keySet then none else some (g i)
    split
    · exact supported P A v hv i ‹_›
    · exact hf.1 i ‹_›
  exact congrArg (fun z => ModPre.mk v.1.1.bt v.1.1.a v.1.1.R v.1.1.h z) he

omit [Fintype J] in
private lemma testDist (v : ModView N rule J) (g : Word N) (hf : fits rule v g) :
    v.1.1.toPub.dT = distOn v.1.1.toPub.testSet g v.1.1.h := by
  unfold PubPre.dT distOn
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hr := (Finset.mem_inter.mp hi).1
  have hne : i ∉ v.1.1.toPub.keySet := fun h => (Finset.mem_sdiff.mp h).2 hr
  change i ∈ v.1.1.R at hr
  change restrictOutcome v.1.1.R v.1.1.gEbar i ≠ restrictOutcome v.1.1.R v.1.1.h i ↔ _
  simp only [restrictOutcome, if_pos hr, hf.1 i hne, ne_comm]

private lemma prior (p : ℝ) (R : Finset (Fin N)) :
    tapePrior p R = ((2:ℝ)^(3*N))⁻¹ * ∏ i, if decide (i ∈ R) then p else 1-p := by
  have hn : Finset.univ.filter (fun i => i ∉ R) = Finset.univ \ R := by ext; simp
  simp only [decide_eq_true_eq, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hn, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin]
  unfold tapePrior
  rw [show 3*N = N+N+N by omega, pow_add, pow_add]
  simp only [one_div, inv_pow, _root_.mul_inv_rev]
  ring

open Classical in
private lemma groupBound (P : Params) (hp : 0 ≤ P.pT) (hp' : P.pT ≤ 1)
    (A : EveBobAttack N rule J) (bt a : Basis N) (R : Finset (Fin N)) (h : Outcome N)
    (S : Finset (ModView N rule J)) (g : Word N) (ψ : Word N → ℂ)
    (good : Prop) [Decidable good]
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ v.1.1.bt = bt ∧
      v.1.1.a = a ∧ v.1.1.R = R ∧ v.1.1.h = h ∧ (fits rule v g → good)) :
    ∑ v ∈ S, (if fits rule v g then factor P rule v.1.1 *
      (expectation ψ (A.M v.1 v.2)).re else 0) ≤
    tapePrior P.pT R * (if good then (expectation ψ (A.Mh bt h)).re else 0) := by
  rw [← Finset.sum_filter]
  by_cases hg : good
  · rw [if_pos hg]
    apply marginalBound P hp hp' A (modPre bt a R g h) g ψ
    intro v hv
    obtain ⟨hv',hf⟩ := Finset.mem_filter.mp hv
    obtain ⟨hpos,hb,ha,hr,hh,_⟩ := hs v hv'
    exact ⟨by rw [canonical P A v hpos g hf, hb,ha,hr,hh],hf⟩
  · rw [if_neg hg, mul_zero]
    have hem : S.filter (fun v => fits rule v g) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hv
      exact hg ((hs v hm).2.2.2.2.2 hf)
    rw [hem, Finset.sum_empty]

private lemma changeBasis (P : Params) (D T E : Finset (Fin N)) (a bt : Basis N)
    (ha : ∀ i ∈ T, a i = bt i) (h : Outcome N) (M : Op N) :
    let Q := piZero E bt h ⌈(P.δ + P.ε) * (1-P.pT) * D.card⌉
    (∑ g : Word N, if P.nOmin ≤ D.card ∧ (distOn T g h : ℝ) < P.δ * P.pT * D.card
      then (expectation (Q *ᵥ bb84 g a) M).re else 0) =
    ∑ x : Word N, if P.nOmin ≤ D.card ∧ (distOn T x h : ℝ) < P.δ * P.pT * D.card ∧
          ¬ ((distOn E x h : ℝ) < (P.δ + P.ε) * (1-P.pT) * D.card)
        then (expectation (bb84 x bt) M).re else 0 := by
  intro Q
  let test := fun g : Word N => P.nOmin ≤ D.card ∧ (distOn T g h : ℝ) < P.δ * P.pT * D.card
  have ht (x y : Word N) (he : ∀ i ∈ T, x i = y i) : test x ↔ test y := by
    have hd : distOn T x h = distOn T y h := by
      unfold distOn
      rw [Finset.filter_congr (show ∀ i ∈ T, h i ≠ some (x i) ↔ h i ≠ some (y i) by
        intro i hi; rw [he i hi])]
    simp only [test, hd]
  rw [swapBasis T a bt ha Q M (herm _ _ _ _) test ht]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Q test
  simp only [projectedState, Int.ceil_le, Int.cast_natCast]
  by_cases hf : (P.δ + P.ε) * (1-P.pT) * D.card ≤ (distOn E x h : ℝ)
  · simp [hf, not_lt.mpr hf]
  · simp [hf, lt_of_not_ge hf, expectation]

open Classical Matrix in
theorem solution (N : ℕ) (P : Params) (_hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (_hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (bt z t : Fin N → Bool) (h : Outcome N)
    (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega)
    (hfix : ∀ v ∈ S, v.1.1.bt = bt ∧
      (fun i => decide (v.1.1.a i = flipOutside v.1.1.bt v.1.1.R i)) = z ∧
      (fun i => decide (i ∈ v.1.1.R)) = t ∧ v.1.1.h = h) :
    let D := (detectedSet h).filter (fun i => z i = true)
    let T := D.filter (fun i => t i = true)
    let E := D.filter (fun i => t i = false)
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
      ((2 : ℝ) ^ (3*N))⁻¹ * (∏ i, if t i then P.pT else 1-P.pT) *
        ∑ x : Fin N → ZMod 2,
          if P.nOmin ≤ D.card ∧ (distOn T x h : ℝ) < P.δ * P.pT * D.card ∧
            ¬ ((distOn E x h : ℝ) < (P.δ + P.ε) * (1-P.pT) * D.card)
          then (expectation (bb84 x bt) (A.Mh bt h)).re else 0 := by
  intro D T E
  let R := Finset.univ.filter fun i => t i = true
  let a := fun i => if z i then flipOutside bt R i else !flipOutside bt R i
  let Q := piZero E bt h ⌈(P.δ + P.ε) * (1-P.pT) * D.card⌉
  have ha (i : Fin N) (hi : i ∈ T) : a i = bt i := by
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    have hz := (Finset.mem_filter.mp hi).2
    simp [a, hz, flipOutside, R, ht]
  have info (v : ModView N rule J) (hv : v ∈ S) :
      v.1.1.a = a ∧ v.1.1.R = R ∧ v.1.1.toPub.omega = D ∧
      v.1.1.toPub.testSet = T ∧ v.1.1.toPub.keySet = E := by
    obtain ⟨hb,hz,ht,hh⟩ := hfix v hv
    have hr : v.1.1.R = R := by
      ext i
      simp [R, ← ht]
    have hac : v.1.1.a = a := by
      funext i
      have he := congrFun hz i
      rw [hb,hr] at he
      unfold a
      rw [← he]
      cases v.1.1.a i <;> cases flipOutside bt R i <;> decide
    have ho : v.1.1.toPub.omega = D := by
      ext i
      simp [PubPre.omega, ModPre.toPub, D, ← hz, hh]
    refine ⟨hac,hr,ho,?_,?_⟩
    · unfold PubPre.testSet
      rw [ho]
      change v.1.1.R ∩ D = T
      rw [hr]
      ext i
      simp [R,T,and_comm]
    · unfold PubPre.keySet
      rw [ho]
      change D \ v.1.1.R = E
      rw [hr]
      ext i
      simp [R,E]
  have hq : Qᴴ = Q := herm _ _ _ _
  have hw : ((2 : ℝ) ^ (3*N))⁻¹ * (∏ i, if t i then P.pT else 1-P.pT) =
      tapePrior P.pT R := by
    rw [prior]
    simp [R]
  rw [hw, ← changeBasis P D T E a bt ha h (A.Mh bt h), Finset.mul_sum]
  let val := fun (v : ModView N rule J) (g : Word N) =>
    if fits rule v g then factor P rule v.1.1 *
      (expectation (Q *ᵥ bb84 g a) (A.M v.1 v.2)).re else 0
  refine le_trans (b := ∑ v ∈ S, ∑ g, val v g) (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hb,_,_,hh⟩ := hfix v hv
    obtain ⟨hac,_,ho,_,he⟩ := info v hv
    have hproj : piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h
        (dPlus P P.ε v.1.1.toPub) = Q := by
      unfold dPlus PubPre.nOmega Params.pE
      rw [he,hb,hh,ho]
    dsimp only
    rw [hproj]
    exact expand P A v Q hq a hac
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => ?_
    apply groupBound P hpT.le hpT1 A bt a R h S g (Q *ᵥ bb84 g a)
    intro v hv
    obtain ⟨hb,_,_,hh⟩ := hfix v hv
    obtain ⟨hac,hr,ho,ht,_⟩ := info v hv
    obtain ⟨hpos,htest,hsize⟩ := hs v hv
    refine ⟨hpos,hb,hac,hr,hh,fun hf => ?_⟩
    unfold PT PubPre.nOmega at htest
    unfold PubPre.nOmega at hsize
    rw [testDist v g hf, ht, hh, ho] at htest
    rw [ho] at hsize
    exact ⟨hsize,htest⟩
