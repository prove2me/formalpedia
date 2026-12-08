-- Prove2me | solution 1 for collatz_27_residual_has_logarithmic_lower_bound_on_meeting_clocks
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:51:00.890034+00:00
-- url     : https://prove2.me/submissions/94f9a65b-7773-417f-812e-e896f7646ae0

/-
Adapted from the accepted proof of `collatz_root_assumptions_no_uniform_meeting_bound`
(https://prove2.me/theorems/da1b841f-250c-5fc0-8cb9-740011289643).
The new prefix has one even shortcut step and requires a stronger reverse comparison.
-/

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_69.hex_a5.Thm_syracuse_affine_rejects_forced_27_growing_prefix
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private def runShortcut (x : ℕ) : ℕ :=
  if x%2=0 then x/2 else (3*x+1)/2

private theorem ordinary_iterate_shortcut_cases (t x : ℕ) :
    ∃ d : ℕ, d≤t ∧ (collatzStep^[t] x=runShortcut^[d] x ∨
      ((runShortcut^[d] x)%2=1 ∧
        collatzStep^[t] x=collatzStep (runShortcut^[d] x))) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl⟩
  | succ t ih =>
    rcases ih with ⟨d,hdt,hd | ⟨ho,hd⟩⟩
    · by_cases he : (runShortcut^[d] x)%2=0
      · refine ⟨d+1,by omega,Or.inl ?_⟩
        rw [Function.iterate_succ_apply',hd,stepEven _ he,Function.iterate_succ_apply',
          runShortcut,if_pos he]
      · exact ⟨d,by omega,Or.inr ⟨by omega,by rw [Function.iterate_succ_apply',hd]⟩⟩
    · have he : (collatzStep (runShortcut^[d] x))%2=0 := by
        rw [stepOdd _ ho]
        omega
      refine ⟨d+1,by omega,Or.inl ?_⟩
      rw [Function.iterate_succ_apply',hd,stepEven _ he,stepOdd _ ho,
        Function.iterate_succ_apply',runShortcut,if_neg (by omega)]

private theorem shortcut_preimage_cases {a b : ℕ} (h : runShortcut a=b) :
    a=2*b ∨ (b%3=2 ∧ 3*a+1=2*b) := by
  by_cases he : a%2=0
  · rw [runShortcut,if_pos he] at h
    exact Or.inl (by omega)
  · rw [runShortcut,if_neg he] at h
    have hmul : 3*a+1=2*b := by omega
    exact Or.inr ⟨by omega,hmul⟩

private def collatzShortcutAffinePair : ℕ → ℕ → ℕ × ℕ
  | 0, x => (1,x)
  | t+1, x =>
    let p := collatzShortcutAffinePair t (runShortcut x)
    (if x%2=0 then p.1 else 3*p.1,p.2)

private abbrev shortcutMultiplier (t x : ℕ) : ℕ := (collatzShortcutAffinePair t x).1

private theorem shortcutMultiplier_pos (t x : ℕ) : 0<shortcutMultiplier t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair]
  | succ t ih =>
    simp only [shortcutMultiplier,collatzShortcutAffinePair]
    split
    · exact ih _
    · exact Nat.mul_pos (by decide) (ih _)

private def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => (if x%2=0 then 0 else 1)+shortcutOddCount t (runShortcut x)

private theorem shortcutMultiplier_eq_pow_three (t x : ℕ) :
    shortcutMultiplier t x=3^shortcutOddCount t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutOddCount]
  | succ t ih =>
    have he := ih (runShortcut x)
    simp only [shortcutMultiplier,collatzShortcutAffinePair,shortcutOddCount]
    change (if x%2=0 then shortcutMultiplier t (runShortcut x)
      else 3*shortcutMultiplier t (runShortcut x)) =
      3^((if x%2=0 then 0 else 1)+shortcutOddCount t (runShortcut x))
    rw [he]
    by_cases h : x%2=0 <;> simp [h,pow_add]

private def shortcutNumeratorOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => 2*shortcutNumeratorOffset t (runShortcut x) +
      if x%2=0 then 0 else shortcutMultiplier t (runShortcut x)

private theorem shortcut_numerator_identity (t x : ℕ) :
    2^t*runShortcut^[t] x=shortcutMultiplier t x*x+shortcutNumeratorOffset t x := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutNumeratorOffset]
  | succ t ih =>
    let y := runShortcut x
    let A := shortcutMultiplier t y
    let B := shortcutNumeratorOffset t y
    have he : 2^t*runShortcut^[t] y=A*y+B := ih y
    rw [Function.iterate_succ_apply,pow_succ]
    change (2^t*2)*runShortcut^[t] y=(if x%2=0 then A else 3*A)*x+
      (2*B+(if x%2=0 then 0 else A))
    have hc : (2^t*2)*runShortcut^[t] y=2*(A*y+B) := by
      rw [←he]
      ring
    rw [hc]
    by_cases hx : x%2=0
    · have hy : x=2*y := by dsimp [y]; rw [runShortcut,if_pos hx]; omega
      rw [if_pos hx,if_pos hx,hy]
      ring
    · have hy : 2*y=3*x+1 := by dsimp [y]; rw [runShortcut,if_neg hx]; omega
      rw [if_neg hx,if_neg hx]
      calc
        _ = A*(2*y)+2*B := by ring
        _ = _ := by rw [hy]; ring

private theorem shortcut_numerator_offset_bound (t x : ℕ) :
    shortcutMultiplier t x≤3^t ∧
      shortcutNumeratorOffset t x+2^t≤3^t ∧
      (shortcutMultiplier t x≠3^t → shortcutNumeratorOffset t x+2^t<3^t) ∧
      (shortcutMultiplier t x=3^t → shortcutNumeratorOffset t x+2^t=3^t) := by
  induction t generalizing x with
  | zero => simp [shortcutMultiplier,collatzShortcutAffinePair,shortcutNumeratorOffset]
  | succ t ih =>
    let y := runShortcut x
    let A := shortcutMultiplier t y
    let B := shortcutNumeratorOffset t y
    have h : A≤3^t ∧ B+2^t≤3^t ∧ (A≠3^t → B+2^t<3^t) ∧
        (A=3^t → B+2^t=3^t) := ih y
    change (if x%2=0 then A else 3*A)≤3^(t+1) ∧
      (2*B+(if x%2=0 then 0 else A))+2^(t+1)≤3^(t+1) ∧
      ((if x%2=0 then A else 3*A)≠3^(t+1) →
        (2*B+(if x%2=0 then 0 else A))+2^(t+1)<3^(t+1)) ∧
      ((if x%2=0 then A else 3*A)=3^(t+1) →
        (2*B+(if x%2=0 then 0 else A))+2^(t+1)=3^(t+1))
    have hp : 0<(3:ℕ)^t := Nat.pow_pos (by decide)
    rw [pow_succ (3:ℕ) t,pow_succ (2:ℕ) t]
    by_cases hx : x%2=0
    · simp only [if_pos hx,add_zero]
      exact ⟨by omega,by omega,fun _ => by omega,fun _ => by omega⟩
    · simp only [if_neg hx]
      refine ⟨by omega,by omega,?_,?_⟩
      · intro hne
        have hA : A≠3^t := by omega
        have := h.2.2.1 hA
        omega
      · intro he
        have hA : A=3^t := by omega
        have := h.2.2.2 hA
        omega

private theorem shortcut_all_odd_run (t q : ℕ) (hq : 0<q) :
    runShortcut^[t] (2^t*q-1)=3^t*q-1 := by
  induction t generalizing q with
  | zero => simp
  | succ t ih =>
    have htwo : 2^(t+1)*q=2*(2^t*q) := by rw [pow_succ]; ring
    have hp : 0<2^t*q := Nat.mul_pos (Nat.two_pow_pos t) hq
    have hf : 2^t*(3*q)=3*(2^t*q) := by ring
    have hstep : runShortcut (2^(t+1)*q-1)=2^t*(3*q)-1 := by
      rw [htwo,hf,runShortcut,if_neg (by omega)]
      omega
    rw [Function.iterate_succ_apply,hstep,ih (3*q) (by omega),pow_succ]
    congr 1
    ring

private theorem shortcut_odd_prefix_value (n t : ℕ) (hd : 2^t ∣ n+1) :
    2^t*(runShortcut^[t] n+1)=3^t*(n+1) := by
  obtain ⟨q,hq⟩ := hd
  have hpos : 0<q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hq
    omega
  have hn : n=2^t*q-1 := by omega
  have he : runShortcut^[t] n=3^t*q-1 := by
    rw [hn,shortcut_all_odd_run t q hpos]
  have hp : 0<3^t*q := Nat.mul_pos (Nat.pow_pos (by decide)) hpos
  rw [he,Nat.sub_add_cancel hp,hq]
  ring

private theorem shortcut_odd_count_add (a b k : ℕ) :
    shortcutOddCount (a+b) k=shortcutOddCount a k+shortcutOddCount b (runShortcut^[a] k) := by
  induction a generalizing k with
  | zero => simp [shortcutOddCount]
  | succ a ih =>
    rw [Nat.succ_add,shortcutOddCount,ih,Function.iterate_succ_apply,shortcutOddCount,
      Nat.add_assoc]

private theorem shortcut_odd_count_le (t k : ℕ) : shortcutOddCount t k≤t := by
  induction t generalizing k with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    have hi := ih (runShortcut k)
    rw [shortcutOddCount]
    split <;> omega

private theorem shortcut_reverse_shadow_lower_bound (n l k c u : ℕ)
    (hnu : n≤u) (hgap : c*n<u) (hdiv : 3^shortcutOddCount l k ∣ u)
    (h : runShortcut^[l] k=c+u) : n≤k := by
  induction l generalizing c u with
  | zero =>
    change k=c+u at h
    omega
  | succ l ih =>
    let y := runShortcut^[l] k
    have hy : runShortcut y=c+u := by
      rw [Function.iterate_succ_apply'] at h
      exact h
    have hcount : shortcutOddCount (l+1) k=shortcutOddCount l k+
        (if y%2=0 then 0 else 1) := by
      rw [shortcut_odd_count_add,shortcutOddCount,shortcutOddCount,add_zero]
    rw [hcount] at hdiv
    rcases shortcut_preimage_cases hy with he | ⟨_,ho⟩
    · rw [if_pos (by omega : y%2=0),add_zero] at hdiv
      have hd := dvd_mul_of_dvd_right hdiv 2
      have horder : (2*c)*n<2*u := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hgap (by decide)
      apply ih (2*c) (2*u) (by omega) horder hd
      change y=2*c+2*u
      omega
    · rw [if_neg (by omega : y%2≠0),pow_succ] at hdiv
      obtain ⟨w,hw⟩ := hdiv
      let p := 3^shortcutOddCount l k
      have hu : u=3*(p*w) := by rw [hw]; dsimp [p]; ring
      let c' := (2*c-1)/3
      let u' := 2*(p*w)
      have h2c : 2*c=3*c'+1 := by dsimp [c']; omega
      have hc' : 0<c' := by omega
      have hy' : y=c'+u' := by dsimp [u']; omega
      have horder : c'*n<u' := by
        apply Nat.lt_of_mul_lt_mul_left (a:=3)
        calc
          3*(c'*n) ≤ (3*c'+1)*n := by
            rw [←Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
          _ < 2*u := by rw [←h2c,Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hgap (by decide)
          _ = 3*u' := by dsimp [u']; rw [hu]; ring
      have hn' := (Nat.le_mul_of_pos_left n hc').trans horder.le
      have hdiv' : p ∣ u' := ⟨2*w,by dsimp [u']; ring⟩
      exact ih c' u' hn' horder hdiv' hy'

private theorem shortcut_shifted_numerator (t x : ℕ) :
    2^t*(runShortcut^[t] x+1)=
      shortcutMultiplier t x*x+(shortcutNumeratorOffset t x+2^t) := by
  rw [Nat.mul_add,mul_one,shortcut_numerator_identity,Nat.add_assoc]

private theorem shortcut_odd_prefix_mono (n a b : ℕ) (hba : b≤a)
    (hd : 2^a ∣ n+1) : runShortcut^[b] n≤runShortcut^[a] n := by
  obtain ⟨q,hq⟩ := hd
  have hpos : 0<q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hq
    omega
  have hn : n=2^a*q-1 := by omega
  have hp (p : ℕ) : p^b*p^(a-b)=p^a := by rw [←pow_add,Nat.add_sub_of_le hba]
  have hn' : n=2^b*(2^(a-b)*q)-1 := by rw [←Nat.mul_assoc,hp 2,←hn]
  rw [show runShortcut^[b] n=3^b*(2^(a-b)*q)-1 by
    rw [hn',shortcut_all_odd_run b _ (Nat.mul_pos (Nat.two_pow_pos _) hpos)]]
  rw [hn,shortcut_all_odd_run a q hpos]
  apply Nat.sub_le_sub_right
  calc
    3^b*(2^(a-b)*q) ≤ 3^b*(3^(a-b)*q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide) _))
    _ = 3^a*q := by rw [←Nat.mul_assoc,hp 3]

theorem collatz_prescribed_odd_prefix_no_few_odd_visitor (n J B a b k : ℕ)
    (h2 : 2^J ∣ n+1) (h3 : 3^B ∣ n) (ha : a≤J) (hb : shortcutOddCount (b-a) k≤B)
    (hkn : k<n) : runShortcut^[a] n≠runShortcut^[b] k := by
  intro hmeet
  have h2a := (pow_dvd_pow 2 ha).trans h2
  by_cases hba : b≤a
  · have h2b := (pow_dvd_pow 2 hba).trans h2a
    have hmono := shortcut_odd_prefix_mono n a b hba h2a
    have hbound := shortcut_numerator_offset_bound b k
    have hprod := Nat.mul_le_mul_right k hbound.1
    have hless : 2^b*(runShortcut^[b] k+1)<2^b*(runShortcut^[b] n+1) := by
      rw [shortcut_shifted_numerator,shortcut_odd_prefix_value n b h2b]
      calc
        _ ≤ 3^b*(k+1) := by rw [Nat.mul_add,mul_one]; omega
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    have hlt := Nat.lt_of_mul_lt_mul_left hless
    omega
  · let l := b-a
    let v := runShortcut^[l] k
    let A := shortcutMultiplier a v
    let C := shortcutNumeratorOffset a v+2^a
    have hd : 3^shortcutOddCount l k ∣ n := (pow_dvd_pow 3 hb).trans h3
    have hfwd : runShortcut^[a] v=runShortcut^[a] n := by
      dsimp [v]
      rw [←Function.iterate_add_apply,show a+l=b by dsimp [l]; omega]
      exact hmeet.symm
    have hsum : A*v+C=3^a*(n+1) :=
      (shortcut_shifted_numerator a v).symm.trans
        (hfwd ▸ shortcut_odd_prefix_value n a h2a)
    have hbound := shortcut_numerator_offset_bound a v
    have hApos : 0<A := shortcutMultiplier_pos a v
    by_cases hA : A=3^a
    · have hC : C=3^a := hbound.2.2.2 hA
      have hprod : 3^a*v=3^a*n := by
        rw [hA,hC,Nat.mul_add,mul_one] at hsum
        omega
      have hvn := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hprod
      have hmin := shortcut_reverse_shadow_lower_bound n l k 0 n (Nat.le_refl n)
        (by omega) hd (by simpa using hvn)
      omega
    · have hClt : C<3^a := hbound.2.2.1 hA
      have hCpos : 0<C := by dsimp [C]; have := Nat.two_pow_pos a; omega
      let f := shortcutOddCount a v
      let D := 3^(a-f)
      have hAf : A=3^f := shortcutMultiplier_eq_pow_three a v
      have hfa : f≤a := by
        by_contra! h
        have hp := Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) h
        have hm : A≤3^a := hbound.1
        omega
      have hAD : A*D=3^a := by rw [hAf,←pow_add,Nat.add_sub_of_le hfa]
      have hparts : A*v+C=A*(D*n)+A*D := by
        rw [hsum,Nat.mul_add,mul_one,←Nat.mul_assoc,hAD]
      have hvbig : D*n<v := by
        apply Nat.lt_of_mul_lt_mul_left (a:=A)
        omega
      let c := v-D*n
      have hcpos : 0<c := by dsimp [c]; omega
      have hv : v=c+D*n := by dsimp [c]; exact (Nat.sub_add_cancel hvbig.le).symm
      have hclt : c<D := by
        apply Nat.lt_of_mul_lt_mul_left (a:=A)
        rw [hv,Nat.mul_add] at hparts
        omega
      have hgap := Nat.mul_lt_mul_of_pos_right hclt (show 0<n by omega)
      have hmin := (Nat.le_mul_of_pos_left n hcpos).trans hgap.le
      have hshadow := shortcut_reverse_shadow_lower_bound n l k c (D*n) hmin
        hgap (dvd_mul_of_dvd_right hd D) hv
      omega

theorem collatz_prescribed_odd_prefix_no_shorter_visitor (n J B a b k : ℕ)
    (h2 : 2^J ∣ n+1) (h3 : 3^B ∣ n) (ha : a≤J) (hb : b≤a+B)
    (hkn : k<n) : runShortcut^[a] n≠runShortcut^[b] k :=
  collatz_prescribed_odd_prefix_no_few_odd_visitor n J B a b k h2 h3 ha
    ((shortcut_odd_count_le (b-a) k).trans (by omega)) hkn

private theorem normalized_ordinary_iterate (t x : ℕ) :
    ∃ a≤t+1, runShortcut (collatzStep^[t] x)=runShortcut^[a] x := by
  rcases ordinary_iterate_shortcut_cases t x with ⟨d,hdt,hd | ⟨ho,hd⟩⟩
  · exact ⟨d+1,by omega,by rw [hd,Function.iterate_succ_apply']⟩
  · have he : (collatzStep (runShortcut^[d] x))%2=0 := by rw [stepOdd _ ho]; omega
    refine ⟨d+1,by omega,?_⟩
    rw [hd,Function.iterate_succ_apply',runShortcut,if_pos he,stepOdd _ ho,
      runShortcut,if_neg (by omega)]

private theorem min_preimage_lower_bound (depth y n : ℕ)
    (h : ∀ x t : ℕ, t≤depth → collatzStep^[t] x=y → n≤x) :
    n≤collatzMinPreimage depth y := by
  induction depth generalizing y with
  | zero => exact h y 0 (Nat.le_refl 0) rfl
  | succ depth ih =>
    have hy := h y 0 (Nat.zero_le _) rfl
    have hd (z : ℕ) (hz : collatzStep z=y) : n≤collatzMinPreimage depth z := by
      apply ih
      intro x t ht hx
      exact h x (t+1) (by omega) (by rw [Function.iterate_succ_apply',hx,hz])
    have he : collatzStep (2*y)=y := by rw [stepEven _ (by omega)]; omega
    simp only [collatzMinPreimage,le_min_iff]
    refine ⟨hy,hd _ he,?_⟩
    by_cases h6 : y%6=4
    · rw [if_pos h6]
      exact hd _ (by rw [stepOdd _ (by omega)]; omega)
    · simpa [h6] using hy

private def shiftedOffset (t x : ℕ) : ℕ :=
  shortcutNumeratorOffset t x+2^t

private theorem shiftedOffset_bound_fixed_odds (t x : ℕ) :
    shiftedOffset t x ≤ 3^shortcutOddCount t x * 2^(t-shortcutOddCount t x) := by
  induction t generalizing x with
  | zero => simp [shiftedOffset, shortcutNumeratorOffset, shortcutOddCount]
  | succ t ih =>
    let y := runShortcut x
    let f := shortcutOddCount t y
    let C := shiftedOffset t y
    have hC : C ≤ 3^f * 2^(t-f) := ih y
    have hf : f≤t := shortcut_odd_count_le t y
    have hA : shortcutMultiplier t y=3^f := shortcutMultiplier_eq_pow_three t y
    have hshift : shiftedOffset (t+1) x = 2*C+(if x%2=0 then 0 else 3^f) := by
      simp only [shiftedOffset, shortcutNumeratorOffset, pow_succ (2:ℕ) t]
      rw [show runShortcut x=y by rfl,hA]
      dsimp [C,shiftedOffset]
      ring
    rw [hshift,shortcutOddCount,show runShortcut x=y by rfl]
    by_cases hx : x%2=0
    · simp only [if_pos hx,zero_add,add_zero]
      change 2*C ≤ 3^f * 2^(t+1-f)
      rw [show t+1-f=t-f+1 by omega,pow_succ]
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left 2 hC
    · simp only [if_neg hx]
      change 2*C+3^f ≤ 3^(1+f) * 2^(t+1-(1+f))
      rw [show 1+f=f+1 by omega,show t+1-(f+1)=t-f by omega,pow_succ]
      have hp : 1 ≤ (2:ℕ)^(t-f) := Nat.two_pow_pos _
      calc
        2*C+3^f ≤ 2*(3^f*2^(t-f))+3^f := Nat.add_le_add_right (Nat.mul_le_mul_left _ hC) _
        _ ≤ 2*(3^f*2^(t-f))+3^f*2^(t-f) :=
          Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (3^f) hp) _
        _ = _ := by ring

private theorem allOddShifted (t x : ℕ) (h : shortcutOddCount t x = t) :
    2^t*(runShortcut^[t] x+1)=3^t*(x+1) := by
  have hmult := shortcutMultiplier_eq_pow_three t x
  rw [h] at hmult
  have hC := (shortcut_numerator_offset_bound t x).2.2.2 hmult
  rw [shortcut_shifted_numerator, hmult, hC,Nat.mul_add,mul_one]

private theorem oneEvenShifted (a x : ℕ) (h : shortcutOddCount a x + 1 = a) :
    ∃ j<a, 2^a*(runShortcut^[a] x+1) =
      3^(a-1)*(x+1)+2^j*3^(a-1-j) := by
  induction a generalizing x with
  | zero => simp [shortcutOddCount] at h
  | succ a ih =>
    let y := runShortcut x
    have hf : 2^(a+1)*(runShortcut^[a+1] x+1) = 2*(2^a*(runShortcut^[a] y+1)) := by
      rw [Function.iterate_succ_apply,pow_succ]
      dsimp [y]
      ring
    rw [hf]
    by_cases hx : x%2=0
    · have ha : shortcutOddCount a y=a := by
        simp only [shortcutOddCount,if_pos hx,zero_add] at h
        exact Nat.add_right_cancel h
      have hy : 2*(y+1)=x+2 := by dsimp [y]; rw [runShortcut,if_pos hx]; omega
      refine ⟨0,by omega,?_⟩
      rw [allOddShifted _ _ ha,show a+1-1=a by omega, Nat.sub_zero,pow_zero,one_mul]
      calc
        _ = 3^a*(2*(y+1)) := by ring
        _ = _ := by rw [hy]; ring
    · have ha : shortcutOddCount a y + 1 = a := by
        simp only [shortcutOddCount,if_neg hx] at h
        change 1+shortcutOddCount a y+1=a+1 at h
        omega
      obtain ⟨j,hj,he⟩ := ih y ha
      have hy : 2*(y+1)=3*(x+1) := by
        dsimp [y]
        rw [runShortcut,if_neg hx]
        omega
      refine ⟨j+1,by omega,?_⟩
      rw [he,show a+1-1=a by omega,show a-(j+1)=a-1-j by omega,pow_succ (2:ℕ) j]
      have hpow : 3^(a-1)*3=3^a := by rw [←pow_succ,show a-1+1=a by omega]
      calc
        _ = 3^(a-1)*(2*(y+1))+(2^j*2)*3^(a-1-j) := by ring
        _ = _ := by rw [hy,←Nat.mul_assoc,hpow]

private theorem forced27_steps (n J : ℕ) (hJ : 5≤J) (h2 : 2^J ∣ 9*n+13) :
    n%32=27 ∧ ∀ a, 3≤a → a≤J →
      2^a*(runShortcut^[a] n+1)=3^(a-3)*(9*n+13) := by
  have h32 : 32 ∣ 9*n+13 :=
    (pow_dvd_pow 2 hJ).trans h2
  have hn : n%32=27 := by
    obtain ⟨m,hm⟩ := h32
    omega
  refine ⟨hn,?_⟩
  intro a ha haJ
  have h1 : runShortcut n = (3*n+1)/2 := by
    rw [runShortcut, if_neg (by omega)]
  have h12 : (runShortcut n)%2=1 := by rw [h1]; omega
  have h22 : (runShortcut^[2] n)%2=0 := by
    rw [show (2:ℕ)=1+1 by decide,Function.iterate_succ_apply',Function.iterate_one]
    rw [runShortcut,if_neg (by omega : runShortcut n%2≠0),h1]
    omega
  have hv : 8*(runShortcut^[3] n+1)= 9*n+13 := by
    rw [show (3:ℕ)=2+1 by decide,Function.iterate_succ_apply',runShortcut,if_pos h22]
    rw [show (2:ℕ)=1+1 by decide,Function.iterate_succ_apply',Function.iterate_one]
    rw [runShortcut,if_neg (by omega : runShortcut n%2≠0),h1]
    omega
  have hdiv : 2^(a-3) ∣ runShortcut^[3] n+1 := by
    have haDiv := (pow_dvd_pow 2 haJ).trans h2
    rw [←hv,show a=(a-3)+3 by omega,pow_add] at haDiv
    have hd : 2^(a-3)*8 ∣ 8*(runShortcut^[3] n+1) := by exact haDiv
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) (by simpa [Nat.mul_comm] using hd)
  have out := shortcut_odd_prefix_value _ (a-3) hdiv
  rw [show a=(a-3)+3 by omega, pow_add,Function.iterate_add_apply]
  calc
    _ = 8*(2^(a-3)*(runShortcut^[a-3] (runShortcut^[3] n)+1)) := by ring
    _ = 3^(a-3)*(8*(runShortcut^[3] n+1)) := by rw [out]; ring
    _ = _ := by rw [hv,show a-3+3-3=a-3 by omega]

private theorem pow3_forced27_not_dvd (a n : ℕ) (ha : 3≤a) :
    ¬ 3^(a-2) ∣ 3^(a-3)*(9*n+13) := by
  intro h
  rw [show a-2=(a-3)+1 by omega,pow_succ] at h
  have h3 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<(3:ℕ))) h
  have h3' : 3∣9*n+13 := h3
  omega

private theorem pow3_target_divisor (a : ℕ) (ha : 3≤a) :
    3^(a-1)=3^(a-3)*9 := by
  rw [show a-1=(a-3)+2 by omega,pow_add]
  rfl

private theorem oneEvenForced27_equal (a n v : ℕ) (ha : 3≤a)
    (hf : shortcutOddCount a v+1=a)
    (hs : 2^a*(runShortcut^[a] v+1)=3^(a-3)*(9*n+13)) :
    v=n := by
  obtain ⟨j,hj,he⟩ := oneEvenShifted a v hf
  rw [hs] at he
  have hmain (p : ℕ) (hp : p≤a-1) : 3^p ∣ 3^(a-1)*(v+1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 hp) _
  have hj2 : j=2 := by
    by_contra hn
    by_cases hs : j<2
    · have heD : 3^(a-2) ∣ 2^j*3^(a-1-j) :=
        dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
      exact pow3_forced27_not_dvd a n ha
        (he.symm ▸ dvd_add (hmain _ (by omega)) heD)
    · have hRight : 3^(a-3)∣3^(a-3)*(9*n+13) := dvd_mul_right _ _
      rw [he] at hRight
      have hd := (Nat.dvd_add_iff_right (hmain (a-3) (by omega))).mpr hRight
      have hplus : (a-1-j)+1≤a-3 := by omega
      have hred := (pow_dvd_pow 3 hplus).trans hd
      have hred' : 3^(a-1-j)*3∣3^(a-1-j)*2^j := by
        simpa [pow_succ, Nat.mul_comm] using hred
      have hbad : (3:ℕ)∣2^j := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hred'
      have hb : (3:ℕ)∣2 := Nat.prime_three.dvd_of_dvd_pow hbad
      exact (by decide : ¬(3:ℕ)∣2) hb
  rw [hj2,show a-1-2=a-3 by omega,pow3_target_divisor a ha] at he
  have big : 3^(a-3)*(9*n+13)=3^(a-3)*(9*v+13) := by
    calc
      _ = _ := he
      _ = _ := by ring
  have exact' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:ℕ))) big
  omega

private theorem twoPow_r_lt (m : ℕ) (hm : 2≤m) :
    9*2^m < 13*3^(m-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => decide
  | succ r ih =>
    have h1 : 2+(r+1)=(2+r)+1 := by omega
    have h2 : 2+r+1-1=(2+r-1)+1 := by omega
    have hih := ih (by omega)
    rw [h1,h2,pow_succ (2:ℕ),pow_succ (3:ℕ)]
    have hp : 0 < (3:ℕ)^(2+r-1) := Nat.pow_pos (by decide)
    omega
private theorem shortcut_multiplier_succ_last (l x : ℕ) :
    shortcutMultiplier (l+1) x = shortcutMultiplier l x *
      (if runShortcut^[l] x % 2 = 0 then 1 else 3) := by
  rw [shortcutMultiplier_eq_pow_three, shortcutMultiplier_eq_pow_three, shortcut_odd_count_add,
    pow_add]
  simp only [shortcutOddCount, add_zero]
  split <;> simp

private theorem shortcut_reverse_shadow_split (l k c u : ℕ)
    (hc : 0 < c) (hdiv : 3 ^ shortcutOddCount l k ∣ u)
    (h : runShortcut^[l] k = c + u) :
    ∃ d w : ℕ, 0 < d ∧ k = d + w ∧ runShortcut^[l] d = c ∧
      2 ^ l * u = shortcutMultiplier l d * w ∧
      (∀ n : ℕ, c * n < 2 * u → d * n < 2 * w) := by
  induction l generalizing c u with
  | zero =>
    refine ⟨c,u,hc,?_,?_,?_,fun _ hn => hn⟩
    · simpa using h
    · simp
    · simp [shortcutMultiplier, collatzShortcutAffinePair]
  | succ l ih =>
    let y := runShortcut^[l] k
    have hy : runShortcut y = c+u := by
      simpa only [Function.iterate_succ_apply'] using h
    have hcount : shortcutOddCount (l+1) k = shortcutOddCount l k +
        (if y%2=0 then 0 else 1) := by
      rw [shortcut_odd_count_add, shortcutOddCount, shortcutOddCount, add_zero]
    rw [hcount] at hdiv
    rcases shortcut_preimage_cases hy with he | ⟨_,ho⟩
    · rw [if_pos (by omega : y%2=0),add_zero] at hdiv
      have hnext : runShortcut^[l] k=2*c+2*u := by
        change y=2*c+2*u
        omega
      obtain ⟨d,w,hd,hkw,hwalk,hweight,hscale⟩ :=
        ih (2*c) (2*u) (by omega) (dvd_mul_of_dvd_right hdiv 2) hnext
      have hwalk' : runShortcut^[l+1] d = c := by
        rw [Function.iterate_succ_apply', hwalk, runShortcut, if_pos (by omega)]
        omega
      have hweight' : 2^(l+1)*u = shortcutMultiplier (l+1) d*w := by
        rw [shortcut_multiplier_succ_last, hwalk, if_pos (by omega), mul_one,
          ←hweight, pow_succ, mul_assoc]
      refine ⟨d,w,hd,hkw,hwalk',hweight',fun n hn => hscale n ?_⟩
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hn (by decide)
    · rw [if_neg (by omega : y%2≠0),pow_succ] at hdiv
      obtain ⟨v,hv⟩ := hdiv
      let p := 3 ^ shortcutOddCount l k
      have hu : u = 3*(p*v) := by rw [hv]; dsimp [p]; ring
      let c' := (2*c-1)/3
      let u' := 2*(p*v)
      have hc' : 3*c'+1 = 2*c := by dsimp [c']; omega
      have hc'pos : 0<c' := by omega
      have hnext : runShortcut^[l] k=c'+u' := by
        change y=c'+u'
        dsimp [u']
        omega
      have hdiv' : p ∣ u' := ⟨2*v,by dsimp [u']; ring⟩
      obtain ⟨d,w,hd,hkw,hwalk,hweight,hscale⟩ :=
        ih c' u' hc'pos hdiv' hnext
      have hwalk' : runShortcut^[l+1] d = c := by
        rw [Function.iterate_succ_apply', hwalk, runShortcut, if_neg (by omega)]
        omega
      have hweight' : 2^(l+1)*u = shortcutMultiplier (l+1) d*w := by
        rw [shortcut_multiplier_succ_last, hwalk, if_neg (by omega), hu, pow_succ]
        calc
          _ = 3*(2^l*u') := by dsimp [u']; ring
          _ = _ := by rw [hweight]; ring
      refine ⟨d,w,hd,hkw,hwalk',hweight',fun n hn => hscale n ?_⟩
      apply Nat.lt_of_mul_lt_mul_left (a:=3)
      calc
        3 * (c' * n) ≤ (2*c) * n := by
          rw [←mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        _ < 2*(2*u) := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hn (by decide)
        _ = 3*(2*u') := by dsimp [u']; rw [hu]; ring

private theorem shortcut_cycle_one_height (l : ℕ) : runShortcut^[l] 1 ≤ 2 := by
  have hcycle (t : ℕ) : runShortcut^[t] 1 = 1 ∨ runShortcut^[t] 1 = 2 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
  rcases hcycle l with h | h <;> omega

private theorem shortcut_reverse_shadow_positive_lower_bound (n l k c D : ℕ)
    (hD : 3 ≤ D) (hc : 0 < c) (hgap : c < 2 * D)
    (hdiv : 3 ^ shortcutOddCount l k ∣ D * n)
    (h : runShortcut^[l] k = c + D * n) : n ≤ k := by
  by_contra! hk
  have hn : 0<n := by omega
  have hgap' : c*n < 2*(D*n) := by
    rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hgap hn
  obtain ⟨d,w,hd,hkw,_,hweight,hscale⟩ := shortcut_reverse_shadow_split l k c (D*n) hc hdiv h
  have hw : w<n := by omega
  have hh : d*n<2*n :=
    (hscale n hgap').trans (Nat.mul_lt_mul_of_pos_left hw (by decide))
  have hdlt : d<2 := Nat.lt_of_mul_lt_mul_right hh
  have hd1 : d=1 := by omega
  rw [hd1] at hweight
  have hmul : shortcutMultiplier l 1 ≤ 2^(l+1) := by
    have hf := shortcut_numerator_identity l 1
    rw [mul_one] at hf
    rw [pow_succ]
    exact (Nat.le_add_right _ _).trans (hf.symm ▸
      Nat.mul_le_mul_left (2^l) (shortcut_cycle_one_height l))
  have hDn : D*n ≤ 2*w := by
    apply Nat.le_of_mul_le_mul_left (c:=2^l) _ (Nat.two_pow_pos _)
    rw [hweight, ←mul_assoc, ←pow_succ]
    exact Nat.mul_le_mul_right _ hmul
  have hthree := Nat.mul_le_mul_right n hD
  omega

private theorem forced27_preimage_shape (a n v : ℕ) (ha : 3≤a)
    (hs : 2^a*(runShortcut^[a] v+1)=3^(a-3)*(9*n+13)) :
    (shortcutOddCount a v+1=a ∧ v=n) ∨
    (2≤a-shortcutOddCount a v ∧ ∃ c : ℕ,
      0<c ∧ c<2*3^(a-shortcutOddCount a v-1) ∧
      v=c+3^(a-shortcutOddCount a v-1)*n) := by
  let f := shortcutOddCount a v
  let m := a-f
  let C := shiftedOffset a v
  have hf : f≤a := shortcut_odd_count_le a v
  have hsum : 3^f*v+C=3^(a-3)*(9*n+13) := by
    rw [←hs, shortcut_shifted_numerator, ←shiftedOffset, shortcutMultiplier_eq_pow_three]
  by_cases h0 : f=a
  · have q : 3^(a-2) ∣ 2^a*(runShortcut^[a] v+1) := by
      rw [allOddShifted a v h0]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    exact False.elim (pow3_forced27_not_dvd a n ha (hs ▸ q))
  by_cases h1 : f+1=a
  · exact Or.inl ⟨h1,oneEvenForced27_equal a n v ha h1 hs⟩
  have hm : 2≤m := by dsimp [m]; omega
  let D := 3^(m-1)
  have hD : 3^f*D=3^(a-1) := by
    dsimp [D]
    rw [←pow_add,show f+(m-1)=a-1 by dsimp [m]; omega]
  have hD9 : 3^f*D=3^(a-3)*9 := hD.trans (pow3_target_divisor a ha)
  have hoff := shiftedOffset_bound_fixed_odds a v
  change C≤3^f*2^m at hoff
  have hclt : C < 13*3^(a-3) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9)
    calc
      9*C ≤ 9*(3^f*2^m) := Nat.mul_le_mul_left _ hoff
      _ = 3^f*(9*2^m) := by ring
      _ < 3^f*(13*D) := Nat.mul_lt_mul_of_pos_left (twoPow_r_lt m hm) (Nat.pow_pos (by decide))
      _ = _ := by
        calc
          _ = 13*(3^f*D) := by ring
          _ = _ := by rw [hD9]; ring
  have hsum' : 3^f*v+C=3^f*(D*n)+13*3^(a-3) := by
    rw [hsum, ←Nat.mul_assoc, hD9]
    ring
  have hnv : D*n<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^f)
    omega
  let c := v-D*n
  have hc : 0<c := by dsimp [c]; omega
  have hv : v=c+D*n := (Nat.sub_add_cancel hnv.le).symm
  have hgap : c<2*D := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^f)
    rw [hv,Nat.mul_add] at hsum'
    have hh : 3^f*(2*D)=18*3^(a-3) := by
      calc
        _ = 2*(3^f*D) := by ring
        _ = _ := by rw [hD9]; ring
    rw [hh]
    have hp : 0<(3:ℕ)^(a-3) := Nat.pow_pos (by decide)
    omega
  exact Or.inr ⟨hm,c,hc,hgap,hv⟩

private theorem shortcut_power_halve (r k : ℕ) :
    runShortcut^[r] (2^r*k)=k ∧ shortcutOddCount r (2^r*k)=0 := by
  induction r with
  | zero => simp [shortcutOddCount]
  | succ r ih =>
    have hraw : 2^(r+1)*k=2*(2^r*k) := by rw [pow_succ]; ring
    have he : (2^(r+1)*k)%2=0 := by rw [hraw]; omega
    have hstep : runShortcut (2^(r+1)*k)=2^r*k := by
      rw [runShortcut,if_pos he,hraw]
      omega
    constructor
    · rw [Function.iterate_succ_apply,hstep,ih.1]
    · rw [shortcutOddCount,if_pos he,hstep,ih.2,add_zero]

private theorem twoPow_le_threePow_pred (r : ℕ) (hr : 3≤r) :
    2^r≤3^(r-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 3+(s+1)=(3+s)+1 by omega,show 3+s+1-1=(3+s-1)+1 by omega,
      pow_succ (2:ℕ),pow_succ (3:ℕ)]
    omega

private theorem shortcut_27_no_shorter_visitor (n J B a b k : ℕ)
    (hJ : 5≤J) (h2 : 2^J ∣ 9*n+13) (h3 : 3^B ∣ n) (ha : a≤J) (hb : b≤B)
    (hkn : k<n) : runShortcut^[a] n≠runShortcut^[b] k := by
  intro hmeet
  obtain ⟨hn,hforce⟩ := forced27_steps n J hJ h2
  by_cases small : a<3
  · have h2n : 2^2∣n+1 := by
      have hm : (n+1)%4=0 := by omega
      exact Nat.dvd_of_mod_eq_zero hm
    exact collatz_prescribed_odd_prefix_no_shorter_visitor n 2 B a b k h2n h3
      (by omega) (by omega) hkn hmeet
  have ha3 : 3≤a := by omega
  have eqn := hforce a ha3 ha
  by_cases hab : a≤b
  · let l := b-a
    let v := runShortcut^[l] k
    have eql : runShortcut^[a] v=runShortcut^[a] n := by
      dsimp [v]
      rw [←Function.iterate_add_apply,show a+l=b by dsimp [l]; omega]
      exact hmeet.symm
    have hs : 2^a*(runShortcut^[a] v+1)=3^(a-3)*(9*n+13) := by rw [eql,eqn]
    have hd : 3^shortcutOddCount l k∣n :=
      (pow_dvd_pow 3 ((shortcut_odd_count_le l k).trans (by dsimp [l]; omega : l≤B))).trans h3
    rcases forced27_preimage_shape a n v ha3 hs with ⟨_,he⟩ | ⟨hm,c,hc,hgap,he⟩
    · have hmin := shortcut_reverse_shadow_lower_bound n l k 0 n (Nat.le_refl n)
        (by omega) hd (by simpa using he)
      omega
    · let D := 3^(a-shortcutOddCount a v-1)
      have hD : 3≤D := by
        change (3:ℕ)^1≤3^(a-shortcutOddCount a v-1)
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hmin := shortcut_reverse_shadow_positive_lower_bound n l k c D hD hc hgap
        (dvd_mul_of_dvd_right hd D) he
      omega
  · let r := a-b
    let v := 2^r*k
    have hr : 1≤r := by dsimp [r]; omega
    have hav : a=b+r := by dsimp [r]; omega
    have hP : runShortcut^[r] v=k ∧ shortcutOddCount r v=0 := shortcut_power_halve r k
    have heq : runShortcut^[a] v=runShortcut^[b] k := by
      rw [hav,Function.iterate_add_apply,hP.1]
    have hs : 2^a*(runShortcut^[a] v+1)=3^(a-3)*(9*n+13) := by rw [heq,←hmeet,eqn]
    have hf : shortcutOddCount a v=shortcutOddCount b k := by
      rw [show a=r+b by omega,shortcut_odd_count_add,hP.1,hP.2,zero_add]
    rcases forced27_preimage_shape a n v ha3 hs with ⟨_,he⟩ | ⟨hm,c,hc,hgap,he⟩
    · have hv : v%2=0 := by
        dsimp [v]
        rw [show r=(r-1)+1 by omega,pow_succ]
        have hmul : 2^(r-1)*2*k=2*(2^(r-1)*k) := by ring
        rw [hmul]
        omega
      omega
    · let D := 3^(a-shortcutOddCount a v-1)
      have hCount : b-shortcutOddCount b k+r=a-shortcutOddCount a v := by
        rw [hf]
        have hle := shortcut_odd_count_le b k
        omega
      by_cases hp : 2^r≤D
      · have hi : v<2^r*n := Nat.mul_lt_mul_of_pos_left hkn (Nat.two_pow_pos _)
        have hh := Nat.mul_le_mul_right n hp
        change v=c+D*n at he
        omega
      · have hDr : 3^(r-1)≤D := by
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hrLt : r<3 := by
          by_contra! hh
          exact hp ((twoPow_le_threePow_pred r hh).trans hDr)
        have hrNot1 : r≠1 := by
          intro hh
          apply hp
          rw [hh]
          have h3D : 3≤D := by
            change (3:ℕ)^1≤3^(a-shortcutOddCount a v-1)
            exact Nat.pow_le_pow_right (by decide) (by omega)
          exact (by decide : (2:ℕ)^1≤3).trans h3D
        have hr2 : r=2 := by omega
        have hm2 : a-shortcutOddCount a v=2 := by
          by_contra hne
          have h9D : 9≤D := by
            change (3:ℕ)^2≤3^(a-shortcutOddCount a v-1)
            exact Nat.pow_le_pow_right (by decide) (by omega)
          apply hp
          rw [hr2]
          exact (by decide : (2:ℕ)^2≤9).trans h9D
        have happ : shortcutOddCount b k=b := by
          have hh := shortcut_odd_count_le b k
          omega
        have hDvd : 3^b∣2^b*(runShortcut^[b] k+1) := by
          rw [allOddShifted b k happ]
          exact dvd_mul_right _ _
        have hpowEq : 2^a=2^r * 2^b := by rw [←pow_add,show r+b=a by omega]
        have rhsDvd : 3^(a-2)∣3^(a-3)*(9*n+13) := by
          rw [←hs,heq,hpowEq,Nat.mul_assoc,show a-2=b by omega]
          exact dvd_mul_of_dvd_right hDvd _
        exact pow3_forced27_not_dvd a n ha3 rhsDvd

private theorem ordinary_27_no_shorter_visitor (n J B a b k : ℕ)
    (hJ : 5≤J) (h2 : 2^J∣9*n+13) (h3 : 3^B∣n)
    (ha : a+1≤J) (hb : b+1≤B) (hkn : k<n) :
    collatzStep^[a] n≠collatzStep^[b] k := by
  intro he
  obtain ⟨i,hi,hI⟩ := normalized_ordinary_iterate a n
  obtain ⟨j,hj,hJ'⟩ := normalized_ordinary_iterate b k
  exact shortcut_27_no_shorter_visitor n J B i j k hJ h2 h3 (hi.trans ha)
    (hj.trans hb) hkn (hI.symm.trans ((congrArg runShortcut he).trans hJ'))

/-- Take a positive CRT representative with ternary quotient at most the binary modulus.
Both simultaneous clocks can then be read off from the bit length of the start. -/
private theorem small_positive_27_CRT (j : ℕ) (hj : 5 ≤ j) :
    ∃ n : ℕ, 3 ^ j ≤ n ∧ n < 6 ^ j ∧ 2 ^ j ∣ 9 * n + 13 ∧ 3 ^ j ∣ n := by
  let m := 2 ^ j
  let p := 3 ^ (j + 2)
  let period := m * p
  have hcop : m.Coprime p := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have hperiod : 0 < period := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  obtain ⟨r, hr2, hr3⟩ := Nat.chineseRemainder hcop 0 13
  let s := r % period
  have hslt : s < period := Nat.mod_lt _ hperiod
  have hsr : Nat.ModEq period s r := by simp [s, Nat.ModEq]
  have hs2 : Nat.ModEq m s 0 := (hsr.of_dvd (dvd_mul_right m p)).trans hr2
  have hs3 : Nat.ModEq p s 13 := (hsr.of_dvd (dvd_mul_left p m)).trans hr3
  let y := if 13 ≤ s then s else s + period
  have hbigm : 32 ≤ m := by
    exact Nat.pow_le_pow_right Nat.zero_lt_two hj
  have hbig : 32 ≤ period :=
    hbigm.trans (Nat.le_mul_of_pos_right m (Nat.pow_pos (by decide)))
  have hylo : 13 ≤ y := by
    unfold y
    split <;> omega
  have hyhi : y < period + 13 := by
    unfold y
    split <;> omega
  have hys : Nat.ModEq period y s := by
    unfold y
    split <;> simp [Nat.ModEq]
  have hy2 : m ∣ y := Nat.modEq_zero_iff_dvd.mp ((hys.of_dvd (dvd_mul_right m p)).trans hs2)
  have hy3 : Nat.ModEq p y 13 := (hys.of_dvd (dvd_mul_left p m)).trans hs3
  have hypos : 13 < y := by
    by_contra! h
    have hyEq : y = 13 := by omega
    rw [hyEq] at hy2
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 13) (by omega)) hy2
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hylo).mp hy3.symm
  let n := 3 ^ j * q
  have hp9 : p = 9 * 3 ^ j := by dsimp [p]; rw [pow_add]; ring
  have hny : 9 * n + 13 = y := by
    have hh : y - 13 = 9 * n := by rw [hq, hp9, Nat.mul_assoc]
    omega
  have hqpos : 0 < q := by
    by_contra! h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hperiodEq : period = 9 * 6 ^ j := by
    dsimp [period, m]
    rw [hp9, show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    ring
  have hnlo : 3 ^ j ≤ n := Nat.le_mul_of_pos_right _ hqpos
  have hnhi : n < 6 ^ j := by rw [hperiodEq, ← hny] at hyhi; omega
  exact ⟨n, hnlo, hnhi, hny ▸ hy2, ⟨q, rfl⟩⟩

theorem solution (base N : ℕ) (hb : 6 ≤ base) :
    ∃ n : ℕ, N ≤ n ∧ 2310000 ≤ n ∧ n % 32 = 27 ∧
      (n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7) ∧
      (∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n)) ∧
      n % 81 ≠ 10 ∧ n % 9216 ≠ 1563 ∧
      (∀ k a b : ℕ, k < n → a ≤ Nat.log base n → b ≤ Nat.log base n →
        collatzStep^[a] n ≠ collatzStep^[b] k) ∧
      (∀ K ≤ Nat.log base n, syracuseAffineCertificate K (n % 2 ^ K) = false) := by
  let bound := max N 2310000
  let j := max 129 (Nat.log 3 bound + 1)
  have hj129 : 129 ≤ j := le_max_left _ _
  have hj : 5 ≤ j := by omega
  obtain ⟨n, hnlo, hnhi, h2, h3⟩ := small_positive_27_CRT j hj
  have hnpos : 0 < n := (Nat.pow_pos (by decide)).trans_le hnlo
  have hsize : bound ≤ n := by
    have hc := Nat.lt_pow_succ_log_self (by decide : 1 < (3 : ℕ)) bound
    have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
      (show Nat.log 3 bound + 1 ≤ j from le_max_right _ _)
    exact (hc.trans_le (hp.trans hnlo)).le
  have hlog : Nat.log base n < j :=
    (Nat.log_lt_iff_lt_pow (by omega : 1 < base) hnpos.ne').mpr
      (hnhi.trans_le (Nat.pow_le_pow_left hb j))
  have hclass := (forced27_steps n j hj h2).1
  have h3Small := (pow_dvd_pow 3 (show 17 ≤ j by omega)).trans h3
  have h9 : n % 9 = 0 :=
    Nat.mod_eq_zero_of_dvd ((show 9 ∣ 3 ^ 17 by decide).trans h3Small)
  have h81 : n % 81 = 0 :=
    Nat.mod_eq_zero_of_dvd ((show 81 ∣ 3 ^ 17 by decide).trans h3Small)
  have h9216 : n % 9216 ≠ 1563 := by
    intro bad
    have h := Nat.mod_mod_of_dvd n (by decide : 9 ∣ 9216)
    rw [bad, h9] at h
    contradiction
  have hclock (k a b : ℕ) (hk : k < n) (ha : a ≤ Nat.log base n)
      (hb' : b ≤ Nat.log base n) : collatzStep^[a] n ≠ collatzStep^[b] k :=
    ordinary_27_no_shorter_visitor n j j a b k hj h2 h3 (by omega) (by omega) hk
  have hpreimage (t : ℕ) (ht : t ≤ 128) : n ≤ collatzMinPreimage 16 (collatzStep^[t] n) := by
    apply min_preimage_lower_bound
    intro k s hs he
    by_contra! hk
    exact ordinary_27_no_shorter_visitor n j j t s k hj h2 h3 (by omega) (by omega) hk he.symm
  have hrejected (K : ℕ) (hK : K ≤ Nat.log base n) :
      syracuseAffineCertificate K (n % 2 ^ K) = false := by
    by_cases hKlarge : 5 ≤ K
    · have hD : 2 ^ K ∣ 9 * n + 13 := (pow_dvd_pow 2 (by omega)).trans h2
      have hM : n % 2 ^ K ≡ n [MOD 2 ^ K] := by simp [Nat.ModEq]
      have hX := ((hM.mul_left 9).add_right 13).trans (Nat.modEq_zero_iff_dvd.mpr hD)
      exact syracuse_affine_rejects_forced_27_growing_prefix K (n % 2 ^ K) hKlarge
        (Nat.modEq_zero_iff_dvd.mp hX)
    · have hD : 2 ^ K ∣ 2 ^ 5 := pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd n hD, show (2 : ℕ) ^ 5 = 32 by decide, hclass]
      have hCases : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by omega
      rcases hCases with h | h | h | h | h <;> subst K <;> decide
  exact ⟨n, (le_max_left _ _).trans hsize, (le_max_right _ _).trans hsize,
    hclass, Or.inl h9, hpreimage, by omega, h9216, hclock, hrejected⟩
