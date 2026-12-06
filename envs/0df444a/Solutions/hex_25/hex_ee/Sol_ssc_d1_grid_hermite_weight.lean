-- Prove2me | solution 1 for ssc_d1_grid_hermite_weight
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.760082+00:00
-- url     : https://prove2.me/submissions/fbaa8d7c-92c4-400c-8818-c5f563aeaf74

import Definitions.hex_44.hex_b0.Def_SscDyadic
import Theorems.hex_12.hex_ca.Thm_ssc_d1_grid_valuation
import Theorems.hex_9d.hex_34.Thm_ssc_d1_grid_shells
import Theorems.hex_78.hex_a6.Thm_ssc_d1_hermite_loss
import Mathlib.Tactic.FieldSimp
private theorem pairedLevels {a : ℕ} (t q : Ssc.D1.Grid a) (ht : t ≠ 0) (hq : q ≠ 0)
    (hne : t ≠ q) :
    min (Ssc.D1.gridLevel q) (Ssc.D1.gridLevel (t-q)) ≤ Ssc.D1.gridLevel t ∧
    (Ssc.D1.gridLevel q ≠ Ssc.D1.gridLevel (t-q) →
      Ssc.D1.gridLevel t = min (Ssc.D1.gridLevel q) (Ssc.D1.gridLevel (t-q))) := by
  let y : ℤ := (t.val:ℤ)-q.val
  have ylift : (y : Ssc.D1.Grid a) = t-q := by simp [y]
  have yn : y ≠ 0 := by
    intro e
    exact sub_ne_zero.mpr hne (by simpa [e] using ylift.symm)
  have tn : (t.val:ℚ) ≠ 0 := by exact_mod_cast (ZMod.val_eq_zero t).not.mpr ht
  have qn : (q.val:ℚ) ≠ 0 := by exact_mod_cast (ZMod.val_eq_zero q).not.mpr hq
  have yn' : (y:ℚ) ≠ 0 := by exact_mod_cast yn
  have sum : (q.val:ℚ)+y = t.val := by dsimp [y]; push_cast; ring
  have qt : padicValRat 2 (q.val:ℚ) = (Ssc.D1.gridLevel q : ℤ) := by rw [padicValRat.of_nat]; rfl
  have tt : padicValRat 2 (t.val:ℚ) = (Ssc.D1.gridLevel t : ℤ) := by rw [padicValRat.of_nat]; rfl
  have yt : padicValRat 2 (y:ℚ) = (Ssc.D1.gridLevel (t-q):ℤ) := by
    rw [padicValRat.of_int, (ssc_d1_grid_valuation _ (sub_ne_zero.mpr hne) _ ylift).1]
  have nzsum : (q.val:ℚ)+y ≠ 0 := fun eq => tn (sum.symm.trans eq)
  constructor
  · have h := padicValRat.min_le_padicValRat_add (p:=2) nzsum
    rw [sum,tt,qt,yt] at h
    exact_mod_cast h
  · intro diff
    have neq : padicValRat 2 (q.val:ℚ) ≠ padicValRat 2 (y:ℚ) := by
      rw [qt,yt]; exact_mod_cast diff
    have h := padicValRat.add_eq_min nzsum qn yn' neq
    rw [sum,tt,qt,yt] at h
    exact_mod_cast h

private theorem valProduct {ι : Type} (S : Finset ι) (f : ι → ℚ) (nz : ∀ i ∈ S, f i ≠ 0) :
    padicValRat 2 (S.prod f) = S.sum (fun i => padicValRat 2 (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have rest : ∀ j ∈ S, f j ≠ 0 := fun j hj => nz j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (nz _ (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr rest), ih rest]
private theorem valuationOfWeight {a : ℕ} (t : Ssc.D1.Grid a) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (u h : ℕ) :
    padicValRat 2 (Ssc.D1.gridWeight rep u h t) =
      ((Finset.univ.erase 0).erase t).sum (fun q =>
        ((h*(u-Ssc.D1.gridLevel q):ℕ):ℤ) *
          ((Ssc.D1.gridLevel q:ℤ)-(Ssc.D1.gridLevel (t-q):ℤ))) := by
  classical
  let S := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  have denom (q : Ssc.D1.Grid a) (hq : q ∈ S) : rep t - rep q ≠ 0 := by
    intro eq
    have e := congrArg (fun i : ℤ => (i:Ssc.D1.Grid a)) (sub_eq_zero.mp eq)
    rw [lift,lift] at e
    exact (Finset.mem_erase.mp hq).1 e.symm
  have num (q : Ssc.D1.Grid a) (hq : q ∈ S) : rep q ≠ 0 := by
    intro eq
    have qnz := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    exact qnz (by simpa [eq] using (lift q).symm)
  unfold Ssc.D1.gridWeight
  rw [valProduct]
  · apply Finset.sum_congr rfl
    intro q hq
    have hn : (rep q:ℚ) ≠ 0 := by exact_mod_cast num q hq
    have hd : (rep t:ℚ)-(rep q:ℚ) ≠ 0 := by exact_mod_cast denom q hq
    have qnz := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have diff := (Finset.mem_erase.mp hq).1.symm
    have dl : ((rep t - rep q : ℤ):Ssc.D1.Grid a) = t-q := by simp [lift]
    rw [padicValRat.pow, padicValRat.div (neg_ne_zero.mpr hn) hd, padicValRat.neg,
      ← Int.cast_sub, padicValRat.of_int, padicValRat.of_int,
      (ssc_d1_grid_valuation _ qnz _ (lift q)).1, (ssc_d1_grid_valuation _ (sub_ne_zero.mpr diff) _ dl).1]
  · intro q hq
    have hn : (rep q:ℚ) ≠ 0 := by exact_mod_cast num q hq
    have hd : (rep t:ℚ)-(rep q:ℚ) ≠ 0 := by exact_mod_cast denom q hq
    exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hn) hd)

private theorem reflectSum {a : ℕ} (t : Ssc.D1.Grid a) (f : Ssc.D1.Grid a → ℚ) :
    ((Finset.univ.erase 0).erase t).sum (fun q => f (t-q)) = ((Finset.univ.erase 0).erase t).sum f := by
  classical
  let S := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  have lives {q : Ssc.D1.Grid a} (hq : q ∈ S) : t-q ∈ S := by
    obtain ⟨ne,rest⟩ := Finset.mem_erase.mp hq
    have nz := (Finset.mem_erase.mp rest).1
    exact Finset.mem_erase.mpr ⟨fun e => nz (sub_eq_self.mp e),
      Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ne.symm,Finset.mem_univ _⟩⟩
  apply Finset.sum_bij (fun q _ => t-q)
  · exact fun _ h => lives h
  · exact fun _ _ _ _ h => sub_right_inj.mp h
  · exact fun q h => ⟨t-q,lives h,sub_sub_cancel t q⟩
  · intros; rfl
private theorem groupByLevel {a : ℕ} (t : Ssc.D1.Grid a) (ht : t ≠ 0) (w : ℕ → ℚ) :
    let i := Ssc.D1.gridLevel t
    ((Finset.univ.erase 0).erase t).sum (fun q => w (Ssc.D1.gridLevel q) *
      ((Ssc.D1.gridLevel q:ℚ)-(Ssc.D1.gridLevel (t-q):ℚ))) =
    (Finset.range (a-i)).sum (fun k => (2:ℚ)^(a-(i+(k+1))) *
      ((k+1:ℕ):ℚ) * (w (i+(k+1))-w i)) := by
  classical
  let i := Ssc.D1.gridLevel t
  let nz := Finset.univ.erase (0:Ssc.D1.Grid a)
  let S := nz.erase t
  let F := fun q : Ssc.D1.Grid a => w (Ssc.D1.gridLevel q)*
    ((Ssc.D1.gridLevel q:ℚ)-(Ssc.D1.gridLevel (t-q):ℚ))
  let H := fun j : ℕ => if i<j then ((j:ℚ)-i)*(w j-w i) else 0
  let G := fun q : Ssc.D1.Grid a => H (Ssc.D1.gridLevel q)
  have balance (q : Ssc.D1.Grid a) (hq : q ∈ S) : F q + F (t-q) = G q + G (t-q) := by
    obtain ⟨different,hn⟩ := Finset.mem_erase.mp hq
    have pair := pairedLevels t q ht (Finset.mem_erase.mp hn).1 different.symm
    let v := Ssc.D1.gridLevel q
    let b := Ssc.D1.gridLevel (t-q)
    change min v b ≤ i ∧ (v ≠ b → i = min v b) at pair
    dsimp only [F,G]
    rw [sub_sub_cancel]
    change w v*((v:ℚ)-b)+w b*((b:ℚ)-v) = H v+H b
    rcases lt_trichotomy v b with h|h|h
    · have eq := (pair.2 h.ne).trans (min_eq_left h.le)
      dsimp [H]
      rw [eq, if_neg (lt_irrefl _), if_pos h]
      ring
    · have le : v ≤ i := by simpa [h] using pair.1
      dsimp [H]
      rw [← h,if_neg (not_lt.mpr le)]
      ring
    · have eq := (pair.2 h.ne').trans (min_eq_right h.le)
      dsimp [H]
      rw [eq, if_pos h, if_neg (lt_irrefl _)]
      ring
  have equal : S.sum F = S.sum G := by
    have sums := Finset.sum_congr (s₁:=S) rfl balance
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, reflectSum t F, reflectSum t G] at sums
    linarith
  have gt : G t = 0 := by simp [G,H,i]
  have erase : S.sum G = nz.sum G := by
    have add := Finset.sum_erase_add nz G (Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩)
    simpa [gt,S] using add
  let level := fun k : ℕ => i+(k+1)
  let coeff := fun k : ℕ => ((k+1:ℕ):ℚ)*(w (level k)-w i)
  let strata := Finset.range (a-i)
  have expand (q : Ssc.D1.Grid a) (hq : q ∈ nz) : G q = strata.sum (fun k =>
      if Ssc.D1.gridLevel q = level k then coeff k else 0) := by
    have bound := (ssc_d1_grid_valuation q (Finset.mem_erase.mp hq).1 (q.val:ℤ) (by simp)).2
    by_cases high : i < Ssc.D1.gridLevel q
    · let k := Ssc.D1.gridLevel q-i-1
      have eq : Ssc.D1.gridLevel q = level k := by dsimp [level,k]; omega
      have member : k ∈ strata := Finset.mem_range.mpr (by dsimp [k]; omega)
      rw [Finset.sum_eq_single k]
      · dsimp only [G,H]
        rw [if_pos high,if_pos eq,eq]
        simp [coeff,level]
      · intro j _ diff
        exact if_neg (fun e => diff (by dsimp [level] at eq e; omega))
      · exact fun h => (h member).elim
    · dsimp only [G,H]
      rw [if_neg high]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply if_neg
      dsimp [level]
      omega
  change S.sum F = _
  rw [equal,erase,Finset.sum_congr rfl expand,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have bound : level k ≤ a := by
    have small := Finset.mem_range.mp hk
    dsimp [level]; omega
  have count := ssc_d1_grid_shells a (level k) bound
  rw [← Finset.sum_filter]
  change (Ssc.D1.gridShell a (level k)).sum (fun _ => coeff k) = _
  simp [count,nsmul_eq_mul,coeff,level,i,mul_assoc]

theorem solution {a : ℕ} (t : Ssc.D1.Grid a) (ht : t ≠ 0) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (u h : ℕ) :
    padicNorm 2 (Ssc.D1.gridWeight rep u h t) ≤
      (2:ℚ)^(6*h*2^(a-Ssc.D1.gridLevel t)) := by
  let i := Ssc.D1.gridLevel t
  let D := 2^(a-i)
  let w := fun j : ℕ => (h:ℚ)*((u-j:ℕ):ℚ)
  let S := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  let E := Ssc.D1.gridWeight rep u h t
  have integral : ((padicValRat 2 E:ℤ):ℚ) =
      S.sum (fun q => w (Ssc.D1.gridLevel q)*((Ssc.D1.gridLevel q:ℚ)-(Ssc.D1.gridLevel (t-q):ℚ))) := by
    dsimp only [E]
    rw [valuationOfWeight t rep lift u h, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp [w]
  have shape := groupByLevel t ht w
  have formula : ((padicValRat 2 E:ℤ):ℚ) = (D:ℚ)*(Finset.range (a-i)).sum (fun k =>
      ((k+1:ℕ):ℚ)/(2:ℚ)^(k+1) *
        ((h:ℚ)*((u-(i+(k+1)):ℕ):ℚ)-(h:ℚ)*((u-i:ℕ):ℚ))) := by
    rw [integral, shape, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have room := Finset.mem_range.mp hk
    change k < a-i at room
    have num : a-(i+(k+1))+(k+1) = a-i := by omega
    have powEq : (D:ℚ) = 2^(a-(i+(k+1)))*(2:ℚ)^(k+1) := by
      dsimp [D]; push_cast; rw [← pow_add,num]
    change (2:ℚ)^(a-(i+(k+1)))*((k+1:ℕ):ℚ)*(w (i+(k+1))-w i) =
      (D:ℚ)*(((k+1:ℕ):ℚ)/(2:ℚ)^(k+1)*(w (i+(k+1))-w i))
    rw [powEq]
    field_simp
  have loss := ssc_d1_hermite_loss u i (a-i) h D
  rw [← formula] at loss
  have limit : -(6*(D:ℤ)*(h:ℤ)) ≤ padicValRat 2 E := by exact_mod_cast loss
  by_cases zero : E=0
  · change padicNorm 2 E ≤ _
    rw [zero,padicNorm.zero]
    positivity
  · change padicNorm 2 E ≤ (2:ℚ)^(6*h*D)
    rw [padicNorm.eq_zpow_of_nonzero zero, ← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℚ))
    push_cast
    linarith
