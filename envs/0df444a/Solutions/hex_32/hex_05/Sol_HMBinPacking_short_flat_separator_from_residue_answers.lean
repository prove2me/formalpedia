-- Prove2me | solution 1 for HMBinPacking.short_flat_separator_from_residue_answers
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:57:34.573002+00:00
-- url     : https://prove2.me/submissions/cd0f9284-ed35-4ee1-8474-480a3bb74606

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles

open HMBinPacking Finset
open ExponomialAssortment.FPTAS (encodeNat encodeInt encodeRat)

/-! The cone inequalities and sparse dot-product identity follow the public proofs of
HMBinPacking.cone_separation_from_one_residue_answer and HMBinPacking.rational_strong_separation_answers.
The encoding estimates here control the complete dense output and the normalized queries. -/

namespace PackingSeparation

private theorem natLength (a : ℕ) : (encodeNat a).length = 2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega

private theorem encLength (a : ℚ) : enc a = 2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [enc,encodeRat,encodeInt,natLength]; omega

private theorem vecLength {n : ℕ} (f : Fin n → ℚ) : (encVec f).length = ∑ i, enc (f i) := by
  simp [encVec,enc,List.sum_ofFn,Function.comp_def]

private theorem component {n : ℕ} (f : Fin n → ℚ) (i : Fin n) : enc (f i) ≤ (encVec f).length := by
  rw [vecLength]
  exact Finset.single_le_sum (f := fun j => enc (f j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem sizeMul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem encMul (a b : ℚ) : enc (a*b) ≤ enc a + enc b := by
  have hg : 0 < (a.num * b.num).natAbs.gcd (a.den*b.den) :=
    Nat.gcd_pos_of_pos_right _ (Nat.mul_pos a.den_pos b.den_pos)
  have hnum := congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd a b)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hnum
  have hn : (a*b).num.natAbs ≤ a.num.natAbs*b.num.natAbs := by
    rw [hnum]; apply Nat.le_mul_of_pos_right; simpa only [Int.natAbs_mul] using hg
  have hd : (a*b).den ≤ a.den*b.den := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  have h₁ := (Nat.size_le_size hn).trans (sizeMul _ _)
  have h₂ := (Nat.size_le_size hd).trans (sizeMul _ _)
  simp only [encLength]; omega

private theorem encDiv (a b : ℚ) (hb : 0 < b) : enc (a/b) ≤ enc a + enc b := by
  have hn : 0 < b.num := Rat.num_pos.mpr hb
  have h : enc b⁻¹ = enc b := by
    simp [encLength,Rat.num_inv,Rat.den_inv,Int.sign_eq_one_of_pos hn,hn.ne']
    <;> omega
  simpa only [div_eq_mul_inv,h] using encMul a b⁻¹

private theorem encNeg (a : ℚ) : enc (-a) = enc a := by simp [encLength]
private theorem encNatCast (a : ℕ) : enc (a : ℚ) = (encodeNat a).length + 4 := by
  simp [encLength,natLength,Nat.size_one] <;> omega

private def col (I : Instance) (r : Fin I.d → Fin I.d) (j : Fin (I.d+1)) : Fin (D I) :=
  finProdFinEquiv (j,finFunctionFinEquiv r)

private theorem dimLe (I : Instance) : I.d ≤ D I := by
  exact (Nat.le_succ I.d).trans (Nat.le_mul_of_pos_right _ (pow_pos I.d_pos _))

private theorem fieldSize (I : Instance) :
    (encodeNat I.B).length ≤ inputLength I ∧ (encodeNat I.b).length ≤ inputLength I ∧
    ∀ i, (encodeNat (I.a i)).length ≤ inputLength I := by
  have hv : (encodeNatVec I.a).length = ∑ i, (encodeNat (I.a i)).length := by
    simp [encodeNatVec,List.sum_ofFn,Function.comp_def]
  unfold inputLength encodeInstance
  simp only [List.length_append]
  refine ⟨by omega,by omega,fun i => ?_⟩
  have h : (encodeNat (I.a i)).length ≤ ∑ j, (encodeNat (I.a j)).length :=
    Finset.single_le_sum (f := fun j => (encodeNat (I.a j)).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

private theorem lengthThree (I : Instance) : 3 ≤ inputLength I := by
  simp only [inputLength,encodeInstance,List.length_append,natLength]
  omega

private theorem queryLength (I : Instance) (y : Fin (D I) → ℚ) (r : Fin I.d → Fin I.d)
    (ht : 0 < y (col I r (Fin.last I.d))) :
    (encVec (fun i => y (col I r (Fin.castSucc i)) / y (col I r (Fin.last I.d)))).length ≤
      I.d * (2 * (encVec y).length) := by
  rw [vecLength]
  calc
    _ ≤ ∑ _i : Fin I.d, 2*(encVec y).length := Finset.sum_le_sum fun i _ =>
      (encDiv _ _ ht).trans (by have := component y (col I r (Fin.castSucc i))
                                have := component y (col I r (Fin.last I.d))
                                omega)
    _ = _ := by simp

private theorem sparseLen {n : ℕ} {J : Type} [Fintype J] (g : J → Fin n) (hg : Function.Injective g)
    (v : J → ℚ) (C : ℕ) (h₀ : enc 0 ≤ C) (hv : ∀ i, enc (v i) ≤ C) :
    (encVec (fun i => ∑ j, if g j = i then v j else 0)).length ≤ n*C := by
  classical
  rw [vecLength]
  calc
    _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => by
      by_cases hi : ∃ j, g j = i
      · obtain ⟨j,rfl⟩ := hi
        simpa only [hg.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hv j
      · have hn : ∀ j, g j ≠ i := fun j h => hi ⟨j,h⟩
        simpa [hn] using h₀
    _ = _ := by simp


private lemma boundConfig (I : Instance) (r : Fin I.d → Fin I.d) (x : Fin I.d → ℝ)
    (hx : x ∈ Pr I r) (i) : 0 ≤ x i ∧ x i ≤ I.B := by
  let Q : Set (Fin I.d → ℝ) := {v | 0 ≤ v i ∧ v i ≤ I.B}
  have hf : zCast '' Sr I r ⊆ Q := by
    rintro _ ⟨v,⟨⟨hpos,hcap⟩,_⟩,rfl⟩
    have hh := Finset.single_le_sum (f := fun j => (I.s j:ℤ)*v j)
      (fun j (_ : j ∈ univ) => mul_nonneg (by positivity) (hpos j)) (Finset.mem_univ i)
    have hsi : (1:ℤ) ≤ I.s i := by exact_mod_cast I.s_pos i
    have hu : v i ≤ I.B := le_trans (by simpa using mul_le_mul_of_nonneg_right hsi (hpos i)) (hh.trans hcap)
    change 0 ≤ ((v i:ℤ):ℝ) ∧ ((v i:ℤ):ℝ) ≤ I.B
    exact ⟨by exact_mod_cast hpos i,by exact_mod_cast hu⟩
  apply convexHull_min hf _ hx
  intro a ha b hb x y hxp hyp he
  change 0 ≤ x*a i + y*b i ∧ x*a i + y*b i ≤ I.B
  constructor
  · exact add_nonneg (mul_nonneg hxp ha.1) (mul_nonneg hyp hb.1)
  · have h1 := mul_le_mul_of_nonneg_left ha.2 hxp
    have h2 := mul_le_mul_of_nonneg_left hb.2 hyp
    nlinarith [congrArg (fun t : ℝ => t * (I.B:ℝ)) he]

private theorem coneBound (I : Instance) (r : Fin I.d → Fin I.d)
    (z : Fin I.d → ℚ) (t : ℚ) (C : ℕ) (hseven : 7 ≤ C) (hB : enc (I.B : ℚ) ≤ C)
    (oracle : 0 < t → ∃ w : List Bool, IsSepAnswer (Pr I r) (fun i => z i / t) w ∧ w.length ≤ C) :
    (qCast z, (t:ℝ)) ∈ Cr I r ∨
    ∃ (u : Fin I.d → ℚ) (a : ℚ),
      (∀ i, enc (u i) ≤ C) ∧ enc a ≤ C ∧
      (∀ b ∈ Cr I r, (∑ i, (u i : ℝ) * b.1 i) + (a:ℝ) * b.2 ≤ 0) ∧
      0 < (∑ i, (u i : ℝ) * (z i:ℝ)) + (a:ℝ) * (t:ℝ) := by
  classical
  have ez : enc 0 ≤ C := (by decide : enc 0 ≤ 7).trans hseven
  have eo : enc 1 ≤ C := (by decide : enc 1 ≤ 7).trans hseven
  have em : enc (-1) ≤ C := (by decide : enc (-1) ≤ 7).trans hseven
  let dot (u : Fin I.d → ℚ) (x : Fin I.d → ℝ) := ∑ i, (u i : ℝ)*x i
  have liftineq (u : Fin I.d → ℚ) (a : ℚ) (hu : ∀ x ∈ Pr I r, dot u x + a ≤ 0) :
      ∀ b ∈ Cr I r, dot u b.1 + (a:ℝ)*b.2 ≤ 0 := by
    rintro b (hb | ⟨x,hx,n,hn,rfl⟩)
    · have h0 : b = (0,0) := hb
      subst b; simp [dot]
    · change (∑ i, (u i : ℝ) * (n * x i)) + (a:ℝ)*n ≤ 0
      have hh : (∑ i, (u i : ℝ) * (n * x i)) = n * dot u x := by
        dsimp [dot]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
        intro j _; ring
      rw [hh]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le (hu x hx)]
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · right
    refine ⟨0,-1,fun _ => ez,em,liftineq _ _ (by simp [dot]),?_⟩
    simp; exact_mod_cast hneg
  · by_cases h : ∀ i,z i = 0
    · left
      left; simp [show qCast z = 0 by ext i; simp [qCast,h]]
    push Not at h
    obtain ⟨j,hj⟩ := h
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · right
      let u : Fin I.d → ℚ := fun i => if i=j then -1 else 0
      have eqd (x) : dot u x = -x j := by
        dsimp [dot]
        rw [Finset.sum_eq_single j]
        · simp [u]
        · intro i _ hij; simp [u,hij]
        · simp
      refine ⟨u,0,fun i => by by_cases h : i=j <;> simp [u,h,ez,em],ez,liftineq _ _ (fun x hx => by rw [eqd]; simpa using (boundConfig I r x hx j).1),?_⟩
      change 0 < dot u (qCast z) + _; rw [eqd]; simp [qCast]; exact_mod_cast hneg
    · right
      let u : Fin I.d → ℚ := fun i => if i=j then 1 else 0
      have eqd (x) : dot u x = x j := by
        dsimp [dot]
        rw [Finset.sum_eq_single j]
        · simp [u]
        · intro i _ hij; simp [u,hij]
        · simp
      refine ⟨u,-I.B,fun i => by by_cases h : i=j <;> simp [u,h,ez,eo],by simpa [encNeg] using hB,liftineq _ _ (fun x hx => by rw [eqd]; simp; linarith [(boundConfig I r x hx j).2]),?_⟩
      change 0 < dot u (qCast z) + _; rw [eqd]; simp [qCast]; exact_mod_cast hpos
  · let y (i) := z i / t
    have tr : (0:ℝ) < t := by exact_mod_cast hpos
    have he : (t:ℝ) • qCast y = qCast z := by
      ext i; simp [Pi.smul_apply,qCast,y,mul_div_cancel₀ _ tr.ne']
    obtain ⟨w,hw,hlen⟩ := oracle hpos
    change IsSepAnswer (Pr I r) y w at hw
    rcases hw with ⟨_,hy⟩ | ⟨u,a,rfl,hall,hbad⟩
    · left; right; exact ⟨qCast y,hy,t,tr,Prod.ext he.symm rfl⟩
    · right
      change (encVec u ++ encodeRat a).length + 1 ≤ C at hlen
      rw [List.length_append] at hlen
      change (encVec u).length + enc a + 1 ≤ C at hlen
      refine ⟨u,-a,fun i => (component u i).trans (by omega),by rw [encNeg]; omega,liftineq _ _ (fun x hx => by simp; linarith [hall x hx]),?_⟩
      have hdr : dot u (qCast z) = (t:ℝ) * dot u (qCast y) := by
        rw [← he]; simp only [dot, Finset.mul_sum]; apply Finset.sum_congr rfl;intro i _
        simp only [Pi.smul_apply,smul_eq_mul]; ring
      change 0 < dot u (qCast z) + _
      rw [hdr]; push_cast
      change (a:ℝ) < dot u (qCast y) at hbad
      nlinarith [mul_pos tr (sub_pos.mpr hbad)]

private lemma sparseEval {n : ℕ} {J : Type} [Fintype J] (g : J → Fin n) (v : J → ℚ)
    (x : Fin n → ℝ) :
    ∑ i, ((∑ j, if g j = i then v j else 0 : ℚ) : ℝ)*x i =
      ∑ j, (v j : ℝ)*x (g j) := by
  classical
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (g j)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp


private theorem flatBound (e : ℕ) :
    ∃ c : ℕ, ∀ (I : Instance) (y : Fin (D I) → ℚ),
      (∀ r : Fin I.d → Fin I.d,
        let t := y (finProdFinEquiv (Fin.last I.d,finFunctionFinEquiv r))
        let v := fun i : Fin I.d => y (finProdFinEquiv (Fin.castSucc i,finFunctionFinEquiv r)) / t
        0 < t → ∃ w, IsSepAnswer (Pr I r) v w ∧ w.length ≤ (I.d + inputLength I + (encVec v).length)^e) →
      ∃ w, IsSepAnswer (KFlat I) y w ∧ w.length ≤ (D I + inputLength I + (encVec y).length)^c := by
  refine ⟨3*e+5,?_⟩
  intro I y horacle
  classical
  let H := D I + inputLength I + (encVec y).length
  let C := H^(3*e+3)
  have hd := dimLe I
  have hL := lengthThree I
  have hH : 3 ≤ H := by dsimp [H]; omega
  have hD : D I ≤ H := by dsimp [H]; omega
  have hsize : I.d + inputLength I ≤ H := by dsimp [H]; omega
  have hEll : (encVec y).length ≤ H := by dsimp [H]; omega
  have hC : H^3 ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hseven : 7 ≤ C := (by decide : 7 ≤ 3^3).trans ((Nat.pow_le_pow_left hH 3).trans hC)
  have hzero : enc 0 ≤ C := (by decide : enc 0 ≤ 7).trans hseven
  have hone : enc 1 ≤ C := (by decide : enc 1 ≤ 7).trans hseven
  have hneg : enc (-1) ≤ C := (by decide : enc (-1) ≤ 7).trans hseven
  have hsmall (a : ℕ) (ha : (encodeNat a).length ≤ inputLength I) : enc (a : ℚ) ≤ C := by
    rw [encNatCast]
    have hbody : inputLength I ≤ H := by omega
    calc
      _ ≤ H+4 := by omega
      _ ≤ H^2 := by nlinarith [Nat.mul_le_mul_left H hH]
      _ ≤ H^3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hC
  have hword {z : Fin (D I) → ℚ} {a : ℚ} (hv : (encVec z).length ≤ (D I)*C) (ha : enc a ≤ C) :
      (false :: (encVec z ++ encodeRat a)).length ≤ H^(3*e+5) := by
    change (encVec z ++ encodeRat a).length+1 ≤ _
    rw [List.length_append]
    change (encVec z).length + enc a + 1 ≤ _
    have hprod : (D I)*C ≤ H*C := Nat.mul_le_mul_right C hD
    calc
      _ ≤ H*C + C + 1 := by omega
      _ ≤ (H+2)*C := by nlinarith
      _ ≤ H^2*C := Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left H hH])
      _ = _ := by dsimp [C]; rw [← pow_add]; congr 1 <;> omega
  let Y := qCast y
  let Q := KFlat I
  by_cases hS : ∃ (v : Fin (D I) → ℚ) (a : ℚ),
      (∀ x ∈ Q, ∑ i, (v i : ℝ)*x i ≤ (a:ℝ)) ∧ (a:ℝ) < ∑ i, (v i:ℝ)*Y i ∧
      (false :: (encVec v ++ encodeRat a)).length ≤ H^(3*e+5)
  · obtain ⟨v,a,hv,ha,hw⟩ := hS
    exact ⟨_, Or.inr ⟨v,a,rfl,hv,ha⟩,hw⟩
  have test {J : Type} [Fintype J] (g : J → Fin (D I)) (hg : Function.Injective g)
      (v : J → ℚ) (hv : ∀ j, enc (v j) ≤ C) (a : ℚ) (ha : enc a ≤ C)
      (bound : ∀ x ∈ Q, ∑ j, (v j : ℝ)*x (g j) ≤ (a:ℝ)) :
      ∑ j, (v j : ℝ)*Y (g j) ≤ (a:ℝ) := by
    by_contra! bad
    apply hS
    exact ⟨fun i => ∑ j, if g j = i then v j else 0, a,
      fun x hx => (sparseEval g v x).le.trans (bound x hx), (sparseEval g v Y).symm ▸ bad,
      hword (sparseLen g hg v C hzero hv) ha⟩
  have sumEq {J : Type} [Fintype J] (g : J → Fin (D I)) (hg : Function.Injective g)
      (a : ℚ) (ha : enc a ≤ C) (bound : ∀ x ∈ Q, ∑ j, x (g j) = (a:ℝ)) :
      ∑ j, Y (g j) = (a:ℝ) := by
    apply le_antisymm
    · simpa using test g hg (fun _ => 1) (fun _ => hone) a ha (by intros x hx; simpa using (bound x hx).le)
    · have h := test g hg (fun _ => -1) (fun _ => hneg) (-a) (by simpa [encNeg] using ha)
        (by intros x hx; simp [bound x hx])
      simpa using h
  have box (i : Fin (D I)) (a : ℕ) (ha : enc (a:ℚ) ≤ C)
      (bound : ∀ x ∈ Q, 0 ≤ x i ∧ x i ≤ a) : 0 ≤ Y i ∧ Y i ≤ a := by
    have hi : Function.Injective (fun _ : Unit => i) := fun _ _ _ => Subsingleton.elim _ _
    have hlo := test (fun _ : Unit => i) hi (fun _ => -1) (fun _ => hneg) 0 hzero
      (by intros x hx; simpa using (bound x hx).1)
    have hup := test (fun _ : Unit => i) hi (fun _ => 1) (fun _ => hone) a ha
      (by intros x hx; simpa using (bound x hx).2)
    exact ⟨by simpa using hlo,by simpa using hup⟩
  have injr (j : Fin (I.d+1)) : Function.Injective (fun r => col I r j) := fun r s h =>
    finFunctionFinEquiv.injective (congrArg Prod.snd (finProdFinEquiv.injective h))
  have injj (r : Fin I.d → Fin I.d) : Function.Injective (col I r) := fun j k h =>
    congrArg Prod.fst (finProdFinEquiv.injective h)
  have hf := fieldSize I
  refine ⟨[true], Or.inl ⟨rfl,?_⟩, Nat.one_le_pow _ _ (by omega)⟩
  change unflatten I Y ∈ KSet I
  refine ⟨?_,?_,?_,?_,?_⟩
  · funext i
    simp only [Finset.sum_apply]
    exact sumEq (fun r => col I r (Fin.castSucc i)) (injr _) (I.a i) (hsmall _ (hf.2.2 i)) (by
      intro x hx; simpa [unflatten,col] using congrFun hx.1 i)
  · exact sumEq (fun r => col I r (Fin.last I.d)) (injr _) (I.b) (hsmall _ hf.2.1)
      (fun x hx => by exact_mod_cast hx.2.1)
  · intro r; exact box (col I r (Fin.last I.d)) I.b (hsmall _ hf.2.1) (fun x hx => hx.2.2.1 r)
  · intro r i; exact box (col I r (Fin.castSucc i)) (I.a i) (hsmall _ (hf.2.2 i)) (fun x hx => hx.2.2.2.1 r i)
  · intro r
    let z : Fin I.d → ℚ := fun i => y (col I r (Fin.castSucc i))
    let t := y (col I r (Fin.last I.d))
    have short (ht : 0 < t) :
        ∃ w, IsSepAnswer (Pr I r) (fun i => z i/t) w ∧ w.length ≤ C := by
      obtain ⟨w,hw,hc⟩ := horacle r ht
      have hv : (encVec (fun i => z i/t)).length ≤ I.d*(2*(encVec y).length) := queryLength I y r ht
      have hsq : I.d*(2*(encVec y).length) ≤ H*(2*H) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 hEll)
      have hthree : I.d + inputLength I + (encVec (fun i => z i/t)).length ≤ H^3 := by
        calc
          _ ≤ H + H*(2*H) := Nat.add_le_add hsize (hv.trans hsq)
          _ ≤ 3*H^2 := by nlinarith [Nat.mul_le_mul_left H hH]
          _ ≤ H^3 := by nlinarith [Nat.mul_le_mul_right (H^2) hH]
      refine ⟨w,hw,hc.trans ((Nat.pow_le_pow_left hthree e).trans ?_)⟩
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rcases coneBound I r z t C hseven (hsmall _ hf.1) short with h | ⟨u,a,hu,ha,hvalid,hbad⟩
    · exact h
    · let v : Fin (I.d+1) → ℚ := Fin.lastCases a u
      have hlen : ∀ j, enc (v j) ≤ C := Fin.lastCases (by simpa [v] using ha) (fun i => by simpa [v] using hu i)
      have ev (x : Fin (D I) → ℝ) : ∑ j, (v j:ℝ)*x (col I r j) =
          (∑ i, (u i:ℝ) * x (col I r (Fin.castSucc i))) + (a:ℝ)*x (col I r (Fin.last I.d)) := by
        rw [Fin.sum_univ_castSucc]; simp [v]
      have bad := test (col I r) (injj r) v hlen 0 hzero
        (by intro x hx; rw [ev]; simpa [col,unflatten] using hvalid _ (hx.2.2.2.2 r))
      rw [ev,Rat.cast_zero] at bad
      exact False.elim (not_lt_of_ge bad hbad)

end PackingSeparation

theorem solution (e : ℕ) :
    ∃ c : ℕ, ∀ (I : Instance) (y : Fin (D I) → ℚ),
      (∀ r : Fin I.d → Fin I.d,
        let t := y (finProdFinEquiv (Fin.last I.d,finFunctionFinEquiv r))
        let v := fun i : Fin I.d => y (finProdFinEquiv (Fin.castSucc i,finFunctionFinEquiv r)) / t
        0 < t → ∃ w, IsSepAnswer (Pr I r) v w ∧ w.length ≤ (I.d + inputLength I + (encVec v).length)^e) →
      ∃ w, IsSepAnswer (KFlat I) y w ∧ w.length ≤ (D I + inputLength I + (encVec y).length)^c := PackingSeparation.flatBound e
