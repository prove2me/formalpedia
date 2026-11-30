-- Prove2me | solution 1 for CSOffTheGrid.system_matrix_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T09:23:11.47218+00:00
-- url     : https://prove2.me/submissions/16575dc4-a5ec-4a93-9947-cf2e9b910f61

import Mathlib
import Definitions.hex_aa.hex_5a.Def_CSOffTheGrid_Basic

section
namespace AetherFejer
theorem diff_fiber (n : ℕ) (k : ℤ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => (p.1.val : ℤ)-p.2.val = k)).card =
       n-k.natAbs := by
  classical
  let F := Finset.univ.filter (fun p : Fin n × Fin n => (p.1.val : ℤ)-p.2.val = k)
  let J := Finset.Ico (max 0 (-k)) (min (n:ℤ) ((n:ℤ)-k))
  change F.card = _
  have e : F.card = J.card := by
    apply Finset.card_bij (fun (p : Fin n × Fin n) _ => (p.2.val : ℤ))
    · rintro ⟨i,j⟩ hp
      have h := (Finset.mem_filter.mp hp).2
      change (i.val:ℤ)-j.val = k at h
      change (j.val:ℤ) ∈ Finset.Ico _ _
      rw [Finset.mem_Ico,max_le_iff,lt_min_iff]
      have hi := i.isLt
      have hj := j.isLt
      omega
    · rintro ⟨i,j⟩ hp ⟨i',j'⟩ hp' he
      have h := (Finset.mem_filter.mp hp).2
      have h' := (Finset.mem_filter.mp hp').2
      change (i.val:ℤ)-j.val=k at h
      change (i'.val:ℤ)-j'.val=k at h'
      change (j.val:ℤ)=j'.val at he
      have h1 : i = i' := Fin.ext (by omega)
      have h2 : j = j' := Fin.ext (by omega)
      exact Prod.ext h1 h2
    · intro j hj
      have h := Finset.mem_Ico.mp hj
      change max 0 (-k) ≤ j ∧ j < min (n:ℤ) ((n:ℤ)-k) at h
      rw [max_le_iff,lt_min_iff] at h
      let i' : Fin n := ⟨(j+k).toNat,by omega⟩
      let j' : Fin n := ⟨j.toNat,by omega⟩
      refine ⟨(i',j'),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · change (((j+k).toNat:ℕ):ℤ)-(j.toNat:ℤ)=k
        omega
      · change (j.toNat:ℤ)=j
        omega
  rw [e]
  dsimp [J]
  rw [Int.card_Ico]
  cases k with
  | ofNat k => simp [Int.natAbs] <;> omega
  | negSucc k => simp [Int.natAbs] <;> omega

theorem triangular_sum (n : ℕ) (F : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(n:ℤ)) n, ((n-k.natAbs:ℕ):ℂ)*F k =
      ∑ x : Fin n × Fin n, F ((x.1.val:ℤ)-x.2.val) := by
  classical
  let J := Finset.Icc (-(n:ℤ)) n
  let L (x : Fin n × Fin n) : ℤ := x.1.val - (x.2.val:ℤ)
  have hL x : L x ∈ J := by
    have a := x.1.isLt
    have b := x.2.isLt
    apply Finset.mem_Icc.mpr
    dsimp [L]; omega
  calc
    _ = ∑ k ∈ J, ∑ x ∈ Finset.univ.filter (fun x => L x = k), F (L x) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← diff_fiber]
      calc
        _ = ∑ _x ∈ Finset.univ.filter (fun x => L x = k), F k := by simp [nsmul_eq_mul,L]
        _ = _ := Finset.sum_congr rfl fun i hi => congrArg F (Finset.mem_filter.mp hi).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun x _ => hL x) _
end AetherFejer

open Complex Finset
namespace AetherFejer
noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
theorem wave_norm (x : ℝ) : ‖wave x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]
theorem wave_trig (x : ℝ) : wave x = (Real.cos x:ℂ) + (Real.sin x:ℂ)*I := by
  rw [wave,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
theorem wave_neg (x : ℝ) : wave (-x) = starRingEnd ℂ (wave x) := by
  simp only [wave_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]; ring
theorem wave_nat (x : ℝ) (n : ℕ) : wave ((n:ℝ)*x) = (wave x)^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

theorem chord (x : ℝ) : ‖wave (2*x)-1‖ = 2*|Real.sin x| := by
  have id : wave (2*x)-1 = wave x * (2*(Real.sin x:ℂ)*I) := by
    have e : wave x * wave (-x) = 1 := by rw [← wave_add];simp [wave]
    have h : wave x - wave (-x) = 2*(Real.sin x:ℂ)*I := by
      rw [wave_trig,wave_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
      ring
    rw [← h,mul_sub, e,← wave_add]
    ring_nf
  rw [id,norm_mul,wave_norm,one_mul,norm_mul,Complex.norm_I,mul_one,norm_mul]
  rw [Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem geometric_norm {x : ℝ} (hx : Real.sin x ≠ 0) (M : ℕ) :
    ‖∑ a : Fin M, wave ((a.val:ℝ)*(2*x))‖ = |Real.sin (M*x) / Real.sin x| := by
  have nz : wave (2*x) ≠ 1 := by
    intro h
    have z:=chord x
    rw [h,sub_self,norm_zero] at z
    have := abs_pos.mpr hx
    linarith
  simp_rw [wave_nat]
  rw [Fin.sum_univ_eq_sum_range (fun a => (wave (2*x))^a),geom_sum_eq nz,norm_div, ← wave_nat]
  rw [show (M:ℝ)*(2*x)=2*((M:ℝ)*x) by ring, chord,chord,abs_div]
  ring
end AetherFejer
namespace AetherFejer
open CSOffTheGrid

theorem diff_wave_sum (M : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((M-k.natAbs : ℕ) : ℂ)*wave ((k:ℝ)*x) =
      ((‖∑ i : Fin M, wave ((i.val:ℝ)*x)‖ : ℝ) : ℂ)^2 := by
  rw [triangular_sum]
  let A (i : Fin M) := wave ((i.val:ℝ)*x)
  have h (p : Fin M × Fin M) :
      wave ((((p.1.val:ℤ)-p.2.val:ℤ):ℝ)*x) = A p.1 * starRingEnd ℂ (A p.2) := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]
    change wave _ = wave _ * starRingEnd ℂ (wave _)
    rw [sub_eq_add_neg,wave_add,wave_neg]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← map_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem spectral_formula (M : ℕ) (hM : 0 < M) (f : ℝ) (hf : Real.sin (Real.pi*f) ≠ 0) :
    kerBarDeriv M 0 f = ((Real.sin (M*(Real.pi*f)) / ((M:ℝ)*Real.sin (Real.pi*f)) : ℝ):ℂ)^4 := by
  classical
  let x := -(2*(Real.pi*f))
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  let W (k : ℤ) : ℝ := 1 - |(k:ℝ)/M|
  let a (k : ℤ) : ℂ := (W k:ℂ)*wave ((k:ℝ)*x)
  let u := -(Real.pi*f)
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : Real.sin u ≠ 0 := by simpa [u] using hf
  have hmass : ∑ k ∈ S, a k =
      (((|Real.sin (M*u)/Real.sin u|:ℝ):ℂ)^2)/(M:ℂ) := by
    apply (eq_div_iff hMc).2
    rw [Finset.sum_mul]
    have hw (k : ℤ) (hk : k ∈ S) : W k * (M:ℝ) = ((M-k.natAbs : ℕ):ℝ) := by
      have h := Finset.mem_Icc.mp hk
      change -(M:ℤ) ≤ k ∧ k ≤ M at h
      have hh : k.natAbs ≤ M := by omega
      rw [Nat.cast_sub hh, Nat.cast_natAbs, Int.cast_abs]
      simp only [W,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (M:ℝ) by positivity)]
      field_simp
    calc
      _ = ∑ k ∈ S, ((M-k.natAbs:ℕ):ℂ)*wave ((k:ℝ)*x) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : (W k:ℂ)*(M:ℂ) = ((M-k.natAbs:ℕ):ℂ) := by exact_mod_cast hw k hk
        simp only [a]; rw [mul_right_comm, h]
      _ = _ := by
        rw [diff_wave_sum,show x=2*u by dsimp [x,u]; ring,geometric_norm hu]
  let R (j : ℤ) := Finset.Icc (max (j-M) (-(M : ℤ))) (min (j+M) (M : ℤ))
  have hconv (F : ℤ → ℤ → ℂ) :
      (∑ j ∈ symJ M, ∑ k ∈ R j, F k (j-k)) =
        ∑ k ∈ S, ∑ l ∈ S, F k l := by
    rw [Finset.sum_sigma', ← Finset.sum_product']
    apply Finset.sum_nbij' (fun a => (a.2, a.1-a.2)) (fun b => ⟨b.1+b.2,b.1⟩)
    · rintro ⟨j,k⟩ h
      simp only [Finset.mem_sigma, R, symJ, Finset.mem_Icc, max_le_iff, le_min_iff] at h
      simp only [Finset.mem_product, S, Finset.mem_Icc]
      omega
    · rintro ⟨k,l⟩ h
      simp only [Finset.mem_product, S, Finset.mem_Icc] at h
      simp only [Finset.mem_sigma, R, symJ, Finset.mem_Icc, max_le_iff, le_min_iff]
      omega
    · rintro ⟨j,k⟩ _
      simp
    · rintro ⟨k,l⟩ _
      simp
    · rintro ⟨j,k⟩ _
      rfl
  have ht (j : ℤ) : (gM M j:ℂ)*wave ((j:ℝ)*x) =
      (1/(M:ℂ))*∑ k ∈ R j, a k * a (j-k) := by
    simp only [gM,R,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_sum,mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [a,W,Int.cast_sub,sub_div]
    rw [mul_mul_mul_comm,← wave_add,← add_mul,add_sub_cancel]
  have he (j : ℤ) : Complex.exp (-(((2*Real.pi*f*(j:ℝ):ℝ):ℂ)*Complex.I)) = wave ((j:ℝ)*x) := by
    unfold wave x
    congr 1
    push_cast
    ring
  simp only [kerBarDeriv,pow_zero,one_mul,he,ht,← Finset.mul_sum,hconv (fun k l => a k * a l)]
  simp only [← Finset.mul_sum,← Finset.sum_mul,hmass]
  simp only [u,mul_neg,Real.sin_neg,neg_div_neg_eq]
  rw [← Complex.ofReal_pow]
  push_cast
  have ha (t : ℝ) : ((|t|:ℝ):ℂ)^2 = (t:ℂ)^2 := by exact_mod_cast sq_abs t
  rw [ha]
  push_cast
  ring
end AetherFejer

noncomputable section
namespace AetherFejer
open CSOffTheGrid
theorem hasDeriv_ker (M l : ℕ) (t : ℝ) :
    HasDerivAt (kerBarDeriv M l) (kerBarDeriv M (l+1) t) t := by
  let w (j : ℤ) := -2*(Real.pi:ℂ)*Complex.I*(j:ℂ)
  let E (j : ℤ) (x : ℝ) := Complex.exp (w j*(x:ℂ))
  have hd (j : ℤ) : HasDerivAt (E j) (w j * E j t) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (w j)).cexp
    simpa [E,mul_comm] using h
  have he (l : ℕ) : kerBarDeriv M l = fun x => (1/(M:ℂ)) *
      ∑ j ∈ symJ M, (w j ^ l * (gM M j:ℂ)) * E j x := by
    funext x
    unfold kerBarDeriv
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold E w
    congr 2
    push_cast
    ring
  rw [he,he]
  have h := (HasDerivAt.fun_sum (u := symJ M) (fun j _ => (hd j).const_mul ((w j)^l*(gM M j:ℂ)))).const_mul (1/(M:ℂ))
  have sumEq : (∑ i ∈ symJ M, w i ^ l * (gM M i:ℂ) * (w i * E i t)) =
      ∑ i ∈ symJ M, w i ^ (l+1) * (gM M i:ℂ) * E i t := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [sumEq] at h
  exact h

end AetherFejer
namespace AetherPacking
noncomputable def centered (x : ℝ) : ℝ := x - (round x : ℤ)
end AetherPacking
open scoped BigOperators

namespace AetherPacking
theorem side_sum {ι : Type*} (T : Finset ι) (x : ι → ℝ) (cap : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ cap j) (hx : ∀ i ∈ T, 0 ≤ x i)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|)
    (C : ℝ) (bound : ∀ N, ∑ j ∈ Finset.range N, cap j ≤ C) :
    ∑ i ∈ T, cap ⌊x i⌋₊ ≤ C := by
  classical
  let bin (i : ι) := ⌊x i⌋₊
  have inject : ∀ i ∈ T, ∀ j ∈ T, bin i = bin j → i = j := by
    intro i hi j hj he
    by_contra hne
    have s := sep i hi j hj hne
    have li := Nat.floor_le (hx i hi)
    have lj := Nat.floor_le (hx j hj)
    have ui := Nat.lt_floor_add_one (x i)
    have uj := Nat.lt_floor_add_one (x j)
    change ⌊x i⌋₊ = ⌊x j⌋₊ at he
    rw [he] at li ui
    exact (not_lt_of_ge s) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let N := T.sup bin + 1
  have inc : T.image bin ⊆ Finset.range N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  calc
    _ = ∑ j ∈ T.image bin, cap j := (Finset.sum_image (fun i hi j hj h => inject i hi j hj h)).symm
    _ ≤ ∑ j ∈ Finset.range N, cap j := Finset.sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => hc j)
    _ ≤ C := bound N

theorem circle_row_sum {ι : Type*} (T : Finset ι) (x : ι → ℝ) (cap : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ cap j) (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|)
    (C : ℝ) (bound : ∀ N, ∑ j ∈ Finset.range N, cap j ≤ C) :
    ∑ i ∈ T, cap ⌊|x i|⌋₊ ≤ 2*C := by
  classical
  let S := T.filter fun i => 0 ≤ x i
  let U := T.filter fun i => ¬ 0 ≤ x i
  have pos := side_sum S x cap hc (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi j hj => sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1) C bound
  have neg := side_sum U (fun i => -x i) cap hc
    (fun i hi => neg_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hi).2))
    (fun i hi j hj h => by
      change 1 ≤ |-x i - -x j|
      rw [show -x i - -x j = -(x i-x j) by ring, abs_neg]
      exact sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h) C bound
  have p : ∑ i ∈ S, cap ⌊|x i|⌋₊ = ∑ i ∈ S, cap ⌊x i⌋₊ :=
    Finset.sum_congr rfl (fun i hi => by rw [abs_of_nonneg (Finset.mem_filter.mp hi).2])
  have n : ∑ i ∈ U, cap ⌊|x i|⌋₊ = ∑ i ∈ U, cap ⌊-x i⌋₊ :=
    Finset.sum_congr rfl (fun i hi => by rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)])
  have combined := Finset.sum_filter_add_sum_filter_not T (fun i => 0 ≤ x i) (fun i => cap ⌊|x i|⌋₊)
  change _ + _ = _ at combined
  rw [← combined]
  change (∑ i ∈ S, _) + (∑ i ∈ U, _) ≤ _
  rw [p,n]
  linarith
end AetherPacking

namespace AetherFejer
open CSOffTheGrid
theorem scalar_tail (z : ℝ) (hz : 0 < z) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/(z+j+1)^4) ≤ 1/(3*z^3)-1/(3*(z+N)^3) := by
  clear * - hz
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have pos : 0 < z + N := by positivity
    have step (y : ℝ) (hy : 0 < y) :
        1/(y+1)^4 ≤ 1/(3*y^3) - 1/(3*(y+1)^3) := by
      field_simp
      linarith only [hy,sq_nonneg y,pow_pos hy 3]
    rw [← add_assoc]; linarith only [ih,step (z+N) pos]

noncomputable def rowCap (n : ℕ) : ℝ := if n=0 then 0 else 2/((n:ℝ)+1)^4
theorem rowCap_sum (N : ℕ) : ∑ j ∈ Finset.range N, rowCap j ≤ 0.175 := by
  let cap := rowCap
  have h (n : ℕ) : 0 ≤ cap n := by dsimp [cap,rowCap];split_ifs <;> positivity
  have small : ∑ j ∈ Finset.range 4, cap j = 2/2^4+2/3^4+2/4^4 := by
    norm_num [cap,rowCap,Finset.sum_range_succ]
  by_cases hn : N ≤ 4
  · have hi := Finset.sum_le_sum_of_subset_of_nonneg (f := cap) (Finset.range_mono hn) (fun j _ _ => h j)
    linarith [small]
  let n := N-4
  have en : N = 4+n := by dsimp [n];omega
  rw [en,Finset.sum_range_add]
  change ∑ j ∈ Finset.range 4, cap j + ∑ j ∈ Finset.range n, cap (4+j) ≤ _
  rw [small]
  have eq (j : ℕ) : cap (4+j) = 2 * (1/(4+(j:ℝ)+1)^4) := by
    simp [cap,rowCap,Nat.cast_add];ring
  simp_rw [eq,← Finset.mul_sum]
  have tt := scalar_tail 4 (by norm_num) n
  have pos : 0 ≤ 1/(3*(4+(n:ℝ))^3) := by positivity
  linarith

theorem packed_indexed {s M : ℕ} (hM : 0 < M) (f : Fin s → ℝ) (hs : IsSeparated f (1/(M:ℝ)))
    (t : Fin s) (F : Fin s → ℝ) (hF : ∀ i, i ≠ t →
      F i ≤ rowCap ⌊|(M:ℝ)*AetherPacking.centered (f i-f t)|⌋₊) :
    ∑ i ∈ Finset.univ.erase t, F i ≤ 0.35 := by
  classical
  let g i := (M:ℝ)*AetherPacking.centered (f i-f t)
  have hh : (0:ℝ) < M := by exact_mod_cast hM
  have sep (i j : Fin s) (ne : i ≠ j) : 1 ≤ |g i-g j| := by
    have near := round_le (f i-f j) (round (f i-f t)-round (f j-f t))
    have l := (hs i j ne).trans near
    have z : 1/(M:ℝ) ≤ |AetherPacking.centered (f i-f t)-AetherPacking.centered (f j-f t)| := by
      have e : AetherPacking.centered (f i-f t)-AetherPacking.centered (f j-f t) = (f i-f j)-(((round (f i-f t)-round (f j-f t) : ℤ):ℝ)) := by
        simp only [AetherPacking.centered, Int.cast_sub]
        ring
      rw [e];exact l
    dsimp [g];rw [← mul_sub,abs_mul,abs_of_pos hh,mul_comm]
    exact (div_le_iff₀ hh).mp z
  have cap_nonneg n : 0 ≤ rowCap n := by dsimp [rowCap];split_ifs <;> positivity
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase t, rowCap ⌊|g i|⌋₊ :=
      Finset.sum_le_sum (fun i hi => hF i (Finset.ne_of_mem_erase hi))
    _ ≤ 2*0.175 := AetherPacking.circle_row_sum _ g rowCap cap_nonneg (fun i _ j _ => sep i j) 0.175 rowCap_sum
    _ = _ := by norm_num
end AetherFejer
namespace AetherFejerSigned
noncomputable def den (m y : ℝ) := m*Real.sin (y/m)
noncomputable def base (m y : ℝ) := Real.sin y^4 / den m y^4
noncomputable def numer (y : ℝ) := Real.sin y^4
noncomputable def n1 (y : ℝ) := 4*Real.sin y^3*Real.cos y
noncomputable def n2 (y : ℝ) := Real.sin y^2*(12-16*Real.sin y^2)
noncomputable def aCoeff (m y : ℝ) := Real.cos (y/m)/den m y
noncomputable def firstNum (m y : ℝ) := n1 y - 4*aCoeff m y*numer y
noncomputable def secondNum (m y : ℝ) := n2 y - 8*aCoeff m y*n1 y +
  (20*(aCoeff m y)^2+4/m^2)*numer y

theorem den_diff {m : ℝ} (hm : m ≠ 0) (y : ℝ) : HasDerivAt (den m) (Real.cos (y/m)) y := by
  have h := (((hasDerivAt_id y).div_const m).sin.const_mul m)
  apply h.congr_deriv
  simp only [id_eq]
  field_simp [hm]
theorem num_diff (y : ℝ) : HasDerivAt numer (n1 y) y := by
  change HasDerivAt (Real.sin ^ 4) _ _
  apply ((Real.hasDerivAt_sin y).pow 4).congr_deriv
  norm_num [n1]
theorem n1_diff (y : ℝ) : HasDerivAt n1 (n2 y) y := by
  have h := (((Real.hasDerivAt_sin y).pow 3).const_mul 4).mul (Real.hasDerivAt_cos y)
  have eq : n2 y = 4 * (3*Real.sin y^(3-1)*Real.cos y)*Real.cos y + 4*Real.sin y^3*(-Real.sin y) := by
    dsimp [n2];nlinarith only [congrArg (fun u:ℝ => 12*Real.sin y^2*u) (Real.sin_sq_add_cos_sq y)]
  apply h.congr_deriv
  rw [eq]
  norm_num
theorem a_diff {m y : ℝ} (hm : m ≠ 0) (hd : den m y ≠ 0) :
    HasDerivAt (aCoeff m) (-(aCoeff m y)^2-1/m^2) y := by
  have h := (((hasDerivAt_id y).div_const m).cos).div (den_diff hm y) hd
  apply h.congr_deriv
  have hs : Real.sin (y/m) ≠ 0 := fun hz => hd (by simp [den,hz])
  dsimp [aCoeff,den]
  field_simp [hm, hs] <;> ring

theorem base_diff {m y : ℝ} (hm : m ≠ 0) (hd : den m y ≠ 0) :
    HasDerivAt (base m) (firstNum m y/den m y^4) y := by
  have h := (num_diff y).div ((den_diff hm y).pow 4) (pow_ne_zero 4 hd)
  apply h.congr_deriv
  simp only [firstNum,aCoeff,Pi.pow_apply]
  field_simp
  ring

theorem d1_diff {m y : ℝ} (hm : m ≠ 0) (hd : den m y ≠ 0) :
    HasDerivAt (deriv (base m)) (secondNum m y/den m y^4) y := by
  have loc : deriv (base m) =ᶠ[nhds y] (fun z => firstNum m z/den m z^4) := by
    filter_upwards [(den_diff hm y).continuousAt.eventually_ne hd] with z hz using (base_diff hm hz).deriv
  have df := (n1_diff y).sub (((a_diff hm hd).const_mul 4).mul (num_diff y))
  have h := df.div ((den_diff hm y).pow 4) (pow_ne_zero 4 hd)
  apply HasDerivAt.congr_of_eventuallyEq _ loc
  apply h.congr_deriv
  simp only [secondNum,aCoeff,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp
  ring
end AetherFejerSigned
namespace AetherShell

theorem geometry {u m U : ℝ} (hu : 1 ≤ u) (hm : 2*u ≤ m) (hU : 0 < U) (hUu : U ≤ u) :
    let x := Real.pi*u/m
    let D := m*Real.sin x
    2*u ≤ D ∧ 0 ≤ Real.cos x/D ∧ Real.cos x/D ≤ 1/(3*U) ∧
    1/m^2 ≤ 1/(4*U^2) := by
  let x := Real.pi*u/m
  change 2*u ≤ m*Real.sin x ∧ _
  have hp := Real.pi_pos
  have mu : 0 < m := by linarith
  have pu : 0 < u := by linarith
  have hx : 0 < x := div_pos (mul_pos hp pu) mu
  have xle : x ≤ Real.pi/2 := by
    apply (div_le_iff₀ mu).2
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hm)]
  have xs : x*m = Real.pi*u := div_mul_cancel₀ _ mu.ne'
  have hD : 2*u ≤ m*Real.sin x := by
    have h := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx.le xle) mu.le
    calc 2*u = m*(2/Real.pi*x) := by dsimp [x]; field_simp <;> ring
         _ ≤ _ := h
  have hD0 : 0 < m*Real.sin x := by linarith
  have hc := Real.cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,xle⟩)
  have hxc : x*Real.cos x ≤ Real.sin x := by
    rcases xle.lt_or_eq with lt|eq
    · have h := Real.le_tan hx.le lt
      rw [Real.tan_eq_sin_div_cos] at h
      exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith,lt⟩)).mp h
    · simp [eq]
  refine ⟨hD,div_nonneg hc hD0.le,?_,?_⟩
  · apply (div_le_div_iff₀ hD0 (by positivity : 0 < 3*U)).2
    have hpi : 3*U ≤ Real.pi*u := by nlinarith only [Real.pi_gt_three, hUu,mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) pu.le]
    have hb := mul_le_mul_of_nonneg_left hpi hc
    have h := mul_le_mul_of_nonneg_left hxc mu.le
    calc Real.cos x*(3*U) ≤ Real.cos x*(Real.pi*u) := hb
         _ = m*(x*Real.cos x) := by rw [← xs];ring
         _ ≤ _ := by linarith only [h]
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_nonneg (show 0 ≤ m-2*U by linarith) (show 0 ≤ m+2*U by linarith)]

theorem bins {u : ℝ} (hu : 1 ≤ u) :
    ∃ (n : ℕ) (j : Fin 64), n=⌊u⌋₊ ∧ 1 ≤ n ∧
      (j.val:ℝ)/64 ≤ u-n ∧ u-n ≤ ((j.val:ℝ)+1)/64 ∧
      (1+(j.val:ℝ)/64)*((n:ℝ)+1) ≤ 2*u ∧ 1+(j.val:ℝ)/64 ≤ u := by
  let n := ⌊u⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hu)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l : (n:ℝ) ≤ u := Nat.floor_le (by linarith)
  have h : u < n+1 := Nat.lt_floor_add_one u
  let k := ⌊64*(u-n)⌋₊
  have hk : k < 64 := (Nat.floor_lt (by linarith)).mpr (by push_cast;linarith)
  have kl : (k:ℝ) ≤ 64*(u-n) := Nat.floor_le (by linarith)
  have kh : 64*(u-n) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,⟨k,hk⟩,rfl,hn,by dsimp;linarith,by dsimp;linarith,?_,by dsimp;linarith⟩
  change (1+(k:ℝ)/64)*((n:ℝ)+1) ≤ 2*u
  calc _ ≤ (1+(u-n))*((n:ℝ)+1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h.le)]

theorem shell_budget {U u D e : ℝ} {n : ℕ}
    (hU : 0 ≤ U) (hu : 0 < u) (hd : 2*u ≤ D)
    (hbin : U*((n:ℝ)+1) ≤ 2*u) (hp : e*8 ≤ (2*U)^4) :
    e/D^4 ≤ 2/((n:ℝ)+1)^4 := by
  have hD : 0 < D := by linarith
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hpow := pow_le_pow_left₀ (mul_nonneg hU hn.le) (hbin.trans hd) 4
  have h := mul_le_mul_of_nonneg_right hp (pow_nonneg hn.le 4)
  apply (div_le_div_iff₀ (pow_pos hD 4) (pow_pos hn 4)).2
  nlinarith only [h, hpow]
end AetherShell
namespace AetherPhase64
open Real

private theorem c0 : (1 / 1 : ℝ) ≤ Real.cos ((0 : ℝ) * Real.pi / 128) ∧ Real.cos ((0 : ℝ) * Real.pi / 128) ≤ (1 / 1 : ℝ) := by
  norm_num [show ((0 : ℝ) * Real.pi / 128) = 0 by ring]

private theorem c64 : (0 / 1 : ℝ) ≤ Real.cos ((64 : ℝ) * Real.pi / 128) ∧ Real.cos ((64 : ℝ) * Real.pi / 128) ≤ (0 / 1 : ℝ) := by
  norm_num [show ((64 : ℝ) * Real.pi / 128) = Real.pi / 2 by ring]

private theorem c32 : (35355339 / 50000000 : ℝ) ≤ Real.cos ((32 : ℝ) * Real.pi / 128) ∧ Real.cos ((32 : ℝ) * Real.pi / 128) ≤ (707106783 / 1000000000 : ℝ) := by
  have h := c64
  have eq : Real.cos (2 * ((32 : ℝ) * Real.pi / 128)) = Real.cos ((64 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((32 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (707106783 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c16 : (923879531 / 1000000000 : ℝ) ≤ Real.cos ((16 : ℝ) * Real.pi / 128) ∧ Real.cos ((16 : ℝ) * Real.pi / 128) ≤ (184775907 / 200000000 : ℝ) := by
  have h := c32
  have eq : Real.cos (2 * ((16 : ℝ) * Real.pi / 128)) = Real.cos ((32 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((16 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (184775907 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c8 : (980785279 / 1000000000 : ℝ) ≤ Real.cos ((8 : ℝ) * Real.pi / 128) ∧ Real.cos ((8 : ℝ) * Real.pi / 128) ≤ (980785283 / 1000000000 : ℝ) := by
  have h := c16
  have eq : Real.cos (2 * ((8 : ℝ) * Real.pi / 128)) = Real.cos ((16 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((8 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (980785283 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c4 : (39807389 / 40000000 : ℝ) ≤ Real.cos ((4 : ℝ) * Real.pi / 128) ∧ Real.cos ((4 : ℝ) * Real.pi / 128) ≤ (995184729 / 1000000000 : ℝ) := by
  have h := c8
  have eq : Real.cos (2 * ((4 : ℝ) * Real.pi / 128)) = Real.cos ((8 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((4 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (995184729 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c2 : (499397727 / 500000000 : ℝ) ≤ Real.cos ((2 : ℝ) * Real.pi / 128) ∧ Real.cos ((2 : ℝ) * Real.pi / 128) ≤ (499397729 / 500000000 : ℝ) := by
  have h := c4
  have eq : Real.cos (2 * ((2 : ℝ) * Real.pi / 128)) = Real.cos ((4 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((2 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (499397729 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c1 : (999698817 / 1000000000 : ℝ) ≤ Real.cos ((1 : ℝ) * Real.pi / 128) ∧ Real.cos ((1 : ℝ) * Real.pi / 128) ≤ (999698821 / 1000000000 : ℝ) := by
  have h := c2
  have eq : Real.cos (2 * ((1 : ℝ) * Real.pi / 128)) = Real.cos ((2 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((1 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (999698821 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c48 : (38268343 / 100000000 : ℝ) ≤ Real.cos ((48 : ℝ) * Real.pi / 128) ∧ Real.cos ((48 : ℝ) * Real.pi / 128) ≤ (76536687 / 200000000 : ℝ) := by
  have h := c32
  have eq : Real.cos (2 * ((48 : ℝ) * Real.pi / 128)) = -Real.cos ((32 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((48 : ℝ) * Real.pi / 128) = Real.pi - ((32 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((48 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (76536687 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c24 : (83146961 / 100000000 : ℝ) ≤ Real.cos ((24 : ℝ) * Real.pi / 128) ∧ Real.cos ((24 : ℝ) * Real.pi / 128) ≤ (166293923 / 200000000 : ℝ) := by
  have h := c48
  have eq : Real.cos (2 * ((24 : ℝ) * Real.pi / 128)) = Real.cos ((48 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((24 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (166293923 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c12 : (478470167 / 500000000 : ℝ) ≤ Real.cos ((12 : ℝ) * Real.pi / 128) ∧ Real.cos ((12 : ℝ) * Real.pi / 128) ≤ (478470169 / 500000000 : ℝ) := by
  have h := c24
  have eq : Real.cos (2 * ((12 : ℝ) * Real.pi / 128)) = Real.cos ((24 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((12 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (478470169 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c6 : (247294127 / 250000000 : ℝ) ≤ Real.cos ((6 : ℝ) * Real.pi / 128) ∧ Real.cos ((6 : ℝ) * Real.pi / 128) ≤ (15455883 / 15625000 : ℝ) := by
  have h := c12
  have eq : Real.cos (2 * ((6 : ℝ) * Real.pi / 128)) = Real.cos ((12 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((6 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (15455883 / 15625000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c3 : (199458091 / 200000000 : ℝ) ≤ Real.cos ((3 : ℝ) * Real.pi / 128) ∧ Real.cos ((3 : ℝ) * Real.pi / 128) ≤ (997290459 / 1000000000 : ℝ) := by
  have h := c6
  have eq : Real.cos (2 * ((3 : ℝ) * Real.pi / 128)) = Real.cos ((6 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((3 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (997290459 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c40 : (55557023 / 100000000 : ℝ) ≤ Real.cos ((40 : ℝ) * Real.pi / 128) ∧ Real.cos ((40 : ℝ) * Real.pi / 128) ≤ (138892559 / 250000000 : ℝ) := by
  have h := c48
  have eq : Real.cos (2 * ((40 : ℝ) * Real.pi / 128)) = -Real.cos ((48 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((40 : ℝ) * Real.pi / 128) = Real.pi - ((48 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((40 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (138892559 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c20 : (440960631 / 500000000 : ℝ) ≤ Real.cos ((20 : ℝ) * Real.pi / 128) ∧ Real.cos ((20 : ℝ) * Real.pi / 128) ≤ (881921267 / 1000000000 : ℝ) := by
  have h := c40
  have eq : Real.cos (2 * ((20 : ℝ) * Real.pi / 128)) = Real.cos ((40 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((20 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (881921267 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c10 : (970031251 / 1000000000 : ℝ) ≤ Real.cos ((10 : ℝ) * Real.pi / 128) ∧ Real.cos ((10 : ℝ) * Real.pi / 128) ≤ (194006251 / 200000000 : ℝ) := by
  have h := c20
  have eq : Real.cos (2 * ((10 : ℝ) * Real.pi / 128)) = Real.cos ((20 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((10 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (194006251 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c5 : (992479533 / 1000000000 : ℝ) ≤ Real.cos ((5 : ℝ) * Real.pi / 128) ∧ Real.cos ((5 : ℝ) * Real.pi / 128) ≤ (992479537 / 1000000000 : ℝ) := by
  have h := c10
  have eq : Real.cos (2 * ((5 : ℝ) * Real.pi / 128)) = Real.cos ((10 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((5 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (992479537 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c56 : (195090317 / 1000000000 : ℝ) ≤ Real.cos ((56 : ℝ) * Real.pi / 128) ∧ Real.cos ((56 : ℝ) * Real.pi / 128) ≤ (7803613 / 40000000 : ℝ) := by
  have h := c16
  have eq : Real.cos (2 * ((56 : ℝ) * Real.pi / 128)) = -Real.cos ((16 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((56 : ℝ) * Real.pi / 128) = Real.pi - ((16 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((56 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (7803613 / 40000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c28 : (15460209 / 20000000 : ℝ) ≤ Real.cos ((28 : ℝ) * Real.pi / 128) ∧ Real.cos ((28 : ℝ) * Real.pi / 128) ≤ (96626307 / 125000000 : ℝ) := by
  have h := c56
  have eq : Real.cos (2 * ((28 : ℝ) * Real.pi / 128)) = Real.cos ((56 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((28 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (96626307 / 125000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c14 : (941544063 / 1000000000 : ℝ) ≤ Real.cos ((14 : ℝ) * Real.pi / 128) ∧ Real.cos ((14 : ℝ) * Real.pi / 128) ≤ (941544067 / 1000000000 : ℝ) := by
  have h := c28
  have eq : Real.cos (2 * ((14 : ℝ) * Real.pi / 128)) = Real.cos ((28 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((14 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (941544067 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c7 : (24631941 / 25000000 : ℝ) ≤ Real.cos ((7 : ℝ) * Real.pi / 128) ∧ Real.cos ((7 : ℝ) * Real.pi / 128) ≤ (246319411 / 250000000 : ℝ) := by
  have h := c14
  have eq : Real.cos (2 * ((7 : ℝ) * Real.pi / 128)) = Real.cos ((14 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((7 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (246319411 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c36 : (634393281 / 1000000000 : ℝ) ≤ Real.cos ((36 : ℝ) * Real.pi / 128) ∧ Real.cos ((36 : ℝ) * Real.pi / 128) ≤ (79299161 / 125000000 : ℝ) := by
  have h := c56
  have eq : Real.cos (2 * ((36 : ℝ) * Real.pi / 128)) = -Real.cos ((56 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((36 : ℝ) * Real.pi / 128) = Real.pi - ((56 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((36 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (79299161 / 125000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c18 : (903989291 / 1000000000 : ℝ) ≤ Real.cos ((18 : ℝ) * Real.pi / 128) ∧ Real.cos ((18 : ℝ) * Real.pi / 128) ≤ (56499331 / 62500000 : ℝ) := by
  have h := c36
  have eq : Real.cos (2 * ((18 : ℝ) * Real.pi / 128)) = Real.cos ((36 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((18 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (56499331 / 62500000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c9 : (60981383 / 62500000 : ℝ) ≤ Real.cos ((9 : ℝ) * Real.pi / 128) ∧ Real.cos ((9 : ℝ) * Real.pi / 128) ≤ (243925533 / 250000000 : ℝ) := by
  have h := c18
  have eq : Real.cos (2 * ((9 : ℝ) * Real.pi / 128)) = Real.cos ((18 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((9 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (243925533 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c44 : (235698367 / 500000000 : ℝ) ≤ Real.cos ((44 : ℝ) * Real.pi / 128) ∧ Real.cos ((44 : ℝ) * Real.pi / 128) ≤ (23569837 / 50000000 : ℝ) := by
  have h := c40
  have eq : Real.cos (2 * ((44 : ℝ) * Real.pi / 128)) = -Real.cos ((40 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((44 : ℝ) * Real.pi / 128) = Real.pi - ((40 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((44 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (23569837 / 50000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c22 : (26804019 / 31250000 : ℝ) ≤ Real.cos ((22 : ℝ) * Real.pi / 128) ∧ Real.cos ((22 : ℝ) * Real.pi / 128) ≤ (214432153 / 250000000 : ℝ) := by
  have h := c44
  have eq : Real.cos (2 * ((22 : ℝ) * Real.pi / 128)) = Real.cos ((44 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((22 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (214432153 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c11 : (15059001 / 15625000 : ℝ) ≤ Real.cos ((11 : ℝ) * Real.pi / 128) ∧ Real.cos ((11 : ℝ) * Real.pi / 128) ≤ (240944017 / 250000000 : ℝ) := by
  have h := c22
  have eq : Real.cos (2 * ((11 : ℝ) * Real.pi / 128)) = Real.cos ((22 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((11 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (240944017 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c52 : (290284673 / 1000000000 : ℝ) ≤ Real.cos ((52 : ℝ) * Real.pi / 128) ∧ Real.cos ((52 : ℝ) * Real.pi / 128) ≤ (290284681 / 1000000000 : ℝ) := by
  have h := c24
  have eq : Real.cos (2 * ((52 : ℝ) * Real.pi / 128)) = -Real.cos ((24 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((52 : ℝ) * Real.pi / 128) = Real.pi - ((24 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((52 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (290284681 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c26 : (803207529 / 1000000000 : ℝ) ≤ Real.cos ((26 : ℝ) * Real.pi / 128) ∧ Real.cos ((26 : ℝ) * Real.pi / 128) ≤ (401603767 / 500000000 : ℝ) := by
  have h := c52
  have eq : Real.cos (2 * ((26 : ℝ) * Real.pi / 128)) = Real.cos ((52 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((26 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (401603767 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c13 : (474764089 / 500000000 : ℝ) ≤ Real.cos ((13 : ℝ) * Real.pi / 128) ∧ Real.cos ((13 : ℝ) * Real.pi / 128) ≤ (949528183 / 1000000000 : ℝ) := by
  have h := c26
  have eq : Real.cos (2 * ((13 : ℝ) * Real.pi / 128)) = Real.cos ((26 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((13 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (949528183 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c60 : (24504283 / 250000000 : ℝ) ≤ Real.cos ((60 : ℝ) * Real.pi / 128) ∧ Real.cos ((60 : ℝ) * Real.pi / 128) ≤ (19603429 / 200000000 : ℝ) := by
  have h := c8
  have eq : Real.cos (2 * ((60 : ℝ) * Real.pi / 128)) = -Real.cos ((8 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((60 : ℝ) * Real.pi / 128) = Real.pi - ((8 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((60 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (19603429 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c30 : (740951121 / 1000000000 : ℝ) ≤ Real.cos ((30 : ℝ) * Real.pi / 128) ∧ Real.cos ((30 : ℝ) * Real.pi / 128) ≤ (92618891 / 125000000 : ℝ) := by
  have h := c60
  have eq : Real.cos (2 * ((30 : ℝ) * Real.pi / 128)) = Real.cos ((60 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((30 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (92618891 / 125000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c15 : (233248199 / 250000000 : ℝ) ≤ Real.cos ((15 : ℝ) * Real.pi / 128) ∧ Real.cos ((15 : ℝ) * Real.pi / 128) ≤ (932992801 / 1000000000 : ℝ) := by
  have h := c30
  have eq : Real.cos (2 * ((15 : ℝ) * Real.pi / 128)) = Real.cos ((30 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((15 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (932992801 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c34 : (83944869 / 125000000 : ℝ) ≤ Real.cos ((34 : ℝ) * Real.pi / 128) ∧ Real.cos ((34 : ℝ) * Real.pi / 128) ≤ (671558959 / 1000000000 : ℝ) := by
  have h := c60
  have eq : Real.cos (2 * ((34 : ℝ) * Real.pi / 128)) = -Real.cos ((60 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((34 : ℝ) * Real.pi / 128) = Real.pi - ((60 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((34 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (671558959 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c17 : (914209753 / 1000000000 : ℝ) ≤ Real.cos ((17 : ℝ) * Real.pi / 128) ∧ Real.cos ((17 : ℝ) * Real.pi / 128) ≤ (457104879 / 500000000 : ℝ) := by
  have h := c34
  have eq : Real.cos (2 * ((17 : ℝ) * Real.pi / 128)) = Real.cos ((34 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((17 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (457104879 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c38 : (595699301 / 1000000000 : ℝ) ≤ Real.cos ((38 : ℝ) * Real.pi / 128) ∧ Real.cos ((38 : ℝ) * Real.pi / 128) ≤ (148924827 / 250000000 : ℝ) := by
  have h := c52
  have eq : Real.cos (2 * ((38 : ℝ) * Real.pi / 128)) = -Real.cos ((52 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((38 : ℝ) * Real.pi / 128) = Real.pi - ((52 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((38 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (148924827 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c19 : (893224299 / 1000000000 : ℝ) ≤ Real.cos ((19 : ℝ) * Real.pi / 128) ∧ Real.cos ((19 : ℝ) * Real.pi / 128) ≤ (55826519 / 62500000 : ℝ) := by
  have h := c38
  have eq : Real.cos (2 * ((19 : ℝ) * Real.pi / 128)) = Real.cos ((38 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((19 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (55826519 / 62500000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c42 : (514102741 / 1000000000 : ℝ) ≤ Real.cos ((42 : ℝ) * Real.pi / 128) ∧ Real.cos ((42 : ℝ) * Real.pi / 128) ≤ (514102747 / 1000000000 : ℝ) := by
  have h := c44
  have eq : Real.cos (2 * ((42 : ℝ) * Real.pi / 128)) = -Real.cos ((44 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((42 : ℝ) * Real.pi / 128) = Real.pi - ((44 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((42 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (514102747 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c21 : (870086989 / 1000000000 : ℝ) ≤ Real.cos ((21 : ℝ) * Real.pi / 128) ∧ Real.cos ((21 : ℝ) * Real.pi / 128) ≤ (870086993 / 1000000000 : ℝ) := by
  have h := c42
  have eq : Real.cos (2 * ((21 : ℝ) * Real.pi / 128)) = Real.cos ((42 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((21 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (870086993 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c46 : (42755509 / 100000000 : ℝ) ≤ Real.cos ((46 : ℝ) * Real.pi / 128) ∧ Real.cos ((46 : ℝ) * Real.pi / 128) ≤ (427555097 / 1000000000 : ℝ) := by
  have h := c36
  have eq : Real.cos (2 * ((46 : ℝ) * Real.pi / 128)) = -Real.cos ((36 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((46 : ℝ) * Real.pi / 128) = Real.pi - ((36 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((46 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (427555097 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c23 : (844853563 / 1000000000 : ℝ) ≤ Real.cos ((23 : ℝ) * Real.pi / 128) ∧ Real.cos ((23 : ℝ) * Real.pi / 128) ≤ (13200837 / 15625000 : ℝ) := by
  have h := c46
  have eq : Real.cos (2 * ((23 : ℝ) * Real.pi / 128)) = Real.cos ((46 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((23 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (13200837 / 15625000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c50 : (6737797 / 20000000 : ℝ) ≤ Real.cos ((50 : ℝ) * Real.pi / 128) ∧ Real.cos ((50 : ℝ) * Real.pi / 128) ≤ (336889857 / 1000000000 : ℝ) := by
  have h := c28
  have eq : Real.cos (2 * ((50 : ℝ) * Real.pi / 128)) = -Real.cos ((28 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((50 : ℝ) * Real.pi / 128) = Real.pi - ((28 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((50 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (336889857 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c25 : (817584811 / 1000000000 : ℝ) ≤ Real.cos ((25 : ℝ) * Real.pi / 128) ∧ Real.cos ((25 : ℝ) * Real.pi / 128) ≤ (51099051 / 62500000 : ℝ) := by
  have h := c50
  have eq : Real.cos (2 * ((25 : ℝ) * Real.pi / 128)) = Real.cos ((50 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((25 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (51099051 / 62500000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c54 : (15186261 / 62500000 : ℝ) ≤ Real.cos ((54 : ℝ) * Real.pi / 128) ∧ Real.cos ((54 : ℝ) * Real.pi / 128) ≤ (30372523 / 125000000 : ℝ) := by
  have h := c20
  have eq : Real.cos (2 * ((54 : ℝ) * Real.pi / 128)) = -Real.cos ((20 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((54 : ℝ) * Real.pi / 128) = Real.pi - ((20 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((54 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (30372523 / 125000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c27 : (31533857 / 40000000 : ℝ) ≤ Real.cos ((27 : ℝ) * Real.pi / 128) ∧ Real.cos ((27 : ℝ) * Real.pi / 128) ≤ (78834643 / 100000000 : ℝ) := by
  have h := c54
  have eq : Real.cos (2 * ((27 : ℝ) * Real.pi / 128)) = Real.cos ((54 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((27 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (78834643 / 100000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c58 : (146730469 / 1000000000 : ℝ) ≤ Real.cos ((58 : ℝ) * Real.pi / 128) ∧ Real.cos ((58 : ℝ) * Real.pi / 128) ≤ (146730479 / 1000000000 : ℝ) := by
  have h := c12
  have eq : Real.cos (2 * ((58 : ℝ) * Real.pi / 128)) = -Real.cos ((12 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((58 : ℝ) * Real.pi / 128) = Real.pi - ((12 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((58 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (146730479 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c29 : (757208843 / 1000000000 : ℝ) ≤ Real.cos ((29 : ℝ) * Real.pi / 128) ∧ Real.cos ((29 : ℝ) * Real.pi / 128) ≤ (15144177 / 20000000 : ℝ) := by
  have h := c58
  have eq : Real.cos (2 * ((29 : ℝ) * Real.pi / 128)) = Real.cos ((58 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((29 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (15144177 / 20000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c62 : (49067661 / 1000000000 : ℝ) ≤ Real.cos ((62 : ℝ) * Real.pi / 128) ∧ Real.cos ((62 : ℝ) * Real.pi / 128) ≤ (12266921 / 250000000 : ℝ) := by
  have h := c4
  have eq : Real.cos (2 * ((62 : ℝ) * Real.pi / 128)) = -Real.cos ((4 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((62 : ℝ) * Real.pi / 128) = Real.pi - ((4 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((62 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (12266921 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c31 : (724247077 / 1000000000 : ℝ) ≤ Real.cos ((31 : ℝ) * Real.pi / 128) ∧ Real.cos ((31 : ℝ) * Real.pi / 128) ≤ (45265443 / 62500000 : ℝ) := by
  have h := c62
  have eq : Real.cos (2 * ((31 : ℝ) * Real.pi / 128)) = Real.cos ((62 : ℝ) * Real.pi / 128) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((31 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (45265443 / 62500000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c33 : (34477027 / 50000000 : ℝ) ≤ Real.cos ((33 : ℝ) * Real.pi / 128) ∧ Real.cos ((33 : ℝ) * Real.pi / 128) ≤ (689540551 / 1000000000 : ℝ) := by
  have h := c62
  have eq : Real.cos (2 * ((33 : ℝ) * Real.pi / 128)) = -Real.cos ((62 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((33 : ℝ) * Real.pi / 128) = Real.pi - ((62 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((33 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (689540551 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c35 : (16329321 / 25000000 : ℝ) ≤ Real.cos ((35 : ℝ) * Real.pi / 128) ∧ Real.cos ((35 : ℝ) * Real.pi / 128) ≤ (653172847 / 1000000000 : ℝ) := by
  have h := c58
  have eq : Real.cos (2 * ((35 : ℝ) * Real.pi / 128)) = -Real.cos ((58 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((35 : ℝ) * Real.pi / 128) = Real.pi - ((58 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((35 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (653172847 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c37 : (615231587 / 1000000000 : ℝ) ≤ Real.cos ((37 : ℝ) * Real.pi / 128) ∧ Real.cos ((37 : ℝ) * Real.pi / 128) ≤ (307615797 / 500000000 : ℝ) := by
  have h := c54
  have eq : Real.cos (2 * ((37 : ℝ) * Real.pi / 128)) = -Real.cos ((54 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((37 : ℝ) * Real.pi / 128) = Real.pi - ((54 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((37 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (307615797 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c39 : (143952047 / 250000000 : ℝ) ≤ Real.cos ((39 : ℝ) * Real.pi / 128) ∧ Real.cos ((39 : ℝ) * Real.pi / 128) ≤ (287904097 / 500000000 : ℝ) := by
  have h := c50
  have eq : Real.cos (2 * ((39 : ℝ) * Real.pi / 128)) = -Real.cos ((50 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((39 : ℝ) * Real.pi / 128) = Real.pi - ((50 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((39 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (287904097 / 500000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c41 : (534997617 / 1000000000 : ℝ) ≤ Real.cos ((41 : ℝ) * Real.pi / 128) ∧ Real.cos ((41 : ℝ) * Real.pi / 128) ≤ (534997623 / 1000000000 : ℝ) := by
  have h := c46
  have eq : Real.cos (2 * ((41 : ℝ) * Real.pi / 128)) = -Real.cos ((46 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((41 : ℝ) * Real.pi / 128) = Real.pi - ((46 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((41 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (534997623 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c43 : (492898189 / 1000000000 : ℝ) ≤ Real.cos ((43 : ℝ) * Real.pi / 128) ∧ Real.cos ((43 : ℝ) * Real.pi / 128) ≤ (98579639 / 200000000 : ℝ) := by
  have h := c42
  have eq : Real.cos (2 * ((43 : ℝ) * Real.pi / 128)) = -Real.cos ((42 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((43 : ℝ) * Real.pi / 128) = Real.pi - ((42 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((43 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (98579639 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c45 : (224805663 / 500000000 : ℝ) ≤ Real.cos ((45 : ℝ) * Real.pi / 128) ∧ Real.cos ((45 : ℝ) * Real.pi / 128) ≤ (449611333 / 1000000000 : ℝ) := by
  have h := c38
  have eq : Real.cos (2 * ((45 : ℝ) * Real.pi / 128)) = -Real.cos ((38 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((45 : ℝ) * Real.pi / 128) = Real.pi - ((38 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((45 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (449611333 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c47 : (40524131 / 100000000 : ℝ) ≤ Real.cos ((47 : ℝ) * Real.pi / 128) ∧ Real.cos ((47 : ℝ) * Real.pi / 128) ≤ (405241317 / 1000000000 : ℝ) := by
  have h := c34
  have eq : Real.cos (2 * ((47 : ℝ) * Real.pi / 128)) = -Real.cos ((34 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((47 : ℝ) * Real.pi / 128) = Real.pi - ((34 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((47 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (405241317 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c49 : (359895033 / 1000000000 : ℝ) ≤ Real.cos ((49 : ℝ) * Real.pi / 128) ∧ Real.cos ((49 : ℝ) * Real.pi / 128) ≤ (359895041 / 1000000000 : ℝ) := by
  have h := c30
  have eq : Real.cos (2 * ((49 : ℝ) * Real.pi / 128)) = -Real.cos ((30 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((49 : ℝ) * Real.pi / 128) = Real.pi - ((30 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((49 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (359895041 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c51 : (313681737 / 1000000000 : ℝ) ≤ Real.cos ((51 : ℝ) * Real.pi / 128) ∧ Real.cos ((51 : ℝ) * Real.pi / 128) ≤ (19605109 / 62500000 : ℝ) := by
  have h := c26
  have eq : Real.cos (2 * ((51 : ℝ) * Real.pi / 128)) = -Real.cos ((26 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((51 : ℝ) * Real.pi / 128) = Real.pi - ((26 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((51 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (19605109 / 62500000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c53 : (133356377 / 500000000 : ℝ) ≤ Real.cos ((53 : ℝ) * Real.pi / 128) ∧ Real.cos ((53 : ℝ) * Real.pi / 128) ≤ (266712761 / 1000000000 : ℝ) := by
  have h := c22
  have eq : Real.cos (2 * ((53 : ℝ) * Real.pi / 128)) = -Real.cos ((22 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((53 : ℝ) * Real.pi / 128) = Real.pi - ((22 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((53 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (266712761 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c55 : (43820247 / 200000000 : ℝ) ≤ Real.cos ((55 : ℝ) * Real.pi / 128) ∧ Real.cos ((55 : ℝ) * Real.pi / 128) ≤ (54775311 / 250000000 : ℝ) := by
  have h := c18
  have eq : Real.cos (2 * ((55 : ℝ) * Real.pi / 128)) = -Real.cos ((18 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((55 : ℝ) * Real.pi / 128) = Real.pi - ((18 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((55 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (54775311 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c57 : (34192377 / 200000000 : ℝ) ≤ Real.cos ((57 : ℝ) * Real.pi / 128) ∧ Real.cos ((57 : ℝ) * Real.pi / 128) ≤ (170961893 / 1000000000 : ℝ) := by
  have h := c14
  have eq : Real.cos (2 * ((57 : ℝ) * Real.pi / 128)) = -Real.cos ((14 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((57 : ℝ) * Real.pi / 128) = Real.pi - ((14 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((57 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (170961893 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c59 : (12241067 / 100000000 : ℝ) ≤ Real.cos ((59 : ℝ) * Real.pi / 128) ∧ Real.cos ((59 : ℝ) * Real.pi / 128) ≤ (122410681 / 1000000000 : ℝ) := by
  have h := c10
  have eq : Real.cos (2 * ((59 : ℝ) * Real.pi / 128)) = -Real.cos ((10 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((59 : ℝ) * Real.pi / 128) = Real.pi - ((10 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((59 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (122410681 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c61 : (14712911 / 200000000 : ℝ) ≤ Real.cos ((61 : ℝ) * Real.pi / 128) ∧ Real.cos ((61 : ℝ) * Real.pi / 128) ≤ (18391143 / 250000000 : ℝ) := by
  have h := c6
  have eq : Real.cos (2 * ((61 : ℝ) * Real.pi / 128)) = -Real.cos ((6 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((61 : ℝ) * Real.pi / 128) = Real.pi - ((6 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((61 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (18391143 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c63 : (24541209 / 1000000000 : ℝ) ≤ Real.cos ((63 : ℝ) * Real.pi / 128) ∧ Real.cos ((63 : ℝ) * Real.pi / 128) ≤ (6135313 / 250000000 : ℝ) := by
  have h := c2
  have eq : Real.cos (2 * ((63 : ℝ) * Real.pi / 128)) = -Real.cos ((2 : ℝ) * Real.pi / 128) := by
    rw [show 2 * ((63 : ℝ) * Real.pi / 128) = Real.pi - ((2 : ℝ) * Real.pi / 128) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((63 : ℝ) * Real.pi / 128) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (6135313 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

def Slo (j : Fin 64) : ℚ := ((([-1,48,97,145,194,241,288,334,380,424,467,509,550,590,628,664,699,732,763,792,819,845,868,889,907,924,938,950,960,967,972,974,974,972,967,960,950,938,924,907,889,868,845,819,792,763,732,699,664,628,590,550,509,467,424,380,334,288,241,194,145,97,48,-1] : List ℤ).getD j.val 0 : ℤ) : ℚ)/1000
def Shi (j : Fin 64) : ℚ := ((([50,99,148,196,245,292,339,385,431,475,518,560,601,641,679,715,750,783,814,843,870,896,919,940,958,975,989,1001,1011,1018,1023,1025,1025,1023,1018,1011,1001,989,975,958,940,919,896,870,843,814,783,750,715,679,641,601,560,518,475,431,385,339,292,245,196,148,99,50] : List ℤ).getD j.val 0 : ℤ) : ℚ)/1000
def Clo (j : Fin 64) : ℚ := ((([974,972,967,960,950,938,924,907,889,868,845,819,792,763,732,699,664,628,590,550,509,467,424,380,334,288,241,194,145,97,48,-1,-50,-99,-148,-196,-245,-292,-339,-385,-431,-475,-518,-560,-601,-641,-679,-715,-750,-783,-814,-843,-870,-896,-919,-940,-958,-975,-989,-1001,-1011,-1018,-1023,-1025] : List ℤ).getD j.val 0 : ℤ) : ℚ)/1000
def Chi (j : Fin 64) : ℚ := ((([1025,1023,1018,1011,1001,989,975,958,940,919,896,870,843,814,783,750,715,679,641,601,560,518,475,431,385,339,292,245,196,148,99,50,1,-48,-97,-145,-194,-241,-288,-334,-380,-424,-467,-509,-550,-590,-628,-664,-699,-732,-763,-792,-819,-845,-868,-889,-907,-924,-938,-950,-960,-967,-972,-974] : List ℤ).getD j.val 0 : ℤ) : ℚ)/1000
private theorem step0 (x : ℝ) (hlo : (0:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (1:ℝ)*Real.pi/64) :
      ((-1/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 50/1000) ∧
      ((974/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1025/1000) := by
  have δ : |x-((1:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((1:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((1:ℝ)*Real.pi/128)).trans δ)
  have hS := c63
  have hC := c1

  rw [← Real.cos_pi_div_two_sub ((1:ℝ)*Real.pi/128),show Real.pi/2-((1:ℝ)*Real.pi/128) = ((63 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step1 (x : ℝ) (hlo : (1:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (2:ℝ)*Real.pi/64) :
      ((48/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 99/1000) ∧
      ((972/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1023/1000) := by
  have δ : |x-((3:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((3:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((3:ℝ)*Real.pi/128)).trans δ)
  have hS := c61
  have hC := c3

  rw [← Real.cos_pi_div_two_sub ((3:ℝ)*Real.pi/128),show Real.pi/2-((3:ℝ)*Real.pi/128) = ((61 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step2 (x : ℝ) (hlo : (2:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (3:ℝ)*Real.pi/64) :
      ((97/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 148/1000) ∧
      ((967/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1018/1000) := by
  have δ : |x-((5:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((5:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((5:ℝ)*Real.pi/128)).trans δ)
  have hS := c59
  have hC := c5

  rw [← Real.cos_pi_div_two_sub ((5:ℝ)*Real.pi/128),show Real.pi/2-((5:ℝ)*Real.pi/128) = ((59 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step3 (x : ℝ) (hlo : (3:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (4:ℝ)*Real.pi/64) :
      ((145/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 196/1000) ∧
      ((960/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1011/1000) := by
  have δ : |x-((7:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((7:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((7:ℝ)*Real.pi/128)).trans δ)
  have hS := c57
  have hC := c7

  rw [← Real.cos_pi_div_two_sub ((7:ℝ)*Real.pi/128),show Real.pi/2-((7:ℝ)*Real.pi/128) = ((57 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step4 (x : ℝ) (hlo : (4:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (5:ℝ)*Real.pi/64) :
      ((194/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 245/1000) ∧
      ((950/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1001/1000) := by
  have δ : |x-((9:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((9:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((9:ℝ)*Real.pi/128)).trans δ)
  have hS := c55
  have hC := c9

  rw [← Real.cos_pi_div_two_sub ((9:ℝ)*Real.pi/128),show Real.pi/2-((9:ℝ)*Real.pi/128) = ((55 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step5 (x : ℝ) (hlo : (5:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (6:ℝ)*Real.pi/64) :
      ((241/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 292/1000) ∧
      ((938/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 989/1000) := by
  have δ : |x-((11:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((11:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((11:ℝ)*Real.pi/128)).trans δ)
  have hS := c53
  have hC := c11

  rw [← Real.cos_pi_div_two_sub ((11:ℝ)*Real.pi/128),show Real.pi/2-((11:ℝ)*Real.pi/128) = ((53 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step6 (x : ℝ) (hlo : (6:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (7:ℝ)*Real.pi/64) :
      ((288/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 339/1000) ∧
      ((924/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 975/1000) := by
  have δ : |x-((13:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((13:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((13:ℝ)*Real.pi/128)).trans δ)
  have hS := c51
  have hC := c13

  rw [← Real.cos_pi_div_two_sub ((13:ℝ)*Real.pi/128),show Real.pi/2-((13:ℝ)*Real.pi/128) = ((51 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step7 (x : ℝ) (hlo : (7:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (8:ℝ)*Real.pi/64) :
      ((334/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 385/1000) ∧
      ((907/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 958/1000) := by
  have δ : |x-((15:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((15:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((15:ℝ)*Real.pi/128)).trans δ)
  have hS := c49
  have hC := c15

  rw [← Real.cos_pi_div_two_sub ((15:ℝ)*Real.pi/128),show Real.pi/2-((15:ℝ)*Real.pi/128) = ((49 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step8 (x : ℝ) (hlo : (8:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (9:ℝ)*Real.pi/64) :
      ((380/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 431/1000) ∧
      ((889/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 940/1000) := by
  have δ : |x-((17:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((17:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((17:ℝ)*Real.pi/128)).trans δ)
  have hS := c47
  have hC := c17

  rw [← Real.cos_pi_div_two_sub ((17:ℝ)*Real.pi/128),show Real.pi/2-((17:ℝ)*Real.pi/128) = ((47 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step9 (x : ℝ) (hlo : (9:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (10:ℝ)*Real.pi/64) :
      ((424/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 475/1000) ∧
      ((868/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 919/1000) := by
  have δ : |x-((19:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((19:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((19:ℝ)*Real.pi/128)).trans δ)
  have hS := c45
  have hC := c19

  rw [← Real.cos_pi_div_two_sub ((19:ℝ)*Real.pi/128),show Real.pi/2-((19:ℝ)*Real.pi/128) = ((45 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step10 (x : ℝ) (hlo : (10:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (11:ℝ)*Real.pi/64) :
      ((467/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 518/1000) ∧
      ((845/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 896/1000) := by
  have δ : |x-((21:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((21:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((21:ℝ)*Real.pi/128)).trans δ)
  have hS := c43
  have hC := c21

  rw [← Real.cos_pi_div_two_sub ((21:ℝ)*Real.pi/128),show Real.pi/2-((21:ℝ)*Real.pi/128) = ((43 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step11 (x : ℝ) (hlo : (11:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (12:ℝ)*Real.pi/64) :
      ((509/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 560/1000) ∧
      ((819/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 870/1000) := by
  have δ : |x-((23:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((23:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((23:ℝ)*Real.pi/128)).trans δ)
  have hS := c41
  have hC := c23

  rw [← Real.cos_pi_div_two_sub ((23:ℝ)*Real.pi/128),show Real.pi/2-((23:ℝ)*Real.pi/128) = ((41 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step12 (x : ℝ) (hlo : (12:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (13:ℝ)*Real.pi/64) :
      ((550/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 601/1000) ∧
      ((792/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 843/1000) := by
  have δ : |x-((25:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((25:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((25:ℝ)*Real.pi/128)).trans δ)
  have hS := c39
  have hC := c25

  rw [← Real.cos_pi_div_two_sub ((25:ℝ)*Real.pi/128),show Real.pi/2-((25:ℝ)*Real.pi/128) = ((39 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step13 (x : ℝ) (hlo : (13:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (14:ℝ)*Real.pi/64) :
      ((590/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 641/1000) ∧
      ((763/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 814/1000) := by
  have δ : |x-((27:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((27:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((27:ℝ)*Real.pi/128)).trans δ)
  have hS := c37
  have hC := c27

  rw [← Real.cos_pi_div_two_sub ((27:ℝ)*Real.pi/128),show Real.pi/2-((27:ℝ)*Real.pi/128) = ((37 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step14 (x : ℝ) (hlo : (14:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (15:ℝ)*Real.pi/64) :
      ((628/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 679/1000) ∧
      ((732/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 783/1000) := by
  have δ : |x-((29:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((29:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((29:ℝ)*Real.pi/128)).trans δ)
  have hS := c35
  have hC := c29

  rw [← Real.cos_pi_div_two_sub ((29:ℝ)*Real.pi/128),show Real.pi/2-((29:ℝ)*Real.pi/128) = ((35 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step15 (x : ℝ) (hlo : (15:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (16:ℝ)*Real.pi/64) :
      ((664/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 715/1000) ∧
      ((699/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 750/1000) := by
  have δ : |x-((31:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((31:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((31:ℝ)*Real.pi/128)).trans δ)
  have hS := c33
  have hC := c31

  rw [← Real.cos_pi_div_two_sub ((31:ℝ)*Real.pi/128),show Real.pi/2-((31:ℝ)*Real.pi/128) = ((33 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step16 (x : ℝ) (hlo : (16:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (17:ℝ)*Real.pi/64) :
      ((699/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 750/1000) ∧
      ((664/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 715/1000) := by
  have δ : |x-((33:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((33:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((33:ℝ)*Real.pi/128)).trans δ)
  have hS := c31
  have hC := c33

  rw [← Real.cos_pi_div_two_sub ((33:ℝ)*Real.pi/128),show Real.pi/2-((33:ℝ)*Real.pi/128) = ((31 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step17 (x : ℝ) (hlo : (17:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (18:ℝ)*Real.pi/64) :
      ((732/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 783/1000) ∧
      ((628/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 679/1000) := by
  have δ : |x-((35:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((35:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((35:ℝ)*Real.pi/128)).trans δ)
  have hS := c29
  have hC := c35

  rw [← Real.cos_pi_div_two_sub ((35:ℝ)*Real.pi/128),show Real.pi/2-((35:ℝ)*Real.pi/128) = ((29 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step18 (x : ℝ) (hlo : (18:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (19:ℝ)*Real.pi/64) :
      ((763/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 814/1000) ∧
      ((590/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 641/1000) := by
  have δ : |x-((37:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((37:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((37:ℝ)*Real.pi/128)).trans δ)
  have hS := c27
  have hC := c37

  rw [← Real.cos_pi_div_two_sub ((37:ℝ)*Real.pi/128),show Real.pi/2-((37:ℝ)*Real.pi/128) = ((27 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step19 (x : ℝ) (hlo : (19:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (20:ℝ)*Real.pi/64) :
      ((792/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 843/1000) ∧
      ((550/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 601/1000) := by
  have δ : |x-((39:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((39:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((39:ℝ)*Real.pi/128)).trans δ)
  have hS := c25
  have hC := c39

  rw [← Real.cos_pi_div_two_sub ((39:ℝ)*Real.pi/128),show Real.pi/2-((39:ℝ)*Real.pi/128) = ((25 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step20 (x : ℝ) (hlo : (20:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (21:ℝ)*Real.pi/64) :
      ((819/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 870/1000) ∧
      ((509/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 560/1000) := by
  have δ : |x-((41:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((41:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((41:ℝ)*Real.pi/128)).trans δ)
  have hS := c23
  have hC := c41

  rw [← Real.cos_pi_div_two_sub ((41:ℝ)*Real.pi/128),show Real.pi/2-((41:ℝ)*Real.pi/128) = ((23 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step21 (x : ℝ) (hlo : (21:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (22:ℝ)*Real.pi/64) :
      ((845/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 896/1000) ∧
      ((467/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 518/1000) := by
  have δ : |x-((43:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((43:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((43:ℝ)*Real.pi/128)).trans δ)
  have hS := c21
  have hC := c43

  rw [← Real.cos_pi_div_two_sub ((43:ℝ)*Real.pi/128),show Real.pi/2-((43:ℝ)*Real.pi/128) = ((21 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step22 (x : ℝ) (hlo : (22:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (23:ℝ)*Real.pi/64) :
      ((868/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 919/1000) ∧
      ((424/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 475/1000) := by
  have δ : |x-((45:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((45:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((45:ℝ)*Real.pi/128)).trans δ)
  have hS := c19
  have hC := c45

  rw [← Real.cos_pi_div_two_sub ((45:ℝ)*Real.pi/128),show Real.pi/2-((45:ℝ)*Real.pi/128) = ((19 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step23 (x : ℝ) (hlo : (23:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (24:ℝ)*Real.pi/64) :
      ((889/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 940/1000) ∧
      ((380/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 431/1000) := by
  have δ : |x-((47:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((47:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((47:ℝ)*Real.pi/128)).trans δ)
  have hS := c17
  have hC := c47

  rw [← Real.cos_pi_div_two_sub ((47:ℝ)*Real.pi/128),show Real.pi/2-((47:ℝ)*Real.pi/128) = ((17 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step24 (x : ℝ) (hlo : (24:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (25:ℝ)*Real.pi/64) :
      ((907/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 958/1000) ∧
      ((334/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 385/1000) := by
  have δ : |x-((49:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((49:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((49:ℝ)*Real.pi/128)).trans δ)
  have hS := c15
  have hC := c49

  rw [← Real.cos_pi_div_two_sub ((49:ℝ)*Real.pi/128),show Real.pi/2-((49:ℝ)*Real.pi/128) = ((15 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step25 (x : ℝ) (hlo : (25:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (26:ℝ)*Real.pi/64) :
      ((924/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 975/1000) ∧
      ((288/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 339/1000) := by
  have δ : |x-((51:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((51:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((51:ℝ)*Real.pi/128)).trans δ)
  have hS := c13
  have hC := c51

  rw [← Real.cos_pi_div_two_sub ((51:ℝ)*Real.pi/128),show Real.pi/2-((51:ℝ)*Real.pi/128) = ((13 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step26 (x : ℝ) (hlo : (26:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (27:ℝ)*Real.pi/64) :
      ((938/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 989/1000) ∧
      ((241/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 292/1000) := by
  have δ : |x-((53:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((53:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((53:ℝ)*Real.pi/128)).trans δ)
  have hS := c11
  have hC := c53

  rw [← Real.cos_pi_div_two_sub ((53:ℝ)*Real.pi/128),show Real.pi/2-((53:ℝ)*Real.pi/128) = ((11 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step27 (x : ℝ) (hlo : (27:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (28:ℝ)*Real.pi/64) :
      ((950/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1001/1000) ∧
      ((194/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 245/1000) := by
  have δ : |x-((55:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((55:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((55:ℝ)*Real.pi/128)).trans δ)
  have hS := c9
  have hC := c55

  rw [← Real.cos_pi_div_two_sub ((55:ℝ)*Real.pi/128),show Real.pi/2-((55:ℝ)*Real.pi/128) = ((9 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step28 (x : ℝ) (hlo : (28:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (29:ℝ)*Real.pi/64) :
      ((960/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1011/1000) ∧
      ((145/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 196/1000) := by
  have δ : |x-((57:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((57:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((57:ℝ)*Real.pi/128)).trans δ)
  have hS := c7
  have hC := c57

  rw [← Real.cos_pi_div_two_sub ((57:ℝ)*Real.pi/128),show Real.pi/2-((57:ℝ)*Real.pi/128) = ((7 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step29 (x : ℝ) (hlo : (29:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (30:ℝ)*Real.pi/64) :
      ((967/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1018/1000) ∧
      ((97/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 148/1000) := by
  have δ : |x-((59:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((59:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((59:ℝ)*Real.pi/128)).trans δ)
  have hS := c5
  have hC := c59

  rw [← Real.cos_pi_div_two_sub ((59:ℝ)*Real.pi/128),show Real.pi/2-((59:ℝ)*Real.pi/128) = ((5 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step30 (x : ℝ) (hlo : (30:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (31:ℝ)*Real.pi/64) :
      ((972/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1023/1000) ∧
      ((48/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 99/1000) := by
  have δ : |x-((61:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((61:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((61:ℝ)*Real.pi/128)).trans δ)
  have hS := c3
  have hC := c61

  rw [← Real.cos_pi_div_two_sub ((61:ℝ)*Real.pi/128),show Real.pi/2-((61:ℝ)*Real.pi/128) = ((3 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step31 (x : ℝ) (hlo : (31:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (32:ℝ)*Real.pi/64) :
      ((974/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1025/1000) ∧
      ((-1/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 50/1000) := by
  have δ : |x-((63:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((63:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((63:ℝ)*Real.pi/128)).trans δ)
  have hS := c1
  have hC := c63

  rw [← Real.cos_pi_div_two_sub ((63:ℝ)*Real.pi/128),show Real.pi/2-((63:ℝ)*Real.pi/128) = ((1 : ℝ) * Real.pi / 128) by ring] at ss
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step32 (x : ℝ) (hlo : (32:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (33:ℝ)*Real.pi/64) :
      ((974/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1025/1000) ∧
      ((-50/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ 1/1000) := by
  have δ : |x-((65:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((65:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((65:ℝ)*Real.pi/128)).trans δ)
  have hS := c1
  have hC := c63

  rw [← Real.cos_pi_div_two_sub ((65:ℝ)*Real.pi/128),show Real.pi/2-((65:ℝ)*Real.pi/128) = -((1 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((65:ℝ)*Real.pi/128) = Real.pi-((63 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step33 (x : ℝ) (hlo : (33:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (34:ℝ)*Real.pi/64) :
      ((972/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1023/1000) ∧
      ((-99/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -48/1000) := by
  have δ : |x-((67:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((67:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((67:ℝ)*Real.pi/128)).trans δ)
  have hS := c3
  have hC := c61

  rw [← Real.cos_pi_div_two_sub ((67:ℝ)*Real.pi/128),show Real.pi/2-((67:ℝ)*Real.pi/128) = -((3 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((67:ℝ)*Real.pi/128) = Real.pi-((61 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step34 (x : ℝ) (hlo : (34:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (35:ℝ)*Real.pi/64) :
      ((967/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1018/1000) ∧
      ((-148/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -97/1000) := by
  have δ : |x-((69:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((69:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((69:ℝ)*Real.pi/128)).trans δ)
  have hS := c5
  have hC := c59

  rw [← Real.cos_pi_div_two_sub ((69:ℝ)*Real.pi/128),show Real.pi/2-((69:ℝ)*Real.pi/128) = -((5 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((69:ℝ)*Real.pi/128) = Real.pi-((59 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step35 (x : ℝ) (hlo : (35:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (36:ℝ)*Real.pi/64) :
      ((960/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1011/1000) ∧
      ((-196/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -145/1000) := by
  have δ : |x-((71:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((71:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((71:ℝ)*Real.pi/128)).trans δ)
  have hS := c7
  have hC := c57

  rw [← Real.cos_pi_div_two_sub ((71:ℝ)*Real.pi/128),show Real.pi/2-((71:ℝ)*Real.pi/128) = -((7 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((71:ℝ)*Real.pi/128) = Real.pi-((57 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step36 (x : ℝ) (hlo : (36:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (37:ℝ)*Real.pi/64) :
      ((950/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1001/1000) ∧
      ((-245/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -194/1000) := by
  have δ : |x-((73:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((73:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((73:ℝ)*Real.pi/128)).trans δ)
  have hS := c9
  have hC := c55

  rw [← Real.cos_pi_div_two_sub ((73:ℝ)*Real.pi/128),show Real.pi/2-((73:ℝ)*Real.pi/128) = -((9 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((73:ℝ)*Real.pi/128) = Real.pi-((55 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step37 (x : ℝ) (hlo : (37:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (38:ℝ)*Real.pi/64) :
      ((938/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 989/1000) ∧
      ((-292/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -241/1000) := by
  have δ : |x-((75:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((75:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((75:ℝ)*Real.pi/128)).trans δ)
  have hS := c11
  have hC := c53

  rw [← Real.cos_pi_div_two_sub ((75:ℝ)*Real.pi/128),show Real.pi/2-((75:ℝ)*Real.pi/128) = -((11 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((75:ℝ)*Real.pi/128) = Real.pi-((53 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step38 (x : ℝ) (hlo : (38:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (39:ℝ)*Real.pi/64) :
      ((924/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 975/1000) ∧
      ((-339/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -288/1000) := by
  have δ : |x-((77:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((77:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((77:ℝ)*Real.pi/128)).trans δ)
  have hS := c13
  have hC := c51

  rw [← Real.cos_pi_div_two_sub ((77:ℝ)*Real.pi/128),show Real.pi/2-((77:ℝ)*Real.pi/128) = -((13 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((77:ℝ)*Real.pi/128) = Real.pi-((51 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step39 (x : ℝ) (hlo : (39:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (40:ℝ)*Real.pi/64) :
      ((907/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 958/1000) ∧
      ((-385/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -334/1000) := by
  have δ : |x-((79:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((79:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((79:ℝ)*Real.pi/128)).trans δ)
  have hS := c15
  have hC := c49

  rw [← Real.cos_pi_div_two_sub ((79:ℝ)*Real.pi/128),show Real.pi/2-((79:ℝ)*Real.pi/128) = -((15 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((79:ℝ)*Real.pi/128) = Real.pi-((49 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step40 (x : ℝ) (hlo : (40:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (41:ℝ)*Real.pi/64) :
      ((889/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 940/1000) ∧
      ((-431/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -380/1000) := by
  have δ : |x-((81:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((81:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((81:ℝ)*Real.pi/128)).trans δ)
  have hS := c17
  have hC := c47

  rw [← Real.cos_pi_div_two_sub ((81:ℝ)*Real.pi/128),show Real.pi/2-((81:ℝ)*Real.pi/128) = -((17 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((81:ℝ)*Real.pi/128) = Real.pi-((47 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step41 (x : ℝ) (hlo : (41:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (42:ℝ)*Real.pi/64) :
      ((868/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 919/1000) ∧
      ((-475/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -424/1000) := by
  have δ : |x-((83:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((83:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((83:ℝ)*Real.pi/128)).trans δ)
  have hS := c19
  have hC := c45

  rw [← Real.cos_pi_div_two_sub ((83:ℝ)*Real.pi/128),show Real.pi/2-((83:ℝ)*Real.pi/128) = -((19 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((83:ℝ)*Real.pi/128) = Real.pi-((45 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step42 (x : ℝ) (hlo : (42:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (43:ℝ)*Real.pi/64) :
      ((845/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 896/1000) ∧
      ((-518/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -467/1000) := by
  have δ : |x-((85:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((85:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((85:ℝ)*Real.pi/128)).trans δ)
  have hS := c21
  have hC := c43

  rw [← Real.cos_pi_div_two_sub ((85:ℝ)*Real.pi/128),show Real.pi/2-((85:ℝ)*Real.pi/128) = -((21 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((85:ℝ)*Real.pi/128) = Real.pi-((43 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step43 (x : ℝ) (hlo : (43:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (44:ℝ)*Real.pi/64) :
      ((819/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 870/1000) ∧
      ((-560/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -509/1000) := by
  have δ : |x-((87:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((87:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((87:ℝ)*Real.pi/128)).trans δ)
  have hS := c23
  have hC := c41

  rw [← Real.cos_pi_div_two_sub ((87:ℝ)*Real.pi/128),show Real.pi/2-((87:ℝ)*Real.pi/128) = -((23 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((87:ℝ)*Real.pi/128) = Real.pi-((41 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step44 (x : ℝ) (hlo : (44:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (45:ℝ)*Real.pi/64) :
      ((792/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 843/1000) ∧
      ((-601/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -550/1000) := by
  have δ : |x-((89:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((89:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((89:ℝ)*Real.pi/128)).trans δ)
  have hS := c25
  have hC := c39

  rw [← Real.cos_pi_div_two_sub ((89:ℝ)*Real.pi/128),show Real.pi/2-((89:ℝ)*Real.pi/128) = -((25 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((89:ℝ)*Real.pi/128) = Real.pi-((39 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step45 (x : ℝ) (hlo : (45:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (46:ℝ)*Real.pi/64) :
      ((763/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 814/1000) ∧
      ((-641/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -590/1000) := by
  have δ : |x-((91:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((91:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((91:ℝ)*Real.pi/128)).trans δ)
  have hS := c27
  have hC := c37

  rw [← Real.cos_pi_div_two_sub ((91:ℝ)*Real.pi/128),show Real.pi/2-((91:ℝ)*Real.pi/128) = -((27 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((91:ℝ)*Real.pi/128) = Real.pi-((37 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step46 (x : ℝ) (hlo : (46:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (47:ℝ)*Real.pi/64) :
      ((732/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 783/1000) ∧
      ((-679/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -628/1000) := by
  have δ : |x-((93:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((93:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((93:ℝ)*Real.pi/128)).trans δ)
  have hS := c29
  have hC := c35

  rw [← Real.cos_pi_div_two_sub ((93:ℝ)*Real.pi/128),show Real.pi/2-((93:ℝ)*Real.pi/128) = -((29 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((93:ℝ)*Real.pi/128) = Real.pi-((35 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step47 (x : ℝ) (hlo : (47:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (48:ℝ)*Real.pi/64) :
      ((699/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 750/1000) ∧
      ((-715/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -664/1000) := by
  have δ : |x-((95:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((95:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((95:ℝ)*Real.pi/128)).trans δ)
  have hS := c31
  have hC := c33

  rw [← Real.cos_pi_div_two_sub ((95:ℝ)*Real.pi/128),show Real.pi/2-((95:ℝ)*Real.pi/128) = -((31 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((95:ℝ)*Real.pi/128) = Real.pi-((33 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step48 (x : ℝ) (hlo : (48:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (49:ℝ)*Real.pi/64) :
      ((664/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 715/1000) ∧
      ((-750/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -699/1000) := by
  have δ : |x-((97:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((97:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((97:ℝ)*Real.pi/128)).trans δ)
  have hS := c33
  have hC := c31

  rw [← Real.cos_pi_div_two_sub ((97:ℝ)*Real.pi/128),show Real.pi/2-((97:ℝ)*Real.pi/128) = -((33 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((97:ℝ)*Real.pi/128) = Real.pi-((31 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step49 (x : ℝ) (hlo : (49:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (50:ℝ)*Real.pi/64) :
      ((628/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 679/1000) ∧
      ((-783/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -732/1000) := by
  have δ : |x-((99:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((99:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((99:ℝ)*Real.pi/128)).trans δ)
  have hS := c35
  have hC := c29

  rw [← Real.cos_pi_div_two_sub ((99:ℝ)*Real.pi/128),show Real.pi/2-((99:ℝ)*Real.pi/128) = -((35 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((99:ℝ)*Real.pi/128) = Real.pi-((29 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step50 (x : ℝ) (hlo : (50:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (51:ℝ)*Real.pi/64) :
      ((590/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 641/1000) ∧
      ((-814/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -763/1000) := by
  have δ : |x-((101:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((101:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((101:ℝ)*Real.pi/128)).trans δ)
  have hS := c37
  have hC := c27

  rw [← Real.cos_pi_div_two_sub ((101:ℝ)*Real.pi/128),show Real.pi/2-((101:ℝ)*Real.pi/128) = -((37 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((101:ℝ)*Real.pi/128) = Real.pi-((27 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step51 (x : ℝ) (hlo : (51:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (52:ℝ)*Real.pi/64) :
      ((550/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 601/1000) ∧
      ((-843/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -792/1000) := by
  have δ : |x-((103:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((103:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((103:ℝ)*Real.pi/128)).trans δ)
  have hS := c39
  have hC := c25

  rw [← Real.cos_pi_div_two_sub ((103:ℝ)*Real.pi/128),show Real.pi/2-((103:ℝ)*Real.pi/128) = -((39 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((103:ℝ)*Real.pi/128) = Real.pi-((25 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step52 (x : ℝ) (hlo : (52:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (53:ℝ)*Real.pi/64) :
      ((509/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 560/1000) ∧
      ((-870/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -819/1000) := by
  have δ : |x-((105:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((105:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((105:ℝ)*Real.pi/128)).trans δ)
  have hS := c41
  have hC := c23

  rw [← Real.cos_pi_div_two_sub ((105:ℝ)*Real.pi/128),show Real.pi/2-((105:ℝ)*Real.pi/128) = -((41 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((105:ℝ)*Real.pi/128) = Real.pi-((23 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step53 (x : ℝ) (hlo : (53:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (54:ℝ)*Real.pi/64) :
      ((467/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 518/1000) ∧
      ((-896/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -845/1000) := by
  have δ : |x-((107:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((107:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((107:ℝ)*Real.pi/128)).trans δ)
  have hS := c43
  have hC := c21

  rw [← Real.cos_pi_div_two_sub ((107:ℝ)*Real.pi/128),show Real.pi/2-((107:ℝ)*Real.pi/128) = -((43 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((107:ℝ)*Real.pi/128) = Real.pi-((21 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step54 (x : ℝ) (hlo : (54:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (55:ℝ)*Real.pi/64) :
      ((424/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 475/1000) ∧
      ((-919/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -868/1000) := by
  have δ : |x-((109:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((109:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((109:ℝ)*Real.pi/128)).trans δ)
  have hS := c45
  have hC := c19

  rw [← Real.cos_pi_div_two_sub ((109:ℝ)*Real.pi/128),show Real.pi/2-((109:ℝ)*Real.pi/128) = -((45 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((109:ℝ)*Real.pi/128) = Real.pi-((19 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step55 (x : ℝ) (hlo : (55:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (56:ℝ)*Real.pi/64) :
      ((380/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 431/1000) ∧
      ((-940/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -889/1000) := by
  have δ : |x-((111:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((111:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((111:ℝ)*Real.pi/128)).trans δ)
  have hS := c47
  have hC := c17

  rw [← Real.cos_pi_div_two_sub ((111:ℝ)*Real.pi/128),show Real.pi/2-((111:ℝ)*Real.pi/128) = -((47 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((111:ℝ)*Real.pi/128) = Real.pi-((17 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step56 (x : ℝ) (hlo : (56:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (57:ℝ)*Real.pi/64) :
      ((334/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 385/1000) ∧
      ((-958/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -907/1000) := by
  have δ : |x-((113:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((113:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((113:ℝ)*Real.pi/128)).trans δ)
  have hS := c49
  have hC := c15

  rw [← Real.cos_pi_div_two_sub ((113:ℝ)*Real.pi/128),show Real.pi/2-((113:ℝ)*Real.pi/128) = -((49 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((113:ℝ)*Real.pi/128) = Real.pi-((15 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step57 (x : ℝ) (hlo : (57:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (58:ℝ)*Real.pi/64) :
      ((288/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 339/1000) ∧
      ((-975/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -924/1000) := by
  have δ : |x-((115:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((115:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((115:ℝ)*Real.pi/128)).trans δ)
  have hS := c51
  have hC := c13

  rw [← Real.cos_pi_div_two_sub ((115:ℝ)*Real.pi/128),show Real.pi/2-((115:ℝ)*Real.pi/128) = -((51 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((115:ℝ)*Real.pi/128) = Real.pi-((13 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step58 (x : ℝ) (hlo : (58:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (59:ℝ)*Real.pi/64) :
      ((241/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 292/1000) ∧
      ((-989/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -938/1000) := by
  have δ : |x-((117:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((117:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((117:ℝ)*Real.pi/128)).trans δ)
  have hS := c53
  have hC := c11

  rw [← Real.cos_pi_div_two_sub ((117:ℝ)*Real.pi/128),show Real.pi/2-((117:ℝ)*Real.pi/128) = -((53 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((117:ℝ)*Real.pi/128) = Real.pi-((11 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step59 (x : ℝ) (hlo : (59:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (60:ℝ)*Real.pi/64) :
      ((194/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 245/1000) ∧
      ((-1001/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -950/1000) := by
  have δ : |x-((119:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((119:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((119:ℝ)*Real.pi/128)).trans δ)
  have hS := c55
  have hC := c9

  rw [← Real.cos_pi_div_two_sub ((119:ℝ)*Real.pi/128),show Real.pi/2-((119:ℝ)*Real.pi/128) = -((55 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((119:ℝ)*Real.pi/128) = Real.pi-((9 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step60 (x : ℝ) (hlo : (60:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (61:ℝ)*Real.pi/64) :
      ((145/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 196/1000) ∧
      ((-1011/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -960/1000) := by
  have δ : |x-((121:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((121:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((121:ℝ)*Real.pi/128)).trans δ)
  have hS := c57
  have hC := c7

  rw [← Real.cos_pi_div_two_sub ((121:ℝ)*Real.pi/128),show Real.pi/2-((121:ℝ)*Real.pi/128) = -((57 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((121:ℝ)*Real.pi/128) = Real.pi-((7 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step61 (x : ℝ) (hlo : (61:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (62:ℝ)*Real.pi/64) :
      ((97/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 148/1000) ∧
      ((-1018/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -967/1000) := by
  have δ : |x-((123:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((123:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((123:ℝ)*Real.pi/128)).trans δ)
  have hS := c59
  have hC := c5

  rw [← Real.cos_pi_div_two_sub ((123:ℝ)*Real.pi/128),show Real.pi/2-((123:ℝ)*Real.pi/128) = -((59 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((123:ℝ)*Real.pi/128) = Real.pi-((5 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step62 (x : ℝ) (hlo : (62:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (63:ℝ)*Real.pi/64) :
      ((48/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 99/1000) ∧
      ((-1023/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -972/1000) := by
  have δ : |x-((125:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((125:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((125:ℝ)*Real.pi/128)).trans δ)
  have hS := c61
  have hC := c3

  rw [← Real.cos_pi_div_two_sub ((125:ℝ)*Real.pi/128),show Real.pi/2-((125:ℝ)*Real.pi/128) = -((61 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((125:ℝ)*Real.pi/128) = Real.pi-((3 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem step63 (x : ℝ) (hlo : (63:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ (64:ℝ)*Real.pi/64) :
      ((-1/1000:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 50/1000) ∧
      ((-1025/1000:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ -974/1000) := by
  have δ : |x-((127:ℝ)*Real.pi/128)| ≤ (25/1000:ℝ) := abs_le.mpr ⟨by linarith only [hlo,Real.pi_lt_d2],by linarith only [hhi,Real.pi_lt_d2]⟩
  have ss := abs_le.mp ((Real.abs_sin_sub_sin_le x ((127:ℝ)*Real.pi/128)).trans δ)
  have cc := abs_le.mp ((Real.abs_cos_sub_cos_le x ((127:ℝ)*Real.pi/128)).trans δ)
  have hS := c63
  have hC := c1

  rw [← Real.cos_pi_div_two_sub ((127:ℝ)*Real.pi/128),show Real.pi/2-((127:ℝ)*Real.pi/128) = -((63 : ℝ) * Real.pi / 128) by ring,Real.cos_neg] at ss
  rw [show ((127:ℝ)*Real.pi/128) = Real.pi-((1 : ℝ) * Real.pi / 128) by ring,Real.cos_pi_sub] at cc
  constructor <;> constructor <;> linarith only [ss.1,ss.2,cc.1,cc.2,hS.1,hS.2,hC.1,hC.2]
private theorem block0 (i : Fin 8) : ∀ x : ℝ, ((i.val+0:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+0+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+0,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step0
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step1
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step2
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step3
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step4
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step5
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step6
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step7
private theorem block8 (i : Fin 8) : ∀ x : ℝ, ((i.val+8:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+8+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+8,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step8
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step9
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step10
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step11
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step12
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step13
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step14
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step15
private theorem block16 (i : Fin 8) : ∀ x : ℝ, ((i.val+16:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+16+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+16,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step16
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step17
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step18
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step19
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step20
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step21
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step22
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step23
private theorem block24 (i : Fin 8) : ∀ x : ℝ, ((i.val+24:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+24+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+24,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step24
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step25
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step26
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step27
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step28
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step29
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step30
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step31
private theorem block32 (i : Fin 8) : ∀ x : ℝ, ((i.val+32:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+32+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+32,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step32
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step33
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step34
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step35
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step36
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step37
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step38
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step39
private theorem block40 (i : Fin 8) : ∀ x : ℝ, ((i.val+40:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+40+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+40,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step40
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step41
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step42
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step43
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step44
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step45
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step46
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step47
private theorem block48 (i : Fin 8) : ∀ x : ℝ, ((i.val+48:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+48+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+48,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step48
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step49
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step50
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step51
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step52
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step53
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step54
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step55
private theorem block56 (i : Fin 8) : ∀ x : ℝ, ((i.val+56:ℕ):ℝ)*Real.pi/64 ≤ x → x ≤ ((i.val+56+1:ℕ):ℝ)*Real.pi/64 →
    let j : Fin 64 := ⟨i.val+56,by omega⟩
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  fin_cases i
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step56
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step57
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step58
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step59
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step60
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step61
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step62
  · simpa [Slo,Shi,Clo,Chi,List.getD] using step63
theorem phase_bounds (j : Fin 64) (x : ℝ) (hlo : (j.val:ℝ)*Real.pi/64 ≤ x) (hhi : x ≤ ((j.val:ℝ)+1)*Real.pi/64) :
    (((Slo j:ℚ):ℝ) ≤ Real.sin x ∧ Real.sin x ≤ ((Shi j:ℚ):ℝ)) ∧
    (((Clo j:ℚ):ℝ) ≤ Real.cos x ∧ Real.cos x ≤ ((Chi j:ℚ):ℝ)) := by
  by_cases h0 : j.val < 8
  · let i : Fin 8 := ⟨j.val-0,by omega⟩
    have he : i.val + 0 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 0,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block0 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h8 : j.val < 16
  · let i : Fin 8 := ⟨j.val-8,by omega⟩
    have he : i.val + 8 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 8,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block8 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h16 : j.val < 24
  · let i : Fin 8 := ⟨j.val-16,by omega⟩
    have he : i.val + 16 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 16,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block16 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h24 : j.val < 32
  · let i : Fin 8 := ⟨j.val-24,by omega⟩
    have he : i.val + 24 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 24,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block24 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h32 : j.val < 40
  · let i : Fin 8 := ⟨j.val-32,by omega⟩
    have he : i.val + 32 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 32,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block32 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h40 : j.val < 48
  · let i : Fin 8 := ⟨j.val-40,by omega⟩
    have he : i.val + 40 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 40,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block40 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h48 : j.val < 56
  · let i : Fin 8 := ⟨j.val-48,by omega⟩
    have he : i.val + 48 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 48,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block48 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  by_cases h56 : j.val < 64
  · let i : Fin 8 := ⟨j.val-56,by omega⟩
    have he : i.val + 56 = j.val := by dsimp [i] <;> omega
    have e : (⟨i.val + 56,by omega⟩ : Fin 64) = j := Fin.ext he
    have hh := block56 i x (by simpa only [he] using hlo) (by simpa only [he,Nat.cast_add,Nat.cast_one] using hhi)
    simpa only [e] using hh
  omega
end AetherPhase64
namespace AetherPhase64
abbrev B := ℚ × ℚ
def inside (x : ℝ) (s : B) : Prop := (s.1:ℝ) ≤ x ∧ x ≤ (s.2:ℝ)
def add (a b : B) : B := (a.1+b.1,a.2+b.2)
def mul (a b : B) : B :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
def point (a : ℚ) : B := (a,a)
def mag (a : B) := max |a.1| |a.2|
theorem add_ok {a b : B} {x y : ℝ} (hx : inside x a) (hy : inside y b) : inside (x+y) (add a b) := by
  change _ ≤ _ ∧ _ ≤ _
  simpa [add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem point_ok (q : ℚ) : inside (q:ℝ) (point q) := ⟨le_rfl,le_rfl⟩
theorem scalar {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (y : ℝ) :
    min (l*y) (u*y) ≤ x*y ∧ x*y ≤ max (l*y) (u*y) := by
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right hl hy),(mul_le_mul_of_nonneg_right hu hy).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge hy)),(mul_le_mul_of_nonpos_right hl (le_of_not_ge hy)).trans (le_max_left ..)⟩
theorem mul_ok {a b : B} {x y : ℝ} (hx : inside x a) (hy : inside y b) : inside (x*y) (mul a b) := by
  have h := scalar hx.1 hx.2 y
  have p := scalar hy.1 hy.2 (a.1:ℝ)
  have q := scalar hy.1 hy.2 (a.2:ℝ)
  rw [mul_comm (b.1:ℝ),mul_comm (b.2:ℝ),mul_comm y] at p q
  constructor
  · simp only [mul,Rat.cast_min,Rat.cast_mul]
    exact (min_le_min p.1 q.1).trans h.1
  · simp only [mul,Rat.cast_max,Rat.cast_mul]
    exact h.2.trans (max_le_max p.2 q.2)
theorem mag_ok {a : B} {x : ℝ} (hx : inside x a) : |x| ≤ (mag a:ℝ) := by
  simp only [mag,Rat.cast_max,Rat.cast_abs]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans hx.1),hx.2.trans ((le_abs_self _).trans (le_max_right ..))⟩

def caps64 (j : Fin 64) : B × B × B :=
  let s := (Slo j,Shi j)
  let c := (Clo j,Chi j)
  let u : ℚ := 1+j.val/64
  let a := (0,1/(3*u))
  let b := (0,1/(4*u^2))
  let s2 := mul s s
  let p := mul s2 s2
  let q := mul (point 4) (mul (mul s s2) c)
  let r := mul s2 (add (point 12) (mul (point (-16)) s2))
  (p,add q (mul (point (-4)) (mul a p)),
    add (add r (mul (point (-8)) (mul a q)))
      (mul (add (mul (point 20) (mul a a)) (mul (point 4) b)) p))

private def exactBudget (j : Fin 64) : Prop :=
    let U : ℚ := 1+j.val/64
    let v := caps64 j
    (mag v.1+mag v.2.1)*8 ≤ (2*U)^4 ∧ (mag v.2.1+mag v.2.2)*8 ≤ (2*U)^4
private instance (j : Fin 64) : Decidable (exactBudget j) := by unfold exactBudget; infer_instance
private theorem lineBudget0 : exactBudget 0 := by decide +kernel
private theorem lineBudget1 : exactBudget 1 := by decide +kernel
private theorem lineBudget2 : exactBudget 2 := by decide +kernel
private theorem lineBudget3 : exactBudget 3 := by decide +kernel
private theorem lineBudget4 : exactBudget 4 := by decide +kernel
private theorem lineBudget5 : exactBudget 5 := by decide +kernel
private theorem lineBudget6 : exactBudget 6 := by decide +kernel
private theorem lineBudget7 : exactBudget 7 := by decide +kernel
private theorem lineBudget8 : exactBudget 8 := by decide +kernel
private theorem lineBudget9 : exactBudget 9 := by decide +kernel
private theorem lineBudget10 : exactBudget 10 := by decide +kernel
private theorem lineBudget11 : exactBudget 11 := by decide +kernel
private theorem lineBudget12 : exactBudget 12 := by decide +kernel
private theorem lineBudget13 : exactBudget 13 := by decide +kernel
private theorem lineBudget14 : exactBudget 14 := by decide +kernel
private theorem lineBudget15 : exactBudget 15 := by decide +kernel
private theorem lineBudget16 : exactBudget 16 := by decide +kernel
private theorem lineBudget17 : exactBudget 17 := by decide +kernel
private theorem lineBudget18 : exactBudget 18 := by decide +kernel
private theorem lineBudget19 : exactBudget 19 := by decide +kernel
private theorem lineBudget20 : exactBudget 20 := by decide +kernel
private theorem lineBudget21 : exactBudget 21 := by decide +kernel
private theorem lineBudget22 : exactBudget 22 := by decide +kernel
private theorem lineBudget23 : exactBudget 23 := by decide +kernel
private theorem lineBudget24 : exactBudget 24 := by decide +kernel
private theorem lineBudget25 : exactBudget 25 := by decide +kernel
private theorem lineBudget26 : exactBudget 26 := by decide +kernel
private theorem lineBudget27 : exactBudget 27 := by decide +kernel
private theorem lineBudget28 : exactBudget 28 := by decide +kernel
private theorem lineBudget29 : exactBudget 29 := by decide +kernel
private theorem lineBudget30 : exactBudget 30 := by decide +kernel
private theorem lineBudget31 : exactBudget 31 := by decide +kernel
private theorem lineBudget32 : exactBudget 32 := by decide +kernel
private theorem lineBudget33 : exactBudget 33 := by decide +kernel
private theorem lineBudget34 : exactBudget 34 := by decide +kernel
private theorem lineBudget35 : exactBudget 35 := by decide +kernel
private theorem lineBudget36 : exactBudget 36 := by decide +kernel
private theorem lineBudget37 : exactBudget 37 := by decide +kernel
private theorem lineBudget38 : exactBudget 38 := by decide +kernel
private theorem lineBudget39 : exactBudget 39 := by decide +kernel
private theorem lineBudget40 : exactBudget 40 := by decide +kernel
private theorem lineBudget41 : exactBudget 41 := by decide +kernel
private theorem lineBudget42 : exactBudget 42 := by decide +kernel
private theorem lineBudget43 : exactBudget 43 := by decide +kernel
private theorem lineBudget44 : exactBudget 44 := by decide +kernel
private theorem lineBudget45 : exactBudget 45 := by decide +kernel
private theorem lineBudget46 : exactBudget 46 := by decide +kernel
private theorem lineBudget47 : exactBudget 47 := by decide +kernel
private theorem lineBudget48 : exactBudget 48 := by decide +kernel
private theorem lineBudget49 : exactBudget 49 := by decide +kernel
private theorem lineBudget50 : exactBudget 50 := by decide +kernel
private theorem lineBudget51 : exactBudget 51 := by decide +kernel
private theorem lineBudget52 : exactBudget 52 := by decide +kernel
private theorem lineBudget53 : exactBudget 53 := by decide +kernel
private theorem lineBudget54 : exactBudget 54 := by decide +kernel
private theorem lineBudget55 : exactBudget 55 := by decide +kernel
private theorem lineBudget56 : exactBudget 56 := by decide +kernel
private theorem lineBudget57 : exactBudget 57 := by decide +kernel
private theorem lineBudget58 : exactBudget 58 := by decide +kernel
private theorem lineBudget59 : exactBudget 59 := by decide +kernel
private theorem lineBudget60 : exactBudget 60 := by decide +kernel
private theorem lineBudget61 : exactBudget 61 := by decide +kernel
private theorem lineBudget62 : exactBudget 62 := by decide +kernel
private theorem lineBudget63 : exactBudget 63 := by decide +kernel
theorem budget64 : ∀ j : Fin 64,
    let U : ℚ := 1+j.val/64
    let v := caps64 j
    (mag v.1+mag v.2.1)*8 ≤ (2*U)^4 ∧ (mag v.2.1+mag v.2.2)*8 ≤ (2*U)^4 := by
  intro j
  change exactBudget j
  fin_cases j
  · exact lineBudget0
  · exact lineBudget1
  · exact lineBudget2
  · exact lineBudget3
  · exact lineBudget4
  · exact lineBudget5
  · exact lineBudget6
  · exact lineBudget7
  · exact lineBudget8
  · exact lineBudget9
  · exact lineBudget10
  · exact lineBudget11
  · exact lineBudget12
  · exact lineBudget13
  · exact lineBudget14
  · exact lineBudget15
  · exact lineBudget16
  · exact lineBudget17
  · exact lineBudget18
  · exact lineBudget19
  · exact lineBudget20
  · exact lineBudget21
  · exact lineBudget22
  · exact lineBudget23
  · exact lineBudget24
  · exact lineBudget25
  · exact lineBudget26
  · exact lineBudget27
  · exact lineBudget28
  · exact lineBudget29
  · exact lineBudget30
  · exact lineBudget31
  · exact lineBudget32
  · exact lineBudget33
  · exact lineBudget34
  · exact lineBudget35
  · exact lineBudget36
  · exact lineBudget37
  · exact lineBudget38
  · exact lineBudget39
  · exact lineBudget40
  · exact lineBudget41
  · exact lineBudget42
  · exact lineBudget43
  · exact lineBudget44
  · exact lineBudget45
  · exact lineBudget46
  · exact lineBudget47
  · exact lineBudget48
  · exact lineBudget49
  · exact lineBudget50
  · exact lineBudget51
  · exact lineBudget52
  · exact lineBudget53
  · exact lineBudget54
  · exact lineBudget55
  · exact lineBudget56
  · exact lineBudget57
  · exact lineBudget58
  · exact lineBudget59
  · exact lineBudget60
  · exact lineBudget61
  · exact lineBudget62
  · exact lineBudget63
end AetherPhase64
namespace AetherPhase64
theorem closed_row_envelope (j : Fin 64) (y a b : ℝ)
    (hy0 : (j.val:ℝ)*Real.pi/64 ≤ y) (hy1 : y ≤ ((j.val:ℝ)+1)*Real.pi/64)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/(3*(1+(j.val:ℝ)/64)))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1/(4*(1+(j.val:ℝ)/64)^2)) :
    let s := Real.sin y
    let c := Real.cos y
    let p := s^4
    let q := 4*s^3*c
    let r := s^2*(12-16*s^2)
    let Q := q-4*a*p
    let R := r-8*a*q+(20*a^2+4*b)*p
    (|p|+|Q|)*8 ≤ (2*(1+(j.val:ℝ)/64))^4 ∧
    (|Q|+|R|)*8 ≤ (2*(1+(j.val:ℝ)/64))^4 := by
  obtain ⟨hs,hc⟩ := phase_bounds j y hy0 hy1
  let sr := Real.sin y
  let cr := Real.cos y
  let u : ℚ := 1+j.val/64
  let S := (Slo j,Shi j)
  let C := (Clo j,Chi j)
  let A : B := (0,1/(3*u))
  let B' : B := (0,1/(4*u^2))
  have s_ok : inside sr S := hs
  have c_ok : inside cr C := hc
  have a_ok : inside a A := by simpa [inside,A,u] using And.intro ha0 ha1
  have b_ok : inside b B' := by simpa [inside,B',u] using And.intro hb0 hb1
  have s2 := mul_ok s_ok s_ok
  have p := mul_ok s2 s2
  have q := mul_ok (point_ok 4) (mul_ok (mul_ok s_ok s2) c_ok)
  have r := mul_ok s2 (add_ok (point_ok 12) (mul_ok (point_ok (-16)) s2))
  have Q := add_ok q (mul_ok (point_ok (-4)) (mul_ok a_ok p))
  have R := add_ok (add_ok r (mul_ok (point_ok (-8)) (mul_ok a_ok q)))
    (mul_ok (add_ok (mul_ok (point_ok 20) (mul_ok a_ok a_ok)) (mul_ok (point_ok 4) b_ok)) p)
  have hp : |sr^4| ≤ (mag (caps64 j).1 : ℝ) := by convert mag_ok p using 1 <;> first | rfl | congr 1 <;> ring
  have hQ : |4*sr^3*cr-4*a*sr^4| ≤ (mag (caps64 j).2.1:ℝ) := by convert mag_ok Q using 1 <;> first | rfl | congr 1 <;> push_cast <;> ring
  have hR : |sr^2*(12-16*sr^2)-8*a*(4*sr^3*cr)+(20*a^2+4*b)*sr^4| ≤ (mag (caps64 j).2.2:ℝ) := by
    convert mag_ok R using 1 <;> first | rfl | congr 1 <;> push_cast <;> ring
  have bc := budget64 j
  have btc : ((mag (caps64 j).1:ℝ)+(mag (caps64 j).2.1:ℝ))*8 ≤ (2*(1+(j.val:ℝ)/64))^4 := by
    have h := (Rat.cast_le (K := ℝ)).2 bc.1
    push_cast at h
    exact h
  have bbc : ((mag (caps64 j).2.1:ℝ)+(mag (caps64 j).2.2:ℝ))*8 ≤ (2*(1+(j.val:ℝ)/64))^4 := by
    have h := (Rat.cast_le (K := ℝ)).2 bc.2
    push_cast at h
    exact h
  exact ⟨(mul_le_mul_of_nonneg_right (add_le_add hp hQ) (by norm_num : (0:ℝ) ≤ 8)).trans btc,
         (mul_le_mul_of_nonneg_right (add_le_add hQ hR) (by norm_num : (0:ℝ) ≤ 8)).trans bbc⟩
end AetherPhase64
namespace AetherClosedRows
open AetherFejerSigned

theorem reduced_jets (n : ℕ) (u : ℝ) :
    let y := Real.pi*(u-n)
    numer (Real.pi*u) = numer y ∧ n1 (Real.pi*u) = n1 y ∧ n2 (Real.pi*u) = n2 y := by
  let y := Real.pi*(u-n)
  have e : Real.pi*u = y + n*Real.pi := by dsimp [y];ring
  have z : ((-1:ℝ)^n)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have alt := sq_eq_one_iff.mp z
  change numer (Real.pi*u) = numer y ∧ n1 (Real.pi*u) = n1 y ∧ n2 (Real.pi*u) = n2 y
  unfold numer n1 n2
  rw [e, Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi]
  rcases alt with h|h <;> simp [h] <;> ring_nf <;> simp

theorem positive_rows {m u : ℝ} (hu : 1 ≤ u) (hm : 2*u ≤ m) :
    let w := Real.pi*u
    let d := den m w
    (|numer w| + |firstNum m w|)/d^4 ≤ AetherFejer.rowCap ⌊u⌋₊ ∧
    (|firstNum m w| + |secondNum m w|)/d^4 ≤ AetherFejer.rowCap ⌊u⌋₊ := by
  obtain ⟨n,j,hn,hn1,jlo,jhi,step,jle⟩ := AetherShell.bins hu
  let U := 1+(j.val:ℝ)/64
  let w := Real.pi*u
  let y := Real.pi*(u-n)
  have U0 : 0 < U := by dsimp [U];positivity
  obtain ⟨hD,ha,ha',hb⟩ := AetherShell.geometry hu hm U0 jle
  have hy0 : (j.val:ℝ)*Real.pi/64 ≤ y := by dsimp [y]; nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr jlo)]
  have hy1 : y ≤ ((j.val:ℝ)+1)*Real.pi/64 := by dsimp [y]; nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr jhi)]
  have env := AetherPhase64.closed_row_envelope j y (aCoeff m w) (1/m^2) hy0 hy1 ha ha' (by positivity) hb
  obtain ⟨hp,hq,hr⟩ := reduced_jets n u
  change numer w = numer y at hp
  change n1 w = n1 y at hq
  change n2 w = n2 y at hr
  change (|numer y| + |n1 y-4*aCoeff m w*numer y|)*8 ≤ (2*U)^4 ∧
    (|n1 y-4*aCoeff m w*numer y|+|n2 y-8*aCoeff m w*n1 y+(20*aCoeff m w^2+4*(1/m^2))*numer y|)*8 ≤ (2*U)^4 at env
  change (|numer w|+|firstNum m w|)/(den m w)^4 ≤ _ ∧ (|firstNum m w|+|secondNum m w|)/(den m w)^4 ≤ _
  rw [← hn,AetherFejer.rowCap,if_neg (by omega : n ≠ 0)]
  unfold firstNum secondNum
  rw [hp,hq,hr]
  rw [show 4/m^2=4*(1/m^2) by ring]
  exact ⟨AetherShell.shell_budget U0.le (by linarith) hD step env.1,
    AetherShell.shell_budget U0.le (by linarith) hD step env.2⟩
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid AetherFejerSigned

theorem scaled_jets {M : ℕ} (hm : 0 < M) {x : ℝ} (hx : Real.sin (Real.pi*x) ≠ 0) :
    let c := Real.pi*(M:ℝ)
    let w := c*x
    let d := den M w
    kerBarDeriv M 0 x = (numer w/d^4 : ℝ) ∧
    kerBarDeriv M 1 x = (firstNum M w/d^4*c : ℝ) ∧
    kerBarDeriv M 2 x = (secondNum M w/d^4*c*c : ℝ) := by
  let c := Real.pi*(M:ℝ)
  have hm0 : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have scaled (t : ℝ) : c*t/M = Real.pi*t := by dsimp [c];field_simp
  have hd (t : ℝ) (ht : Real.sin (Real.pi*t) ≠ 0) : den M (c*t) ≠ 0 := by
    unfold den;rw [scaled];exact mul_ne_zero hm0 ht
  have z (t : ℝ) (ht : Real.sin (Real.pi*t) ≠ 0) :
      kerBarDeriv M 0 t = (base M (c*t):ℂ) := by
    rw [AetherFejer.spectral_formula M hm t ht]
    rw [show (M:ℝ)*(Real.pi*t) = c*t by dsimp [c];ring]
    simp [base,den,scaled,div_pow]
  have cder (t : ℝ) : HasDerivAt (fun t => c*t) c t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul c
  have ct : Continuous (fun t : ℝ => Real.sin (Real.pi*t)) := by fun_prop
  have z1 (t : ℝ) (ht : Real.sin (Real.pi*t) ≠ 0) :
      kerBarDeriv M 1 t = ((deriv (base M) (c*t)*c : ℝ):ℂ) := by
    have ev : (fun v : ℝ => (base M (c*v):ℂ)) =ᶠ[nhds t] kerBarDeriv M 0 := by
      filter_upwards [ct.continuousAt.eventually_ne ht] with v hv using (z v hv).symm
    have g := ((base_diff hm0 (hd t ht)).differentiableAt.hasDerivAt).comp t (cder t)
    exact ((AetherFejer.hasDeriv_ker M 0 t).congr_of_eventuallyEq ev).unique
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t g)
  have ev : (fun v : ℝ => ((deriv (base M) (c*v)*c:ℝ):ℂ)) =ᶠ[nhds x] kerBarDeriv M 1 := by
    filter_upwards [ct.continuousAt.eventually_ne hx] with v hv using (z1 v hv).symm
  have g := ((d1_diff hm0 (hd x hx)).comp x (cder x)).mul_const c
  exact ⟨z x hx, by rw [z1 x hx,(base_diff hm0 (hd x hx)).deriv],
    ((AetherFejer.hasDeriv_ker M 1 x).congr_of_eventuallyEq ev).unique
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x g)⟩
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid
theorem origin {M : ℕ} (hM : 2 ≤ M) :
    kerBarDeriv M 0 0 = 1 ∧ kerBarDeriv M 1 0 = 0 ∧
    kerBarDeriv M 2 0 = -(kerCurv M : ℂ) ∧ (Real.pi*(M:ℝ))^2 ≤ kerCurv M := by
  classical
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsymSum (F : ℤ → ℝ) (n : ℕ) :
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n, F k) =
        F 0 + ∑ i ∈ Finset.range n, (F ((i : ℤ)+1) + F (-((i : ℤ)+1))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
          insert (-((n : ℤ)+1)) (insert ((n : ℤ)+1) (Finset.Icc (-(n : ℤ)) n)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
        omega
      rw [he, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
      · ring
      · simp
      · simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
  let W (k : ℤ) : ℝ := 1 - |(k : ℝ)/M|
  let S := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have htriSums (n : ℕ) :
      (∑ i ∈ Finset.range n, (1-((i : ℝ)+1)/M)) =
        n - (n : ℝ)*(n+1)/(2*M) ∧
      (∑ i ∈ Finset.range n, ((i : ℝ)+1)^2*(1-((i : ℝ)+1)/M)) =
        n*(n+1)*(2*(n : ℝ)+1)/6 - (n : ℝ)^2*(n+1)^2/(4*M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> field_simp <;> ring
  have hwplus (i : ℕ) : W ((i : ℤ)+1) = 1-((i : ℝ)+1)/M := by
    simp [W, abs_of_nonneg (show 0 ≤ ((i : ℝ)+1)/M by positivity)]
  have hwminus (i : ℤ) : W (-i) = W i := by simp [W, neg_div]
  have hwzero : W 0 = 1 := by simp [W]
  have hmass : (∑ k ∈ S, W k) = M := by
    rw [show S = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, hsymSum, hwzero]
    simp_rw [hwminus, hwplus, ← two_mul, ← Finset.mul_sum, (htriSums M).1]
    field_simp
    ring
  have hfirst : (∑ k ∈ S, (k : ℝ)*W k) = 0 := by
    rw [show S = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, hsymSum]
    simp only [hwminus, Int.cast_neg, Int.cast_zero, zero_mul, zero_add, neg_mul, add_neg_cancel, Finset.sum_const_zero]
  have hsecond : (∑ k ∈ S, (k : ℝ)^2*W k) = (M : ℝ)*(M^2-1)/6 := by
    rw [show S = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, hsymSum]
    simp only [Int.cast_zero, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul,
      zero_add, Int.cast_neg, neg_sq, hwminus, hwplus, Int.cast_add, Int.cast_one, Int.cast_natCast]
    simp_rw [← two_mul, ← Finset.mul_sum, (htriSums M).2]
    field_simp
    ring
  let R (j : ℤ) := Finset.Icc (max (j-M) (-(M : ℤ))) (min (j+M) (M : ℤ))
  have hconv (F : ℤ → ℤ → ℝ) :
      (∑ j ∈ symJ M, ∑ k ∈ R j, F k (j-k)) =
        ∑ k ∈ S, ∑ l ∈ S, F k l := by
    rw [Finset.sum_sigma', ← Finset.sum_product']
    apply Finset.sum_nbij' (fun a => (a.2, a.1-a.2)) (fun b => ⟨b.1+b.2,b.1⟩)
    · rintro ⟨j,k⟩ h
      simp only [Finset.mem_sigma, R, symJ, Finset.mem_Icc, max_le_iff, le_min_iff] at h
      simp only [Finset.mem_product, S, Finset.mem_Icc]
      omega
    · rintro ⟨k,l⟩ h
      simp only [Finset.mem_product, S, Finset.mem_Icc] at h
      simp only [Finset.mem_sigma, R, symJ, Finset.mem_Icc, max_le_iff, le_min_iff]
      omega
    · rintro ⟨j,k⟩ _
      simp
    · rintro ⟨k,l⟩ _
      simp
    · rintro ⟨j,k⟩ _
      rfl
  have hmoment : (∑ j ∈ symJ M, (j : ℝ)^2*gM M j) = (M : ℝ)*(M^2-1)/3 := by
    have hg (j : ℤ) : (j : ℝ)^2*gM M j =
        (1/(M : ℝ)) * ∑ k ∈ R j, (((k : ℝ)+(↑(j-k) : ℝ))^2 * W k * W (j-k)) := by
      simp only [gM, W, R, Int.cast_sub, sub_div, add_sub_cancel]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have he (k l : ℤ) : ((k : ℝ)+(l : ℝ))^2*W k*W l =
        ((k : ℝ)^2*W k)*W l + (2*((k : ℝ)*W k))*((l : ℝ)*W l) +
          W k*((l : ℝ)^2*W l) := by ring
    simp_rw [hg]
    rw [← Finset.mul_sum, hconv (fun k l => ((k : ℝ)+(l : ℝ))^2 * W k * W l)]
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hfirst, hsecond,
      mul_zero, add_zero, ← Finset.sum_mul]
    field_simp
    ring
  have hsum : (∑ j ∈ symJ M, (j : ℂ)^2*(gM M j : ℂ)) =
      (M : ℂ)*((M : ℂ)^2-1)/3 := by exact_mod_cast hmoment
  have hc : kerBarDeriv M 2 0 = -(4 * (Real.pi : ℂ)^2 * ((M : ℂ)^2-1)/3) := by
    unfold kerBarDeriv
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hh (j : ℤ) : (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ))^2 * (gM M j : ℂ) =
        (-4*(Real.pi : ℂ)^2)*((j : ℂ)^2*(gM M j : ℂ)) := by
      rw [mul_pow, mul_pow, Complex.I_sq]
      ring
    simp_rw [hh, ← Finset.mul_sum, hsum]
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    field_simp [hMc] <;> ring
  have hcurvature : kerCurv M = 4 * Real.pi^2 * ((M : ℝ)^2-1)/3 := by
    rw [kerCurv, hc, norm_neg]
    have hnon : 0 ≤ 4 * Real.pi^2 * ((M : ℝ)^2-1)/3 := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have hsq : 0 ≤ (M : ℝ)^2-1 := by nlinarith
      positivity
    simpa using (Complex.norm_real (4 * Real.pi^2 * ((M : ℝ)^2-1)/3)).trans (Real.norm_of_nonneg hnon)
  have hg (j : ℤ) : gM M j = 1/(M:ℝ)*∑ k ∈ R j, W k*W (j-k) := by
    unfold gM W R
    simp only [Int.cast_sub,sub_div]
  have mass : (∑ j ∈ symJ M, gM M j) = (M:ℝ) := by
    simp_rw [hg]
    rw [← Finset.mul_sum,hconv (fun k l => W k*W l)]
    simp_rw [← Finset.mul_sum,hmass,← Finset.sum_mul,hmass]
    field_simp
  have moment1 : (∑ j ∈ symJ M, (j:ℝ)*gM M j) = 0 := by
    have hg1 (j : ℤ) : (j:ℝ)*gM M j = 1/(M:ℝ)*∑ k ∈ R j,
        (((k:ℝ)+(↑(j-k):ℝ))*W k*W (j-k)) := by
      rw [hg,mul_left_comm,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    simp_rw [hg1]
    rw [← Finset.mul_sum, hconv (fun k l => ((k:ℝ)+(l:ℝ))*W k*W l)]
    have he (k l : ℤ) : ((k:ℝ)+(l:ℝ))*W k*W l = ((k:ℝ)*W k)*W l+W k*((l:ℝ)*W l) := by ring
    simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,hmass,hfirst,mul_zero,add_zero,←Finset.sum_mul,zero_mul]
  have hm0 : (M:ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have cmass : (∑ j ∈ symJ M,(gM M j:ℂ)) = M := by exact_mod_cast mass
  have cmom : (∑ j ∈ symJ M,(j:ℂ)*(gM M j:ℂ)) = 0 := by exact_mod_cast moment1
  refine ⟨?_,?_,?_,?_⟩
  · simp [kerBarDeriv,cmass,hm0]
  · have eq (j : ℤ) : -2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(gM M j:ℂ) = (-2*(Real.pi:ℂ)*Complex.I)*((j:ℂ)*(gM M j:ℂ)) := by ring
    simp only [kerBarDeriv, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_one,eq,← Finset.mul_sum,cmom]
  · rw [hc,hcurvature];push_cast;ring
  · rw [hcurvature]
    have hn : (2:ℝ) ≤ M := by exact_mod_cast hM
    nlinarith only [mul_nonneg (sq_nonneg Real.pi) (mul_nonneg (show 0 ≤ (M:ℝ)-2 by linarith) (show 0 ≤ (M:ℝ)+2 by linarith))]
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid

theorem ker_shift (M l : ℕ) (x : ℝ) (k : ℤ) : kerBarDeriv M l (x-k) = kerBarDeriv M l x := by
  have E (j : ℤ) : -(((2*Real.pi*(x-k)*(j:ℝ):ℝ):ℂ)*Complex.I) =
      -(((2*Real.pi*x*(j:ℝ):ℝ):ℂ)*Complex.I) + ((k*j:ℤ):ℂ)*(2*Real.pi*Complex.I) := by
    push_cast;ring
  simp only [kerBarDeriv,E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem ker_norm_neg (M l : ℕ) (x : ℝ) : ‖kerBarDeriv M l x‖ = ‖kerBarDeriv M l (-x)‖ := by
  have h : starRingEnd ℂ (kerBarDeriv M l x) = (-1 : ℂ)^l * kerBarDeriv M l (-x) := by
    simp only [kerBarDeriv, map_mul, map_div₀, map_one, map_natCast, map_sum, map_pow,
      map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      ← Complex.exp_conj, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [mul_left_comm ((-1 : ℂ)^l)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : -2 * (Real.pi : ℂ) * -Complex.I * (j : ℂ) =
        (-1) * (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) := by push_cast; ring
    rw [hc, mul_pow]
    simp only [mul_neg, neg_mul, neg_neg, Complex.ofReal_ofNat]
    ring
  simpa [norm_mul] using congrArg norm h

theorem folded (M l : ℕ) (x : ℝ) : ‖kerBarDeriv M l x‖ = ‖kerBarDeriv M l |x-(round x:ℤ)|‖ := by
  rw [←ker_shift M l x (round x)]
  rcases le_total 0 (x-(round x:ℤ)) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact ker_norm_neg M l _
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid AetherFejerSigned
theorem pointwise {M : ℕ} (hm : 2 ≤ M) (v : ℝ)
    (hsep : 1/(M:ℝ) ≤ |v-(round v:ℤ)|) :
    let κ := kerCurv M
    let cap := AetherFejer.rowCap ⌊|(M:ℝ)*AetherPacking.centered v|⌋₊
    ‖kerBarDeriv M 0 v‖ + ‖kerBarDeriv M 1 v‖/Real.sqrt κ ≤ cap ∧
    ‖kerBarDeriv M 1 v‖/Real.sqrt κ + ‖kerBarDeriv M 2 v‖/κ ≤ cap := by
  let t := |v-(round v:ℤ)|
  let u := (M:ℝ)*t
  let c := Real.pi*(M:ℝ)
  let w := c*t
  let d := den M w
  let κ := kerCurv M
  have hM : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0 < 1/(M:ℝ)) hsep
  have htle : t ≤ 1/2 := abs_sub_round v
  have hu : 1 ≤ u := by simpa [u,mul_comm] using (div_le_iff₀ hM).mp hsep
  have hum : 2*u ≤ (M:ℝ) := by dsimp [u];nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr htle)]
  have hx : 0 < Real.sin (Real.pi*t) := Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos ht,by nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr htle),Real.pi_pos]⟩
  have hd : 0 < d := by
    have he : w/M=Real.pi*t := by dsimp [w,c];field_simp
    dsimp [d,den];rw [he];exact mul_pos hM hx
  have hκ : c^2 ≤ κ := (origin hm).2.2.2
  have hc : 0 < c := mul_pos Real.pi_pos hM
  have hκ0 : 0 < κ := lt_of_lt_of_le (sq_pos_of_pos hc) hκ
  have hs : c ≤ Real.sqrt κ := (Real.le_sqrt (by positivity) hκ0.le).2 hκ
  have hs0 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have he : Real.pi*u = w := by dsimp [u,w,c];ring
  have e := positive_rows hu hum
  rw [he] at e
  obtain ⟨z0,z1,z2⟩ := scaled_jets (by omega : 0 < M) hx.ne'
  change kerBarDeriv M 0 t = ((numer w/d^4:ℝ):ℂ) at z0
  change kerBarDeriv M 1 t = ((firstNum M w/d^4*c:ℝ):ℂ) at z1
  change kerBarDeriv M 2 t = ((secondNum M w/d^4*c*c:ℝ):ℂ) at z2
  have mag (l : ℕ) : ‖kerBarDeriv M l v‖ = ‖kerBarDeriv M l t‖ := folded M l v
  have cap : |(M:ℝ)*AetherPacking.centered v| = u := by rw [abs_mul,abs_of_pos hM];rfl
  dsimp only
  rw [mag 0, mag 1, mag 2, cap,z0,z1,z2]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,
    abs_of_pos hd,abs_of_pos hc]
  have first : |firstNum M w|/d^4*c/Real.sqrt κ ≤ |firstNum M w|/d^4 :=
    (div_le_iff₀ hs0).2 (mul_le_mul_of_nonneg_left hs (by positivity))
  have second : |secondNum M w|/d^4*c*c/κ ≤ |secondNum M w|/d^4 := by
    apply (div_le_iff₀ hκ0).2
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  exact ⟨(add_le_add (le_refl (|numer w|/d^4)) first).trans (by simpa only [add_div] using e.1),
    (add_le_add first second).trans (by simpa only [add_div] using e.2)⟩
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid
theorem matrix_step {M s : ℕ} (f : Fin s → ℝ)
    (h0 : kerBarDeriv M 0 0 = 1) (h1 : kerBarDeriv M 1 0 = 0)
    (h2 : kerBarDeriv M 2 0 = -(kerCurv M:ℂ)) (hκ : 0 < kerCurv M)
    (bound : ∀ t : Fin s,
      (∑ i ∈ Finset.univ.erase t, (‖kerBarDeriv M 0 (f t-f i)‖ + ‖kerBarDeriv M 1 (f t-f i)‖/Real.sqrt (kerCurv M))) ≤ 0.35 ∧
      (∑ i ∈ Finset.univ.erase t, (‖kerBarDeriv M 1 (f t-f i)‖/Real.sqrt (kerCurv M) + ‖kerBarDeriv M 2 (f t-f i)‖/kerCurv M)) ≤ 0.35) :
    ∀ i, ∑ j, ‖(1-sysMatBar M f) i j‖ ≤ 0.35 := by
  classical
  let B := 1-sysMatBar M f
  have hκ' : (kerCurv M:ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hd t : B (Sum.inl t) (Sum.inl t) = 0 ∧ B (Sum.inl t) (Sum.inr t) = 0 ∧
      B (Sum.inr t) (Sum.inl t) = 0 ∧ B (Sum.inr t) (Sum.inr t) = 0 := by
    simp [B,sysMatBar,sysMatOf,Matrix.one_apply,h0,h1,h2,hκ']
  have erase (t : Fin s) (a b : Fin s → ℝ) (ha : a t = 0) (hb : b t = 0) :
      ∑ k, a k + ∑ k, b k = ∑ k ∈ Finset.univ.erase t, (a k+b k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ t),ha,hb];ring
  intro i
  change ∑ j, ‖B i j‖ ≤ _
  cases i with
  | inl t =>
    rw [Fintype.sum_sum_type,erase t _ _ (by simp [(hd t).1]) (by simp [(hd t).2.1])]
    apply le_trans _ (bound t).1
    apply Finset.sum_le_sum
    intro j hj
    have e : t ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [B,Matrix.one_apply,sysMatBar,sysMatOf,e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_div]
  | inr t =>
    rw [Fintype.sum_sum_type,erase t _ _ (by simp [(hd t).2.2.1]) (by simp [(hd t).2.2.2])]
    apply le_trans _ (bound t).2
    apply Finset.sum_le_sum
    intro j hj
    have e : t ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [B,Matrix.one_apply,sysMatBar,sysMatOf,e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos hκ,norm_div]
end AetherClosedRows
namespace AetherClosedRows
open CSOffTheGrid
theorem row_bound {s M : ℕ} (hm : 2 ≤ M) (f : Fin s → ℝ) (hs : IsSeparated f (1/(M:ℝ))) :
    ∀ i, ∑ j, ‖(1-sysMatBar M f) i j‖ ≤ 0.35 := by
  have hM : 0 < M := by omega
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨h0,h1,h2,hnorm⟩ := origin hm
  apply matrix_step f h0 h1 h2 (lt_of_lt_of_le (by positivity) hnorm)
  intro t
  have P (i : Fin s) (hi : i ≠ t) := pointwise hm (f i-f t) (hs i t hi)
  have flip (l : ℕ) (i : Fin s) : ‖kerBarDeriv M l (f t-f i)‖ = ‖kerBarDeriv M l (f i-f t)‖ := by
    simpa only [neg_sub] using ker_norm_neg M l (f t-f i)
  constructor
  · apply AetherFejer.packed_indexed hM f hs t
    intro i hi
    rw [flip 0,flip 1]
    exact (P i hi).1
  · apply AetherFejer.packed_indexed hM f hs t
    intro i hi
    rw [flip 1,flip 2]
    exact (P i hi).2
end AetherClosedRows
namespace AetherMinimalRows
open CSOffTheGrid
theorem row_bound {s M : ℕ} (hm : 2 ≤ M) (f : Fin s → ℝ) (hs : IsSeparated f (1/(M:ℝ))) :
    ∀ i, ∑ j, ‖(1-sysMatBar M f) i j‖ ≤ 0.35 := AetherClosedRows.row_bound hm f hs
end AetherMinimalRows
end

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace CSOffTheGrid

theorem _root_.solution (M : ℕ) (hM : 2 ≤ M) {s : ℕ} (f : Fin s → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) (hsep : IsSeparated f (1 / (M : ℝ))) :
    (sysMatBar M f).det ≠ 0 ∧ opNorm (1 - sysMatBar M f) ≤ 0.3623 ∧
      opNorm (sysMatBar M f) ≤ 1.3623 ∧ opNorm (sysMatBar M f)⁻¹ ≤ 1.568 := by
  classical
  by_cases hs : s = 0
  · subst s
    haveI : Subsingleton (Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℂ) := inferInstance
    have hz : sysMatBar M f = 0 := Subsingleton.elim _ _
    have ho : (1 : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℂ) = 0 := Subsingleton.elim _ _
    have hd : (sysMatBar M f).det = 1 := by rw [hz, ← ho, Matrix.det_one]
    have hi : (sysMatBar M f)⁻¹ = 0 := Subsingleton.elim _ _
    rw [hd, hi, hz, ho, sub_zero]
    norm_num [opNorm]
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hkernel (l : ℕ) (x : ℝ) :
      starRingEnd ℂ (kerBarDeriv M l x) = (-1 : ℂ)^l * kerBarDeriv M l (-x) := by
    simp only [kerBarDeriv, map_mul, map_div₀, map_one, map_natCast, map_sum, map_pow,
      map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      ← Complex.exp_conj, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [mul_left_comm ((-1 : ℂ)^l)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : -2 * (Real.pi : ℂ) * -Complex.I * (j : ℂ) =
        (-1) * (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) := by push_cast; ring
    rw [hc, mul_pow]
    simp only [mul_neg, neg_mul, neg_neg, Complex.ofReal_ofNat]
    ring
  have hHerm : (sysMatBar M f).IsHermitian := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, sysMatBar, sysMatOf, hkernel, neg_sub, neg_div]
  let A := sysMatBar M f
  letI := Matrix.instCStarAlgebra (n := Fin s ⊕ Fin s)
  have hone : ‖(1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ)‖ ≤ 1 := by
    change ‖Matrix.toEuclideanCLM (n := Fin s ⊕ Fin s) (𝕜 := ℂ) 1‖ ≤ 1
    rw [map_one]
    apply ContinuousLinearMap.norm_id_le
  suffices h : ‖1 - A‖ ≤ 0.35 by
    have hu : IsUnit A := by
      simpa using (Units.oneSub (1-A) (lt_of_le_of_lt h (by norm_num))).isUnit
    have hd := A.isUnit_iff_isUnit_det.mp hu
    have hA := norm_sub_le (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ) (1-A)
    rw [sub_sub_cancel] at hA
    have he : A⁻¹ = 1 + (1-A)*A⁻¹ := by
      rw [sub_mul, one_mul, Matrix.mul_nonsing_inv _ hd]
      abel
    have hb := norm_add_le (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ) ((1-A)*A⁻¹)
    rw [← he] at hb
    have hm := (norm_mul_le (1-A) A⁻¹).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    change A.det ≠ 0 ∧ ‖1-A‖ ≤ _ ∧ ‖A‖ ≤ _ ∧ ‖A⁻¹‖ ≤ _
    exact ⟨hd.ne_zero, by linarith, by linarith, by linarith⟩
  let B := 1-A
  have hB : IsSelfAdjoint B := (IsSelfAdjoint.one _).sub (show IsSelfAdjoint A from hHerm)
  suffices hrow : ∀ i, ∑ j, ‖B i j‖ ≤ 0.35 by
    let r : NNReal := ⟨0.35, by norm_num⟩
    have hspec : spectralRadius ℂ B ≤ (r : ENNReal) := by
      refine iSup_le fun z => iSup_le fun hz => ?_
      rw [← Matrix.spectrum_toLin'] at hz
      obtain ⟨i, hi⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz)
      rw [mem_closedBall_iff_norm] at hi
      apply ENNReal.coe_le_coe.mpr
      change ‖z‖ ≤ 0.35
      calc
        ‖z‖ ≤ ‖z - B i i‖ + ‖B i i‖ := norm_le_norm_sub_add _ _
        _ ≤ (∑ j ∈ Finset.univ.erase i, ‖B i j‖) + ‖B i i‖ := add_le_add hi le_rfl
        _ = ∑ j, ‖B i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
        _ ≤ _ := hrow i
    rw [hB.spectralRadius_eq_nnnorm] at hspec
    exact ENNReal.coe_le_coe.mp hspec
  exact AetherMinimalRows.row_bound hM f hsep

end CSOffTheGrid
