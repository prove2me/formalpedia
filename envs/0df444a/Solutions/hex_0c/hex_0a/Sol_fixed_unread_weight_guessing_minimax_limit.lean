-- Prove2me | solution 1 for fixed_unread_weight_guessing_minimax_limit
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:27:59.970177+00:00
-- url     : https://prove2.me/submissions/362d9072-a57b-4338-897b-4d6eed44650b

import Definitions.hex_80.hex_cc.Def_B66P0203

open scoped BigOperators
open Set
noncomputable section

namespace BinomialMode

private theorem rpos (r : ℕ) : (0:ℝ)<(r:ℝ)+1 := by positivity

private theorem switch_mono (r : ℕ) : Monotone (switch r) :=
  fun a b h => div_le_div_of_nonneg_right (by exact_mod_cast h) (rpos r).le

private theorem switch_pos (r j : ℕ) (hj : 0<j) : 0<switch r j :=
  div_pos (by exact_mod_cast hj) (rpos r)

private theorem switch_lt_one (r j : ℕ) (hj : j≤r) : switch r j<1 := by
  have h : (j:ℝ)≤r := by exact_mod_cast hj
  exact (div_lt_one (rpos r)).2 (by linarith)

private theorem mass_pos (r j : ℕ) (hj : j≤r) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    0<modeMass r j p := by
  have C : (0:ℝ)<r.choose j := by exact_mod_cast Nat.choose_pos hj
  exact mul_pos (mul_pos C (pow_pos p0 _)) (pow_pos (sub_pos.2 p1) _)

theorem mass_nonneg (r j : ℕ) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    0≤modeMass r j p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _)) (pow_nonneg (sub_nonneg.2 hp.2) _)

private theorem adjacent_diff (r j : ℕ) (hj : j<r) (p : ℝ) :
    (j+1:ℝ)*(modeMass r (j+1) p-modeMass r j p)=
      (r.choose j:ℝ)*p^j*(1-p)^(r-(j+1))*(((r:ℝ)+1)*p-(j+1)) := by
  have h : (r.choose (j+1):ℝ)*(j+1:ℝ)=(r.choose j:ℝ)*((r:ℝ)-j) := by
    exact_mod_cast (by
      rw [←Nat.cast_sub hj.le]
      exact_mod_cast Nat.choose_succ_right_eq r j :
      (r.choose (j+1):ℝ)*(j+1:ℝ)=(r.choose j:ℝ)*((r:ℝ)-j))
  have E : (1-p)^(r-j)=(1-p)^(r-(j+1))*(1-p) := by
    nth_rw 1 [show r-j=r-(j+1)+1 by omega,pow_succ]
  simp only [modeMass,pow_succ p j,E]
  linear_combination p^j*(1-p)^(r-(j+1))*p*h

private theorem adjacent_le (r j : ℕ) (hj : j<r) {p : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (hs : switch r (j+1)≤p) :
    modeMass r j p≤modeMass r (j+1) p := by
  have B := (div_le_iff₀ (rpos r)).1 hs
  push_cast at B
  have M : 0≤(r.choose j:ℝ)*p^j*(1-p)^(r-(j+1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _)) (pow_nonneg (sub_nonneg.2 hp.2) _)
  have E : 0≤(j+1:ℝ)*(modeMass r (j+1) p-modeMass r j p) := by
    rw [adjacent_diff r j hj]
    exact mul_nonneg M (by linarith)
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right E (by positivity))

private theorem adjacent_ge (r j : ℕ) (hj : j<r) {p : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (hs : p≤switch r (j+1)) :
    modeMass r (j+1) p≤modeMass r j p := by
  have B := (le_div_iff₀ (rpos r)).1 hs
  push_cast at B
  have M : 0≤(r.choose j:ℝ)*p^j*(1-p)^(r-(j+1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _)) (pow_nonneg (sub_nonneg.2 hp.2) _)
  have E : (j+1:ℝ)*(modeMass r (j+1) p-modeMass r j p)≤0 := by
    rw [adjacent_diff r j hj]
    exact mul_nonpos_of_nonneg_of_nonpos M (by linarith)
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right E (by positivity))

theorem mass_mode (r j : ℕ) (jr : j≤r) {p : ℝ} (hp : p∈Icc (0:ℝ) 1)
    (lo : switch r j≤p) (hi : p≤switch r (j+1)) :
    ∀ k≤r,modeMass r k p≤modeMass r j p := by
  intro k kr
  rcases le_total k j with h | h
  · have go : ∀ (i : ℕ), k ≤ i → i ≤ j → modeMass r k p ≤ modeMass r i p := by
      intro i e
      induction i,e using Nat.le_induction with
      | base => intro _; rfl
      | succ i ki ih =>
        intro g
        exact (ih (by omega)).trans
          (adjacent_le r i (by omega) hp ((switch_mono r g).trans lo))
    exact go j h le_rfl
  · induction k, h using Nat.le_induction with
    | base => rfl
    | succ i ji ih =>
        apply (adjacent_ge r i (by omega) hp (hi.trans (switch_mono r (Nat.succ_le_succ ji)))).trans
        exact ih (by omega)

private theorem switch_match (r j : ℕ) (hj : j<r) :
    modeMass r j (switch r (j+1))=switchMass r (j+1) := by
  have hi : switch r (j+1)∈Icc (0:ℝ) 1 :=
    ⟨(switch_pos r _ (by omega)).le,(switch_lt_one r _ (by omega)).le⟩
  exact le_antisymm (adjacent_le r j hj hi le_rfl) (adjacent_ge r j hj hi le_rfl)

private theorem switch_cover (r : ℕ) {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    ∃ j≤r,switch r j≤p ∧ p≤switch r (j+1) := by
  classical
  have e : switch r (r+1)=1 := by unfold switch; push_cast; exact div_self (rpos r).ne'
  have ex : ∃ j,p≤switch r (j+1) := ⟨r,e ▸ hp.2⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (e ▸ hp.2),?_,Nat.find_spec ex⟩
  cases eq : Nat.find ex with
  | zero => simpa [switch] using hp.1
  | succ n =>
    exact le_of_not_ge fun h => (Nat.not_lt_of_ge (Nat.find_min' ex h)) (by omega)

private theorem mass_no_valley (r j : ℕ) (jr : j≤r)
    {a b p : ℝ} (a0 : 0≤a) (b1 : b≤1) (ap : a≤p) (pb : p≤b) :
    min (modeMass r j a) (modeMass r j b)≤modeMass r j p := by
  by_cases J : j=0
  · subst j
    apply (min_le_right _ _).trans
    simp only [modeMass,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul,Nat.sub_zero]
    exact pow_le_pow_left₀ (sub_nonneg.2 b1) (sub_le_sub_left pb 1) _
  by_cases R : j=r
  · subst j
    apply (min_le_left _ _).trans
    simp only [modeMass,Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one,one_mul]
    exact pow_le_pow_left₀ a0 ap _
  by_cases al : a=0
  · subst a
    have Z : modeMass r j 0=0 := by simp [modeMass,zero_pow J]
    exact (min_le_left _ _).trans (by rw [Z]; exact mass_nonneg r j ⟨ap,pb.trans b1⟩)
  by_cases bl : b=1
  · subst b
    have Z : modeMass r j 1=0 := by simp [modeMass,zero_pow (by omega : r-j≠0)]
    exact (min_le_right _ _).trans (by rw [Z]; exact mass_nonneg r j ⟨a0.trans ap,pb⟩)
  have a0' : 0<a := lt_of_le_of_ne a0 (Ne.symm al)
  have b1' : b<1 := lt_of_le_of_ne b1 bl
  have q0 : (0:ℝ)<r.choose j := by exact_mod_cast Nat.choose_pos jr
  let g (x : ℝ) := Real.log (r.choose j)+j*Real.log x+(r-j:ℕ)*Real.log (1-x)
  have log_eq (x : ℝ) (h : x∈Ioo (0:ℝ) 1) : Real.log (modeMass r j x)=g x := by
    have xp : 0<x := h.1
    have x1 : 0<1-x := sub_pos.2 h.2
    simp only [modeMass,g,Real.log_mul (mul_ne_zero q0.ne' (pow_ne_zero _ xp.ne'))
      (pow_ne_zero _ x1.ne'),Real.log_mul q0.ne' (pow_ne_zero _ xp.ne'),Real.log_pow]
  let U := Ioo (0:ℝ) 1
  have L : ConcaveOn ℝ U Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (fun _ h => h.1) (convex_Ioo _ _)
  have K : ConcaveOn ℝ U (fun x => Real.log (1-x)) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy A B A0 B0 AB
    have h := strictConcaveOn_log_Ioi.concaveOn.2
      (show 1-x∈Ioi (0:ℝ) from sub_pos.2 hx.2)
      (show 1-y∈Ioi (0:ℝ) from sub_pos.2 hy.2) A0 B0 AB
    simp only [smul_eq_mul] at h ⊢
    have E : A*(1-x)+B*(1-y)=1-(A*x+B*y) := by linear_combination AB
    simpa only [E] using h
  have G : ConcaveOn ℝ U g :=
    ((concaveOn_const _ (convex_Ioo (0:ℝ) 1)).add (L.smul (Nat.cast_nonneg j))).add
      (K.smul (Nat.cast_nonneg (r-j)))
  have AH : a∈U := ⟨a0',ap.trans_lt (pb.trans_lt b1')⟩
  have BH : b∈U := ⟨a0'.trans_le (ap.trans pb),b1'⟩
  have PH : p∈U := ⟨a0'.trans_le ap,pb.trans_lt b1'⟩
  have h := G.min_le_of_mem_Icc AH BH ⟨ap,pb⟩
  rw [←log_eq a AH,←log_eq b BH,←log_eq p PH] at h
  rcases le_total (modeMass r j a) (modeMass r j b) with e | e
  · rw [min_eq_left e]
    rw [min_eq_left ((Real.log_le_log_iff (mass_pos r j jr AH.1 AH.2)
      (mass_pos r j jr BH.1 BH.2)).2 e)] at h
    exact (Real.log_le_log_iff (mass_pos r j jr AH.1 AH.2) (mass_pos r j jr PH.1 PH.2)).1 h
  · rw [min_eq_right e]
    rw [min_eq_right ((Real.log_le_log_iff (mass_pos r j jr BH.1 BH.2)
      (mass_pos r j jr AH.1 AH.2)).2 e)] at h
    exact (Real.log_le_log_iff (mass_pos r j jr BH.1 BH.2) (mass_pos r j jr PH.1 PH.2)).1 h

private def tick (k : ℕ) : ℝ := (1+1/(k:ℝ))^k

private theorem tick_mono {u v : ℕ} (u0 : 0<u) (uv : u≤v) : tick u≤tick v := by
  have U : (0:ℝ)<u := by exact_mod_cast u0
  have UV : (u:ℝ)≤v := by exact_mod_cast uv
  have V := U.trans_le UV
  have A : 0≤(u:ℝ)/v := (div_pos U V).le
  have A1 : (u:ℝ)/v≤1 := (div_le_one V).2 UV
  have B : 0≤1-(u:ℝ)/v := sub_nonneg.2 A1
  have p : 0<1+1/(u:ℝ) := by positivity
  have q : 0<1+1/(v:ℝ) := by positivity
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+1/(u:ℝ)∈Ioi 0 from p) (mem_Ioi.2 (zero_lt_one : (0:ℝ)<1))
    A B (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at h
  have E : (u:ℝ)/v*(1+1/(u:ℝ))+(1-(u:ℝ)/v)*1=1+1/(v:ℝ) := by
    field_simp [U.ne',V.ne'] <;> ring
  rw [E] at h
  have H := mul_le_mul_of_nonneg_left h V.le
  have VU : (v:ℝ)*((u:ℝ)/v)=u := by field_simp [V.ne']
  rw [←mul_assoc,VU] at H
  exact (Real.log_le_log_iff (pow_pos p _) (pow_pos q _)).1 (by simpa [tick,Real.log_pow] using H)

private theorem switch_fraction (r k : ℕ) (h : k≤r) :
    switchMass r k=(r.choose k:ℝ)*(k:ℝ)^k*((r-k:ℕ)+1:ℝ)^(r-k)/((r:ℝ)+1)^r := by
  have E : 1-switch r k=((r-k:ℕ)+1:ℝ)/((r:ℝ)+1) := by
    push_cast [Nat.cast_sub h]
    unfold switch
    field_simp [(rpos r).ne'] <;> ring
  have P : ((r:ℝ)+1)^r=((r:ℝ)+1)^k*((r:ℝ)+1)^(r-k) := by
    rw [←pow_add,Nat.add_sub_of_le h]
  rw [switchMass,modeMass,E,switch,div_pow,div_pow,P]
  field_simp [(rpos r).ne'] <;> ring

private theorem switch_compare (r k : ℕ) (k0 : 0<k) (kr : k<r) :
    switchMass r (k+1)*tick (r-k)=switchMass r k*tick k := by
  let a := r-(k+1)
  have ak : r-k=a+1 := by dsimp [a]; omega
  have K : (0:ℝ)<k := by exact_mod_cast k0
  have A : (0:ℝ)<(a:ℝ)+1 := by positivity
  have A' : (0:ℝ)<(a:ℝ)+1+1 := by positivity
  have E (x : ℝ) (hx : x≠0) : 1+1/x=(x+1)/x := by field_simp
  have ch : (r.choose (k+1):ℝ)*(k+1:ℝ)=(r.choose k:ℝ)*(a+1:ℝ) := by
    exact_mod_cast (ak ▸ Nat.choose_succ_right_eq r k)
  rw [switch_fraction r (k+1) (by omega),switch_fraction r k kr.le]
  change (_/((r:ℝ)+1)^r)*tick (r-k)=(_/((r:ℝ)+1)^r)*tick k
  rw [ak]
  simp only [tick,Nat.cast_add,Nat.cast_one,pow_succ, E _ A.ne',E _ K.ne',div_pow]
  let U := (a:ℝ)+1
  let V := U+1
  let W := (k:ℝ)+1
  let Z := ((r:ℝ)+1)^r
  change ((r.choose (k+1):ℝ)*(W^k*W)*U^a/Z)*(V^a/U^a*(V/U))=
    ((r.choose k:ℝ)*(k:ℝ)^k*(V^a*V)/Z)*(W^k/(k:ℝ)^k)
  change (r.choose (k+1):ℝ)*W=(r.choose k:ℝ)*U at ch
  have pU : U≠0 := A.ne'
  have pZ : Z≠0 := pow_ne_zero _ (rpos r).ne'
  calc
    _ = ((r.choose (k+1):ℝ)*W)*(W^k*(V^a*V))/(Z*U) := by
      field_simp [pU,pZ] <;> ring
    _ = _ := by
      rw [ch]
      field_simp [pU,pZ,K.ne'] <;> ring

private theorem switch_center_le (r : ℕ) (hr : 0<r) (k : ℕ) (k0 : 0<k) (kr : k≤r) :
    switchMass r (center r)≤switchMass r k := by
  have c0 : 0<center r := by unfold center; omega
  have cr : center r≤r := by unfold center; omega
  have step (j : ℕ) (j0 : 0<j) (jr : j<r) :
      (j≤r-j → switchMass r (j+1)≤switchMass r j) ∧
      (r-j≤j → switchMass r j≤switchMass r (j+1)) := by
    have A := switch_compare r j j0 jr
    have U : 0<tick (r-j) := by unfold tick; positivity
    have B : 0≤switchMass r j :=
      (mass_pos r j jr.le (switch_pos r j j0) (switch_lt_one r j jr.le)).le
    constructor
    · intro h
      apply (mul_le_mul_iff_left₀ U).1
      rw [A]
      exact mul_le_mul_of_nonneg_left (tick_mono j0 h) B
    · intro h
      apply (mul_le_mul_iff_left₀ U).1
      rw [A]
      exact mul_le_mul_of_nonneg_left (tick_mono (by omega) h) B
  rcases le_total k (center r) with h | h
  · have go : ∀ j,k≤j → j≤center r → switchMass r j≤switchMass r k := by
      intro j h
      induction j,h using Nat.le_induction with
      | base => intro _; rfl
      | succ i ki ih =>
          intro hi
          have C := hi
          unfold center at C
          exact ((step i (by omega) (by omega)).1 (by omega)).trans (ih (by omega))
    exact go (center r) h le_rfl
  · induction k, h using Nat.le_induction with
    | base => rfl
    | succ i ci ih =>
        apply (ih (by omega) (by omega)).trans
        apply (step i (by omega) (by omega)).2
        unfold center at ci
        omega

theorem center_mode_minimum (r : ℕ) (hr : 0<r) :
    (∀ p∈Icc (0:ℝ) 1,∃ j≤r,switchMass r (center r)≤modeMass r j p) ∧
    (∀ j≤r,modeMass r j (switch r (center r))≤switchMass r (center r)) := by
  have c0 : 0<center r := by unfold center; omega
  have cr : center r≤r := by unfold center; omega
  have V : switchMass r (center r)≤1 := by
    unfold switchMass modeMass
    have P := switch_pos r (center r) c0
    have Q := switch_lt_one r (center r) cr
    have E := Finset.single_le_sum (s:=Finset.range (r+1))
      (f:=fun j => (r.choose j:ℝ)*switch r (center r)^j*(1-switch r (center r))^(r-j))
      (fun j _ => (mass_nonneg r j (p:=switch r (center r)) ⟨P.le,Q.le⟩))
      (Finset.mem_range.2 (by omega : center r<r+1))
    have A := add_pow (switch r (center r)) (1-switch r (center r)) r
    rw [add_sub_cancel,one_pow] at A
    apply E.trans_eq
    refine Eq.trans ?_ A.symm
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro p hp
    obtain ⟨j,jr,l,h⟩ := switch_cover r hp
    refine ⟨j,jr,le_trans (le_min ?_ ?_) (mass_no_valley _ _ jr ?_ ?_ l h)⟩
    · by_cases j0 : j=0
      · subst j
        simpa [switch,modeMass] using V
      · exact switch_center_le r hr j (by omega) jr
    · by_cases e : j=r
      · subst j
        simpa [switch,modeMass,div_self (rpos r).ne'] using V
      · rw [switch_match r j (by omega)]
        exact switch_center_le _ hr _ (by omega) (by omega)
    · exact div_nonneg (Nat.cast_nonneg _) (rpos r).le
    · have T := switch_mono r (Nat.succ_le_succ jr)
      simpa [switch,div_self (rpos r).ne'] using T
  · apply mass_mode r _ cr ⟨(switch_pos r _ c0).le,(switch_lt_one r _ cr).le⟩ le_rfl
    exact switch_mono r (Nat.le_succ _)

end BinomialMode

namespace GuessWeight

private theorem sum_bool (f : Bool→ℝ) : (∑ b,f b)=f false+f true := by
  have E : (Finset.univ : Finset Bool)={false,true} := by decide
  rw [E]
  simp

private theorem input_split (p : ℝ) {n : ℕ} (x : Bits (n+1)) (i : Fin (n+1)) :
    inputWeight p x=chance p (x i)*inputWeight p (fun j=>x (i.succAbove j)) :=
  Fin.prod_univ_succAbove (fun j=>chance p (x j)) i

private theorem count_split {n : ℕ} (x : Bits (n+1)) (i : Fin (n+1)) :
    count x=bit (x i)+count (fun j=>x (i.succAbove j)) :=
  Fin.sum_univ_succAbove (fun j=>bit (x j)) i

private theorem expect_split (p : ℝ) {n : ℕ} (i : Fin (n+1)) (f : Bool→Bits n→ℝ) :
    (∑ x : Bits (n+1),inputWeight p x*f (x i) (fun j=>x (i.succAbove j)))=
    (1-p)*(∑ y : Bits n,inputWeight p y*f false y)+p*(∑ y : Bits n,inputWeight p y*f true y) := by
  let E := Fin.insertNthEquiv (fun _ : Fin (n+1)=>Bool) i
  rw [← E.sum_comp, Fintype.sum_prod_type]
  simp only [E, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    input_split p _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc,←Finset.mul_sum]
  rw [sum_bool]
  rfl

private theorem input_nonneg {p : ℝ} (hp : p∈Icc (0:ℝ) 1) {n : ℕ} (x : Bits n) :
    0 ≤ inputWeight p x := by
  unfold inputWeight
  exact Finset.prod_nonneg fun i _ => by
    cases h:x i <;> simp [chance,h,hp.1,sub_nonneg.2 hp.2]

private theorem input_sum (p : ℝ) (n : ℕ) : (∑ x : Bits n,inputWeight p x)=1 := by
  induction n with
  | zero => simp [inputWeight]
  | succ n ih =>
    have H := expect_split p (0 : Fin (n+1)) (fun _ _=>1)
    simp only [mul_one,ih] at H
    rw [H]
    ring

def bitMass (n j : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Bits n,if count x=j then inputWeight p x else 0

private theorem bitMass_eq (n j : ℕ) (p : ℝ) :
    bitMass n j p=(n.choose j:ℝ)*p^j*(1-p)^(n-j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [bitMass,count,inputWeight]
    | succ j => simp [bitMass,count]
  | succ n ih =>
    have E := expect_split p (0 : Fin (n+1))
      (fun b y => if bit b+count y=j then 1 else 0)
    have L : (∑ x : Bits (n+1),inputWeight p x*
        (if bit (x 0)+count (fun i=>x ((0:Fin (n+1)).succAbove i))=j then 1 else 0))=
          bitMass (n+1) j p := by
      unfold bitMass
      apply Finset.sum_congr rfl
      intro x _
      rw [←count_split x (0 : Fin (n+1))]
      split <;> simp
    rw [L] at E
    have A : (∑ y : Bits n,inputWeight p y*(if bit false+count y=j then 1 else 0))=bitMass n j p := by
      unfold bitMass
      exact Finset.sum_congr rfl fun y _ => by simp [bit]
    rw [A] at E
    cases j with
    | zero =>
      simp [bit,Nat.choose_zero_right,ih,pow_succ] at E ⊢
      rw [E]
      ring
    | succ j =>
      have B : (∑ y : Bits n,inputWeight p y*(if bit true+count y=j+1 then 1 else 0))=
          bitMass n j p := by
        unfold bitMass
        apply Finset.sum_congr rfl
        intro y _
        have K : bit true+count y=j+1 ↔ count y=j := by unfold bit; simp; omega
        rw [if_congr K rfl rfl]
        split <;> simp
      change bitMass (n+1) (j+1) p=_ at E
      rw [B,ih,ih] at E
      by_cases J : j<n
      · rw [E,Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,pow_succ p j]
        have D : n-j=n-(j+1)+1 := by omega
        rw [D]
        simp only [pow_succ (1-p) (n-(j+1))]
        ring
      · have h := Nat.choose_eq_zero_of_lt (show n<j+1 by omega)
        rw [h,Nat.cast_zero] at E
        rw [E,Nat.choose_succ_succ',h,add_zero,Nat.add_sub_add_right,pow_succ p j]
        ring

theorem binomial_leaf_value {r : ℕ} {p : ℝ} (g : Guess r) :
    (∑ x : Bits r,inputWeight p x*g.val (countIndex x))=
      ∑ i : Fin (r+1),((r.choose i:ℝ)*p^(i:ℕ)*(1-p)^(r-i))*g.val i := by
  symm
  simp_rw [←bitMass_eq]
  let index (x : Bits r) := countIndex x
  change (∑ i : Fin (r+1),bitMass r i p*g.val i)=
    ∑ x : Bits r,inputWeight p x*g.val (index x)
  unfold bitMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (index x)]
  · simp [index,countIndex]
  · intro i _ ne
    have d : count x≠i := fun q => ne (Fin.ext q.symm)
    simp [d]
  · simp

theorem binomial_leaf_envelope {r : ℕ} {p v : ℝ} (h : ∀ j≤r,(r.choose j:ℝ)*p^j*(1-p)^(r-j)≤v)
    (g : Guess r) :
    (∑ x : Bits r,inputWeight p x*g.val (countIndex x))≤v := by
  rw [binomial_leaf_value]
  calc
    _ ≤ ∑ i : Fin (r+1),v*g.val i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h i (by omega)) (g.property.1 i)
    _ = v := by rw [←Finset.mul_sum,g.property.2,mul_one]

/-- I.i.d. averaging of any adaptive strategy is bounded by the best
possible i.i.d. leaf guess. The hypothesis is only about the unobserved bits. -/
theorem adaptive_expectation_le {r n : ℕ} (T : ReadTree r n) {p v : ℝ}
    (hp : p∈Icc (0:ℝ) 1)
    (leaf : ∀ g : Guess r,(∑ x : Bits r,inputWeight p x*g.val (countIndex x))≤v) :
    (∑ x : Bits (r+n),inputWeight p x*T.score x)≤v := by
  induction T with
  | guess g => exact leaf g
  | @query n i L H l h =>
    simp only [ReadTree.score]
    have E := expect_split p i (fun b x => if b then H.score x else L.score x)
    simp only [Bool.false_eq_true,if_false,if_true] at E
    refine E.trans_le ?_
    calc
      _ ≤ (1-p)*v+p*v := add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.2 hp.2))
        (mul_le_mul_of_nonneg_left h hp.1)
      _ = v := by ring
  | @mix k a L H l h =>
    simp only [ReadTree.score,mul_add,Finset.sum_add_distrib]
    have S (b : ℝ) (U : ReadTree r k) : (∑ x,inputWeight p x*(b*U.score x))=
        b*(∑ x,inputWeight p x*U.score x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [S,S]
    calc
      _ ≤ (1-a.val)*v+a.val*v := add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.2 a.property.2))
        (mul_le_mul_of_nonneg_left h a.property.1)
      _ = v := by ring

/-- A worst-case input is bounded by the same prior-average envelope. -/
theorem adaptive_worst_case_le {r n : ℕ} (T : ReadTree r n) {p v : ℝ}
    (hp : p∈Icc (0:ℝ) 1)
    (leaf : ∀ g : Guess r,(∑ x : Bits r,inputWeight p x*g.val (countIndex x))≤v) :
    ∃ x : Bits (r+n),T.score x≤v := by
  by_contra! h
  have sum := adaptive_expectation_le T hp leaf
  have S : v<∑ x,inputWeight p x*T.score x := by
    have NE : ∃ x : Bits (r+n),0 < inputWeight p x := by
      by_contra! h
      have E : (∑ x : Bits (r+n),inputWeight p x)=0 := Finset.sum_eq_zero fun x _ =>
        le_antisymm (h x) (input_nonneg hp x)
      rw [input_sum] at E
      norm_num at E
    obtain ⟨x,hx⟩ := NE
    have L := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun x=>inputWeight p x*v)
      (g:=fun x=>inputWeight p x*T.score x)
      (fun y _=>mul_le_mul_of_nonneg_left (h y).le (input_nonneg hp y))
      ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x) hx⟩
    rwa [←Finset.sum_mul,input_sum,one_mul] at L
  exact (not_lt_of_ge sum) S

private theorem score_bounds {r n : ℕ} (t : ReadTree r n) (x : Bits (r+n)) :
    0≤t.score x ∧ t.score x≤1 := by
  induction t with
  | guess g =>
    change 0≤g.val _ ∧ g.val _≤1
    refine ⟨g.property.1 _,?_⟩
    exact (Finset.single_le_sum (fun i _ => g.property.1 i) (Finset.mem_univ _)).trans_eq g.property.2
  | query i L H l h =>
    simp only [ReadTree.score]
    split
    · exact h _
    · exact l _
  | mix a L H l h =>
    simp only [ReadTree.score]
    have A := a.property
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 A.2) (l x).1) (mul_nonneg A.1 (h x).1),?_⟩
    have F := add_le_add (mul_le_mul_of_nonneg_left (l x).2 (sub_nonneg.2 A.2))
      (mul_le_mul_of_nonneg_left (h x).2 A.1)
    simpa using F

private theorem hidden_count_le {r N : ℕ} (e : Fin r ↪ Fin N) (x : Bits N) :
    count (fun i=>x (e i))≤count x := by
  unfold count
  have E : (∑ j∈Finset.univ.image e,bit (x j))=(∑ i : Fin r,bit (x (e i))) :=
    Finset.sum_image e.injective.injOn
  rw [←E]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- A fixed set of hidden coordinates can be realized by actual distinct
queries. No entry in this set is queried by the construction. -/
theorem hide {r n : ℕ} (e : Fin r ↪ Fin (r+n)) (g : ℕ→Guess r) (offset : ℕ) :
    ∃ T : ReadTree r n,∀ x : Bits (r+n),
      T.score x=(g (offset+(count x-count (fun i=>x (e i))))).val
        (countIndex (fun i=>x (e i))) := by
  induction n generalizing offset with
  | zero =>
    refine ⟨.guess (g offset),fun x => ?_⟩
    let p : Fin r ≃ Fin r := Equiv.ofBijective e ⟨e.injective,
      Finite.surjective_of_injective e.injective⟩
    have E : count (fun i=>x (e i))=count x := by
      unfold count
      exact p.sum_comp (fun j=>bit (x j))
    have C : countIndex (fun i=>x (e i))=countIndex x := Fin.ext E
    simp [ReadTree.score,E,C]
  | succ n ih =>
    have missing : ∃ j : Fin (r+n+1),∀ i,j≠e i := by
      by_contra! hx
      have B := Fintype.card_le_of_surjective e (fun j => by
        obtain ⟨i,h⟩ := hx j
        exact ⟨i,h.symm⟩)
      simp only [Fintype.card_fin] at B
      omega
    obtain ⟨j,hj⟩ := missing
    let k : Fin r ↪ Fin (r+n) := {
      toFun := fun i=>(finSuccAboveEquiv j).symm ⟨e i,(hj i).symm⟩
      inj' := by
        intro i i' h
        have B := congrArg (finSuccAboveEquiv j) h
        simp only [Equiv.apply_symm_apply] at B
        exact e.injective (congrArg Subtype.val B) }
    have K (i : Fin r) : j.succAbove (k i)=e i := by
      exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨e i,(hj i).symm⟩)
    obtain ⟨U,hu⟩ := ih k offset
    obtain ⟨V,hv⟩ := ih k (offset+1)
    refine ⟨.query j U V,fun x=>?_⟩
    let y : Bits (r+n) := fun i=>x (j.succAbove i)
    have e1 : count (fun i=>y (k i))=count (fun i=>x (e i)) := by simp [y,K]
    have I : countIndex (fun i=>y (k i))=countIndex (fun i=>x (e i)) := Fin.ext e1
    have e2 : count x=bit (x j)+count y := count_split x j
    have le := hidden_count_le k y
    rw [e1] at le
    simp only [ReadTree.score]
    change (if x j then V.score y else U.score y)=_
    by_cases h : x j=true
    · have e3 : count x=1+count y := by simpa [bit,h] using e2
      rw [if_pos h,hv,I,e1,e3]
      have a : offset+1+(count y-count (fun i=>x (e i)))=
          offset+(1+count y-count (fun i=>x (e i))) := by omega
      rw [a]
    · rw [if_neg h,hu,I,e1,e2]
      have hf : x j=false := Bool.eq_false_iff.2 h
      simp [hf,bit]

private theorem uniform_mix {r n : ℕ} {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (T : ι→ReadTree r n) :
    ∃ A : ReadTree r n,∀ x,A.score x=(∑ i∈s,(T i).score x)/(s.card:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s ha ih =>
    by_cases h : s.Nonempty
    · obtain ⟨V,v⟩ := ih h
      have S₀ : (0:ℝ)<(s.card:ℝ) := by exact_mod_cast Finset.card_pos.2 h
      let p : {p : ℝ // p∈Icc (0:ℝ) 1} :=
        ⟨1/((s.card:ℝ)+1),⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩⟩
      refine ⟨.mix p V (T a),fun x=>?_⟩
      simp only [ReadTree.score,v,p,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      have E : (s.card:ℝ)+1≠0 := by positivity
      field_simp [S₀.ne',E] <;> ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]
      exact ⟨T a,by simp⟩

private theorem sum_chance {N : ℕ} (x : Bits N) (f : Bool→ℝ) :
    (∑ i,f (x i))=((N:ℝ)-count x)*f false+(count x:ℝ)*f true := by
  have E (i : Fin N) : f (x i)=(1-(bit (x i):ℝ))*f false+(bit (x i):ℝ)*f true := by
    cases h:x i <;> simp [bit,h]
  simp only [E,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,count,Nat.cast_sum]

def populationRate {N : ℕ} (x : Bits N) : ℝ := (count x:ℝ)/(N:ℝ)

private theorem population_unit {N : ℕ} (x : Bits N) : populationRate x∈Icc (0:ℝ) 1 := by
  by_cases h : N=0
  · simp [populationRate,h]
  have d : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero h
  exact ⟨by unfold populationRate; positivity,(div_le_one d).2 (by exact_mod_cast count_le x)⟩

private theorem independent_seeds {N : ℕ} (hn : 0<N) (x : Bits N) (r : ℕ) (f : Bits r→ℝ) :
    (∑ s : Fin r→Fin N, f (fun i=>x (s i)))/(N:ℝ)^r=
      ∑ y : Bits r,inputWeight (populationRate x) y*f y := by
  have D : (0:ℝ)<N := by exact_mod_cast hn
  induction r with
  | zero =>
    have h : (fun s : Fin 0→Fin N => f (fun i=>x (s i)))=fun _=>f Fin.elim0 := by
      funext s
      congr 1
      funext i
      exact i.elim0
    have q : (fun y : Bits 0=>f y)=fun _=>f Fin.elim0 := by
      funext y
      congr 1
      funext i
      exact i.elim0
    rw [h]
    simp only [pow_zero,div_one,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    have Q (y : Bits 0) : f y=f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    simp only [Q,inputWeight,Finset.univ_eq_empty,Finset.prod_empty,one_mul,
      Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
  | succ r ih =>
    let F (b : Bool) (y : Bits r) := f ((0:Fin (r+1)).insertNth b y)
    have S := expect_split (populationRate x) (0:Fin (r+1)) F
    have H (y : Bits (r+1)) : F (y 0) (fun i=>y ((0:Fin (r+1)).succAbove i))=f y := by
      change f ((0:Fin (r+1)).insertNth (y 0) ((0:Fin (r+1)).removeNth y))=f y
      simp
    simp only [H] at S
    rw [S]
    let E := Fin.insertNthEquiv (fun _ : Fin (r+1)=>Fin N) (0:Fin (r+1))
    rw [←E.sum_comp,Fintype.sum_prod_type]
    have K (a : Fin N) (z : Fin r→Fin N) :
        f (fun i=>x (E (a,z) i))=F (x a) (fun i=>x (z i)) := by
      congr 1
      funext i
      refine Fin.succAboveCases (0:Fin (r+1)) ?_ (fun j=>?_) i
      · simp [E]
      · simp [E]
    simp only [K]
    have U (a : Fin N) := (div_eq_iff (pow_ne_zero r D.ne')).1 (ih (F (x a)))
    simp only [U,←Finset.sum_mul,pow_succ]
    have X := sum_chance x (fun b => ∑ y,inputWeight (populationRate x) y*F b y)
    rw [X]
    unfold populationRate
    field_simp [D.ne'] <;> ring

private theorem collision_pair {r N : ℕ} (i j : Fin (r+1)) (ne : i≠j) :
    (Finset.univ.filter fun s : Fin (r+1)→Fin N=>s i=s j).card=N^r := by
  classical
  obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq ne.symm
  let E : {s : Fin (r+1)→Fin N // s i=s (i.succAbove j')} ≃ (Fin r→Fin N) := {
    toFun := fun s=>i.removeNth s.val
    invFun := fun z=>⟨i.insertNth (z j') z,by simp⟩
    left_inv := by
      intro s
      apply Subtype.ext
      have h := s.property
      change i.insertNth (s.val (i.succAbove j')) (i.removeNth s.val)=s.val
      rw [←h]
      simp
    right_inv := fun z=>Fin.removeNth_insertNth _ _ _ }
  have C := Fintype.card_congr E
  simpa [Fintype.card_subtype,Fintype.card_fun] using C

private theorem collision_count (N r : ℕ) (h0 : 0<r) :
    (Finset.univ.filter fun s : Fin r→Fin N=>¬Function.Injective s).card≤r^2*N^(r-1) := by
  classical
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  let bad := (Finset.univ.filter fun s : Fin (t+1)→Fin N=>¬Function.Injective s)
  let pairBad (p : Fin (t+1)×Fin (t+1)) :=
    Finset.univ.filter fun s : Fin (t+1)→Fin N=>p.1≠p.2 ∧ s p.1=s p.2
  have B : bad ⊆ Finset.univ.biUnion pairBad := by
    intro s hs
    have hn : ¬Function.Injective s := (Finset.mem_filter.1 hs).2
    simp only [Function.Injective,not_forall,_root_.not_imp] at hn
    obtain ⟨i,j,hij,ne⟩ := hn
    exact Finset.mem_biUnion.2 ⟨(i,j),Finset.mem_univ _,Finset.mem_filter.2 ⟨Finset.mem_univ _,ne,hij⟩⟩
  calc
    bad.card ≤ (Finset.univ.biUnion pairBad).card := Finset.card_le_card B
    _ ≤ ∑ p,(pairBad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin (t+1)×Fin (t+1),N^t := by
      apply Finset.sum_le_sum
      intro p _
      by_cases h : p.1=p.2
      · simp [pairBad,h]
      · simpa [pairBad,h] using (collision_pair (N:=N) p.1 p.2 h).le
    _ = (t+1)^2*N^(t+1-1) := by simp [Finset.sum_const,Fintype.card_prod,pow_two,nsmul_eq_mul]

def observedRate (n k : ℕ) : ℝ := min 1 ((k:ℝ)/(n:ℝ))

private theorem observed_unit (n k : ℕ) : observedRate n k∈Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

private theorem observed_close {r n K j : ℕ} (hn : 0<n) (hk : K≤r+n)
    (hj : j≤r) (H : j≤K) :
    |observedRate n (K-j)-(K:ℝ)/((r+n:ℕ):ℝ)|≤(r:ℝ)/(n:ℝ) := by
  have N : (0:ℝ)<n := by exact_mod_cast hn
  have T : (0:ℝ)<((r+n:ℕ):ℝ) := by exact_mod_cast (by omega : 0<r+n)
  let p := (K:ℝ)/((r+n:ℕ):ℝ)
  have p0 : 0≤p := by unfold p; positivity
  have p1 : p≤1 := (div_le_one T).2 (by exact_mod_cast hk)
  have C : (r:ℝ)≥j := by exact_mod_cast hj
  have E : ((K-j:ℕ):ℝ)/(n:ℝ)-p=(p*(r:ℝ)-(j:ℝ))/(n:ℝ) := by
    unfold p
    push_cast [Nat.cast_sub H]
    field_simp [N.ne',show (r:ℝ)+(n:ℝ)≠0 by positivity] <;> ring
  have low : -((r:ℝ)/n)≤((K-j:ℕ):ℝ)/n-p := by
    rw [E,←neg_div]
    exact div_le_div_of_nonneg_right (by linarith [mul_nonneg p0 (Nat.cast_nonneg r)]) N.le
  have high : ((K-j:ℕ):ℝ)/n-p≤(r:ℝ)/n := by
    rw [E]
    exact div_le_div_of_nonneg_right (by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg r) p1, Nat.cast_nonneg (α:=ℝ) j]) N.le
  change |min 1 (((K-j:ℕ):ℝ)/(n:ℝ))-p|≤_
  apply abs_le.2
  constructor
  · rw [←min_sub_sub_right]
    exact le_min (by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) r) N.le]) low
  · exact (sub_le_sub_right (min_le_right _ _) _).trans high

private def fallback {r : ℕ} (g : Guess r) : (n : ℕ)→ReadTree r n
  | 0 => .guess g
  | n+1 => let t := fallback g n; .query 0 t t

theorem sample_approximation (r n : ℕ) (hr : 0<r) (hn : 0<n) (ε : ℝ) (ep : 0≤ε)
    (g : ℝ→Guess r)
    (close : ∀ (p q : ℝ),p∈Icc (0:ℝ) 1 → q∈Icc (0:ℝ) 1 → |q-p|≤(r:ℝ)/(n:ℝ) →
      ∀ j,(g p).val j-ε≤(g q).val j) :
    ∃ T : ReadTree r n,∀ x : Bits (r+n),
      (∑ y : Bits r,inputWeight (populationRate x) y*(g (populationRate x)).val (countIndex y))-
        ε-((r:ℝ)^2/((r+n:ℕ):ℝ))≤T.score x := by
  classical
  let N := r+n
  have Np : 0<N := by dsimp [N]; omega
  have NR : (0:ℝ)<N := by exact_mod_cast Np
  let u (k : ℕ) := g (observedRate n k)
  let Seed := Fin r→Fin N
  let A (s : Seed) : ReadTree r n :=
    if h : Function.Injective s then Classical.choose (hide ⟨s,h⟩ u 0) else fallback (g 0) n
  obtain ⟨T,ts⟩ := uniform_mix (Finset.univ : Finset Seed)
    ⟨fun _=>⟨0,Np⟩,Finset.mem_univ _⟩ A
  refine ⟨T,?_⟩
  intro x
  let p := populationRate x
  let f (y : Bits r) := (g p).val (countIndex y)
  let fail (s : Seed) : ℝ := if Function.Injective s then 0 else 1
  have np : 0<(N:ℝ)^r := pow_pos NR r
  have h (s : Seed) : f (fun i=>x (s i))-ε-fail s≤(A s).score x := by
    by_cases hs : Function.Injective s
    · have C := Classical.choose_spec (hide ⟨s,hs⟩ u 0) x
      let J := count (fun i=>x (s i))
      have hJ : J≤r := count_le _
      have HK : J≤count x := hidden_count_le ⟨s,hs⟩ x
      have near := observed_close hn (count_le x) hJ HK
      have P := close p (observedRate n (count x-J)) (population_unit x)
        (observed_unit _ _) near (countIndex (fun i=>x (s i)))
      simp only [fail,hs,if_true,sub_zero,A,dif_pos]
      rw [C,Nat.zero_add]
      exact P
    · have G : f (fun i=>x (s i))≤1 := by
        apply (Finset.single_le_sum (fun j _ => (g p).property.1 j) (Finset.mem_univ _)).trans_eq
        exact (g p).property.2
      have Z := (score_bounds (A s) x).1
      simp only [fail,hs,if_false]
      linarith
  have R : Fintype.card Seed=N^r := by simp [Seed,Fintype.card_fun]
  have F : (∑ s : Seed,fail s)=((Finset.univ.filter fun s : Seed=>¬Function.Injective s).card:ℝ) := by
    calc
      _ = ∑ s∈(Finset.univ.filter fun s : Seed=>¬Function.Injective s),(1:ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : Function.Injective s <;> simp [fail,hs]
      _ = _ := by simp
  have Fc : (∑ s : Seed,fail s)/(N:ℝ)^r≤(r:ℝ)^2/(N:ℝ) := by
    rw [F]
    apply (div_le_iff₀ np).2
    have E : (r:ℝ)^2/(N:ℝ)*(N:ℝ)^r=(r:ℝ)^2*(N:ℝ)^(r-1) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp [NR.ne'] <;> ring
    rw [E]
    exact_mod_cast collision_count N r hr
  have H := Finset.sum_le_sum (s := (Finset.univ:Finset Seed)) (fun s _ => h s)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,R,nsmul_eq_mul,Nat.cast_pow] at H
  have HH := (div_le_div_iff_of_pos_right np).2 H
  rw [sub_div,sub_div, mul_div_cancel_left₀ _ np.ne',independent_seeds Np x r f] at HH
  have TT := ts x
  simp only [Finset.card_univ,R,Nat.cast_pow] at TT
  rw [TT]
  exact (sub_le_sub_left Fc _).trans HH

end GuessWeight

open scoped BigOperators
open Set BinomialMode GuessWeight

private theorem mode_mass_continuous (r j : ℕ) : Continuous (modeMass r j) := by
  unfold modeMass
  fun_prop

private theorem continuous_rule (r : ℕ) (hr : 0<r) (δ : ℝ) (hδ : 0<δ) :
    ∃ g : ℝ→Guess r,
      (∀ i,Continuous (fun p => (g p).val i)) ∧
      (∀ p∈Icc (0:ℝ) 1,switchMass r (BinomialMode.center r)-δ ≤ ∑ i : Fin (r+1),modeMass r i p*(g p).val i) := by
  let v := switchMass r (BinomialMode.center r)
  let u (p : ℝ) := max 0 (min 1 p)
  let w (i : Fin (r+1)) (p : ℝ) := max 0 (modeMass r i (u p)-(v-δ))
  let A (p : ℝ) := ∑ i : Fin (r+1),w i p
  have ui (p : ℝ) : u p∈Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have up {p : ℝ} (h : p∈Icc (0:ℝ) 1) : u p=p := by simp [u,min_eq_right h.2,max_eq_right h.1]
  have w0 (i : Fin (r+1)) (p : ℝ) : 0≤w i p := le_max_left _ _
  have Ap (p : ℝ) : 0<A p := by
    obtain ⟨j,hj,h⟩ := (center_mode_minimum r hr).1 (u p) (ui p)
    let i : Fin (r+1) := ⟨j,by omega⟩
    have l : 0<modeMass r j (u p)-(v-δ) := by dsimp [v]; linarith
    have E : 0<w i p := l.trans_le (le_max_right _ _)
    exact E.trans_le (Finset.single_le_sum (fun i _ => w0 i p) (Finset.mem_univ i))
  let g (p : ℝ) : Guess r := ⟨fun i => w i p/A p,⟨fun i => div_nonneg (w0 i p) (Ap p).le,by
    change (∑ i : Fin (r+1),w i p/A p)=1
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,show (∑ i : Fin (r+1),w i p)=A p by rfl,mul_inv_cancel₀ (Ap p).ne']⟩⟩
  refine ⟨g,?_,?_⟩
  · have cu : Continuous u := continuous_const.max (continuous_const.min continuous_id)
    have cw (i : Fin (r+1)) : Continuous (w i) :=
      continuous_const.max (((mode_mass_continuous r i).comp cu).sub continuous_const)
    have cA : Continuous A := continuous_finsetSum _ (fun i _ => cw i)
    exact fun i => (cw i).div cA (fun p => (Ap p).ne')
  · intro p hp
    have H (i : Fin (r+1)) : (v-δ)*(g p).val i≤modeMass r i p*(g p).val i := by
      by_cases D : v-δ≤modeMass r i p
      · exact mul_le_mul_of_nonneg_right D ((g p).property.1 i)
      · have Z : w i p=0 := by
          have l : modeMass r i p-(v-δ)≤0 := by linarith [le_of_not_ge D]
          simp [w,up hp,max_eq_left l]
        simp [g,Z]
    calc
      _ = ∑ i : Fin (r+1),(v-δ)*(g p).val i := by rw [←Finset.mul_sum, (g p).property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => H i

private theorem finite_uniform {k : ℕ} (g : ℝ→Guess k) (cg : ∀ i,Continuous (fun p => (g p).val i))
    {ε : ℝ} (εp : 0<ε) : ∃ ρ>0,∀ (p q : ℝ),p∈Icc 0 1 → q∈Icc 0 1 → |q-p|<ρ →
      ∀ i,(g p).val i-ε≤(g q).val i := by
  classical
  have C : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have H (i : Fin (k+1)) := (Metric.uniformContinuousOn_iff.1
    (C.uniformContinuousOn_of_continuous (cg i).continuousOn)) ε εp
  choose R Rp Hr using H
  let F := (Finset.univ : Finset (Fin (k+1))).image R
  have Fs : F.Nonempty := ⟨R 0,Finset.mem_image.2 ⟨0,Finset.mem_univ _,rfl⟩⟩
  let ρ := F.min' Fs
  obtain ⟨i,_,eq⟩ := Finset.mem_image.1 (Finset.min'_mem F Fs)
  refine ⟨ρ,?_,?_⟩
  · dsimp [ρ]; simpa only [←eq] using Rp i
  intro p q hp hq d j
  have J : ρ≤R j := Finset.min'_le _ _ (Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩)
  have h := Hr j q hq p hp (by simpa [Real.dist_eq] using d.trans_le J)
  rw [Real.dist_eq] at h
  linarith [(abs_lt.1 h).1]

/-- Upper and lower guarantees characterize the asymptotic minimax value of
randomized adaptive weight guessing with a fixed number of unread bits. -/
theorem solution (r : ℕ) (hr : 0<r) :
    (∀ (n : ℕ) (T : ReadTree r n),∃ x : Bits (r+n),T.score x≤switchMass r (BinomialMode.center r)) ∧
    (∀ ε : ℝ,0<ε → ∃ n₀ : ℕ,∀ n≥n₀,∃ T : ReadTree r n,
      ∀ x : Bits (r+n),switchMass r (BinomialMode.center r)-ε≤T.score x) := by
  constructor
  · intro n T
    have cr : BinomialMode.center r≤r := by unfold BinomialMode.center; omega
    have P : switch r (BinomialMode.center r)∈Icc (0:ℝ) 1 := by
      have C : (BinomialMode.center r:ℝ)≤r := by exact_mod_cast cr
      unfold switch
      exact ⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩
    apply adaptive_worst_case_le T P
    exact binomial_leaf_envelope (center_mode_minimum r hr).2
  · intro ε e
    let δ := ε/3
    have dp : 0<δ := by dsimp [δ]; positivity
    obtain ⟨g,cg,L⟩ := continuous_rule r hr δ dp
    obtain ⟨ρ,rp,unif⟩ := finite_uniform g cg dp
    obtain ⟨n₀,h₀⟩ := exists_nat_gt (1+(r:ℝ)/ρ+(r:ℝ)^2/δ)
    refine ⟨n₀,?_⟩
    intro n hn
    have H : (n₀:ℝ)≤n := by exact_mod_cast hn
    have Z : (0:ℝ)<n := by linarith [div_nonneg (Nat.cast_nonneg r) rp.le,div_nonneg (sq_nonneg (r:ℝ)) dp.le]
    have nn : 0<n := by exact_mod_cast Z
    have R : (r:ℝ)/(n:ℝ)<ρ := by
      apply (div_lt_iff₀ Z).2
      have rr : (r:ℝ)/ρ<n := by linarith [div_nonneg (sq_nonneg (r:ℝ)) dp.le]
      have z := (div_lt_iff₀ rp).1 rr
      linarith
    have D : (r:ℝ)^2/((r+n:ℕ):ℝ)<δ := by
      have d : 0<((r+n:ℕ):ℝ) := by positivity
      apply (div_lt_iff₀ d).2
      have rr : (r:ℝ)^2/δ<n := by linarith [div_nonneg (Nat.cast_nonneg r) rp.le]
      have hs := (div_lt_iff₀ dp).1 rr
      push_cast
      linarith [mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) r)]
    obtain ⟨T,q⟩ := sample_approximation r n hr nn δ dp.le g
      (fun p q hp hq d => unif p q hp hq (d.trans_lt R))
    refine ⟨T,?_⟩
    intro x
    have hx : populationRate x∈Icc (0:ℝ) 1 := by
      unfold populationRate
      exact ⟨by positivity,(div_le_one (by positivity)).2 (by exact_mod_cast count_le x)⟩
    have G := L (populationRate x) hx
    have W := q x
    rw [binomial_leaf_value] at W
    let E := ∑ i : Fin (r+1),modeMass r i (populationRate x)*(g (populationRate x)).val i
    change switchMass r (BinomialMode.center r)-δ≤E at G
    change E-δ-(r:ℝ)^2/((r+n:ℕ):ℝ)≤T.score x at W
    change switchMass r (BinomialMode.center r)-ε≤T.score x
    linarith only [G,W,D,show δ=ε/3 from rfl]
