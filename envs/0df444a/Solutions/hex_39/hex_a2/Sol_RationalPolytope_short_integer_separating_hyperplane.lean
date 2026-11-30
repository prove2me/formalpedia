-- Prove2me | solution 1 for RationalPolytope.short_integer_separating_hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:13:38.086149+00:00
-- url     : https://prove2.me/submissions/423f1188-5acc-48a6-84f4-c95d3fe1757f

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_28.hex_54.Def_HMBinPacking_Casts

import Theorems.hex_8b.hex_17.Thm_RationalPolyhedron_bounded_integer_direction_in_positive_halfspace

open HMBinPacking ExponomialAssortment.FPTAS Matrix Set Finset
open scoped Classical
noncomputable section
namespace PackingFacets

private lemma natlen (a : ℕ) : (encodeNat a).length=2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega
private lemma ratlen (a : ℚ) : (encodeRat a).length=2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [encodeRat,encodeInt,natlen]; omega
private lemma rint (a : ℤ) : (encodeRat (a:ℚ)).length=2*a.natAbs.size+5 := by
  simp [ratlen,Nat.size_one]
private lemma vecLen {n : ℕ} (v : Fin n→ℚ) : (encVec v).length=∑ i,(encodeRat (v i)).length := by
  simp [encVec,List.sum_ofFn,Function.comp_def]

private lemma clear {n v : ℕ} (p : Fin n → ℚ) (hv : (encVec p).length ≤ v) :
    ∃ (c : ℕ) (r : Fin n→ℤ), 0<c ∧ c≤2^(2*v) ∧ (∀ i, |r i| ≤ ((2^(2*v):ℕ):ℤ)) ∧
      ∀ i, (r i:ℝ) = (c:ℝ)*(p i:ℝ) := by
  let c := ∏ i,(p i).den
  let t := fun i : Fin n => ∏ j ∈ Finset.univ.erase i,(p j).den
  let r := fun i => (p i).num*(t i:ℤ)
  let d := ∑ j,(p j).den.size
  have dv : d ≤ v := by
    apply le_trans _ hv; rw [vecLen]; apply Finset.sum_le_sum; intro i _; rw [ratlen]; omega
  have nle (i : Fin n) : (p i).num.natAbs.size ≤ v := by
    rw [vecLen] at hv
    have h := Finset.single_le_sum (f:=fun j=>(encodeRat (p j)).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [ratlen] at h; omega
  have cp : 0 < c := Finset.prod_pos (fun i _=>(p i).den_pos)
  have cb : c ≤ 2^d := by
    dsimp only [c,d]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _=>(Nat.lt_size_self _).le)
  have eqn (i) : (p i).den*t i=c := Finset.mul_prod_erase Finset.univ (fun j=>(p j).den) (Finset.mem_univ i)
  refine ⟨c,r,cp,cb.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · intro i
    have ht : t i ≤ c := by rw [← eqn i]; exact Nat.le_mul_of_pos_left _ (p i).den_pos
    have hn : (p i).num.natAbs ≤ 2^v := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (nle i))
    have hp := Nat.mul_le_mul hn (ht.trans (cb.trans (Nat.pow_le_pow_right (by decide) dv)))
    rw [← pow_add,show v+v=2*v by omega] at hp
    have hri : (r i).natAbs ≤ 2^(2*v) := by simpa [r,Int.natAbs_mul] using hp
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hri)
  · intro i
    have hden : ((p i).den : ℚ) ≠ 0 := by exact_mod_cast (p i).den_ne_zero
    have ha := (div_eq_iff hden).mp (p i).num_div_den
    have hq : (r i : ℚ) = (c : ℚ)*p i := by
      rw [← eqn i,Nat.cast_mul]
      simp only [r,Int.cast_mul,Int.cast_natCast]
      linear_combination (t i:ℚ)*ha
    exact_mod_cast hq

private lemma asDot {n : ℕ} (f : (Fin n→ℝ) →ₗ[ℝ] ℝ) (x : Fin n→ℝ) :
    f x=(fun i=>f (Pi.single i 1)) ⬝ᵥ x := by
  have hx : x=∑ i : Fin n,x i • Pi.single i 1 := by ext j; simp [Pi.single_apply,eq_comm]
  conv_lhs => rw [hx]
  simp [dotProduct,mul_comm]

private lemma fact (m : ℕ) : m.factorial < 2^(m*m+1) := by
  calc
    m.factorial ≤ m^m := Nat.factorial_le_pow m
    _ ≤ (2^m)^m := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
    _ = 2^(m*m) := (pow_mul _ _ _).symm
    _ < 2^(m*m+1) := Nat.pow_lt_pow_right (by decide) (by omega)

private abbrev pack {n : ℕ} (b : ℝ) (x : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.cons b x

end PackingFacets
open PackingFacets

theorem solution {n : ℕ} (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (z : Fin n → ℝ) (hz : z ∉ convexHull ℝ (HMBinPacking.qCast '' V)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    ∃ (a : Fin n → ℤ) (b : ℤ),
      (∀ i, (a i).natAbs.size ≤ k) ∧ b.natAbs.size ≤ k ∧
      (∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), ∑ i, (a i:ℝ)*x i ≤ (b:ℝ)) ∧
      (b:ℝ) < ∑ i, (a i:ℝ)*z i ∧
      (false :: (HMBinPacking.encVec (fun i=>(a i:ℚ)) ++ encodeRat (b:ℚ))).length ≤
        (n+1)*(2*k+5)+1 := by
  classical
  let P := convexHull ℝ (qCast '' V)
  let vert := Set.extremePoints ℝ P
  have finite : vert.Finite := (hV.image qCast).subset extremePoints_convexHull_subset
  letI : Fintype vert := finite.fintype
  have hcpt : IsCompact P := (hV.image qCast).isCompact_convexHull ℝ
  have hcv : Convex ℝ P := convex_convexHull ℝ _
  choose sq hs hlen using fun i : vert=> hv i.1 i.2
  choose c r hc hcmax hr hrow using fun i : vert=> clear (sq i) (hlen i)
  let row : vert→Fin (n+1)→ℤ := fun i=>Fin.cons (-(c i:ℤ)) (r i)
  let C := 2^(2*v)
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : ∀ i j, |row i j|≤(C:ℤ) := by
    intro i j
    refine Fin.cases ?_ (fun k=>?_) j
    · simpa [row,abs_neg,C] using (Int.ofNat_le.mpr (hcmax i))
    · simpa [row,C] using hr i k
  have heval (i : vert) (β : ℝ) (a : Fin n→ℝ) :
      (∑ j, (row i j:ℝ)*pack β a j) = (c i:ℝ)*((a ⬝ᵥ i.1)-β) := by
    have hcast (k) : ((sq i k):ℝ)=i.1 k := congrFun (hs i) k
    rw [Fin.sum_univ_succ]
    simp only [row,pack,Fin.cons_zero,Fin.cons_succ,Int.cast_neg,Int.cast_natCast,hrow,hcast]
    simp only [dotProduct,Finset.mul_sum,mul_sub]
    have hsum : (∑ j,(c i:ℝ)*(i.1 j)*a j) = ∑ j,(c i:ℝ)*(a j*i.1 j) := by
      apply Finset.sum_congr rfl; intros; ring
    rw [hsum]; ring
  have objective (b : ℝ) (a : Fin n→ℝ) :
      (∑ j, pack (-1:ℝ) z j * pack b a j) = a ⬝ᵥ z - b := by
    simp [pack,dotProduct,Fin.sum_univ_succ,mul_comm,sub_eq_add_neg,add_comm]
  obtain ⟨f,beta,hVf,hzf⟩ := geometric_hahn_banach_closed_point hcv hcpt.isClosed hz
  let a : Fin n→ℝ := fun i=> f (Pi.single i 1)
  have hrepr (x : Fin n→ℝ) : f x = a ⬝ᵥ x := asDot f.toLinearMap x
  have hx : ∃ x : Fin (n+1)→ℝ, (∀ i, ∑ j,(row i j:ℝ)*x j≤0) ∧
      0 < ∑ j, pack (-1:ℝ) z j*x j := by
    refine ⟨pack beta a,?_,?_⟩
    · intro i; rw [heval,←hrepr]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hVf _ (extremePoints_subset i.2)).le)
    · rw [objective,←hrepr]; exact sub_pos.mpr hzf
  obtain ⟨u,hub,hu,hpos⟩ := RationalPolyhedron.bounded_integer_direction_in_positive_halfspace row C hC hb _ hx
  let co : Fin n→ℝ := fun k=>(u k.succ:ℝ)
  have hfun : (fun j=>(u j:ℝ)) = pack (u 0:ℝ) co := by ext j; refine Fin.cases rfl (fun _=>rfl) j
  have valid : ∀ x ∈ P, co ⬝ᵥ x ≤ (u 0:ℝ) := by
    have one : vert ⊆ {x | co ⬝ᵥ x ≤ (u 0:ℝ)} := by
      intro x hx
      have h := hu ⟨x,hx⟩
      change (fun j=>(row ⟨x,hx⟩ j:ℝ)) ⬝ᵥ (fun j=>(u j:ℝ)) ≤ 0 at h
      rw [hfun] at h
      change ∑ j, (row ⟨x,hx⟩ j:ℝ)*pack (u 0:ℝ) co j ≤ 0 at h
      rw [heval] at h
      have hp : (0:ℝ)<c ⟨x,hx⟩ := by exact_mod_cast hc ⟨x,hx⟩
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hp)
    have hhalf : Convex ℝ {x | co ⬝ᵥ x ≤ (u 0:ℝ)} := convex_halfSpace_le
      ⟨fun x y=>dotProduct_add co x y,fun c x=>by simp [dotProduct_smul]⟩ _
    have hclosed : IsClosed {x | co ⬝ᵥ x ≤ (u 0:ℝ)} := isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    have all := closure_minimal (convexHull_min one hhalf) hclosed
    rw [show closure (convexHull ℝ vert)=P from closure_convexHull_extremePoints hcpt hcv] at all
    exact all
  change 0 < (pack (-1:ℝ) z) ⬝ᵥ (fun j=>(u j:ℝ)) at hpos
  rw [hfun] at hpos
  change 0 < ∑ j, pack (-1:ℝ) z j * pack (u 0:ℝ) co j at hpos
  rw [objective] at hpos
  let k := (n+1)*(n+1)+1+2*v*(n+1)
  have bits (j) : (u j).natAbs.size ≤ k := by
    apply Nat.size_le.mpr
    have hh : (u j).natAbs ≤ (n+1).factorial*C^(n+1) := by
      exact_mod_cast (show ((u j).natAbs:ℤ) ≤ ((n+1).factorial:ℤ)*(C:ℤ)^(n+1) by
        simpa only [Int.natCast_natAbs] using hub j)
    apply hh.trans_lt
    calc
      _ < 2^((n+1)*(n+1)+1)*C^(n+1) := Nat.mul_lt_mul_of_pos_right (fact _) (by positivity)
      _ = 2^k := by dsimp [k,C]; rw [← pow_mul,← pow_add]
  refine ⟨fun j=>u j.succ,u 0,fun j=>bits j.succ,bits 0,valid,sub_pos.mp hpos,?_⟩
  change (encVec (fun j=>(u j.succ:ℚ))++encodeRat (u 0:ℚ)).length+1≤(n+1)*(2*k+5)+1
  rw [List.length_append,vecLen,rint]
  have hvv : (∑ j : Fin n, (encodeRat (u j.succ:ℚ)).length) ≤ n*(2*k+5) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n=>2*k+5)
      (fun j _=>by rw [rint]; have h:=bits j.succ; omega)
  have hz0:=bits 0
  rw [Nat.add_mul,Nat.one_mul]; omega

end
