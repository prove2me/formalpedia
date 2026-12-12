-- Prove2me | solution 1 for GeomRescale.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:42:10.595862+00:00
-- url     : https://prove2.me/submissions/0a9894be-da7b-4710-9714-eae6f1546f7c

import Mathlib
import Definitions.hex_69.hex_83.Def_GeomRescale_ell
import Definitions.hex_e8.hex_7e.Def_GeomRescale_IsRun
import Theorems.hex_93.hex_d9.Thm_GeomRescale_claim_2_2
import Theorems.hex_03.hex_fd.Thm_GeomRescale_lemma_3_5
import Theorems.hex_b2.hex_d1.Thm_GeomRescale_lemma_3_8
import Theorems.hex_ff.hex_a6.Thm_GeomRescale_lemma_3_9
import Theorems.hex_43.hex_c5.Thm_GeomRescale_lemma_3_11
import Theorems.hex_4b.hex_85.Thm_GeomRescale_lemma_3_12
import Theorems.hex_a2.hex_91.Thm_GeomRescale_lemma_3_13
import Theorems.hex_86.hex_a1.Thm_GeomRescale_operation_count

open NonmonotoneSubmod.Shared SchrijverSFM.Alg GeomRescale

namespace RescalingProof

set_option maxHeartbeats 1200000
set_option autoImplicit false
noncomputable section

/- The elementary norm and positive definiteness lemmas below are adapted from
   shivm's Apache-2.0 Prove2Me submissions 72672842-a7a1-41b5-a9cf-8f88e4d7b29b
   (Lemma 3.8) and 31fc4aaa-b755-4c4b-a8ff-d91e45108163 (operation count). -/
theorem norm1_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ norm1 z :=
  Finset.sum_nonneg (fun v _ => abs_nonneg (z v))

theorem norm1_eq_two {n : ℕ} (z : Fin n → ℝ) :
    norm1 z = 2 * xsum z (Finset.univ.filter (fun v => 0 < z v)) - xsum z Finset.univ := by
  unfold norm1 xsum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 0 < z v) (fun v => |z v|),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => 0 < z v) z]
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => 0 < z v), |z v| =
      ∑ v ∈ Finset.univ.filter (fun v => 0 < z v), z v :=
    Finset.sum_congr rfl (fun v hv => abs_of_pos (Finset.mem_filter.mp hv).2)
  have h2 : ∑ v ∈ Finset.univ.filter (fun v => ¬ 0 < z v), |z v| =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ 0 < z v), -z v :=
    Finset.sum_congr rfl (fun v hv => abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hv).2))
  rw [h1, h2, Finset.sum_neg_distrib]
  ring

theorem norm2_le_norm1 {n : ℕ} (z : Fin n → ℝ) : norm2 z ≤ norm1 z := by
  unfold norm2
  rw [Real.sqrt_le_left (norm1_nonneg z)]
  have : ∀ v, z v ^ 2 ≤ |z v| * norm1 z := by
    intro v
    have h1 : |z v| ≤ norm1 z :=
      Finset.single_le_sum (f := fun v => |z v|) (fun v _ => abs_nonneg (z v)) (Finset.mem_univ v)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  calc ∑ v, z v ^ 2 ≤ ∑ v, |z v| * norm1 z := Finset.sum_le_sum (fun v _ => this v)
    _ = norm1 z ^ 2 := by rw [← Finset.sum_mul]; unfold norm1; ring

theorem norm2_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < norm2 x := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  unfold norm2
  apply Real.sqrt_pos.mpr
  have h1 : x v ^ 2 ≤ ∑ u, x u ^ 2 :=
    Finset.single_le_sum (f := fun u => x u ^ 2) (fun u _ => sq_nonneg (x u)) (Finset.mem_univ v)
  have h2 : 0 < x v ^ 2 := by
    have : x v ≠ 0 := hv
    positivity
  linarith

theorem psd_lsum {n : ℕ} {α : Type} (l : List α) (A : α → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ a ∈ l, (A a).PosSemidef) : ((l.map A).sum).PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self)).add (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem vmv_psd {n : ℕ} (g : Fin n → ℝ) : (Matrix.vecMulVec g g).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star g

theorem rescaled_pd {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (Q R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.PosDef) (data : List ((Fin n → ℝ) × ℝ)) (hw : ∀ p ∈ data, 0 ≤ p.2) :
    (rescaled ε Q R data).PosDef := by
  unfold rescaled
  have hpos : (0 : ℝ) < ((1 + ε) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  refine Matrix.PosDef.smul (hR.add_posSemidef (psd_lsum _ _ (fun p hp => ?_))) hpos
  exact (vmv_psd p.1).smul (div_nonneg (hw p hp) (sq_nonneg _))

theorem eps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < eps n := by
  unfold eps
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem inv_eps_sq {n : ℕ} (hn : 1 ≤ n) : 1 / eps n ^ 2 = 400 * (n : ℝ) ^ 2 := by
  have h : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold eps
  field_simp; ring

variable {n : ℕ} {f : Finset (Fin n) → ℤ} {Λ : ℝ}

/-- The base inequalities force substantial mass on BOTH sides of a violating cut. -/
lemma gap (hsub : Submodular (fR f)) (hf : f ∅ = 0) (μ : ℤ)
    (hm : max 0 (-f Finset.univ) ≤ μ) (S : Finset (Fin n)) (hs : f S < -μ) :
    (μ : ℝ) + 2 ≤ Lone (fR f) := by
  have hc := claim_2_2 (fR f) hsub (by simp [fR, hf])
  obtain ⟨v, hv, he⟩ := hc.1.1.1
  have hS := hv.1 S
  have hu := hv.2
  have hcut : xsum v S ≤ -(μ : ℝ) - 1 :=
    hS.trans (by unfold fR; exact_mod_cast (show f S ≤ -μ - 1 by omega))
  have htot : -(μ : ℝ) ≤ xsum v Finset.univ := by
    rw [hu]; unfold fR; exact_mod_cast (show -μ ≤ f Finset.univ by omega)
  have h₁ : -xsum v S ≤ ∑ i ∈ S, |v i| := by
    unfold xsum
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => neg_le_abs _
  have h₂ : xsum v Sᶜ ≤ ∑ i ∈ Sᶜ, |v i| := Finset.sum_le_sum fun i _ => le_abs_self _
  rw [← he]
  unfold norm1
  unfold xsum at *
  linarith [Finset.sum_add_sum_compl S v, Finset.sum_add_sum_compl S (fun i => |v i|)]

lemma growth {x D : ℝ} (hn : 1 ≤ n) (hx : 2 ≤ x) (k : ℕ)
    (hk : 5 * (n : ℝ) * Real.logb 2 x ≤ (k : ℝ)) (hd : (16/9 : ℝ)^k ≤ D) :
    x^2 < √(D ^ (1 / (n : ℝ)) - 1) := by
  have hn' : (0 : ℝ) < n := by positivity
  let t := Real.logb 2 x
  have ht : 1 ≤ t := by
    simpa [t] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hx
  have he : (2:ℝ)^t = x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hk' : (5:ℝ)*t ≤ (k:ℝ)*(1/n) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hn']
    dsimp [t]; linarith
  have hpow : (17/16:ℝ)*x^4 < D ^ (1/(n:ℝ)) := by
    calc
      _ ≤ (17/16:ℝ)^t * ((2:ℝ)^t)^4 := by
        rw [he]; gcongr
        exact Real.self_le_rpow_of_one_le (by norm_num) ht
      _ = ((17/16:ℝ)*2^4)^t := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm (↑(4:ℕ) : ℝ)]
      _ < ((16/9:ℝ)^5)^t := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
      _ = (16/9:ℝ)^(5*t) := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16/9)]; norm_num
      _ ≤ (16/9:ℝ)^((k:ℝ)*(1/n)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk'
      _ ≤ _ := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 16/9), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hd (by positivity)
  have hx4 : (2:ℝ)^4 ≤ x^4 := by gcongr
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

lemma violating {μ : ℤ} (hm : max 0 (-f Finset.univ) ≤ μ) (hf : f ∅ = 0)
    {S : Finset (Fin n)} (hs : f S < -μ) {v : Fin n → ℝ}
    (hv : v ∈ baseB (enlarge (fR f) (μ : ℝ))) :
    xsum v S < 0 := by
  have hs0 : S ≠ ∅ := by rintro rfl; omega
  have hsu : S ≠ Finset.univ := by rintro rfl; omega
  apply lt_of_le_of_lt (hv.1 S)
  simp only [enlarge, if_neg (not_or.mpr ⟨hs0, hsu⟩), fR]
  exact_mod_cast (show f S + μ < 0 by omega)

lemma exhaustive (hn : 1 ≤ n) (hsub : Submodular (fR f)) (hf : f ∅ = 0)
    (hΛ : Ltwo (fR f) ≤ Λ) (s : St n) (hr : Reachable f Λ s)
    (hm : max 0 (-f Finset.univ) ≤ s.vn.μ)
    (hd : (16/9 : ℝ)^s.i ≤ s.R.det) (hg : 0 < s.i → s.Γ ≠ [])
    (ht : numRounds n Λ ≤ s.i) (S : Finset (Fin n)) : -s.vn.μ ≤ f S := by
  by_contra! hs
  let μ := s.vn.μ
  let x := (n:ℝ)*Λ
  let B := √(n:ℝ)*Λ
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hμ : (0:ℝ) ≤ μ := by exact_mod_cast le_trans (le_max_left _ _) hm
  have c := claim_2_2 (fR f) hsub (by simp [fR,hf])
  have hL : Lone (fR f) ≤ B := c.2.1.2.trans (mul_le_mul_of_nonneg_left hΛ (Real.sqrt_nonneg _))
  have hgap : (μ:ℝ)+2 ≤ Lone (fR f) := gap hsub hf μ hm S hs
  have hB : 2 ≤ B := by linarith
  have hΛ0 : 0 < Λ := by
    by_contra! h
    have : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h
    linarith
  have hBx : B ≤ x :=
    mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hn0.le).mpr (by nlinarith)) hΛ0.le
  have hx : 2 ≤ x := hB.trans hBx
  have hk : 5*(n:ℝ)*Real.logb 2 x ≤ s.i :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hi : 0 < s.i := by
    have hl : 1 ≤ Real.logb 2 x := by
      simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2) hx
    exact_mod_cast (show (0:ℝ) < s.i from lt_of_lt_of_le (by positivity) hk)
  obtain ⟨g,hg',hdet⟩ := lemma_3_13 hn f hsub hf Λ hΛ s hr (hg hi)
  have hgb := (lemma_3_9 hn f hsub hf Λ hΛ s hr).1 g hg'
  have hg0 : g ≠ 0 := by
    have := violating hm hf hs hgb
    rintro rfl
    simp [xsum] at this
  have hw := (lemma_3_8 f hsub hf μ ⟨S,hs⟩ (by unfold μ; omega)).1
  have homega : 1/x^2 ≤ GeomRescale.omega (fR f) (μ:ℝ) := by
    apply le_csInf
    · exact ⟨_,g,⟨hgb,hg0⟩,rfl⟩
    rintro _ ⟨z, ⟨hz,hne⟩,rfl⟩
    have hnz := norm2_pos (show z ≠ 0 from hne)
    have hzB : norm2 z ≤ x*B := by
      apply (norm2_le_norm1 z).trans
      rw [norm1_eq_two, hz.2, show enlarge (fR f) (μ : ℝ) Finset.univ = 0 by simp [enlarge]]
      let U := Finset.univ.filter fun i => 0 < z i
      have hfu : fR f U ≤ Lone (fR f) :=
        (le_abs_self _).trans ((Finset.le_sup' (fun V => |fR f V|) (Finset.mem_univ U)).trans c.2.2.1.1)
      have hU : xsum z U ≤ Lone (fR f) + μ := by
        refine (hz.1 U).trans ?_
        unfold enlarge
        split <;> linarith
      change 2*xsum z U - 0 ≤ x*B
      nlinarith [sq_nonneg (B-2),mul_le_mul_of_nonneg_right hBx (show 0 ≤ B by linarith)]
    rw [le_div_iff₀ hnz]
    apply le_trans _ (hw z hz)
    rw [div_mul_eq_mul_div, one_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ x*B * √(n:ℝ) := mul_le_mul_of_nonneg_right hzB (Real.sqrt_nonneg _)
      _ = x^2 := by
        unfold B x
        linear_combination (n:ℝ)*Λ^2 * Real.sq_sqrt hn0.le
  have hng := norm2_pos hg0
  have hlow := (mul_le_mul_of_nonneg_right homega hng.le).trans
    ((lemma_3_11 hn f hsub hf Λ hΛ s hr).2 g ⟨hgb,hg0⟩)
  have hq : 0 < qnorm s.Q g := lt_of_lt_of_le (by positivity) hlow
  have hbound : norm2 g ≤ qnorm s.Q g * x^2 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < x^2),mul_comm] at hlow
    exact hlow
  exact (not_lt_of_ge (hdet.trans hbound)) (mul_lt_mul_of_pos_left (growth hn hx s.i hk hd) hq)

lemma weighted_cut (Q : Matrix (Fin n) (Fin n) ℝ) (hp : Q.PosDef)
    (S : Finset (Fin n)) (l : List ((Fin n → ℝ) × ℝ))
    (hs : ∀ p ∈ l, xsum p.1 S < 0) (hc : ∀ p ∈ l, 0 ≤ p.2) :
    let u := xsum (l.map (fun p => p.2 • unitQ Q p.1)).sum S
    u ≤ 0 ∧ (u = 0 → (l.map Prod.snd).sum = 0) := by
  induction l with
  | nil => simp [xsum]
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := ih (fun q h => hs q (List.mem_cons_of_mem _ h))
      (fun q h => hc q (List.mem_cons_of_mem _ h))
    have h := hs p List.mem_cons_self
    have hp0 := hc p List.mem_cons_self
    have hp1 : p.1 ≠ 0 := by intro he; simp [he,xsum] at h
    have hq : 0 < qnorm Q p.1 := by
      apply Real.sqrt_pos.mpr
      simpa [qdot] using hp.dotProduct_mulVec_pos hp1
    have hz : xsum (p.2 • unitQ Q p.1) S = p.2 * ((qnorm Q p.1)⁻¹ * xsum p.1 S) := by
      simp [xsum,unitQ,Finset.mul_sum]
    have ha (v w : Fin n → ℝ) : xsum (v+w) S = xsum v S + xsum w S := by
      simp [xsum,Finset.sum_add_distrib]
    have hneg := mul_neg_of_pos_of_neg (inv_pos.mpr hq) h
    simp only [List.map_cons,List.sum_cons,ha,hz]
    refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp0 hneg.le) h1, fun he => ?_⟩
    have hz' : p.2 = 0 := by
      by_contra hne
      linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hp0 (Ne.symm hne)) hneg]
    rw [hz',zero_mul,zero_add] at he
    rw [hz',zero_add,h2 he]

lemma early {Q : Matrix (Fin n) (Fin n) ℝ} (hp : Q.PosDef) (hf : f ∅ = 0)
    (v : VN n) (hm : max 0 (-f Finset.univ) ≤ v.μ)
    (hc : IsCorrectOutput f Q (eps n) v.μ v) (hy : v.y = 0)
    (S : Finset (Fin n)) : f v.W ≤ f S := by
  obtain ⟨_, hw, hb, hpos, hsum, he, _⟩ := hc
  rw [hw]
  by_contra! hs
  have h := (weighted_cut Q hp S v.data (fun p h => violating hm hf hs (hb p h)) hpos).2
  rw [← he, hy] at h
  have h0 := h (by simp [xsum])
  linarith

def block (n : ℕ) := 400*n^2+3

def Spend (n : ℕ) (A B : ℝ) (i e o : ℕ) : Prop :=
  (e:ℝ) ≤ 1+i*A ∧ (o:ℝ) ≤ (n:ℝ)^2+i*(2*B)

structure Costs (f : Finset (Fin n) → ℤ) (Λ A B : ℝ) : Prop where
  call : ∀ (μ : ℤ) (W : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
        (e o : ℕ) (v : VN n), max 0 (-f Finset.univ) ≤ μ → f W = -μ → Q.PosDef →
        Relation.ReflTransGen (VNStep f Q (eps n)) (vnStart f μ W Q σ e o) v →
        (v.evals : ℝ) ≤ e + A ∧ (v.ops : ℝ) + (n : ℝ)^2 ≤ o + B
  after : ∀ s s' : St n, Reachable f Λ s → s.mode = Mode.afterCall → Step f Λ s s' →
        s'.vn.evals = s.vn.evals ∧ (s'.vn.ops : ℝ) ≤ s.vn.ops + B

def Control (f : Finset (Fin n) → ℤ) (Λ A B : ℝ) (s : St n) (k : ℕ) : Prop :=
  match s.mode with
  | .start => s = init n ∧ k = 0
  | .head =>
    max 0 (-f Finset.univ) ≤ s.vn.μ ∧ f s.vn.W = -s.vn.μ ∧
    Spend n A B s.i s.vn.evals s.vn.ops ∧ k ≤ 1 + s.i*block n
  | .inner =>
    s.i < numRounds n Λ ∧
    (∀ l : List (VN n), (s.vn :: l).IsChain (VNStep f s.Q (eps n)) →
      k + l.length ≤ 2 + s.i*block n + 400*n^2) ∧
    ∃ μ W σ e o, max 0 (-f Finset.univ) ≤ μ ∧ f W = -μ ∧ Spend n A B s.i e o ∧
      Relation.ReflTransGen (VNStep f s.Q (eps n)) (vnStart f μ W s.Q σ e o) s.vn
  | .afterCall =>
    s.i < numRounds n Λ ∧ k ≤ (s.i+1)*block n ∧
    max 0 (-f Finset.univ) ≤ s.vn.μ ∧ IsCorrectOutput f s.Q (eps n) s.vn.μ s.vn ∧
    (s.vn.evals:ℝ) ≤ 1 + ((s.i:ℝ)+1)*A ∧ (s.vn.ops:ℝ) + B ≤ (n:ℝ)^2 + ((s.i:ℝ)+1)*(2*B)
  | .done W =>
    (∀ S, f W ≤ f S) ∧ k ≤ 2 + numRounds n Λ * block n ∧
    Spend n A B (numRounds n Λ) s.vn.evals s.vn.ops

structure Good (f : Finset (Fin n) → ℤ) (Λ A B : ℝ) (s : St n) (k : ℕ) : Prop where
  reach : Reachable f Λ s
  pd : s.R.PosDef
  qpd : s.Q.PosDef
  det : (16/9:ℝ)^s.i ≤ s.R.det
  gamma : 0 < s.i → s.Γ ≠ []
  rounds : s.i ≤ numRounds n Λ
  control : Control f Λ A B s k

variable {A B : ℝ} {s : St n} {k : ℕ}

lemma initial : Good f Λ A B (init n) 0 := by
  exact ⟨.refl, Matrix.PosDef.one, Matrix.PosDef.one, by simp [init], by simp [init],
    Nat.zero_le _, ⟨rfl,rfl⟩⟩

lemma spend_mono {e o i j : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hij : i ≤ j)
    (h : Spend n A B i e o) : Spend n A B j e o :=
  ⟨h.1.trans (by gcongr),h.2.trans (by gcongr)⟩

lemma advance (hn : 1 ≤ n) (hsub : Submodular (fR f)) (hf : f ∅ = 0)
    (hΛ : Ltwo (fR f) ≤ Λ) (ha : 0 ≤ A) (hb : 0 ≤ B) (cost : Costs f Λ A B)
    {s' : St n} (h : Good f Λ A B s k) (step : Step f Λ s s') :
    Good f Λ A B s' (k+1) := by
  obtain ⟨hr,hR,hQ,hd,hg,hi,hc⟩ := h
  unfold Control at hc
  have hr' : Reachable f Λ s' := Relation.ReflTransGen.tail hr step
  cases step with
  | start hm =>
    rw [hm] at hc
    obtain ⟨rfl,rfl⟩ := hc
    refine ⟨hr', hR,hQ,hd,hg,hi, le_rfl, ?_, ?_, ?_⟩
    · change f (if f Finset.univ < 0 then Finset.univ else ∅) = -max 0 (-f Finset.univ)
      split_ifs
      · rw [max_eq_right (by omega)]; ring
      · rw [hf,max_eq_left (by omega)]; simp
    · simp [Spend,init]
    · simp [init]
  | finish hm ht =>
    rw [hm] at hc
    obtain ⟨hμ,hW,hc,hk⟩ := hc
    have he := hi.antisymm ht
    refine ⟨hr',hR,hQ,hd,hg,hi,?_,?_,?_⟩
    · intro S
      rw [hW]
      exact exhaustive hn hsub hf hΛ s hr hμ hd hg ht S
    · rw [he] at hk; omega
    · rw [he] at hc; exact hc
  | call σ hm ht =>
    rw [hm] at hc
    obtain ⟨hμ,hW,hc,hk⟩ := hc
    refine ⟨hr',hR,hQ,hd,hg,hi,ht,?_,s.vn.μ,s.vn.W,σ,s.vn.evals,s.vn.ops,hμ,hW,hc,.refl⟩
    intro l hl
    have hb' := (lemma_3_5 f hsub hf _ hμ _ hW _ hQ _ (eps_pos hn) σ s.vn.evals s.vn.ops).2.1 l hl
    rw [inv_eps_sq hn] at hb'
    have hl' : l.length ≤ 400*n^2 := hb'.trans (Nat.ceil_le.mpr (by push_cast; exact le_rfl))
    change k + 1 + l.length ≤ 2 + s.i*block n + 400*n^2
    omega
  | iterate v hm hv =>
    rw [hm] at hc
    obtain ⟨ht,hk,μ,W,σ,e,o,hμ,hW,hc,hv0⟩ := hc
    refine ⟨hr',hR,hQ,hd,hg,hi,?_⟩
    unfold Control
    dsimp only
    rw [hm]
    refine ⟨ht,?_,μ,W,σ,e,o,hμ,hW,hc,hv0.tail hv⟩
    intro l hl
    have := hk (v::l) (List.isChain_cons_cons.mpr ⟨hv,hl⟩)
    simp only [List.length_cons] at this
    omega
  | exit hm hq =>
    rw [hm] at hc
    obtain ⟨ht,hk,μ,W,σ,e,o,hμ,hW,⟨he,ho⟩,hv0⟩ := hc
    have hout := (lemma_3_5 f hsub hf _ hμ _ hW _ hQ _ (eps_pos hn) σ e o).2.2 _ hv0 hq
    obtain ⟨hle,hw,hb',hp,hsum,hy,hy'⟩ := hout
    obtain ⟨he',ho'⟩ := cost.call μ W s.Q σ e o s.vn hμ hW hQ hv0
    refine ⟨hr',hR,hQ,hd,hg,hi,ht,?_,hμ.trans hle,⟨le_rfl,hw,hb',hp,hsum,hy,hy'⟩,?_,?_⟩
    · have := hk [] (by simp)
      change k+1 ≤ (s.i+1)*block n
      rw [Nat.add_mul,one_mul]
      unfold block at *
      omega
    · dsimp only; linarith
    · dsimp only; push_cast; linarith
  | stop hm hy =>
    rw [hm] at hc
    obtain ⟨ht,hk,hμ,hout,he,ho⟩ := hc
    obtain ⟨he',ho'⟩ := cost.after _ _ hr hm (.stop s hm hy)
    have hle := Nat.mul_le_mul_right (block n) (show s.i + 1 ≤ numRounds n Λ from ht)
    refine ⟨hr',hR,hQ,hd,hg,hi,early hQ hf s.vn hμ hout hy,by omega,?_⟩
    apply spend_mono ha hb (show s.i+1 ≤ numRounds n Λ from ht)
    constructor
    · dsimp only; push_cast; linarith
    · dsimp only at ho' ⊢; push_cast at ho' ⊢; linarith
  | rescale hm hy =>
    rw [hm] at hc
    obtain ⟨ht,hk,hμ,hout,he,ho⟩ := hc
    obtain ⟨_,hw,_,hp,hsum,_,_⟩ := hout
    have hpd := rescaled_pd _ (eps_pos hn).le s.Q s.R hR s.vn.data hp
    have hstep := Step.rescale (Λ := Λ) (f := f) s hm hy
    obtain ⟨he',ho'⟩ := cost.after _ _ hr hm hstep
    have hd' := lemma_3_12 hn f hsub hf Λ hΛ s _ hr hstep rfl
    refine ⟨hr',hpd,hpd.inv,?_,?_,ht,hμ,hw,⟨?_,?_⟩,?_⟩
    · apply le_trans _ hd'
      dsimp only
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left hd (by norm_num)
    · intro _ hempty
      simp only [List.append_eq_nil_iff,List.map_eq_nil_iff] at hempty
      simp [hempty.2] at hsum
    · dsimp only; push_cast; linarith
    · dsimp only at ho' ⊢; push_cast at ho' ⊢; linarith
    · dsimp only; omega

lemma bound (h : Good f Λ A B s k) : k ≤ 2 + numRounds n Λ * block n := by
  have hc := h.control
  have hi := Nat.mul_le_mul_right (block n) h.rounds
  unfold Control at hc
  cases hm : s.mode with
  | start => rw [hm] at hc; exact hc.2.le.trans (Nat.zero_le _)
  | head =>
    rw [hm] at hc
    have := hc.2.2.2
    omega
  | inner =>
    rw [hm] at hc
    have hk := hc.2.1 [] (by simp)
    have hle := Nat.mul_le_mul_right (block n) (show s.i+1 ≤ numRounds n Λ from hc.1)
    rw [Nat.add_mul,one_mul] at hle
    unfold block at *
    omega
  | afterCall =>
    rw [hm] at hc
    exact hc.2.1.trans ((Nat.mul_le_mul_right _ (show s.i+1 ≤ numRounds n Λ from hc.1)).trans
      (Nat.le_add_left _ _))
  | done W => rw [hm] at hc; exact hc.2.1

lemma live (hn : 1 ≤ n) (hsub : Submodular (fR f)) (hf : f ∅ = 0)
    (h : Good f Λ A B s k) (hnd : ∀ W, s.mode ≠ Mode.done W) : ∃ s', Step f Λ s s' := by
  cases hm : s.mode with
  | start => exact ⟨_,.start s hm⟩
  | head =>
    rcases le_or_gt (numRounds n Λ) s.i with h1 | h1
    · exact ⟨_,.finish s hm h1⟩
    · exact ⟨_,.call s 1 hm h1⟩
  | inner =>
    rcases le_or_gt (qnorm s.Q s.vn.y) (eps n) with h1 | h1
    · exact ⟨_,.exit s hm h1⟩
    have hc := h.control
    unfold Control at hc
    rw [hm] at hc
    obtain ⟨_,_,μ,W,σ,e,o,hμ,hW,_,hv⟩ := hc
    obtain ⟨v,hv'⟩ := (lemma_3_5 f hsub hf μ hμ W hW s.Q h.qpd (eps n)
      (eps_pos hn) σ e o).1 _ hv h1
    exact ⟨_,.iterate s v hm hv'⟩
  | afterCall =>
    by_cases hz : s.vn.y = 0
    · exact ⟨_,.stop s hm hz⟩
    · exact ⟨_,.rescale s hm hz⟩
  | done W => exact (hnd W hm).elim

lemma finalCost (hn : 1 ≤ n) {C : ℝ} (hc : 0 < C) {e o : ℕ}
    (h : Spend n (C*(n:ℝ)^3) (C*(n:ℝ)^4) (numRounds n Λ) e o)
    {EO : ℝ} (he : 0 ≤ EO) :
    (e:ℝ)*EO + o ≤ (1+12*C) * ((n:ℝ)^4 * EO + (n:ℝ)^5) * ell n Λ := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hel : 1 ≤ ell n Λ := by unfold ell; linarith [le_max_left (0:ℝ) (Real.logb 2 (n*Λ))]
  have ht : (numRounds n Λ:ℝ) ≤ 6*n*ell n Λ := by
    let L := Real.logb 2 (n*Λ)
    have hl : 0 ≤ max 0 L := le_max_left _ _
    have hle : 5*n*L ≤ (5:ℝ)*n*max 0 L := by gcongr; exact le_max_right _ _
    have hceil := Nat.ceil_mono hle
    have hceil' := Nat.ceil_lt_add_one (show 0 ≤ (5:ℝ)*n*max 0 L by positivity)
    apply (Nat.cast_le.mpr hceil).trans
    apply hceil'.le.trans
    change 5*(n:ℝ)*max 0 L + 1 ≤ 6*n*(1+max 0 L)
    nlinarith
  have he1 : 1 ≤ (n:ℝ)^4 * ell n Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hel
  have ho1 : (n:ℝ)^2 ≤ (n:ℝ)^5 * ell n Λ :=
    (pow_le_pow_right₀ hn1 (by decide : 2 ≤ 5)).trans (le_mul_of_one_le_right (by positivity) hel)
  have he' : (e:ℝ) ≤ (1+12*C) * n^4 * ell n Λ := by
    apply h.1.trans
    have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ C*(n:ℝ)^3 by positivity)
    have h3 : 0 ≤ C*(n:ℝ)^4*ell n Λ := by positivity
    linarith
  have ho' : (o:ℝ) ≤ (1+12*C) * n^5 * ell n Λ := by
    apply h.2.trans
    have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*(C*(n:ℝ)^4) by positivity)
    linarith
  linarith [mul_le_mul_of_nonneg_right he' he]

end
end RescalingProof

open RescalingProof
set_option maxHeartbeats 1200000
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : Finset (Fin n) → ℤ), Submodular (fR f) →
      f ∅ = 0 → ∀ Λ : ℝ, Ltwo (fR f) ≤ Λ →
      (∀ s : St n, Reachable f Λ s → (∀ W, s.mode ≠ Mode.done W) → ∃ s', Step f Λ s s') ∧
      (∀ l : List (St n), IsRun f Λ l → l.length ≤ 3 + numRounds n Λ * (400 * n ^ 2 + 3)) ∧
      (∀ (s : St n) (W : Finset (Fin n)), Reachable f Λ s → s.mode = Mode.done W →
        ∀ S, f W ≤ f S) ∧
      (∀ (s : St n) (W : Finset (Fin n)), Reachable f Λ s → s.mode = Mode.done W →
        ∀ EO : ℝ, 0 ≤ EO →
          (s.vn.evals : ℝ) * EO + (s.vn.ops : ℝ) ≤
            C * ((n : ℝ) ^ 4 * EO + (n : ℝ) ^ 5) * ell n Λ) := by
  obtain ⟨C,hC,hcount⟩ := operation_count
  refine ⟨1+12*C,by positivity,?_⟩
  intro n hn f hsub hf Λ hΛ
  let A := C*(n:ℝ)^3
  let B := C*(n:ℝ)^4
  obtain ⟨hcall,hafter⟩ := hcount n hn f hsub hf
  have costs : Costs f Λ A B := ⟨hcall,hafter Λ hΛ⟩
  have go : ∀ {s s' : St n} {k : ℕ}, Good f Λ A B s k → Step f Λ s s' →
      Good f Λ A B s' (k+1) :=
    fun h h' => advance hn hsub hf hΛ (by unfold A; positivity) (by unfold B; positivity) costs h h'
  have allGood : ∀ s, Reachable f Λ s → ∃ k, Good f Λ A B s k := by
    intro s hs
    unfold Reachable at hs
    induction hs with
    | refl => exact ⟨0,initial⟩
    | tail _ h ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,go hk h⟩
  have finish (s : St n) (W : Finset (Fin n)) (hr : Reachable f Λ s) (hm : s.mode = .done W) :
      (∀ S, f W ≤ f S) ∧ Spend n A B (numRounds n Λ) s.vn.evals s.vn.ops := by
    obtain ⟨_,h⟩ := allGood s hr
    have h' := h.control
    unfold Control at h'
    rw [hm] at h'
    exact ⟨h'.1,h'.2.2⟩
  refine ⟨fun s hr => live hn hsub hf (allGood s hr).choose_spec, ?_,
    fun s W hr hm => (finish s W hr hm).1,
    fun s W hr hm _ he => finalCost hn hC (finish s W hr hm).2 he⟩
  rintro l ⟨⟨t,rfl⟩,ht⟩
  have aux (s : St n) (k : ℕ) (h : Good f Λ A B s k) (u : List (St n))
      (hu : (s::u).IsChain (Step f Λ)) : k + u.length ≤ 2 + numRounds n Λ * block n := by
    induction u generalizing s k with
    | nil => simpa using bound h
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.isChain_cons_cons.mp hu
      have := ih a (k+1) (go h ha) hl
      simp only [List.length_cons]
      omega
  have := aux _ 0 initial t ht
  unfold block at this
  simp only [List.length_cons]
  omega
