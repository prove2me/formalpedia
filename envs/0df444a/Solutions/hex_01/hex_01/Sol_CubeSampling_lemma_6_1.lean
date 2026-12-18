-- Prove2me | solution 1 for CubeSampling.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T22:41:23.242669+00:00
-- url     : https://prove2.me/submissions/d50d1f0a-e2bc-4758-b249-b67cb1ea60f8

import Mathlib
import Definitions.hex_6f.hex_81.Def_CubeSampling_IsOrthonormalFamily
import Definitions.hex_7c.hex_c6.Def_CubeSampling_cubeMeasure
import Definitions.hex_a9.hex_73.Def_CubeSampling_cubeProb
import Definitions.hex_e9.hex_2f.Def_CubeSampling_outsideEnergy
import Definitions.hex_2f.hex_c8.Def_CubeSampling_outsideCov
import Definitions.hex_6e.hex_dc.Def_CubeSampling_empCov
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
open CubeSampling Matrix Finset Real MeasureTheory
namespace SampleProof
set_option maxHeartbeats 1200000
abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
variable {m d n : ℕ} {A B G P : Sq m}
lemma spec (h : A.IsHermitian) : A = h.eigenvectorUnitary.val *
    diagonal h.eigenvalues * h.eigenvectorUnitary.valᴴ := by
  exact h.spectral_theorem

lemma kernel (h : B.IsHermitian) : ∃ P : Sq m, P.PosSemidef ∧
    (1 - P).PosSemidef ∧ B * P = 0 ∧ P.trace + B.rank = (m : ℝ) := by
  let U := h.eigenvectorUnitary.val
  let f := fun i => if h.eigenvalues i = 0 then (1 : ℝ) else 0
  have u : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have v : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  refine ⟨U * diagonal f * Uᴴ, ?_, ?_, ?_, ?_⟩
  · apply PosSemidef.mul_mul_conjTranspose_same
    apply posSemidef_diagonal_iff.mpr
    intro i
    simp [f]; split <;> norm_num
  · have e : 1 - U * diagonal f * Uᴴ = U * (1 - diagonal f) * Uᴴ := by
      rw [mul_sub,mul_one,sub_mul,v]
    rw [e]
    apply PosSemidef.mul_mul_conjTranspose_same
    rw [← diagonal_one,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    simp [f]; split <;> norm_num
  · have e : diagonal h.eigenvalues * diagonal f = 0 := by
      rw [diagonal_mul_diagonal]
      have z : (fun i => h.eigenvalues i * f i) = (0 : Fin m → ℝ) := by
        funext i
        by_cases hi : h.eigenvalues i = 0 <;> simp [f,hi]
      rw [z]; exact diagonal_zero
    calc
      _ = U * diagonal h.eigenvalues * Uᴴ * (U * diagonal f * Uᴴ) :=
        congrArg (· * (U * diagonal f * Uᴴ)) (spec h)
      _ = 0 := by rw [← mul_assoc,← mul_assoc, mul_assoc _ Uᴴ U,u,mul_one,mul_assoc U _ (diagonal f),e,mul_zero,zero_mul]
  · rw [trace_mul_cycle, u, one_mul, trace_diagonal, h.rank_eq_card_non_zero_eigs,
        Fintype.card_subtype]
    have a := card_filter_add_card_filter_not (s := univ) (fun i => h.eigenvalues i = 0)
    simp only [card_univ,Fintype.card_fin] at a
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast a

lemma lower (a : A.PosSemidef) (p : P.PosSemidef) (q : (1-P).PosSemidef)
    (c : ℝ) (hc : 0 ≤ c) :
    c * (P.trace - ((univ.filter fun i => a.isHermitian.eigenvalues i ≤ c).card : ℝ))
      ≤ (A * P).trace := by
  let U := a.isHermitian.eigenvectorUnitary.val
  let M := Uᴴ * P * U
  let f := a.isHermitian.eigenvalues
  have u : Uᴴ * U = 1 := a.isHermitian.eigenvectorUnitary.property.1
  have v : U * Uᴴ = 1 := a.isHermitian.eigenvectorUnitary.property.2
  have m0 : M.PosSemidef := p.conjTranspose_mul_mul_same U
  have m1 : (1-M).PosSemidef := by
    have hh := q.conjTranspose_mul_mul_same U
    rw [mul_sub,mul_one,sub_mul,u] at hh
    exact hh
  have tr : M.trace = P.trace := by unfold M; rw [trace_mul_cycle,v,one_mul]
  have tr' : (A * P).trace = (diagonal f * M).trace := by
    have e : A = U * diagonal f * Uᴴ := spec a.isHermitian
    rw [e,mul_assoc, mul_assoc,trace_mul_comm, ← mul_assoc,← mul_assoc,← mul_assoc]
  have e : (((univ.filter fun i => f i ≤ c).card) : ℝ) =
      ∑ i, if f i ≤ c then (1:ℝ) else 0 := by simp
  rw [← tr,tr',e,Matrix.trace,Matrix.trace,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [diag_apply,diagonal_mul]
  have hl : 0 ≤ M i i := m0.diag_nonneg
  have hu : M i i ≤ 1 := by simpa using m1.diag_nonneg (i:=i)
  have hf : 0 ≤ f i := a.eigenvalues_nonneg i
  split
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hu)).trans (mul_nonneg hf hl)
  · next h => rw [sub_zero]; exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hl

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma trprod (g : G.PosSemidef) (p : P.PosSemidef) : 0 ≤ (G * P).trace := by
  have hh : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr p
  obtain ⟨L,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh
  rw [← mul_assoc,trace_mul_cycle]
  exact (g.mul_mul_conjTranspose_same L).trace_nonneg

lemma many (b : B.PosSemidef) (g : G.PosSemidef) (h : A = B + G)
    (a : A.IsHermitian) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (r : (B.rank : ℝ) ≤ m/4) (t : G.trace ≤ 32 * ρ * m) :
    m/2 ≤ (univ.filter fun i => a.eigenvalues i ≤ 128 * ρ).card := by
  have s : A.PosSemidef := h.symm ▸ b.add g
  have enough : (m : ℝ) ≤ 2 * ((univ.filter fun i => a.eigenvalues i ≤ 128 * ρ).card : ℝ) := by
    rcases hρ.eq_or_lt with he|hp
    · subst ρ
      have gg := g.trace_eq_zero_iff.mp (le_antisymm (by simpa using t) g.trace_nonneg)
      rw [gg,add_zero] at h
      rw [← h,a.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at r
      have f : (univ.filter fun i => a.eigenvalues i = 0) ⊆
          (univ.filter fun i => a.eigenvalues i ≤ 128 * 0) := by
        intro i hi
        simp only [mem_filter] at *
        exact ⟨hi.1,by simp [hi.2]⟩
      have e := card_filter_add_card_filter_not (s:=univ) (fun i => a.eigenvalues i = 0)
      simp only [card_univ,Fintype.card_fin] at e
      have r' : 4 * (univ.filter fun i => a.eigenvalues i ≠ 0).card ≤ m := by
        exact_mod_cast (show 4 * (((univ.filter fun i => a.eigenvalues i ≠ 0).card) : ℝ) ≤ m by linarith)
      have w := card_le_card f
      change _ + (univ.filter fun i => a.eigenvalues i ≠ 0).card = m at e
      have l : m ≤ 2 * (univ.filter fun i => a.eigenvalues i ≤ 128 * 0).card := by omega
      exact_mod_cast l
    · obtain ⟨P,p,q,z,j⟩ := kernel b.isHermitian
      have u := lower s p q (128 * ρ) (by positivity)
      have v := trprod g q
      have ee : A * P = G * P := by rw [h,add_mul,z,zero_add]
      rw [ee] at u
      rw [mul_sub,mul_one,trace_sub] at v
      apply le_of_mul_le_mul_left _ hp
      linarith [congrArg (ρ * ·) j,mul_le_mul_of_nonneg_left r hp.le]
  norm_cast at enough
  omega
lemma small (a : A.IsHermitian) (c : ℝ) (v : Fin m → ℝ) (hv : ∑ j, v j ^ 2 = 1)
    (e : v ⬝ᵥ A *ᵥ v ≤ c) : ∃ i, a.eigenvalues i ≤ c := by
  by_contra! h
  let U := a.eigenvectorUnitary.val
  have u : U * Uᴴ = 1 := a.eigenvectorUnitary.property.2
  have hp : (A - c • (1 : Sq m)).PosDef := by
    have he : A - c • (1 : Sq m) = U * (diagonal a.eigenvalues - c • 1) * Uᴴ := by
      rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,u,← spec a]
    rw [he]
    apply PosDef.mul_mul_conjTranspose_same
    · rw [← diagonal_one,← diagonal_smul,diagonal_sub,posDef_diagonal_iff]
      exact fun i => sub_pos.mpr (by simpa using h i)
    · intro x y he
      have ht := congrArg (fun w => w ᵥ* Uᴴ) he
      simpa only [vecMul_vecMul,u,vecMul_one] using ht
  have nv : v ≠ 0 := by intro hh; simp [hh] at hv
  have hh := hp.dotProduct_mulVec_pos nv
  have v1 : v ⬝ᵥ v = 1 := by simpa [dotProduct,sq] using hv
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    v1,smul_eq_mul,mul_one] at hh
  exact (not_lt.mpr e) (sub_pos.mp hh)
def cov (F : Fin n → Fin m → ℝ) (S : Finset (Fin n)) : Sq m :=
  (n : ℝ)⁻¹ • ∑ i ∈ S, vecMulVec (F i) (F i)
lemma covSpec (F : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    (cov F S).PosSemidef ∧ (cov F S).rank ≤ S.card := by
  let W : Matrix (Fin m) S ℝ := Matrix.of fun i j => F j i
  have e : cov F S = (n : ℝ)⁻¹ • (W * Wᴴ) := by
    unfold cov
    congr 1
    ext i j
    simp only [Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply,conjTranspose_apply,
      star_trivial,W,of_apply]
    exact (sum_attach S fun a => F a i * F a j).symm
  rw [e]
  refine ⟨(posSemidef_self_mul_conjTranspose W).smul (by positivity),?_⟩
  rw [← Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe S))

def power (Φ : Fin m → Cube d → ℝ) (x : Cube d) := ∑ j, Φ j x ^ 2
lemma first (Φ : Fin m → Cube d → ℝ) (E : Set (Cube d)) (X : Fin n → Cube d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∑ i, E.indicator (fun _ => (1 : ℝ)) (X i) ≤ m / 4)
    (h2 : (n : ℝ)⁻¹ * ∑ i, Eᶜ.indicator (power Φ) (X i) ≤ 32 * (ρ * m)) :
    m/2 ≤ (univ.filter fun i => (empCov_isHermitian Φ n X).eigenvalues i ≤ 128 * ρ).card := by
  classical
  let F := fun i j => Φ j (X i)
  let s := univ.filter fun i => X i ∈ E
  let t := univ.filter fun i => X i ∉ E
  apply many (covSpec F s).1 (covSpec F t).1 _ _ hρ
  · have hh : (s.card : ℝ) ≤ m/4 := by
      simpa [s,Set.indicator,← sum_filter] using h1
    exact le_trans (Nat.cast_le.mpr (covSpec F s).2) hh
  · rw [cov,trace_smul,smul_eq_mul,trace_sum]
    simp only [trace_vecMulVec,dotProduct]
    simpa [Set.indicator,Set.mem_compl_iff,sum_filter,t,F,power,sq,mul_assoc] using h2
  · unfold cov
    rw [← smul_add,sum_filter_add_sum_filter_not]
    rfl

lemma second (Φ : Fin m → Cube d → ℝ) (X : Fin n → Cube d)
    (v : Fin m → ℝ) (hv : ∑ j, v j ^ 2 = 1) (c : ℝ)
    (h : (n : ℝ)⁻¹ * ∑ i, (∑ j, v j * Φ j (X i)) ^ 2 ≤ c) :
    ∃ i, (empCov_isHermitian Φ n X).eigenvalues i ≤ c := by
  apply small _ _ v hv
  rw [empCov,smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,smul_eq_mul]
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro i _
  rw [vecMulVec_mulVec,dotProduct_smul,op_smul_eq_mul,dotProduct_comm _ v]
  rw [sq]; rfl

section
variable {α : Type} [Fintype α]
def wt (p : α → ℝ) (x : Fin n → α) := ∏ i, p (x i)
lemma mass (p : α → ℝ) (hp : ∑ x, p x = 1) (n : ℕ) :
    ∑ x : Fin n → α, wt p x = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun _ : Fin n => p)]
  simp [hp]

lemma marginal (p : α → ℝ) (hp : ∑ x, p x = 1) (f : α → ℝ) (i : Fin n) :
    ∑ x : Fin n → α, wt p x * f (x i) = ∑ a, p a * f a := by
  let g (j : Fin n) (b : α) := p b * (if j = i then f b else 1)
  have gg (j) : ∑ b, g j b = if j = i then ∑ b, p b * f b else 1 := by
    by_cases e : j = i <;> simp [g,e,hp]
  calc
    _ = ∑ x : Fin n → α, ∏ j, g j (x j) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [g,prod_mul_distrib,prod_ite_eq',mem_univ,if_true,wt]
    _ = _ := by rw [← Fintype.prod_sum g]; simp [gg]

lemma avgCost (p : α → ℝ) (hp : ∑ x, p x = 1) (f : α → ℝ) (n : ℕ) (z : ℝ) :
    ∑ x : Fin n → α, wt p x * (z * ∑ i, f (x i)) = z * (n * ∑ a, p a * f a) := by
  simp_rw [mul_left_comm (wt p _) z,← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  simp [marginal p hp,← mul_sum]

lemma markov (w f : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a)
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hm : ∑ a, w a * f a ≤ b*t) :
    ∑ a, (if t < f a then w a else 0) ≤ b := by
  by_cases h : t = 0
  · subst t
    rw [mul_zero] at hm
    refine le_trans (le_of_eq (sum_eq_zero ?_)) hb
    intro a ha
    split
    · next hp =>
      by_contra hn
      exact (not_lt.mpr hm) ((mul_pos (lt_of_le_of_ne (hw a) (Ne.symm hn)) hp).trans_le
        (single_le_sum (f:=fun i => w i * f i) (fun i _ => mul_nonneg (hw i) (hf i)) ha))
    · rfl
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ht (Ne.symm h))
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro a _
  split
  · next h => exact mul_le_mul_of_nonneg_left h.le (hw a)
  · rw [zero_mul]; exact mul_nonneg (hw a) (hf a)
end
def uni (d : ℕ) (_ : Cube d) : ℝ := ((2:ℝ)^d)⁻¹
lemma u0 (x : Cube d) : 0 ≤ uni d x := by unfold uni; positivity
lemma u1 (d : ℕ) : ∑ x, uni d x = 1 := by
  simp [uni,Cube]
lemma mean (f : Cube d → ℝ) : ∑ x, uni d x * f x = cubeMean d f := by
  rw [cubeMean,mul_sum]
  rfl

lemma toMass (S : Set (Fin n → Cube d)) [DecidablePred (· ∈ S)] :
    ENNReal.ofReal (∑ x, if x ∈ S then wt (uni d) x else 0) =
      (Measure.pi fun _ : Fin n => cubeMeasure d) S := by
  let s := univ.filter (· ∈ S)
  have e : (s : Set (Fin n → Cube d)) = S := by ext; simp [s]
  unfold wt
  rw [← sum_filter,ENNReal.ofReal_sum_of_nonneg (fun (x : Fin n → Cube d) (_ : x ∈ s) => prod_nonneg (s:=univ) fun i _ => u0 (x i))]
  conv_rhs => rw [← e,← sum_measure_singleton]
  apply sum_congr rfl
  intro x _
  rw [Measure.pi_singleton,ENNReal.ofReal_prod_of_nonneg (fun i (_ : i ∈ univ) => u0 (x i))]
  apply prod_congr rfl
  intro i _
  rw [cubeMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp [uni,Cube,ENNReal.ofReal_inv_of_pos,ENNReal.ofReal_pow]

lemma wt0 {p : Cube d → ℝ} (hp : ∀ x, 0 ≤ p x) (x : Fin n → Cube d) :
    0 ≤ wt p x := prod_nonneg fun _ _ => hp _
lemma meanNorm (p f : Cube d → ℝ) (hp : ∑ x, p x = 1) {b : ℝ} (hb : 0 ≤ b)
    (he : ∑ x, p x * f x ≤ b) (n : ℕ) :
    ∑ x : Fin n → Cube d, wt p x * ((n : ℝ)⁻¹ * ∑ i, f (x i)) ≤ b := by
  rw [avgCost p hp]
  by_cases hn : n = 0
  · simpa [hn] using hb
  rwa [inv_mul_cancel_left₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]

lemma outsideBound (Φ : Fin m → Cube d → ℝ) (E : Set (Cube d)) (ρ : ℝ)
    (H : (ρ • (1 : Sq m) - outsideCov d Φ E).PosSemidef) (hm : 2 ≤ m) :
    0 ≤ ρ ∧ cubeMean d (Eᶜ.indicator (power Φ)) ≤ ρ * m := by
  classical
  let f := fun j => Eᶜ.indicator fun x => Φ j x * Φ j x
  have jj (j : Fin m) : cubeMean d (f j) ≤ ρ := by
    simpa [outsideCov, f] using H.diag_nonneg (i:=j)
  constructor
  · let j : Fin m := ⟨0,by omega⟩
    refine le_trans ?_ (jj j)
    rw [← mean]
    exact sum_nonneg fun x _ => mul_nonneg (u0 _) (Set.indicator_nonneg
      (fun _ _ => mul_self_nonneg _) _)
  have e : cubeMean d (Eᶜ.indicator (power Φ)) = ∑ j, cubeMean d (f j) := by
    unfold cubeMean
    rw [← mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ E <;> simp [f,hx,power,sq]
  rw [e]
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _ => jj j)

lemma partI (Φ : Fin m → Cube d → ℝ) (E : Set (Cube d)) (ρ : ℝ) (n : ℕ)
    (hp : 0 < cubeProb d E) (H : (ρ • (1 : Sq m) - outsideCov d Φ E).PosSemidef)
    (hm : 2 ≤ m) (hn : (n : ℝ) ≤ m / (128 * cubeProb d E)) :
    ENNReal.ofReal (15 / 16) ≤ (Measure.pi fun _ : Fin n => cubeMeasure d)
          {X | m / 2 ≤ (Finset.univ.filter fun j =>
            (empCov_isHermitian Φ n X).eigenvalues j ≤ 128 * ρ).card} := by
  classical
  obtain ⟨hr,he⟩ := outsideBound Φ E ρ H hm
  let f := E.indicator (fun _ => (1 : ℝ))
  let g := Eᶜ.indicator (power Φ)
  let F := fun X : Fin n → Cube d => (1:ℝ) * ∑ i, f (X i)
  let G := fun X : Fin n → Cube d => (n : ℝ)⁻¹ * ∑ i, g (X i)
  have hF (X) : 0 ≤ F X := mul_nonneg zero_le_one (sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hG (X) : 0 ≤ G X := mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) _)
  have mF : ∑ X, wt (uni d) X * F X ≤ (1/32) * (m/4 : ℝ) := by
    unfold F
    rw [avgCost _ (u1 d),mean,one_mul]
    change (n : ℝ) * cubeProb d E ≤ _
    linarith [(le_div_iff₀ (by positivity : 0 < 128 * cubeProb d E)).mp hn]
  have mG : ∑ X, wt (uni d) X * G X ≤ (1/32) * (32 * (ρ * m)) := by
    convert meanNorm (uni d) g (u1 d) (by positivity : 0 ≤ ρ * m) (by rw [mean];exact he) n using 1
    ring
  have a := markov _ F (wt0 u0) hF (by norm_num) (by positivity) mF
  have b := markov _ G (wt0 u0) hG (by norm_num) (by positivity) mG
  rw [← toMass]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b:=∑ X, (wt (uni d) X - (if (m:ℝ)/4 < F X then wt (uni d) X else 0) -
      (if 32 * (ρ*m) < G X then wt (uni d) X else 0))) ?_ ?_
  · rw [sum_sub_distrib,sum_sub_distrib,mass _ (u1 d)]
    linarith
  apply sum_le_sum
  intro X _
  have h := wt0 u0 X
  by_cases i : (m:ℝ)/4 < F X
  · rw [if_pos i]; split_ifs <;> linarith
  rw [if_neg i]
  by_cases j : 32 * (ρ*m) < G X
  · rw [if_pos j]; split_ifs <;> linarith
  have hs := first Φ E X hr (by simpa only [F,one_mul,f] using le_of_not_gt i) (le_of_not_gt j)
  simp only [Set.mem_ofPred_eq,if_neg j,if_pos hs]
  simp
lemma survive {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hn : (n:ℝ) ≤ t / (512*p)) :
    exp (-t/256) ≤ (1-p)^n := by
  have h : 0 < 1-p := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hl
  have hi : (1-p)⁻¹ ≤ 2*p+1 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith
  have hh : -2*p ≤ log (1-p) := by linarith
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos h _),Real.log_exp,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    (le_div_iff₀ (by positivity : 0 < 512*p)).mp hn]

def condP (E : Set (Cube d)) (x : Cube d) := (Eᶜ.indicator (uni d)) x / (1-cubeProb d E)
lemma condMass (E : Set (Cube d)) (hp : cubeProb d E ≤ 1/2) :
    ∑ x, condP E x = 1 := by
  classical
  have e : (∑ x, Eᶜ.indicator (uni d) x) + cubeProb d E = 1 := by
    rw [cubeProb,← mean,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) (u1 d)
    intro x _
    by_cases h : x ∈ E <;> simp [h]
  unfold condP
  rw [← sum_div,eq_sub_of_add_eq e,div_self (by linarith)]
lemma condCost (E : Set (Cube d)) (hp : cubeProb d E ≤ 1/2)
    (f : Cube d → ℝ) (ρ : ℝ) (h : outsideEnergy d E f ≤ ρ) :
    0 ≤ ρ ∧ ∑ x, condP E x * (f x)^2 ≤ 2*ρ := by
  classical
  rw [outsideEnergy,← mean] at h
  have hr : 0 ≤ ρ := le_trans (sum_nonneg fun _ _ => mul_nonneg (u0 _)
    (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)) h
  refine ⟨hr,?_⟩
  simp only [condP,div_mul_eq_mul_div,← sum_div]
  rw [div_le_iff₀ (by linarith)]
  refine le_trans (b:=ρ) ?_ (by nlinarith)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x _
  by_cases hx : x ∈ E <;> simp [hx]
lemma compareWt (E : Set (Cube d)) (hp : cubeProb d E ≤ 1/2)
    (X : Fin n → Cube d) :
    (1-cubeProb d E)^n * wt (condP E) X ≤ wt (uni d) X := by
  classical
  have h : 0 < 1-cubeProb d E := by linarith
  have e : (1-cubeProb d E)^n = ∏ _ : Fin n, (1-cubeProb d E) := by simp
  rw [e,wt,wt,← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    exact mul_nonneg h.le (div_nonneg (Set.indicator_nonneg (fun _ _ => u0 _) _) h.le)
  intro i _
  rw [condP, mul_div_cancel₀ _ h.ne']
  by_cases hi : X i ∈ E
  · simpa [hi] using u0 (X i)
  · simp [hi]

lemma partII (Φ : Fin m → Cube d → ℝ) (E : Set (Cube d)) (ρ : ℝ) (n : ℕ)
    (hp : 0 < cubeProb d E) (hp' : cubeProb d E ≤ 1/2)
    (t : ℝ) (hn : (n:ℝ) ≤ t / (512*cubeProb d E)) (v : Fin m → ℝ)
    (hv : ∑ j, v j ^ 2 = 1) (he : outsideEnergy d E (fun x => ∑ j, v j * Φ j x) ≤ ρ) :
    ENNReal.ofReal (15 / 16 * Real.exp (-t / 256)) ≤ (Measure.pi fun _ : Fin n => cubeMeasure d)
          {X | ∃ j, (empCov_isHermitian Φ n X).eigenvalues j ≤ 32 * ρ} := by
  classical
  let f := fun x => ∑ j, v j * Φ j x
  let F := fun X : Fin n → Cube d => (n : ℝ)⁻¹ * ∑ i, f (X i)^2
  let q := 1-cubeProb d E
  have hq : 0 < q := by unfold q;linarith
  have h0 (x) : 0 ≤ condP E x :=
    div_nonneg (Set.indicator_nonneg (fun _ _ => u0 _) _) hq.le
  obtain ⟨hr,hh⟩ := condCost E hp' f ρ he
  have hF (X) : 0 ≤ F X := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have mF : ∑ X, wt (condP E) X * F X ≤ (1/16) * (32 * ρ) := by
    convert meanNorm (condP E) (fun x => f x ^ 2) (condMass E hp') (by positivity) hh n using 1
    ring
  have a := markov _ F (wt0 h0) hF (by norm_num) (by positivity) mF
  rw [← toMass]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b:= q^n * ∑ X, (wt (condP E) X -
      (if 32 * ρ < F X then wt (condP E) X else 0))) ?_ ?_
  · rw [sum_sub_distrib,mass _ (condMass E hp'),mul_comm (15/16:ℝ)]
    exact mul_le_mul (survive hp hp' hn) (by linarith) (by norm_num) (pow_nonneg hq.le _)
  rw [mul_sum]
  apply sum_le_sum
  intro X _
  by_cases i : 32 * ρ < F X
  · rw [if_pos i,sub_self,mul_zero]
    split
    · exact wt0 u0 X
    · exact le_rfl
  have hs := second Φ X v hv (32 * ρ) (le_of_not_gt i)
  simp only [if_neg i,sub_zero,Set.mem_ofPred_eq,if_pos hs]
  exact compareWt E hp' X

end SampleProof
open SampleProof

theorem solution {d m : ℕ} (Φ : Fin m → Cube d → ℝ) (hΦ : IsOrthonormalFamily Φ)
    (E : Set (Cube d)) (hp : 0 < cubeProb d E) (hp' : cubeProb d E ≤ 1 / 2) (ρ : ℝ) (n : ℕ) :
    ((ρ • (1 : Matrix (Fin m) (Fin m) ℝ) - outsideCov d Φ E).PosSemidef → 2 ≤ m →
        (n : ℝ) ≤ m / (128 * cubeProb d E) →
        ENNReal.ofReal (15 / 16) ≤ (Measure.pi fun _ : Fin n => cubeMeasure d)
          {X | m / 2 ≤ (Finset.univ.filter fun j =>
            (empCov_isHermitian Φ n X).eigenvalues j ≤ 128 * ρ).card}) ∧
    (∀ t : ℝ, Real.log 4 ≤ t → (n : ℝ) ≤ t / (512 * cubeProb d E) →
      ∀ v : Fin m → ℝ, ∑ j, v j ^ 2 = 1 →
        outsideEnergy d E (fun x => ∑ j, v j * Φ j x) ≤ ρ →
        ENNReal.ofReal (15 / 16 * Real.exp (-t / 256)) ≤ (Measure.pi fun _ : Fin n => cubeMeasure d)
          {X | ∃ j, (empCov_isHermitian Φ n X).eigenvalues j ≤ 32 * ρ}) := by
  exact ⟨partI Φ E ρ n hp, fun t _ => partII Φ E ρ n hp hp' t⟩

end
