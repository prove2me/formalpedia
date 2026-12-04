-- Prove2me | solution 1 for OptLocalHamSim.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:13:03.874239+00:00
-- url     : https://prove2.me/submissions/e1faecfc-6ffb-470c-9f3a-c64af5579c8e

import Mathlib
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam

section
open scoped Matrix Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.Lem27

open OptLocalHamSim NormedSpace

section Mat

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Commutator. -/
def cm (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A

lemma evol_eq (G : Matrix n n ℂ) (s : ℝ) : evol G s = exp (s • ((-Complex.I) • G)) := by
  unfold evol
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  ring

lemma evol_conjTranspose (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    (evol G s)ᴴ = exp (s • (-((-Complex.I) • G))) := by
  rw [evol_eq, ← Matrix.exp_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hG.eq]
  simp

lemma evol_unitary (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) :
    evol G s ∈ unitary (Matrix n n ℂ) := by
  have h1 := evol_conjTranspose G hG s
  have hc : Commute (s • ((-Complex.I) • G)) (s • (-((-Complex.I) • G))) :=
    ((Commute.refl _).neg_right.smul_left s).smul_right s
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, h1, evol_eq]
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ hc.symm]
    simp [exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ hc]
    simp [exp_zero]

lemma norm_heis (G : Matrix n n ℂ) (hG : G.IsHermitian) (s : ℝ) (M : Matrix n n ℂ) :
    ‖heis G s M‖ = ‖M‖ := by
  have hU := evol_unitary G hG s
  have hU' : (evol G s)ᴴ ∈ unitary (Matrix n n ℂ) := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  unfold heis
  rw [CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _ hU']

lemma heis_zero (G M : Matrix n n ℂ) : heis G 0 M = M := by
  unfold heis evol
  simp [exp_zero]

lemma heis_hasDerivAt (G : Matrix n n ℂ) (hG : G.IsHermitian) (F : ℝ → Matrix n n ℂ)
    (F' : Matrix n n ℂ) (s : ℝ) (hF : HasDerivAt F F' s) :
    HasDerivAt (fun u => heis G u (F u))
      (heis G s (F' + Complex.I • cm G (F s))) s := by
  set A : Matrix n n ℂ := (-Complex.I) • G with hA
  have hfun : (fun u => heis G u (F u))
      = fun u : ℝ => exp (u • (-A)) * F u * exp (u • A) := by
    funext u
    unfold heis
    rw [evol_conjTranspose G hG, evol_eq]
  rw [hfun]
  have hV := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
  have hU := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  have := (hV.mul hF).mul hU
  refine this.congr_deriv ?_
  unfold heis
  rw [evol_conjTranspose G hG, evol_eq, ← hA]
  have e : Complex.I • cm G (F s) = -A * F s + F s * A := by
    rw [hA]
    unfold cm
    rw [neg_smul, neg_neg, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub, sub_eq_add_neg]
  rw [e]
  simp only [Pi.mul_apply, mul_add, add_mul, mul_assoc]
  abel

lemma heisNeg_hasDerivAt (G : Matrix n n ℂ) (hG : G.IsHermitian) (O : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun u => heis G (-u) O) (-(Complex.I • cm G (heis G (-s) O))) s := by
  set A : Matrix n n ℂ := (-Complex.I) • G with hA
  have hfun : (fun u => heis G (-u) O)
      = fun u : ℝ => exp (u • A) * O * exp (u • (-A)) := by
    funext u
    unfold heis
    rw [evol_conjTranspose G hG, evol_eq, ← hA, neg_smul, smul_neg, neg_neg, neg_smul, ← smul_neg]
  rw [hfun, congrFun hfun s]
  have hU := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  have hV := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
  have := (hU.mul_const O).mul hV
  refine this.congr_deriv ?_
  have e : ∀ P : Matrix n n ℂ, -(Complex.I • cm G P) = A * P + P * (-A) := by
    intro P
    rw [hA]
    unfold cm
    rw [mul_neg, mul_smul_comm, smul_mul_assoc, smul_sub, neg_smul, neg_smul]
    abel
  rw [e]
  simp only [mul_assoc]

lemma norm_cm_le (A B : Matrix n n ℂ) : ‖cm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold cm
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  nlinarith

lemma cm_sum {ι : Type} (T : Finset ι) (f : ι → Matrix n n ℂ) (P : Matrix n n ℂ) :
    cm (∑ i ∈ T, f i) P = ∑ i ∈ T, cm (f i) P := by
  unfold cm
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

lemma mvt (f f' : ℝ → Matrix n n ℂ) (B B' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hB : ∀ x, HasDerivAt B (B' x) x) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ x ∈ Set.Ico 0 t, ‖f' x‖ ≤ B' x) (hB0 : B 0 = 0) : ‖f t - f 0‖ ≤ B t := by
  have hg : ∀ x, HasDerivAt (fun u => f u - f 0) (f' x) x := fun x => (hf x).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun u => f u - f 0) (f' := f')
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt) (B := B) (B' := B')
    (by simp [hB0]) hB hb (Set.right_mem_Icc.2 ht)

/-- One step of the Lieb-Robinson iteration. -/
lemma step (K H B O : Matrix n n ℂ) (hK : K.IsHermitian) (hG : (K + H).IsHermitian)
    (hBK : B * K = K * B) (s : ℝ) (hs : 0 ≤ s) (β β' : ℝ → ℝ) (hβ : ∀ x, HasDerivAt β (β' x) x)
    (hβ0 : β 0 = 0)
    (hb : ∀ x ∈ Set.Ico 0 s, 2 * ‖B‖ * ‖cm H (heis (K + H) (-x) O)‖ ≤ β' x) :
    ‖cm B (heis (K + H) (-s) O)‖ ≤ ‖cm B O‖ + β s := by
  set G := K + H with hGdef
  let W : ℝ → Matrix n n ℂ := fun u => heis K u (cm B (heis G (-u) O))
  have hW : ∀ x, HasDerivAt W
      (heis K x (-(Complex.I • cm B (cm H (heis G (-x) O))))) x := by
    intro x
    have h1 := heisNeg_hasDerivAt G hG O x
    have h2 : HasDerivAt (fun u => cm B (heis G (-u) O))
        (cm B (-(Complex.I • cm G (heis G (-x) O)))) x := by
      have := (h1.const_mul B).sub (h1.mul_const B)
      exact this
    have h3 := heis_hasDerivAt K hK _ _ x h2
    refine h3.congr_deriv ?_
    congr 1
    generalize heis G (-x) O = P
    have e1 : cm B (-(Complex.I • cm G P)) = -(Complex.I • cm B (cm G P)) := by
      unfold cm
      rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_sub Complex.I (B * _)]
      abel
    have e2 : cm B (cm G P) = cm B (cm H P) + cm K (cm B P) := by
      have j : cm B (cm K P) = cm K (cm B P) := by
        unfold cm
        have a1 : B * (K * P) = K * (B * P) := by rw [← mul_assoc, hBK, mul_assoc]
        have a2 : P * K * B = P * B * K := by rw [mul_assoc, ← hBK, ← mul_assoc]
        simp only [mul_sub, sub_mul]
        rw [a1, a2]
        simp only [mul_assoc]
        abel
      rw [← j, hGdef]
      unfold cm
      simp only [add_mul, mul_add, mul_sub, sub_mul]
      abel
    rw [e1, e2, smul_add]
    abel
  have := mvt W _ β β' hW hβ s hs (fun x hx => by
    rw [norm_heis K hK, norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact (norm_cm_le _ _).trans (hb x hx)) hβ0
  have e0 : W 0 = cm B O := by
    simp only [W, neg_zero, heis_zero]
  have es : ‖W s‖ = ‖cm B (heis G (-s) O)‖ := norm_heis K hK _ _
  rw [← es, ← e0]
  have := norm_le_norm_add_norm_sub' (W s) (W 0)
  linarith

end Mat

section Supp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma commute_of_disjoint (S T : Set ι) (hST : Disjoint S T)
    (A B : Matrix (ι → Bool) (ι → Bool) ℂ) (hA : SupportedOn S A) (hB : SupportedOn T B) :
    A * B = B * A := by
  classical
  have key : ∀ (S T : Set ι), Disjoint S T → ∀ (A B : Matrix (ι → Bool) (ι → Bool) ℂ),
      SupportedOn S A → SupportedOn T B → ∀ x y,
      (∀ i, i ∉ S → i ∉ T → x i = y i) →
      (A * B) x y = A x (fun i => if i ∈ S then y i else x i)
        * B (fun i => if i ∈ S then y i else x i) y := by
    intro S T hST A B hA hB x y hxy
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single
    · intro z _ hz
      by_contra hne
      apply hz
      funext i
      have h1 : i ∉ S → x i = z i := by
        intro hi
        by_contra hc
        exact hne (by rw [hA.1 x z ⟨i, hi, hc⟩, zero_mul])
      have h2 : i ∉ T → z i = y i := by
        intro hi
        by_contra hc
        exact hne (by rw [hB.1 z y ⟨i, hi, hc⟩, mul_zero])
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        exact h2 (Set.disjoint_left.1 hST hi)
      · rw [if_neg hi]
        exact (h1 hi).symm
    · simp
  ext x y
  by_cases hxy : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [key S T hST A B hA hB x y hxy,
      key T S hST.symm B A hB hA x y (fun i h1 h2 => hxy i h2 h1)]
    rw [mul_comm (B x _)]
    congr 1
    · apply hA.2
      · intro i hi
        simp [hi]
      · intro i hi
        by_cases hiT : i ∈ T
        · simp [hiT]
        · simp [hiT, hxy i hi hiT]
      · intro i hi
        have hiT : i ∉ T := Set.disjoint_left.1 hST hi
        simp [hi, hiT]
    · apply hB.2
      · intro i hi
        by_cases hiS : i ∈ S
        · simp [hiS]
        · simp [hiS, hxy i hiS hi]
      · intro i hi
        simp [hi]
      · intro i hi
        have hiS : i ∉ S := Set.disjoint_right.1 hST hi
        simp [hi, hiS]
  · push Not at hxy
    obtain ⟨i, hiS, hiT, hne⟩ := hxy
    have z1 : ∀ (S T : Set ι) (A B : Matrix (ι → Bool) (ι → Bool) ℂ), SupportedOn S A →
        SupportedOn T B → i ∉ S → i ∉ T → (A * B) x y = 0 := by
      intro S T A B hA hB hiS hiT
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h1 : x i = z i
      · rw [hB.1 z y ⟨i, hiT, by rw [← h1]; exact hne⟩, mul_zero]
      · rw [hA.1 x z ⟨i, hiS, h1⟩, zero_mul]
    rw [z1 S T A B hA hB hiS hiT, z1 T S B A hB hA hiT hiS]

end Supp

section Main

variable {D q : ℕ} {L : Fin D → ℕ}

/-- The facts about the interaction used in the proof (invariant under `h ↦ -h`). -/
structure Good (R ν : ℝ) (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) :
    Prop where
  herm : ∀ Z, (h Z).IsHermitian
  supp : ∀ Z, SupportedOn (qubitsOf q Z) (h Z)
  dia : ∀ Z, h Z ≠ 0 → (diam Z : ℝ) ≤ R
  str : ∀ x : Site L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Site L) => x ∈ Z), ‖h Z‖ ≤ 1
  card : ∀ Z, h Z ≠ 0 → (Z.card : ℝ) ≤ ν

lemma Good.neg {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) : Good R ν (fun Z => -(h Z)) where
  herm Z := (g.herm Z).neg
  supp Z := by
    constructor
    · intro x y hxy
      rw [Matrix.neg_apply, (g.supp Z).1 x y hxy, neg_zero]
    · intro x y x' y' h1 h2 h3
      rw [Matrix.neg_apply, Matrix.neg_apply, (g.supp Z).2 x y x' y' h1 h2 h3]
  dia Z hZ := g.dia Z (by simpa using hZ)
  str x := by simpa using g.str x
  card Z hZ := g.card Z (by simpa using hZ)

lemma isHerm_sum (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (hh : ∀ Z, (h Z).IsHermitian) (T : Finset (Finset (Site L))) :
    (∑ Z ∈ T, h Z).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun Z _ => (hh Z).eq)

lemma disj_qubits {Z X : Finset (Site L)} (h : Disjoint Z X) :
    Disjoint (qubitsOf q Z) (qubitsOf q X) :=
  Set.disjoint_left.2 (fun _ h1 h2 => Finset.disjoint_left.1 h h1 h2)

/-- Terms inside `Y` that meet `Z`. -/
def nb (Y Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  Finset.univ.filter (fun Z' => Z' ⊆ Y ∧ ¬ Disjoint Z' Z)

/-- The chain weights. -/
noncomputable def a (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (X Y : Finset (Site L)) : ℕ → Finset (Site L) → ℝ
  | 0, Z => if Disjoint Z X then 0 else 1
  | k + 1, Z => ∑ Z' ∈ nb Y Z, 2 * ‖h Z'‖ * a h X Y k Z'

lemma a_nonneg (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (X Y : Finset (Site L)) (k : ℕ) : ∀ Z, 0 ≤ a h X Y k Z := by
  induction k with
  | zero => intro Z; simp only [a]; split_ifs <;> norm_num
  | succ k ih =>
    intro Z
    simp only [a]
    exact Finset.sum_nonneg (fun Z' _ => mul_nonneg (by positivity) (ih Z'))

lemma a_neg (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ)
    (X Y : Finset (Site L)) (k : ℕ) : ∀ Z, a (fun Z => -(h Z)) X Y k Z = a h X Y k Z := by
  induction k with
  | zero => intro Z; simp only [a]
  | succ k ih =>
    intro Z
    simp only [a, norm_neg, ih]

lemma str_sum {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (P : Finset (Site L)) :
    ∑ Z, (if Disjoint Z P then 0 else ‖h Z‖) ≤ (P.card : ℝ) := by
  calc ∑ Z, (if Disjoint Z P then 0 else ‖h Z‖)
      ≤ ∑ Z, ∑ x ∈ P, (if x ∈ Z then ‖h Z‖ else 0) := by
        apply Finset.sum_le_sum
        intro Z _
        have hn : ∀ x ∈ P, (0:ℝ) ≤ (if x ∈ Z then ‖h Z‖ else 0) := by
          intro x _; split_ifs <;> simp
        split_ifs with hd
        · exact Finset.sum_nonneg hn
        · obtain ⟨x, hxZ, hxP⟩ := Finset.not_disjoint_iff.1 hd
          have := Finset.single_le_sum hn hxP
          rwa [if_pos hxZ] at this
    _ = ∑ x ∈ P, ∑ Z ∈ Finset.univ.filter (fun Z : Finset (Site L) => x ∈ Z), ‖h Z‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => (Finset.sum_filter _ _).symm)
    _ ≤ ∑ _x ∈ P, (1:ℝ) := Finset.sum_le_sum (fun x _ => g.str x)
    _ = (P.card : ℝ) := by simp

lemma weight_sum {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (hν : 0 ≤ ν) (X Y : Finset (Site L)) (k : ℕ) :
    ∀ (v : Finset (Site L) → ℝ) (M : ℝ), 0 ≤ M → (∀ Z, 0 ≤ v Z) → (∀ Z, h Z ≠ 0 → v Z ≤ M) →
      ∑ Z, ‖h Z‖ * v Z * a h X Y k Z ≤ (X.card : ℝ) * M * (2 * ν) ^ k := by
  induction k with
  | zero =>
    intro v M hM hv hvM
    rw [pow_zero, mul_one, mul_comm (X.card : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (str_sum g X) hM)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Z _
    simp only [a]
    split_ifs with hd
    · simp
    · rw [mul_one, mul_comm M]
      by_cases hZ : h Z = 0
      · simp [hZ]
      · exact mul_le_mul_of_nonneg_left (hvM Z hZ) (norm_nonneg _)
  | succ k ih =>
    intro v M hM hv hvM
    let v' : Finset (Site L) → ℝ := fun Z' =>
      if Z' ⊆ Y then ∑ Z, (if Disjoint Z' Z then 0 else 2 * ‖h Z‖ * v Z) else 0
    have e : ∑ Z, ‖h Z‖ * v Z * a h X Y (k+1) Z = ∑ Z', ‖h Z'‖ * v' Z' * a h X Y k Z' := by
      have e1 : ∀ Z, ‖h Z‖ * v Z * a h X Y (k+1) Z = ∑ Z', (if Z' ⊆ Y ∧ ¬ Disjoint Z' Z then
          ‖h Z‖ * v Z * (2 * ‖h Z'‖ * a h X Y k Z') else 0) := by
        intro Z
        simp only [a, nb]
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_congr rfl (fun Z _ => e1 Z), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Z' _
      simp only [v']
      by_cases hY : Z' ⊆ Y
      · rw [if_pos hY, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro Z _
        by_cases hd : Disjoint Z' Z
        · simp [hd]
        · rw [if_pos ⟨hY, hd⟩, if_neg hd]
          ring
      · simp [hY]
    have hv'0 : ∀ Z, 0 ≤ v' Z := by
      intro Z'
      simp only [v']
      split_ifs
      · apply Finset.sum_nonneg
        intro Z _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hv Z)
      · exact le_rfl
    have hv'M : ∀ Z, h Z ≠ 0 → v' Z ≤ 2 * M * ν := by
      intro Z' hZ'
      simp only [v']
      split_ifs
      · calc ∑ Z, (if Disjoint Z' Z then 0 else 2 * ‖h Z‖ * v Z)
            ≤ ∑ Z, 2 * M * (if Disjoint Z Z' then 0 else ‖h Z‖) := by
              apply Finset.sum_le_sum
              intro Z _
              by_cases hd : Disjoint Z' Z
              · rw [if_pos hd, if_pos hd.symm, mul_zero]
              · rw [if_neg hd, if_neg (fun c => hd c.symm)]
                by_cases hZ : h Z = 0
                · simp [hZ]
                · have := mul_le_mul_of_nonneg_left (hvM Z hZ)
                    (show 0 ≤ 2 * ‖h Z‖ by positivity)
                  linarith
          _ = 2 * M * ∑ Z, (if Disjoint Z Z' then 0 else ‖h Z‖) := by rw [Finset.mul_sum]
          _ ≤ 2 * M * ν := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact (str_sum g Z').trans (g.card Z' hZ')
      · positivity
    rw [e]
    refine (ih v' (2 * M * ν) (by positivity) hv'0 hv'M).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

lemma l1dist_triangle (x y z : Site L) : l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  omega

lemma l1dist_le_diam {Z : Finset (Site L)} {x y : Site L} (hx : x ∈ Z) (hy : y ∈ Z) :
    l1dist x y ≤ diam Z := by
  unfold diam
  exact le_trans (Finset.le_sup (f := fun y => l1dist x y) hy)
    (Finset.le_sup (f := fun x => Z.sup fun y => l1dist x y) hx)

lemma chain_dist {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (X Y : Finset (Site L)) (k : ℕ) :
    ∀ Z, h Z ≠ 0 → a h X Y k Z ≠ 0 → ∃ x ∈ X, ∀ y ∈ Z, (l1dist x y : ℝ) ≤ (k+1) * max 1 R := by
  induction k with
  | zero =>
    intro Z hZ ha
    have hd : ¬ Disjoint Z X := by
      intro c
      exact ha (by simp only [a]; rw [if_pos c])
    obtain ⟨x, hxZ, hxX⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨x, hxX, fun y hy => ?_⟩
    have h1 : (l1dist x y : ℝ) ≤ (diam Z : ℝ) := by exact_mod_cast l1dist_le_diam hxZ hy
    have h2 := g.dia Z hZ
    have h3 := le_max_right (1:ℝ) R
    push_cast
    linarith
  | succ k ih =>
    intro Z hZ ha
    simp only [a] at ha
    obtain ⟨Z', hZ', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hZ'0 : h Z' ≠ 0 := by
      intro c
      exact hne (by simp [c])
    have ha' : a h X Y k Z' ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨x, hx, hall⟩ := ih Z' hZ'0 ha'
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at hZ'
    obtain ⟨z, hz', hz⟩ := Finset.not_disjoint_iff.1 hZ'.2
    refine ⟨x, hx, fun y hy => ?_⟩
    have h0 : (l1dist x y : ℝ) ≤ l1dist x z + l1dist z y := by
      exact_mod_cast l1dist_triangle x z y
    have h1 : (l1dist z y : ℝ) ≤ (diam Z : ℝ) := by exact_mod_cast l1dist_le_diam hz hy
    have h2 := g.dia Z hZ
    have h3 := le_max_right (1:ℝ) R
    have h4 := hall z hz'
    push_cast
    nlinarith

lemma setDist_le {X Y : Finset (Site L)} {x y : Site L} (hx : x ∈ X) (hy : y ∈ Y) :
    setDist X Y ≤ l1dist x y := by
  have hmem : (x, y) ∈ X ×ˢ Y := Finset.mem_product.2 ⟨hx, hy⟩
  unfold setDist
  rw [dif_pos ⟨_, hmem⟩]
  exact Finset.inf'_le (fun p : Site L × Site L => l1dist p.1 p.2) hmem

lemma pow_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ (k+1) / ((k+1).factorial : ℝ)) (u ^ k / (k.factorial : ℝ)) u := by
  have := (hasDerivAt_pow (k+1) u).div_const ((k+1).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The iterated Lieb-Robinson bound. -/
lemma lr {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (X Y : Finset (Site L))
    (O : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (hO : SupportedOn (qubitsOf q X) O)
    (M : ℝ) (hM : 1 ≤ M) (hM2 : ∑ Z, 2 * ‖h Z‖ ≤ M) (N : ℕ) :
    ∀ Z (s : ℝ), 0 ≤ s → ‖cm (h Z) (heis (HamOn h Y) (-s) O)‖ ≤
      2 * ‖O‖ * ‖h Z‖ * ((∑ k ∈ Finset.range N, a h X Y k Z * (s ^ k / (k.factorial : ℝ)))
        + M ^ N * (s ^ N / (N.factorial : ℝ))) := by
  have hGH : (HamOn h Y).IsHermitian := isHerm_sum h g.herm _
  induction N with
  | zero =>
    intro Z s _
    refine (norm_cm_le _ _).trans (le_of_eq ?_)
    rw [norm_heis _ hGH]
    simp
    ring
  | succ N ih =>
    intro Z s hs
    set T := nb Y Z with hT
    set K : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
      ∑ Z' ∈ (Finset.univ.filter (fun Z' : Finset (Site L) => Z' ⊆ Y)).filter
        (fun Z' => Disjoint Z' Z), h Z' with hKdef
    set H : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ := ∑ Z' ∈ T, h Z' with hHdef
    have hsum : K + H = HamOn h Y := by
      have : T = (Finset.univ.filter (fun Z' : Finset (Site L) => Z' ⊆ Y)).filter
          (fun Z' => ¬ Disjoint Z' Z) := by
        rw [hT, nb, Finset.filter_filter]
      rw [hKdef, hHdef, this]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hK : K.IsHermitian := isHerm_sum h g.herm _
    have hBK : h Z * K = K * h Z := by
      rw [hKdef, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro Z' hZ'
      rw [Finset.mem_filter] at hZ'
      exact commute_of_disjoint _ _ (disj_qubits hZ'.2.symm) _ _ (g.supp Z) (g.supp Z')
    let β : ℝ → ℝ := fun u => ∑ Z' ∈ T, 4 * ‖O‖ * ‖h Z‖ * ‖h Z'‖ *
      ((∑ k ∈ Finset.range N, a h X Y k Z' * (u ^ (k+1) / ((k+1).factorial : ℝ)))
        + M ^ N * (u ^ (N+1) / ((N+1).factorial : ℝ)))
    let β' : ℝ → ℝ := fun u => ∑ Z' ∈ T, 4 * ‖O‖ * ‖h Z‖ * ‖h Z'‖ *
      ((∑ k ∈ Finset.range N, a h X Y k Z' * (u ^ k / (k.factorial : ℝ)))
        + M ^ N * (u ^ N / (N.factorial : ℝ)))
    have hβ : ∀ x, HasDerivAt β (β' x) x := by
      intro x
      apply HasDerivAt.fun_sum
      intro Z' _
      apply HasDerivAt.const_mul
      apply HasDerivAt.add
      · apply HasDerivAt.fun_sum
        intro k _
        exact (pow_deriv k x).const_mul _
      · exact (pow_deriv N x).const_mul _
    have hβ0 : β 0 = 0 := by simp [β]
    have hst := step K H (h Z) O hK (by rw [hsum]; exact hGH) hBK s hs β β' hβ hβ0 (by
      intro x hx
      rw [hsum, hHdef, cm_sum]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Z' _
      refine (mul_le_mul_of_nonneg_left (ih Z' x hx.1) (by positivity)).trans (le_of_eq ?_)
      ring)
    rw [hsum] at hst
    refine hst.trans ?_
    have h0 : ‖cm (h Z) O‖ ≤ 2 * ‖O‖ * ‖h Z‖ * a h X Y 0 Z := by
      simp only [a]
      split_ifs with hd
      · have : cm (h Z) O = 0 := by
          unfold cm
          rw [commute_of_disjoint _ _ (disj_qubits hd) _ _ (g.supp Z) hO, sub_self]
        simp [this]
      · refine (norm_cm_le _ _).trans (le_of_eq ?_)
        ring
    have hβs : β s = 2 * ‖O‖ * ‖h Z‖ *
        ((∑ k ∈ Finset.range N, a h X Y (k+1) Z * (s ^ (k+1) / ((k+1).factorial : ℝ)))
          + (∑ Z' ∈ T, 2 * ‖h Z'‖) * (M ^ N * (s ^ (N+1) / ((N+1).factorial : ℝ)))) := by
      have e1 : ∑ k ∈ Finset.range N, a h X Y (k+1) Z * (s ^ (k+1) / ((k+1).factorial : ℝ))
          = ∑ Z' ∈ T, 2 * ‖h Z'‖ *
            ∑ k ∈ Finset.range N, a h X Y k Z' * (s ^ (k+1) / ((k+1).factorial : ℝ)) := by
        simp only [a, ← hT, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [e1, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Z' _
      ring
    have hTM : (∑ Z' ∈ T, 2 * ‖h Z'‖) ≤ M :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)) hM2
    have hrem : (∑ Z' ∈ T, 2 * ‖h Z'‖) * (M ^ N * (s ^ (N+1) / ((N+1).factorial : ℝ)))
        ≤ M ^ (N+1) * (s ^ (N+1) / ((N+1).factorial : ℝ)) := by
      have hM0 : 0 ≤ M := by linarith
      rw [pow_succ' M, mul_assoc M]
      exact mul_le_mul_of_nonneg_right hTM (by positivity)
    rw [hβs, Finset.sum_range_succ']
    have : a h X Y 0 Z * (s ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ)) = a h X Y 0 Z := by simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hrem (show 0 ≤ 2 * ‖O‖ * ‖h Z‖ by positivity)
    nlinarith

/-- Duhamel comparison, for nonnegative time. -/
lemma main {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (hν : 1 ≤ ν) (X Y : Finset (Site L))
    (O : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (hO : SupportedOn (qubitsOf q X) O)
    (t : ℝ) (ht : 0 ≤ t) (k0 : ℕ)
    (hk0 : ∀ k Z, ¬ Z ⊆ Y → h Z ≠ 0 → a h X Y k Z ≠ 0 → k0 ≤ k + 1) :
    ‖heis (Ham h) t O - heis (HamOn h Y) t O‖ ≤
      (X.card : ℝ) * ‖O‖ * ∑' k : ℕ, (2 * ν * t) ^ (k + k0) / ((k + k0).factorial : ℝ) := by
  set M : ℝ := 1 + ∑ Z, 2 * ‖h Z‖ with hMdef
  have hS0 : 0 ≤ ∑ Z, 2 * ‖h Z‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hM : 1 ≤ M := by rw [hMdef]; linarith
  have hM2 : ∑ Z, 2 * ‖h Z‖ ≤ M := by rw [hMdef]; linarith
  have hM0 : 0 ≤ M := by linarith
  set G := HamOn h Y with hGdef
  set H := Ham h with hHdef
  have hG : G.IsHermitian := isHerm_sum h g.herm _
  have hH : H.IsHermitian := isHerm_sum h g.herm _
  set out : Finset (Finset (Site L)) := Finset.univ.filter (fun Z => ¬ Z ⊆ Y) with hout
  have hHG : H - G = ∑ Z ∈ out, h Z := by
    rw [hHdef, hGdef, Ham, HamOn, hout]
    rw [sub_eq_iff_eq_add']
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hneg : ∀ u, heis (HamOn (fun Z => -(h Z)) Y) (-u) O = heis G u O := by
    intro u
    have e : HamOn (fun Z => -(h Z)) Y = -G := by
      rw [hGdef]
      unfold HamOn
      rw [Finset.sum_neg_distrib]
    have e2 : ∀ v, evol (-G) (-v) = evol G v := by
      intro v
      unfold evol
      congr 1
      rw [Complex.ofReal_neg, smul_neg, ← neg_smul]
      congr 1
      ring
    rw [e]
    unfold heis
    rw [e2]
  have key : ∀ N, ‖heis H t O - heis G t O‖ ≤ ∑ Z ∈ out, 2 * ‖O‖ * ‖h Z‖ *
      ((∑ k ∈ Finset.range N, a h X Y k Z * (t ^ (k+1) / ((k+1).factorial : ℝ)))
        + M ^ N * (t ^ (N+1) / ((N+1).factorial : ℝ))) := by
    intro N
    let V : ℝ → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ :=
      fun s => heis H s (heis G (-(s - t)) O)
    have hV : ∀ s, HasDerivAt V
        (heis H s (Complex.I • cm (H - G) (heis G (-(s - t)) O))) s := by
      intro s
      have h1 : HasDerivAt (fun u => heis G (-(u - t)) O)
          (-(Complex.I • cm G (heis G (-(s - t)) O))) s :=
        HasDerivAt.comp_sub_const s t (heisNeg_hasDerivAt G hG O (s - t))
      refine (heis_hasDerivAt H hH _ _ s h1).congr_deriv ?_
      congr 1
      generalize heis G (-(s - t)) O = P
      have : cm (H - G) P = cm H P - cm G P := by
        unfold cm
        rw [sub_mul, mul_sub]
        abel
      rw [this, smul_sub]
      abel
    let β : ℝ → ℝ := fun s => ∑ Z ∈ out, 2 * ‖O‖ * ‖h Z‖ *
      ((∑ k ∈ Finset.range N, a h X Y k Z *
          (t ^ (k+1) / ((k+1).factorial : ℝ) - (t - s) ^ (k+1) / ((k+1).factorial : ℝ)))
        + M ^ N * (t ^ (N+1) / ((N+1).factorial : ℝ) - (t - s) ^ (N+1) / ((N+1).factorial : ℝ)))
    let β' : ℝ → ℝ := fun s => ∑ Z ∈ out, 2 * ‖O‖ * ‖h Z‖ *
      ((∑ k ∈ Finset.range N, a h X Y k Z * ((t - s) ^ k / (k.factorial : ℝ)))
        + M ^ N * ((t - s) ^ N / (N.factorial : ℝ)))
    have hd : ∀ (k : ℕ) (s : ℝ), HasDerivAt
        (fun s => t ^ (k+1) / ((k+1).factorial : ℝ) - (t - s) ^ (k+1) / ((k+1).factorial : ℝ))
        ((t - s) ^ k / (k.factorial : ℝ)) s := by
      intro k s
      have := (HasDerivAt.comp_const_sub t s (pow_deriv k (t - s))).const_sub
        (t ^ (k+1) / ((k+1).factorial : ℝ))
      exact this.congr_deriv (neg_neg _)
    have hβ : ∀ x, HasDerivAt β (β' x) x := by
      intro x
      apply HasDerivAt.fun_sum
      intro Z _
      apply HasDerivAt.const_mul
      apply HasDerivAt.add
      · apply HasDerivAt.fun_sum
        intro k _
        exact (hd k x).const_mul _
      · exact (hd N x).const_mul _
    have hβ0 : β 0 = 0 := by simp [β]
    have := mvt V _ β β' hV hβ t ht (fun s hs => by
      rw [norm_heis H hH, norm_smul, Complex.norm_I, one_mul, hHG, cm_sum]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro Z _
      have := lr g.neg X Y O hO M hM (by simpa using hM2) N Z (t - s) (by linarith [hs.2])
      rw [hneg] at this
      simp only [a_neg, norm_neg] at this
      have e : cm (-(h Z)) (heis G (t - s) O) = -(cm (h Z) (heis G (t - s) O)) := by
        unfold cm
        rw [neg_mul, mul_neg]
        abel
      rw [e, norm_neg] at this
      rwa [neg_sub]) hβ0
    have e1 : V t = heis H t O := by
      simp only [V, sub_self, neg_zero, heis_zero]
    have e0 : V 0 = heis G t O := by
      simp only [V, zero_sub, neg_neg, heis_zero]
    rw [e1, e0] at this
    refine this.trans (le_of_eq ?_)
    simp [β]
  set x : ℝ := 2 * ν * t with hx
  have hx0 : 0 ≤ x := by rw [hx]; have : 0 ≤ ν := by linarith
                         positivity
  set tail : ℝ := ∑' k : ℕ, x ^ (k + k0) / ((k + k0).factorial : ℝ) with htail
  have hsummable : Summable (fun k : ℕ => x ^ (k + k0) / ((k + k0).factorial : ℝ)) :=
    (summable_nat_add_iff k0).2 (Real.summable_pow_div_factorial x)
  set C : ℝ := ∑ Z ∈ out, 2 * ‖O‖ * ‖h Z‖ with hC
  have hbound : ∀ N, ‖heis H t O - heis G t O‖ ≤
      (X.card : ℝ) * ‖O‖ * tail + C * (t * ((M * t) ^ N / (N.factorial : ℝ))) := by
    intro N
    refine (key N).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    apply add_le_add
    · have hw : ∀ k, ∑ Z ∈ out, ‖h Z‖ * a h X Y k Z ≤
          if k0 ≤ k + 1 then (X.card : ℝ) * (2 * ν) ^ k else 0 := by
        intro k
        split_ifs with hk
        · have := weight_sum g (by linarith) X Y k (fun _ => 1) 1 zero_le_one
            (fun _ => zero_le_one) (fun _ _ => le_rfl)
          simp only [mul_one] at this
          refine le_trans ?_ this
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun Z _ _ => mul_nonneg (norm_nonneg _) (a_nonneg _ _ _ _ _))
        · apply le_of_eq
          apply Finset.sum_eq_zero
          intro Z hZ
          rw [hout, Finset.mem_filter] at hZ
          by_cases h0 : h Z = 0
          · simp [h0]
          by_cases ha : a h X Y k Z = 0
          · simp [ha]
          exact absurd (hk0 k Z hZ.2 h0 ha) hk
      have e : ∑ Z ∈ out, 2 * ‖O‖ * ‖h Z‖ *
            (∑ k ∈ Finset.range N, a h X Y k Z * (t ^ (k+1) / ((k+1).factorial : ℝ)))
          = ‖O‖ * ∑ k ∈ Finset.range N, 2 * (t ^ (k+1) / ((k+1).factorial : ℝ)) *
              ∑ Z ∈ out, ‖h Z‖ * a h X Y k Z := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [e, mul_comm (X.card : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have step1 : ∑ k ∈ Finset.range N, 2 * (t ^ (k+1) / ((k+1).factorial : ℝ)) *
              ∑ Z ∈ out, ‖h Z‖ * a h X Y k Z
          ≤ (X.card : ℝ) * ∑ k ∈ (Finset.range N).filter (fun k => k0 ≤ k + 1),
              x ^ (k+1) / ((k+1).factorial : ℝ) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        refine (mul_le_mul_of_nonneg_left (hw k) (by positivity)).trans ?_
        split_ifs with hk
        · have h2 : 2 * (2 * ν) ^ k ≤ (2 * ν) ^ (k+1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
          have h3 := mul_le_mul_of_nonneg_right h2
            (show 0 ≤ (X.card : ℝ) * (t ^ (k+1) / ((k+1).factorial : ℝ)) by positivity)
          rw [hx, mul_pow (2 * ν)]
          calc _ = 2 * (2 * ν) ^ k * ((X.card : ℝ) * (t ^ (k+1) / ((k+1).factorial : ℝ))) := by
                ring
            _ ≤ _ := h3
            _ = _ := by ring
        · simp
      refine step1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have step2 : ∑ k ∈ (Finset.range N).filter (fun k => k0 ≤ k + 1),
            x ^ (k+1) / ((k+1).factorial : ℝ)
          ≤ ∑ m ∈ Finset.Ico k0 (k0 + (N+1)), x ^ m / (m.factorial : ℝ) := by
        rw [← Finset.sum_image (f := fun m => x ^ m / (m.factorial : ℝ)) (g := fun k => k + 1)
          (s := (Finset.range N).filter (fun k => k0 ≤ k + 1))
          (fun _ _ _ _ e => Nat.add_right_cancel e)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm
          obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hm
          rw [Finset.mem_Ico]
          omega
        · intro m _ _
          positivity
      refine step2.trans ?_
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, htail]
      simp only [Nat.add_comm k0]
      exact hsummable.sum_le_tsum _ (fun _ _ => by positivity)
    · rw [hC, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro Z _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hf : (N.factorial : ℝ) ≤ ((N+1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ N)
      have : t ^ (N+1) / ((N+1).factorial : ℝ) ≤ t ^ (N+1) / (N.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
      refine (mul_le_mul_of_nonneg_left this (pow_nonneg hM0 _)).trans (le_of_eq ?_)
      rw [mul_pow, pow_succ]
      ring
  have hlim : Filter.Tendsto (fun N : ℕ => (X.card : ℝ) * ‖O‖ * tail
        + C * (t * ((M * t) ^ N / (N.factorial : ℝ)))) Filter.atTop
      (nhds ((X.card : ℝ) * ‖O‖ * tail + C * (t * 0))) :=
    (((FloorSemiring.tendsto_pow_div_factorial_atTop (M * t)).const_mul t).const_mul C).const_add _
  rw [mul_zero, mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

lemma tail_exp (x m μ d : ℝ) (hx : 0 ≤ x) (hm : 0 < m) (hμ : 0 < μ) (k0 : ℕ) (hk : d ≤ m * k0) :
    ∑' k : ℕ, x ^ (k + k0) / ((k + k0).factorial : ℝ) ≤
      Real.exp (x * Real.exp (μ * m)) * Real.exp (-(μ * d)) := by
  set y := x * Real.exp (μ * m) with hy
  have hy0 : 0 ≤ y := by positivity
  have hs : ∀ z : ℝ, Summable (fun k : ℕ => z ^ (k + k0) / ((k + k0).factorial : ℝ)) :=
    fun z => (summable_nat_add_iff k0).2 (Real.summable_pow_div_factorial z)
  have h1 : ∑' k : ℕ, x ^ (k + k0) / ((k + k0).factorial : ℝ)
      ≤ ∑' k : ℕ, y ^ (k + k0) / ((k + k0).factorial : ℝ) * Real.exp (-(μ * d)) := by
    refine (hs x).tsum_le_tsum (fun k => ?_) ((hs y).mul_right _)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hy, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (pow_nonneg hx _) (Real.one_le_exp ?_)
    have h2 : d ≤ m * ((k + k0 : ℕ) : ℝ) := by
      refine hk.trans (mul_le_mul_of_nonneg_left ?_ hm.le)
      exact_mod_cast Nat.le_add_left k0 k
    have := mul_le_mul_of_nonneg_left h2 hμ.le
    nlinarith
  refine h1.trans ?_
  rw [tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hsy := Real.summable_pow_div_factorial y
  have h3 := hsy.sum_add_tsum_nat_add k0
  have h4 : 0 ≤ ∑ i ∈ Finset.range k0, y ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h5 : ∑' n : ℕ, y ^ n / (n.factorial : ℝ) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  linarith

lemma concl {R ν : ℝ} {h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ}
    (g : Good R ν h) (hν : 1 ≤ ν) (X Y : Finset (Site L))
    (O : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (hO : SupportedOn (qubitsOf q X) O)
    (t : ℝ) (ht : |t| ≤ 1) (μ : ℝ) (hμ : 0 < μ) (m : ℝ) (hm : max 1 R = m) (d : ℕ)
    (hdist : ∀ x ∈ X, ∀ y, y ∉ Y → d ≤ l1dist x y) (k0 : ℕ) (hk0def : ⌈(d : ℝ) / m⌉₊ = k0) :
    ‖heis (Ham h) t O - heis (HamOn h Y) t O‖ ≤
        (X.card : ℝ) * ‖O‖ * ∑' k : ℕ, (2 * ν * |t|) ^ (k + k0) / ((k + k0).factorial : ℝ) ∧
      (X.card : ℝ) * ‖O‖ * (∑' k : ℕ, (2 * ν * |t|) ^ (k + k0) / ((k + k0).factorial : ℝ)) ≤
        Real.exp (2 * ν * Real.exp (μ * m)) * (X.card : ℝ) * ‖O‖ * Real.exp (-(μ * d)) := by
  have hm0 : (0:ℝ) < m := hm ▸ lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdk : (d : ℝ) ≤ m * k0 := by
    have := Nat.le_ceil ((d : ℝ) / m)
    rw [hk0def, div_le_iff₀ hm0] at this
    linarith
  have hchain : ∀ (h' : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ),
      Good R ν h' → ∀ k Z, ¬ Z ⊆ Y → h' Z ≠ 0 → a h' X Y k Z ≠ 0 → k0 ≤ k + 1 := by
    intro h' g' k Z hZY hZ ha
    obtain ⟨x, hx, hall⟩ := chain_dist g' X Y k Z hZ ha
    obtain ⟨y, hyZ, hyY⟩ := Finset.not_subset.1 hZY
    have h1 := hall y hyZ
    rw [hm] at h1
    have h2 := hdist x hx y hyY
    have h3 : (d : ℝ) ≤ ((k+1 : ℕ) : ℝ) * m := by
      push_cast
      exact le_trans (by exact_mod_cast h2) h1
    rw [← hk0def, Nat.ceil_le, div_le_iff₀ hm0]
    exact h3
  refine ⟨?_, ?_⟩
  · rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      exact main g hν X Y O hO t h0 k0 (hchain h g)
    · rw [abs_of_nonpos h0]
      have hm' := main g.neg hν X Y O hO (-t) (by linarith) k0 (hchain _ g.neg)
      have e : ∀ G : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ,
          heis (-G) (-t) O = heis G t O := by
        intro G
        have : evol (-G) (-t) = evol G t := by
          unfold evol
          congr 1
          rw [Complex.ofReal_neg, smul_neg, ← neg_smul]
          congr 1
          ring
        unfold heis
        rw [this]
      have e1 : Ham (fun Z => -(h Z)) = -(Ham h) := by
        unfold Ham
        rw [Finset.sum_neg_distrib]
      have e2 : HamOn (fun Z => -(h Z)) Y = -(HamOn h Y) := by
        unfold HamOn
        rw [Finset.sum_neg_distrib]
      rw [e1, e2, e, e] at hm'
      exact hm'
  · have hx0 : 0 ≤ 2 * ν * |t| := by
      have : 0 ≤ ν := by linarith
      positivity
    have h1 := tail_exp (2 * ν * |t|) m μ d hx0 hm0 hμ k0 hdk
    have h2 : Real.exp (2 * ν * |t| * Real.exp (μ * m)) ≤ Real.exp (2 * ν * Real.exp (μ * m)) := by
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have : 0 ≤ 2 * ν := by linarith
      nlinarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left h3 (show 0 ≤ (X.card : ℝ) * ‖O‖ by positivity)).trans
      (le_of_eq ?_)
    ring


end Main

end OptLocalHamSim.Dev.Lem27

namespace OptLocalHamSim

open OptLocalHamSim.Dev.Lem27

theorem chk_lemma_27 {D q : ℕ} (hD : 1 ≤ D) (hq : 1 ≤ q) (L : Fin D → ℕ) (R : ℝ)
    (h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (hh : IsLocalHam R 1 h)
    (ν : ℝ) (hν : 1 ≤ ν) (hνZ : ∀ Z, h Z ≠ 0 → (Z.card : ℝ) ≤ ν)
    (X Y : Finset (Site L)) (hX : X.Nonempty) (hXY : X ⊆ Y)
    (O : Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ) (hO : SupportedOn (qubitsOf q X) O)
    (t : ℝ) (ht : |t| ≤ 1) (μ : ℝ) (hμ : 0 < μ) :
    (Y = Finset.univ → heis (Ham h) t O - heis (HamOn h Y) t O = 0) ∧
    (Y ≠ Finset.univ →
      ‖heis (Ham h) t O - heis (HamOn h Y) t O‖ ≤
        (X.card : ℝ) * ‖O‖ * ∑' k : ℕ,
          (2 * ν * |t|) ^ (k + ⌈(setDist X Yᶜ : ℝ) / max 1 R⌉₊) /
            ((k + ⌈(setDist X Yᶜ : ℝ) / max 1 R⌉₊).factorial : ℝ) ∧
      (X.card : ℝ) * ‖O‖ * (∑' k : ℕ,
          (2 * ν * |t|) ^ (k + ⌈(setDist X Yᶜ : ℝ) / max 1 R⌉₊) /
            ((k + ⌈(setDist X Yᶜ : ℝ) / max 1 R⌉₊).factorial : ℝ)) ≤
        Real.exp (2 * ν * Real.exp (μ * max 1 R)) * (X.card : ℝ) * ‖O‖ *
          Real.exp (-(μ * setDist X Yᶜ))) := by
  constructor
  · intro hY
    have : HamOn h Y = Ham h := by
      subst hY
      unfold HamOn Ham
      rw [Finset.filter_true_of_mem (fun Z _ => Finset.subset_univ Z)]
    rw [this, sub_self]
  · intro _
    have g : Good R ν h :=
      ⟨hh.1, hh.2.1, fun Z hZ => (hh.2.2.1 Z hZ).2, hh.2.2.2, hνZ⟩
    exact concl g hν X Y O hO t ht μ hμ _ rfl _
      (fun x hx y hy => setDist_le hx (Finset.mem_compl.2 hy)) _ rfl

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_27 := @OptLocalHamSim.chk_lemma_27
