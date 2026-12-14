-- Prove2me | solution 1 for LefebvreVariations.burau_four_injective_on_braid_three
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:11:04.545384+00:00
-- url     : https://prove2.me/submissions/4740a59c-87b8-45f1-901d-b6dd69887806

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

namespace P2M_17e4331a

open BraidsLinksMCG BurauFaithful

abbrev G := ArtinBraidGroup 4

def s1 : G := sigma (n := 4) ⟨0, by norm_num⟩
def s2 : G := sigma (n := 4) ⟨1, by norm_num⟩

lemma braid12 : s1 * s2 * s1 = s2 * s1 * s2 := by
  have h : (FreeGroup.of (⟨0, by norm_num⟩ : Fin (4 - 1)) * FreeGroup.of ⟨1, by norm_num⟩ *
      FreeGroup.of ⟨0, by norm_num⟩ * (FreeGroup.of ⟨1, by norm_num⟩ *
      FreeGroup.of ⟨0, by norm_num⟩ * FreeGroup.of ⟨1, by norm_num⟩)⁻¹) ∈ braidRels 4 := by
    right; exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, rfl, rfl⟩
  have := PresentedGroup.one_of_mem h
  simp only [map_mul, map_inv] at this
  exact mul_inv_eq_one.mp this

def a : G := s1 * s2 * s1
def b : G := s1 * s2
def z : G := a * a

lemma b_cube : b * b * b = z := by
  unfold b z a
  calc s1 * s2 * (s1 * s2) * (s1 * s2) = (s1 * s2 * s1) * (s2 * s1 * s2) := by group
    _ = (s1 * s2 * s1) * (s1 * s2 * s1) := by rw [braid12]

lemma s1_eq : s1 = z⁻¹ * b * b * a := by
  rw [← b_cube]; unfold b a; group

lemma s2_eq : s2 = z⁻¹ * a * b * b := by
  unfold z b a; group

lemma s1_inv_eq : s1⁻¹ = z⁻¹ * a * b := by
  unfold z b a; group

lemma s2_inv_eq : s2⁻¹ = z⁻¹ * b * a := by
  rw [← b_cube]; unfold b a; group

lemma comm_z_a : Commute z a := by
  show z * a = a * z
  unfold z; group

lemma comm_z_b : Commute z b := by
  show z * b = b * z
  rw [← b_cube]; group

structure NF where
  pre : Fin 3
  mid : List Bool
  suf : Bool

def syl (e : Bool) : G := if e then a * b else a * (b * b)

def midEval : List Bool → G
  | [] => 1
  | e :: l => midEval l * syl e

def NF.eval (x : NF) : G := b ^ (x.pre : ℕ) * midEval x.mid * (if x.suf then a else 1)

def InNF (g : G) : Prop := ∃ m : ℤ, ∃ x : NF, g = z ^ m * x.eval

lemma comm_z_syl (e : Bool) : Commute z (syl e) := by
  unfold syl
  split_ifs
  · exact comm_z_a.mul_right comm_z_b
  · exact comm_z_a.mul_right (comm_z_b.mul_right comm_z_b)

lemma comm_z_midEval (l : List Bool) : Commute z (midEval l) := by
  induction l with
  | nil => exact Commute.one_right z
  | cons e l ih => exact ih.mul_right (comm_z_syl e)

lemma comm_z_pre (p : ℕ) (l : List Bool) : Commute z (b ^ p * midEval l) :=
  (comm_z_b.pow_right p).mul_right (comm_z_midEval l)

lemma comm_z_eval (x : NF) : Commute z x.eval := by
  unfold NF.eval
  refine (comm_z_pre _ _).mul_right ?_
  split_ifs
  · exact comm_z_a
  · exact Commute.one_right z

lemma inNF_one : InNF 1 := ⟨0, ⟨0, [], false⟩, by simp [NF.eval, midEval]⟩

lemma inNF_mul_a {g : G} (hg : InNF g) : InNF (g * a) := by
  obtain ⟨m, ⟨p, l, s⟩, rfl⟩ := hg
  cases s with
  | false =>
    exact ⟨m, ⟨p, l, true⟩, by simp [NF.eval, mul_assoc]⟩
  | true =>
    refine ⟨m + 1, ⟨p, l, false⟩, ?_⟩
    have hc := (comm_z_pre (p : ℕ) l).eq
    show z ^ m * (b ^ (p : ℕ) * midEval l * a) * a = z ^ (m + 1) * (b ^ (p : ℕ) * midEval l * 1)
    rw [zpow_add_one, mul_one, mul_assoc (z ^ m) z, hc]
    simp only [z, mul_assoc]

lemma inNF_mul_b {g : G} (hg : InNF g) : InNF (g * b) := by
  obtain ⟨m, ⟨p, l, s⟩, rfl⟩ := hg
  cases s with
  | true =>
    refine ⟨m, ⟨p, true :: l, false⟩, ?_⟩
    show z ^ m * (b ^ (p : ℕ) * midEval l * a) * b = z ^ m * (b ^ (p : ℕ) * (midEval l * syl true) * 1)
    simp only [syl, if_true, mul_one, mul_assoc]
  | false =>
    cases l with
    | cons e l =>
      cases e with
      | true =>
        refine ⟨m, ⟨p, false :: l, false⟩, ?_⟩
        show z ^ m * (b ^ (p : ℕ) * (midEval l * syl true) * 1) * b =
          z ^ m * (b ^ (p : ℕ) * (midEval l * syl false) * 1)
        simp only [syl, if_true, Bool.false_eq_true, if_false, mul_one, mul_assoc]
      | false =>
        refine ⟨m + 1, ⟨p, l, true⟩, ?_⟩
        have hc := (comm_z_pre (p : ℕ) l).eq
        have hz : a * (b * b) * b = z * a := by
          rw [mul_assoc a (b * b) b, b_cube]; exact comm_z_a.eq.symm
        show z ^ m * (b ^ (p : ℕ) * (midEval l * syl false) * 1) * b =
          z ^ (m + 1) * (b ^ (p : ℕ) * midEval l * a)
        calc z ^ m * (b ^ (p : ℕ) * (midEval l * syl false) * 1) * b
            = z ^ m * (b ^ (p : ℕ) * midEval l) * (a * (b * b) * b) := by
              simp only [syl, Bool.false_eq_true, if_false, mul_one, mul_assoc]
          _ = z ^ m * (b ^ (p : ℕ) * midEval l) * (z * a) := by rw [hz]
          _ = z ^ m * (z * (b ^ (p : ℕ) * midEval l)) * a := by
              rw [hc]; simp only [mul_assoc]
          _ = z ^ (m + 1) * (b ^ (p : ℕ) * midEval l * a) := by
              rw [zpow_add_one]; simp only [mul_assoc]
    | nil =>
      fin_cases p
      · refine ⟨m, ⟨1, [], false⟩, ?_⟩
        simp [NF.eval, midEval]
      · refine ⟨m, ⟨2, [], false⟩, ?_⟩
        simp [NF.eval, midEval, pow_two, mul_assoc]
      · refine ⟨m + 1, ⟨0, [], false⟩, ?_⟩
        simp only [NF.eval, midEval]
        simp [zpow_add_one, ← b_cube, mul_assoc, pow_two]

lemma inNF_mul_zinv {g : G} (hg : InNF g) : InNF (g * z⁻¹) := by
  obtain ⟨m, x, rfl⟩ := hg
  refine ⟨m - 1, x, ?_⟩
  have hc : Commute z⁻¹ x.eval := (comm_z_eval x).inv_left
  rw [mul_assoc, ← hc.eq, ← mul_assoc, ← zpow_sub_one]

lemma closure_sub_inNF {g : G} (hg : g ∈ Subgroup.closure ({s1, s2} : Set G)) : InNF g := by
  induction hg using Subgroup.closure_induction_right with
  | one => exact inNF_one
  | mul_right x _ y hy ih =>
    rcases hy with rfl | rfl
    · rw [s1_eq]
      simpa only [mul_assoc] using inNF_mul_a (inNF_mul_b (inNF_mul_b (inNF_mul_zinv ih)))
    · rw [s2_eq]
      simpa only [mul_assoc] using inNF_mul_b (inNF_mul_b (inNF_mul_a (inNF_mul_zinv ih)))
  | mul_inv_cancel x _ y hy ih =>
    rcases hy with rfl | rfl
    · rw [s1_inv_eq]
      simpa only [mul_assoc] using inNF_mul_b (inNF_mul_a (inNF_mul_zinv ih))
    · rw [s2_inv_eq]
      simpa only [mul_assoc] using inNF_mul_a (inNF_mul_b (inNF_mul_zinv ih))


/-! ### The homomorphism to `GL₂(ℤ)` -/

def Rinvm : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def Lm : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

def RinvU : GL (Fin 2) ℤ := ⟨Rinvm, !![1, 1; 0, 1], by
  simp [Rinvm, Matrix.one_fin_two], by
  simp [Rinvm, Matrix.one_fin_two]⟩

def LU : GL (Fin 2) ℤ := ⟨Lm, !![1, 0; -1, 1], by
  simp [Lm, Matrix.one_fin_two], by
  simp [Lm, Matrix.one_fin_two]⟩

def gen (i : Fin (4 - 1)) : GL (Fin 2) ℤ := if (i : ℕ) = 1 then LU else RinvU

lemma gen_braid : RinvU * LU * RinvU = LU * RinvU * LU := by
  apply Units.ext
  simp [RinvU, LU, Rinvm, Lm, ]

lemma gen_rels : ∀ r ∈ braidRels 4, FreeGroup.lift gen r = 1 := by
  intro r hr
  rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [gen]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [gen] <;>
      first | exact gen_braid | exact gen_braid.symm

noncomputable def phi : G →* GL (Fin 2) ℤ := PresentedGroup.toGroup gen_rels

lemma phi_s1 : phi s1 = RinvU := by
  have := PresentedGroup.toGroup.of gen_rels (x := ⟨0, by norm_num⟩)
  exact this.trans (by simp [gen])

lemma phi_s2 : phi s2 = LU := by
  have := PresentedGroup.toGroup.of gen_rels (x := ⟨1, by norm_num⟩)
  exact this.trans (by simp [gen])

def Am : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def Bm : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 1]

lemma phi_a : (phi a : Matrix (Fin 2) (Fin 2) ℤ) = Am := by
  simp [a, phi_s1, phi_s2, RinvU, LU, Rinvm, Lm, Am, ]

lemma phi_b : (phi b : Matrix (Fin 2) (Fin 2) ℤ) = Bm := by
  simp [b, phi_s1, phi_s2, RinvU, LU, Rinvm, Lm, Bm, ]

lemma phi_z : (phi z : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  simp [z, phi_a, Am, Matrix.one_fin_two]


def Rm : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

lemma phi_syl_true : (phi (syl true) : Matrix (Fin 2) (Fin 2) ℤ) = -Rm := by
  simp only [syl, if_true, map_mul, Units.val_mul, phi_a, phi_b]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Bm, Rm, Matrix.mul_apply, Fin.sum_univ_two]

lemma phi_syl_false : (phi (syl false) : Matrix (Fin 2) (Fin 2) ℤ) = -Lm := by
  simp only [syl, Bool.false_eq_true, if_false, map_mul, Units.val_mul, phi_a, phi_b]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Bm, Lm, Matrix.mul_apply, Fin.sum_univ_two]

def Pos (W : Matrix (Fin 2) (Fin 2) ℤ) : Prop := 1 ≤ W 0 0 ∧ 1 ≤ W 1 1 ∧ 0 ≤ W 0 1 ∧ 0 ≤ W 1 0

lemma mid_pos (l : List Bool) : ∃ W : Matrix (Fin 2) (Fin 2) ℤ,
    ((phi (midEval l) : Matrix (Fin 2) (Fin 2) ℤ) = W ∨
      (phi (midEval l) : Matrix (Fin 2) (Fin 2) ℤ) = -W) ∧
    Pos W ∧ (l ≠ [] → 1 ≤ W 0 1 + W 1 0) := by
  induction l with
  | nil => exact ⟨1, Or.inl (by simp [midEval]), by simp [Pos], by simp⟩
  | cons e l ih =>
    obtain ⟨W, hW, hpos, -⟩ := ih
    obtain ⟨h00, h11, h01, h10⟩ := hpos
    cases e with
    | true =>
      refine ⟨W * Rm, ?_, ?_, ?_⟩
      · rcases hW with hW | hW
        · right; simp [midEval, hW, phi_syl_true]
        · left; simp [midEval, hW, phi_syl_true]
      · simp only [Pos, Matrix.mul_apply, Fin.sum_univ_two, Rm]
        simp; omega
      · intro _
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Rm]
        simp; omega
    | false =>
      refine ⟨W * Lm, ?_, ?_, ?_⟩
      · rcases hW with hW | hW
        · right; simp [midEval, hW, phi_syl_false]
        · left; simp [midEval, hW, phi_syl_false]
      · simp only [Pos, Matrix.mul_apply, Fin.sum_univ_two, Lm]
        simp; omega
      · intro _
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Lm]
        simp; omega

lemma phi_eval (x : NF) : (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ) =
    Bm ^ (x.pre : ℕ) * (phi (midEval x.mid) : Matrix (Fin 2) (Fin 2) ℤ) *
      (if x.suf then Am else 1) := by
  unfold NF.eval
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_pow, Units.val_pow_eq_pow_val, phi_b]
  split_ifs
  · rw [phi_a]
  · simp

lemma nf_trivial (x : NF) (h : (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
    (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ) = -1) : x = ⟨0, [], false⟩ := by
  obtain ⟨p, l, s⟩ := x
  obtain ⟨W, hW, ⟨h00, h11, h01, h10⟩, hne⟩ := mid_pos l
  rw [phi_eval] at h
  dsimp only at h
  generalize hS : (if s = true then Am else 1) = S at h
  have h2 : Bm ^ (p : ℕ) * W * S = 1 ∨ Bm ^ (p : ℕ) * W * S = -1 := by
    rcases hW with hW | hW
    · rw [hW] at h; exact h
    · rw [hW, Matrix.mul_neg, Matrix.neg_mul] at h
      rcases h with h | h
      · right; rw [← neg_neg (Bm ^ (p : ℕ) * W * S), h]
      · left; rw [← neg_neg (Bm ^ (p : ℕ) * W * S), h, neg_neg]
  clear h hW
  by_cases hl : l = []
  · subst hl
    fin_cases p <;> cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at hS <;>
      subst hS <;> rcases h2 with h2 | h2 <;>
    · have e00 := congrFun (congrFun h2 0) 0
      have e01 := congrFun (congrFun h2 0) 1
      have e10 := congrFun (congrFun h2 1) 0
      have e11 := congrFun (congrFun h2 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, Bm, Am, pow_two, Matrix.vecMul, dotProduct]
        at e00 e01 e10 e11
      first | rfl | omega
  · have hne' := hne hl
    exfalso
    fin_cases p <;> cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at hS <;>
      subst hS <;> rcases h2 with h2 | h2 <;>
    · have e00 := congrFun (congrFun h2 0) 0
      have e01 := congrFun (congrFun h2 0) 1
      have e10 := congrFun (congrFun h2 1) 0
      have e11 := congrFun (congrFun h2 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, Bm, Am, pow_two, Matrix.vecMul, dotProduct]
        at e00 e01 e10 e11
      omega


/-! ### Intertwining the specialized Burau representation with `phi` -/

noncomputable def ev : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)

noncomputable def psi : G →* Matrix (Fin 4) (Fin 4) ℤ :=
  (ev.mapMatrix : Matrix (Fin 4) (Fin 4) (LaurentPolynomial ℤ) →+* Matrix (Fin 4) (Fin 4) ℤ).toMonoidHom.comp
    ((Units.coeHom _).comp (burauRep 4))

def Fm : Matrix (Fin 4) (Fin 2) ℤ := !![1, 0; 1, 1; 0, 1; 0, 0]

lemma ev_T1 : ev (LaurentPolynomial.T 1) = -1 := by
  simp [ev, LaurentPolynomial.eval₂_T]

lemma burauRep_s1 : burauRep 4 s1 = burauGen ⟨0, by norm_num⟩ :=
  PresentedGroup.toGroup.of (burauGen_relations 4) (x := ⟨0, by norm_num⟩)

lemma burauRep_s2 : burauRep 4 s2 = burauGen ⟨1, by norm_num⟩ :=
  PresentedGroup.toGroup.of (burauGen_relations 4) (x := ⟨1, by norm_num⟩)

lemma psi_s1 : psi s1 * Fm = Fm * Rinvm := by
  have : psi s1 = (burauMatrix (n := 4) ⟨0, by norm_num⟩).map ev := by
    simp only [psi, MonoidHom.comp_apply, burauRep_s1]; rfl
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, burauMatrix_apply, Fm, Rinvm, ev_T1]

lemma psi_s2 : psi s2 * Fm = Fm * Lm := by
  have : psi s2 = (burauMatrix (n := 4) ⟨1, by norm_num⟩).map ev := by
    simp only [psi, MonoidHom.comp_apply, burauRep_s2]; rfl
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, burauMatrix_apply, Fm, Lm, ev_T1]

def interSub : Subgroup G where
  carrier := {g | psi g * Fm = Fm * (phi g : Matrix (Fin 2) (Fin 2) ℤ)}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Units.val_mul, Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx,
      Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    have h1 : psi x⁻¹ * psi x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : (phi x : Matrix (Fin 2) (Fin 2) ℤ) * (phi x⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    calc psi x⁻¹ * Fm
        = psi x⁻¹ * Fm * ((phi x : Matrix (Fin 2) (Fin 2) ℤ) *
            (phi x⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [h2, Matrix.mul_one]
      _ = psi x⁻¹ * (Fm * (phi x : Matrix (Fin 2) (Fin 2) ℤ)) *
            (phi x⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by simp only [Matrix.mul_assoc]
      _ = psi x⁻¹ * (psi x * Fm) * (phi x⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hx]
      _ = Fm * (phi x⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma closure_le_interSub : Subgroup.closure ({s1, s2} : Set G) ≤ interSub := by
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · show psi s1 * Fm = Fm * (phi s1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [phi_s1, psi_s1]; rfl
  · show psi s2 * Fm = Fm * (phi s2 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [phi_s2, psi_s2]; rfl

lemma phi_eq_one_of_burau {g : G} (hg : g ∈ Subgroup.closure ({s1, s2} : Set G))
    (h : burauRep 4 g = 1) : (phi g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  have hi := closure_le_interSub hg
  change psi g * Fm = Fm * (phi g : Matrix (Fin 2) (Fin 2) ℤ) at hi
  have hpsi : psi g = 1 := by
    simp only [psi, MonoidHom.comp_apply, h]; simp
  rw [hpsi, Matrix.one_mul] at hi
  ext i j
  have e0 := congrFun (congrFun hi 0) j
  have e2 := congrFun (congrFun hi 2) j
  fin_cases i <;> fin_cases j <;>
    simp [Fm, Matrix.mul_apply, Fin.sum_univ_two] at e0 e2 ⊢ <;> omega

/-! ### Determinant -/

lemma det_burauMatrix (i : Fin (4 - 1)) :
    (burauMatrix i : Matrix (Fin 4) (Fin 4) (LaurentPolynomial ℤ)).det = -LaurentPolynomial.T 1 := by
  rw [burauMatrix, burauQ, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dot_burau_self]
  ring

noncomputable def detRho : G →* (LaurentPolynomial ℤ)ˣ :=
  Matrix.GeneralLinearGroup.det.comp (burauRep 4)

lemma detRho_s1 : (detRho s1 : LaurentPolynomial ℤ) = -LaurentPolynomial.T 1 := by
  simp only [detRho, MonoidHom.comp_apply, burauRep_s1, Matrix.GeneralLinearGroup.val_det_apply]
  exact det_burauMatrix _

lemma detRho_s2 : (detRho s2 : LaurentPolynomial ℤ) = -LaurentPolynomial.T 1 := by
  simp only [detRho, MonoidHom.comp_apply, burauRep_s2, Matrix.GeneralLinearGroup.val_det_apply]
  exact det_burauMatrix _

lemma detRho_z : (detRho z : LaurentPolynomial ℤ) = LaurentPolynomial.T 6 := by
  simp only [z, a, map_mul, Units.val_mul, detRho_s1, detRho_s2]
  have : (LaurentPolynomial.T 6 : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 ^ 6 := by
    rw [LaurentPolynomial.T_pow]; norm_num
  rw [this]; ring

lemma zpow_eq_one_of_burau (m : ℤ) (h : burauRep 4 (z ^ m) = 1) : m = 0 := by
  have hd : detRho (z ^ m) = 1 := by simp [detRho, h]
  rw [map_zpow] at hd
  let u2 : ℚˣ := Units.mk0 2 two_ne_zero
  let ev2 : LaurentPolynomial ℤ →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) u2
  have hmap := congrArg (Units.map ev2.toMonoidHom) hd
  rw [map_zpow, map_one] at hmap
  have hval := congrArg Units.val hmap
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.val_one] at hval
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, detRho_z] at hval
  rw [show ev2 (LaurentPolynomial.T 6) = (2 : ℚ) ^ (6 : ℤ) by
    simp [ev2, LaurentPolynomial.eval₂_T, u2]] at hval
  rw [← zpow_mul] at hval
  have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp hval
  omega


/-! ### Conclusion -/

lemma main_kernel {g : G} (hg : g ∈ Subgroup.closure ({s1, s2} : Set G))
    (h : burauRep 4 g = 1) : g = 1 := by
  have hphi := phi_eq_one_of_burau hg h
  obtain ⟨m, x, rfl⟩ := closure_sub_inNF hg
  have hz : phi z = -1 := Units.ext (by rw [phi_z]; rfl)
  have hx : (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rw [map_mul, map_zpow, hz] at hphi
    rcases Int.even_or_odd m with he | ho
    · rw [he.neg_one_zpow, one_mul] at hphi; left; exact hphi
    · rw [ho.neg_one_zpow, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul] at hphi
      right
      rw [← neg_neg (phi x.eval : Matrix (Fin 2) (Fin 2) ℤ), hphi]
  have hx' := nf_trivial x hx
  subst hx'
  have he : NF.eval ⟨0, [], false⟩ = 1 := by simp [NF.eval, midEval]
  rw [he, mul_one] at h ⊢
  have := zpow_eq_one_of_burau m h
  subst this; simp

end P2M_17e4331a

theorem solution :
    Set.InjOn (BurauFaithful.burauRep 4)
      (Subgroup.closure
        {BraidsLinksMCG.sigma (n := 4) ⟨0, by norm_num⟩,
         BraidsLinksMCG.sigma (n := 4) ⟨1, by norm_num⟩} :
        Set (BraidsLinksMCG.ArtinBraidGroup 4)) := by
  intro x hx y hy hxy
  have hmem : y⁻¹ * x ∈ Subgroup.closure ({P2M_17e4331a.s1, P2M_17e4331a.s2} : Set P2M_17e4331a.G) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) hx
  have h1 : BurauFaithful.burauRep 4 (y⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  exact (inv_mul_eq_one.mp (P2M_17e4331a.main_kernel hmem h1)).symm

