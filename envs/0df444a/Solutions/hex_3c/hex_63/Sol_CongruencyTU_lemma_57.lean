-- Prove2me | solution 1 for CongruencyTU.lemma_57
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-12-12T20:06:13.606123+00:00
-- url     : https://prove2.me/submissions/dec10120-c35f-4675-ba01-b4cb5d4503f3

import Mathlib
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern

open Matrix

/-! A parity form of column signing for a totally unimodular matrix.
Eliminate a column participating in an even row. If there is no such
pivot, an arbitrary odd column can be removed and reinserted with sign +1. -/
namespace CongruencyTUProof
open Matrix
set_option autoImplicit false

variable {I J : Type*}

def Small (z : ℤ) : Prop := -1 ≤ z ∧ z ≤ 1

theorem small_of_sign {z : ℤ} (h : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    Small z := by
  obtain ⟨s,rfl⟩ := h
  cases s <;> unfold Small <;> decide

theorem sign_of_small {z : ℤ} (h : Small z) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  have : z = -1 ∨ z = 0 ∨ z = 1 := by unfold Small at h; omega
  exact this.elim (fun e => ⟨.neg,e.symm⟩) fun h' =>
    h'.elim (fun e => ⟨.zero,e.symm⟩) (fun e => ⟨.pos,e.symm⟩)

variable {A : Matrix I J ℤ} {i : I} {j : J}

theorem pivot_unit (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    A i j = -1 ∨ A i j = 1 := by
  obtain ⟨hl,hu⟩ := small_of_sign (tu.apply i j)
  omega

/-- Schur complement with the newly zero row and column left in place.
Keeping the index types fixed lets us induct on the odd support. -/
def eliminate (A : Matrix I J ℤ) (i : I) (j : J) : Matrix I J ℤ :=
  A - A i j • vecMulVec (A.col j) (A i)

theorem eliminate_tu (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    (eliminate A i j).IsTotallyUnimodular := by
  refine (isTotallyUnimodular_iff _).mpr fun n f g => ?_
  let D : Matrix (Fin 1) (Fin 1) ℤ := of fun _ _ => A i j
  let B : Matrix (Fin n) (Fin 1) ℤ := of fun k _ => A (f k) j
  let C : Matrix (Fin 1) (Fin n) ℤ := of fun _ k => A i (g k)
  have hs : A i j * A i j = 1 := (pivot_unit tu nz).elim
    (fun e => by rw [e]; decide) (fun e => by rw [e]; decide)
  have hD : D * D = 1 := Matrix.ext fun u v => by
    simpa [Matrix.mul_apply, D, Matrix.one_apply, Subsingleton.elim u v] using hs
  let _ : Invertible D := ⟨D,hD,hD⟩
  have hm := (isTotallyUnimodular_iff_fintype A).mp tu (Fin n ⊕ Fin 1)
    (Sum.elim f (fun _ => i)) (Sum.elim g (fun _ => j))
  have block : A.submatrix (Sum.elim f (fun _ : Fin 1 => i)) (Sum.elim g (fun _ : Fin 1 => j)) =
      fromBlocks (A.submatrix f g) B C D :=
    Matrix.ext fun x y => by cases x <;> cases y <;> rfl
  rw [block, det_fromBlocks₂₂, invOf_eq_right_inv hD, det_fin_one] at hm
  have schur : (eliminate A i j).submatrix f g = A.submatrix f g - B * D * C :=
    Matrix.ext fun x y => by simp [eliminate, submatrix_apply, vecMulVec, B, D, C,
      Matrix.mul_apply, Matrix.col, mul_comm, mul_left_comm]
  rw [← schur, show D 0 0 = A i j from rfl] at hm
  obtain ⟨t,ht⟩ := tu.apply i j
  obtain ⟨s,hsg⟩ := hm
  exact ⟨t*s,by rw [SignType.coe_mul, ht, hsg, ← mul_assoc, hs, one_mul]⟩

section
variable [Fintype J] [DecidableEq J]

/-- Changing just the pivot variable implements elimination on every row. -/
theorem eliminate_mul (A : Matrix I J ℤ) (i : I) (j : J) (v : J → ℤ) :
    eliminate A i j *ᵥ v =
      A *ᵥ (v - Pi.single j (A i j * (A *ᵥ v) i)) := by
  simp only [eliminate, sub_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_sub,
    mulVec_single]
  exact congrArg (A *ᵥ v - ·) (funext fun k =>
    (show A i j * (A k j * (A *ᵥ v) i) = A k j * (A i j * (A *ᵥ v) i)
      from mul_left_comm _ _ _))

omit [Fintype J] [DecidableEq J] in
theorem parity_decompose {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) :
    ∃ x : J → ℤ, z - w = (2 : ℤ) • x := by
  refine ⟨fun j => (z j - w j) / 2, funext fun j => ?_⟩
  change z j - w j = 2 * ((z j - w j) / 2)
  specialize h j
  omega

omit [DecidableEq J] in
theorem dot_congr_two {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) (row : J → ℤ) :
    (row ⬝ᵥ w) % 2 = (row ⬝ᵥ z) % 2 := by
  obtain ⟨x,hx⟩ := parity_decompose h
  have e := congrArg (dotProduct row) hx
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at e
  omega

theorem drop_parity (A : Matrix I J ℤ) {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2) (i : I) :
    (A *ᵥ w) i % 2 = ((A *ᵥ z) i - A i j) % 2 := by
  have he : (A *ᵥ w) i % 2 = (A *ᵥ (z - Pi.single j 1)) i % 2 := dot_congr_two h (A i)
  rwa [mulVec_sub, mulVec_single_one] at he

omit [Fintype J] in
theorem restore_parity {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2)
    {t : ℤ} (ht : t % 2 = 1) (l : J) :
    (w - Pi.single j t : J → ℤ) l % 2 = z l % 2 := by
  specialize h l
  by_cases e : l = j <;> simp [e] at h ⊢ <;> omega

/-- A representative of the prescribed coordinate parities with every
row evaluation between -1 and 1. No bound on w itself is needed here. -/
def Signable (A : Matrix I J ℤ) (z : J → ℤ) : Prop :=
  ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ ∀ i, Small ((A *ᵥ w) i)

theorem restore_pivot (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (even : (A *ᵥ z) i % 2 = 0) (nz : A i j ≠ 0)
    (ih : Signable (eliminate A i j) (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  rw [eliminate_mul] at hs
  refine ⟨_,restore_parity hw ?_,hs⟩
  have e := drop_parity A hw i
  rcases pivot_unit tu nz with h | h <;> rw [h] at e ⊢ <;> omega

theorem restore_odd (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (noPivot : ¬∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
    (ih : Signable A (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  refine ⟨_,restore_parity hw (t := 1) rfl,fun i => ?_⟩
  rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply]
  suffices ∀ x y a : ℤ, (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ a ∧ a ≤ 1) →
      x % 2 = (y-a) % 2 → (y % 2 = 0 → a = 0) → -1 ≤ x-a ∧ x-a ≤ 1 from
    this _ _ _ (hs i) (small_of_sign (tu.apply i j)) (drop_parity A hw i)
      (fun he => Classical.byContradiction fun hn => noPivot ⟨i,he,hn⟩)
  omega

theorem signable_on (tu : A.IsTotallyUnimodular) (z : J → ℤ)
    (S : Finset J) (supp : ∀ l ∉ S, z l % 2 = 0) : Signable A z := by
  induction S using Finset.induction_on generalizing A z
  case insert j S _ ih =>
    by_cases hj : z j % 2 = 0
    · exact ih tu z fun l hl => if h : l = j then h.symm ▸ hj else
        supp l (by simp [h,hl])
    have hdec : ∀ l ∉ S, (z - Pi.single j 1 : J → ℤ) l % 2 = 0 :=
      fun l hl => if h : l = j then by simp [h]; omega
      else by simpa [h] using supp l (by simp [h,hl])
    exact Classical.byCases (p := ∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
      (fun h => h.elim fun _ e =>
        restore_pivot tu e.1 e.2 (ih (eliminate_tu tu e.2) _ hdec))
      (fun h => restore_odd tu h (ih tu _ hdec))
  exact ⟨0,fun l => (supp l (Finset.notMem_empty l)).symm,
    by simp [Small]⟩

theorem signable (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    Signable A z := signable_on tu z .univ (fun l h => (h (Finset.mem_univ l)).elim)

/-- The column form of Ghouila-Houri, for an arbitrary parity vector rather
than an explicit subset of columns. Appending the identity bounds each sign. -/
theorem column_signing (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ (∀ l, Small (w l)) ∧ ∀ i, Small ((A *ᵥ w) i) := by
  obtain ⟨w, hw, hs⟩ := signable tu.fromRows_one z
  rw [fromRows_mulVec,one_mulVec] at hs
  exact ⟨w, hw, fun l => hs (.inr l), fun k => hs (.inl k)⟩

end
end CongruencyTUProof


/-! Synchronizing the two summand signings and recovering the midpoint witnesses. -/
namespace CongruencyTUProof
open Matrix CongruencyTU
set_option autoImplicit false

variable {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℤ} {e : Fin k → ℤ} {h : Fin n → ℤ}

theorem right_to_left (tu : (sum3Right h e A).IsTotallyUnimodular) :
    (sum3Left A e h).IsTotallyUnimodular := by
  have eq : sum3Left A e h = (sum3Right h e A).submatrix Sum.swap Sum.swap :=
    Matrix.ext fun i j => by cases i <;> cases j <;> rfl
  exact eq.symm ▸ tu.submatrix Sum.swap Sum.swap

/-- Use the extra column with bottom entry 1 precisely when the internal
row sum is odd. Together the two extra coordinates encode the other block. -/
theorem aux_bounds {a b d s t : ℤ} (ha : a % 2 = d % 2)
    (hs : s % 2 = (if d % 2 = 0 then b else 0) % 2)
    (ht : t % 2 = (if d % 2 = 0 then 0 else b) % 2)
    (bs : Small s) (bt : Small t) (row : Small (a + t)) :
    Small a ∧ Small (s+t) ∧ Small (a+(s+t)) ∧ (s+t) % 2 = b % 2 := by
  unfold Small at *
  by_cases he : d % 2 = 0 <;> simp [he] at hs ht <;> omega

/-- The two interfaces are in the centered unit hexagon. -/
def Coupled (a b : ℤ) : Prop := Small a ∧ Small b ∧ Small (a + b)

theorem block_signing (tu : (sum3Left A e h).IsTotallyUnimodular)
    (z : Fin n → ℤ) (b : ℤ) :
    ∃ (w : Fin n → ℤ) (s : ℤ), (∀ j, w j % 2 = z j % 2) ∧
      s % 2 = b % 2 ∧ Coupled (h ⬝ᵥ w) s ∧
      ∀ i, Small ((A *ᵥ w) i + s * e i) := by
  let d := h ⬝ᵥ z
  let aux : Fin 2 → ℤ := ![if d % 2 = 0 then b else 0, if d % 2 = 0 then 0 else b]
  obtain ⟨W,hw,sw,rows⟩ := column_signing tu (Sum.elim z aux)
  rw [sum3Left, fromBlocks_mulVec] at rows
  have edge : Small (h ⬝ᵥ (W ∘ Sum.inl) + W (.inr 1)) := by
    simpa [Matrix.vecHead, mulVec, dotProduct, Fin.sum_univ_two] using rows (.inr 0)
  have hi : ∀ j, (W ∘ Sum.inl) j % 2 = z j % 2 := fun j => hw (.inl j)
  have ha : (h ⬝ᵥ (W ∘ Sum.inl)) % 2 = d % 2 := dot_congr_two hi h
  have hs : W (.inr 0) % 2 = (if d % 2 = 0 then b else 0) % 2 := hw (.inr 0)
  have ht : W (.inr 1) % 2 = (if d % 2 = 0 then 0 else b) % 2 := hw (.inr 1)
  obtain ⟨b1, b2, b3, b4⟩ := aux_bounds ha hs ht (sw _) (sw _) edge
  refine ⟨W ∘ Sum.inl, W (.inr 0) + W (.inr 1), hi, b4, ⟨b1, b2, b3⟩, fun i => ?_⟩
  have r := rows (.inl i)
  simp only [Sum.elim_inl, Pi.add_apply] at r
  convert r using 2
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring
end CongruencyTUProof

open Matrix CongruencyTU CongruencyTUProof
set_option autoImplicit false

namespace CongruencyTUProof

/-- All row evaluations of the averaging system are in `{-1,0,1}`. -/
def Good (F : Form1) (wA : Fin F.nA → ℤ) (wB : Fin F.nB → ℤ) : Prop :=
  Small (F.f ⬝ᵥ wB) ∧ Small (F.h ⬝ᵥ wA) ∧ Small (F.f ⬝ᵥ wB + F.h ⬝ᵥ wA) ∧
    (∀ i, Small ((F.A *ᵥ wA) i + (F.f ⬝ᵥ wB) * F.e i)) ∧
    ∀ i, Small ((F.h ⬝ᵥ wA) * F.g i + (F.B *ᵥ wB) i)

theorem sync (a s b s' : ℤ) (ha : Small a) (hs : Small s) (hb : Small b) (hs' : Small s')
    (p1 : s % 2 = a % 2) (p2 : b % 2 = s' % 2) (c1 : Small (a + s')) (c2 : Small (b + s)) :
    (s = a ∧ s' = b ∧ Small (a + b)) ∨ (s = -a ∧ s' = -b ∧ Small (-a + b)) ∨
      (-s = a ∧ -s' = b ∧ Small (a + -b)) := by
  unfold Small at *
  omega

theorem form_signing (F : Form1) (hF : F.Valid) (zA : Fin F.nA → ℤ) (zB : Fin F.nB → ℤ) :
    ∃ wA wB, (∀ j, wA j % 2 = zA j % 2) ∧ (∀ j, wB j % 2 = zB j % 2) ∧ Good F wA wB := by
  obtain ⟨wB, s', pB, ps', ⟨ca, cs', cas'⟩, rowB⟩ :=
    block_signing (right_to_left hF.2.1) zB (F.h ⬝ᵥ zA)
  obtain ⟨wA, s, pA, ps, ⟨cb, cs, cbs⟩, rowA⟩ := block_signing hF.1 zA (F.f ⬝ᵥ wB)
  have pb : (F.h ⬝ᵥ wA) % 2 = (F.h ⬝ᵥ zA) % 2 := dot_congr_two pA F.h
  have hneg : ∀ {n : ℕ} (w z : Fin n → ℤ), (∀ j, w j % 2 = z j % 2) →
      ∀ j, (-w) j % 2 = z j % 2 := fun w z h j => by
    have := h j; simp only [Pi.neg_apply]; omega
  rcases sync _ _ _ _ ca cs cb cs' ps (by omega) cas' cbs with
    ⟨e1, e2, hab⟩ | ⟨e1, e2, hab⟩ | ⟨e1, e2, hab⟩
  · refine ⟨wA, wB, pA, pB, ca, cb, hab, fun i => ?_, fun i => ?_⟩
    · subst e1; exact rowA i
    · subst e2; rw [add_comm]; exact rowB i
  · obtain rfl : s = -(F.f ⬝ᵥ wB) := by omega
    obtain rfl : s' = -(F.h ⬝ᵥ wA) := by omega
    refine ⟨wA, -wB, pA, hneg _ _ pB, ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · simp only [dotProduct_neg]; unfold Small at *; omega
    · exact cb
    · simp only [dotProduct_neg]; unfold Small at *; omega
    · have := rowA i
      have e : (F.A *ᵥ wA) i + (F.f ⬝ᵥ -wB) * F.e i = (F.A *ᵥ wA) i + -(F.f ⬝ᵥ wB) * F.e i := by
        simp [dotProduct_neg]
      rw [e]; exact this
    · have := rowB i
      have e : (F.h ⬝ᵥ wA) * F.g i + (F.B *ᵥ -wB) i = -((F.B *ᵥ wB) i + -(F.h ⬝ᵥ wA) * F.g i) := by
        simp [mulVec_neg]
      rw [e]; unfold Small at this ⊢; omega
  · obtain rfl : s = -(F.f ⬝ᵥ wB) := by omega
    obtain rfl : s' = -(F.h ⬝ᵥ wA) := by omega
    refine ⟨-wA, wB, hneg _ _ pA, pB, ca, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · simp only [dotProduct_neg]; unfold Small at *; omega
    · simp only [dotProduct_neg]; unfold Small at *; omega
    · have := rowA i
      have e : (F.A *ᵥ -wA) i + (F.f ⬝ᵥ wB) * F.e i = -((F.A *ᵥ wA) i + -(F.f ⬝ᵥ wB) * F.e i) := by
        simp [mulVec_neg]; ring
      rw [e]; unfold Small at this ⊢; omega
    · have := rowB i
      have e : (F.h ⬝ᵥ -wA) * F.g i + (F.B *ᵥ wB) i = (F.B *ᵥ wB) i + -(F.h ⬝ᵥ wA) * F.g i := by
        simp [dotProduct_neg]; ring
      rw [e]; exact this

theorem good_neg (F : Form1) {wA : Fin F.nA → ℤ} {wB : Fin F.nB → ℤ} (g : Good F wA wB) :
    Good F (-wA) (-wB) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have := g1; simp only [dotProduct_neg]; unfold Small at *; omega
  · have := g2; simp only [dotProduct_neg]; unfold Small at *; omega
  · have := g3; simp only [dotProduct_neg]; unfold Small at *; omega
  · have := g4 i
    have e : (F.A *ᵥ -wA) i + (F.f ⬝ᵥ -wB) * F.e i = -((F.A *ᵥ wA) i + (F.f ⬝ᵥ wB) * F.e i) := by
      simp [mulVec_neg, dotProduct_neg]; ring
    rw [e]; unfold Small at *; omega
  · have := g5 i
    have e : (F.h ⬝ᵥ -wA) * F.g i + (F.B *ᵥ -wB) i = -((F.h ⬝ᵥ wA) * F.g i + (F.B *ᵥ wB) i) := by
      simp [mulVec_neg, dotProduct_neg]; ring
    rw [e]; unfold Small at *; omega

/-- `(x + y + w) / 2`, exact when `w` has the parity of `x + y`. -/
def half {n : ℕ} (x y w : Fin n → ℤ) : Fin n → ℤ := fun j => (x j + y j + w j) / 2

theorem two_half {n : ℕ} {x y w : Fin n → ℤ} (p : ∀ j, w j % 2 = (x + y) j % 2) :
    (2 : ℤ) • half x y w = x + y + w := funext fun j => by
  have := p j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, half] at *; omega

theorem dot_half {n : ℕ} {x y w : Fin n → ℤ} (p : ∀ j, w j % 2 = (x + y) j % 2) (v : Fin n → ℤ) :
    2 * (v ⬝ᵥ half x y w) = v ⬝ᵥ x + v ⬝ᵥ y + v ⬝ᵥ w := by
  have := congrArg (v ⬝ᵥ ·) (two_half p)
  rw [dotProduct_smul, dotProduct_add, dotProduct_add, smul_eq_mul] at this
  exact this

theorem mulVec_half {k n : ℕ} {x y w : Fin n → ℤ} (p : ∀ j, w j % 2 = (x + y) j % 2)
    (M : Matrix (Fin k) (Fin n) ℤ) (i : Fin k) :
    2 * (M *ᵥ half x y w) i = (M *ᵥ x) i + (M *ᵥ y) i + (M *ᵥ w) i := by
  have := congrFun (congrArg (M *ᵥ ·) (two_half p)) i
  rw [mulVec_smul, mulVec_add, mulVec_add] at this
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this

theorem half_bounds {a s d : ℤ} (h : 2 * a = s + d) (hd : Small d) :
    ⌊((s : ℤ) : ℚ) / 2⌋ ≤ a ∧ a ≤ ⌈((s : ℤ) : ℚ) / 2⌉ := by
  unfold Small at hd
  constructor
  · rw [Int.floor_le_iff, div_lt_iff₀ (by norm_num)]
    exact_mod_cast (by omega : s < (a + 1) * 2)
  · rw [Int.le_ceil_iff, lt_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : (a - 1) * 2 < s)

theorem int_avg {L3 L1 L2 LW b : ℤ} (e : 2 * L3 = L1 + L2 + LW) (h1 : L1 ≤ b) (h2 : L2 ≤ b)
    (hw : Small LW) : L3 ≤ b := by
  unfold Small at hw; omega

theorem piece (F : Form1) {x₁A x₂A wA : Fin F.nA → ℤ} {x₁B x₂B wB : Fin F.nB → ℤ}
    (h₁ : F.Relaxed x₁A x₁B) (h₂ : F.Relaxed x₂A x₂B)
    (pA : ∀ j, wA j % 2 = (x₁A + x₂A) j % 2) (pB : ∀ j, wB j % 2 = (x₁B + x₂B) j % 2)
    (g : Good F wA wB) :
    F.Relaxed (half x₁A x₂A wA) (half x₁B x₂B wB) ∧
      2 * (F.f ⬝ᵥ half x₁B x₂B wB) = F.f ⬝ᵥ x₁B + F.f ⬝ᵥ x₂B + F.f ⬝ᵥ wB ∧
      2 * (F.h ⬝ᵥ half x₁A x₂A wA) = F.h ⬝ᵥ x₁A + F.h ⬝ᵥ x₂A + F.h ⬝ᵥ wA := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have df := dot_half pB F.f
  have dh := dot_half pA F.h
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, df, dh⟩
  · have a1 := h₁.1 i; have a2 := h₂.1 i
    have mA := mulVec_half pA F.A i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
    exact int_avg (by linear_combination mA + F.e i * df) a1 a2 (g4 i)
  · have a1 := h₁.2 i; have a2 := h₂.2 i
    have mB := mulVec_half pB F.B i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
    exact int_avg (by linear_combination mB + F.g i * dh) a1 a2 (g5 i)

end CongruencyTUProof

theorem solution (F : Form1) (hF : F.Valid) (α₁ β₁ α₂ β₂ : ℤ)
    (x₁A : Fin F.nA → ℤ) (x₁B : Fin F.nB → ℤ) (x₂A : Fin F.nA → ℤ) (x₂B : Fin F.nB → ℤ)
    (h₁ : F.Relaxed x₁A x₁B) (h₁' : F.For α₁ β₁ x₁A x₁B)
    (h₂ : F.Relaxed x₂A x₂B) (h₂' : F.For α₂ β₂ x₂A x₂B) :
    ∃ (α₃ β₃ α₄ β₄ : ℤ) (x₃A : Fin F.nA → ℤ) (x₃B : Fin F.nB → ℤ)
      (x₄A : Fin F.nA → ℤ) (x₄B : Fin F.nB → ℤ),
      F.Relaxed x₃A x₃B ∧ F.For α₃ β₃ x₃A x₃B ∧ F.Relaxed x₄A x₄B ∧ F.For α₄ β₄ x₄A x₄B ∧
      x₁A + x₂A = x₃A + x₄A ∧ x₁B + x₂B = x₃B + x₄B ∧
      (⌊((α₁ + α₂ : ℤ) : ℚ) / 2⌋ ≤ α₃ ∧ α₃ ≤ ⌈((α₁ + α₂ : ℤ) : ℚ) / 2⌉) ∧
      (⌊((α₁ + α₂ : ℤ) : ℚ) / 2⌋ ≤ α₄ ∧ α₄ ≤ ⌈((α₁ + α₂ : ℤ) : ℚ) / 2⌉) ∧
      (⌊((β₁ + β₂ : ℤ) : ℚ) / 2⌋ ≤ β₃ ∧ β₃ ≤ ⌈((β₁ + β₂ : ℤ) : ℚ) / 2⌉) ∧
      (⌊((β₁ + β₂ : ℤ) : ℚ) / 2⌋ ≤ β₄ ∧ β₄ ≤ ⌈((β₁ + β₂ : ℤ) : ℚ) / 2⌉) ∧
      (⌊((α₁ + β₁ + α₂ + β₂ : ℤ) : ℚ) / 2⌋ ≤ α₃ + β₃ ∧
        α₃ + β₃ ≤ ⌈((α₁ + β₁ + α₂ + β₂ : ℤ) : ℚ) / 2⌉) ∧
      (⌊((α₁ + β₁ + α₂ + β₂ : ℤ) : ℚ) / 2⌋ ≤ α₄ + β₄ ∧
        α₄ + β₄ ≤ ⌈((α₁ + β₁ + α₂ + β₂ : ℤ) : ℚ) / 2⌉) := by
  obtain ⟨wA, wB, pA, pB, g⟩ := CongruencyTUProof.form_signing F hF (x₁A + x₂A) (x₁B + x₂B)
  have nA : ∀ j, (-wA) j % 2 = (x₁A + x₂A) j % 2 := fun j => by
    have := pA j; simp only [Pi.neg_apply]; omega
  have nB : ∀ j, (-wB) j % 2 = (x₁B + x₂B) j % 2 := fun j => by
    have := pB j; simp only [Pi.neg_apply]; omega
  obtain ⟨r3, f3, h3⟩ := CongruencyTUProof.piece F h₁ h₂ pA pB g
  obtain ⟨r4, f4, h4⟩ := CongruencyTUProof.piece F h₁ h₂ nA nB (CongruencyTUProof.good_neg F g)
  obtain ⟨g1, g2, g3, -, -⟩ := g
  obtain ⟨a1, b1⟩ := h₁'
  obtain ⟨a2, b2⟩ := h₂'
  simp only [dotProduct_neg] at f4 h4
  have s1 : Small (-(F.f ⬝ᵥ wB)) := by unfold CongruencyTUProof.Small at *; omega
  have s2 : Small (-(F.h ⬝ᵥ wA)) := by unfold CongruencyTUProof.Small at *; omega
  have s3 : Small (-(F.f ⬝ᵥ wB + F.h ⬝ᵥ wA)) := by unfold CongruencyTUProof.Small at *; omega
  refine ⟨_, _, _, _, CongruencyTUProof.half x₁A x₂A wA, CongruencyTUProof.half x₁B x₂B wB, CongruencyTUProof.half x₁A x₂A (-wA), CongruencyTUProof.half x₁B x₂B (-wB),
    r3, ⟨rfl, rfl⟩, r4, ⟨rfl, rfl⟩, ?_, ?_,
    CongruencyTUProof.half_bounds (by rw [f3, a1, a2]) g1, CongruencyTUProof.half_bounds (by rw [f4, a1, a2]) s1,
    CongruencyTUProof.half_bounds (by rw [h3, b1, b2]) g2, CongruencyTUProof.half_bounds (by rw [h4, b1, b2]) s2,
    CongruencyTUProof.half_bounds (d := F.f ⬝ᵥ wB + F.h ⬝ᵥ wA) (by rw [mul_add, f3, h3, a1, a2, b1, b2]; ring) g3,
    CongruencyTUProof.half_bounds (d := -(F.f ⬝ᵥ wB + F.h ⬝ᵥ wA)) (by rw [mul_add, f4, h4, a1, a2, b1, b2]; ring) s3⟩
  · funext j; have := pA j; simp only [Pi.add_apply, Pi.neg_apply, half] at *; omega
  · funext j; have := pB j; simp only [Pi.add_apply, Pi.neg_apply, half] at *; omega
