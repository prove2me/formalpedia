-- Prove2me | solution 1 for CongruencyTU.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-12-13T03:51:48.50772+00:00
-- url     : https://prove2.me/submissions/74e775d0-9d2d-43f5-89fa-ea218aaf3a8d

import Mathlib
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern

section -- Lean/Proofs/M04_Signing.lean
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
end -- M04_Signing.lean


section -- Lean/Proofs/M04_Blocks.lean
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
end -- M04_Blocks.lean


section -- Lean/Proofs/M04_Final.lean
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

theorem CongruencyTUProof.lemma57 (F : Form1) (hF : F.Valid) (α₁ β₁ α₂ β₂ : ℤ)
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
  obtain ⟨wA, wB, pA, pB, g⟩ := form_signing F hF (x₁A + x₂A) (x₁B + x₂B)
  have nA : ∀ j, (-wA) j % 2 = (x₁A + x₂A) j % 2 := fun j => by
    have := pA j; simp only [Pi.neg_apply]; omega
  have nB : ∀ j, (-wB) j % 2 = (x₁B + x₂B) j % 2 := fun j => by
    have := pB j; simp only [Pi.neg_apply]; omega
  obtain ⟨r3, f3, h3⟩ := piece F h₁ h₂ pA pB g
  obtain ⟨r4, f4, h4⟩ := piece F h₁ h₂ nA nB (good_neg F g)
  obtain ⟨g1, g2, g3, -, -⟩ := g
  obtain ⟨a1, b1⟩ := h₁'
  obtain ⟨a2, b2⟩ := h₂'
  simp only [dotProduct_neg] at f4 h4
  have s1 : Small (-(F.f ⬝ᵥ wB)) := by unfold CongruencyTUProof.Small at *; omega
  have s2 : Small (-(F.h ⬝ᵥ wA)) := by unfold CongruencyTUProof.Small at *; omega
  have s3 : Small (-(F.f ⬝ᵥ wB + F.h ⬝ᵥ wA)) := by unfold CongruencyTUProof.Small at *; omega
  refine ⟨_, _, _, _, half x₁A x₂A wA, half x₁B x₂B wB, half x₁A x₂A (-wA), half x₁B x₂B (-wB),
    r3, ⟨rfl, rfl⟩, r4, ⟨rfl, rfl⟩, ?_, ?_,
    half_bounds (by rw [f3, a1, a2]) g1, half_bounds (by rw [f4, a1, a2]) s1,
    half_bounds (by rw [h3, b1, b2]) g2, half_bounds (by rw [h4, b1, b2]) s2,
    half_bounds (d := F.f ⬝ᵥ wB + F.h ⬝ᵥ wA) (by rw [mul_add, f3, h3, a1, a2, b1, b2]; ring) g3,
    half_bounds (d := -(F.f ⬝ᵥ wB + F.h ⬝ᵥ wA)) (by rw [mul_add, f4, h4, a1, a2, b1, b2]; ring) s3⟩
  · funext j; have := pA j; simp only [Pi.add_apply, Pi.neg_apply, half] at *; omega
  · funext j; have := pB j; simp only [Pi.add_apply, Pi.neg_apply, half] at *; omega
end -- M04_Final.lean


section -- Lean/Proofs/M06_Geometry.lean
namespace CongruencyTUProof.M06.Geometry

-- Bit index 3*a+b; the diagonal is a+b. All loops below are fixed-size.
def points : List Nat := List.range 9
def bit (p : Nat) : Nat := 2 ^ p
def has (m p : Nat) : Bool := m &&& bit p != 0
def subset (m n : Nat) : Bool := m &&& n == m
def mask (ps : List Nat) : Nat := ps.foldl (fun m p => m ||| bit p) 0
def a (p : Nat) : Nat := p / 3
def b (p : Nat) : Nat := p % 3
def diag (p : Nat) : Nat := a p + b p

def bal (p q : Nat) : Nat × Nat :=
  let x := a p + a q
  let y := b p + b q
  if x % 2 == 1 && y % 2 == 1 then
    (3*(x/2)+(y+1)/2, 3*((x+1)/2)+y/2)
  else (3*(x/2)+y/2, 3*((x+1)/2)+(y+1)/2)

def allPairs (f : Nat → Nat → Bool) : Bool :=
  points.all (fun p => points.all (fun q => f p q))

def balancedClosed (h : Nat) : Bool :=
  allPairs fun p q =>
    let (r,s) := bal p q
    !(has h p && has h q) || (has h r && has h s)

def admissible (h m : Nat) : Bool :=
  subset m h && allPairs (fun p q =>
    let (r,s) := bal p q
    !(has h p && has h q && (has m p || has m q)) || (has m r || has m s))

def members (m : Nat) : List Nat := points.filter (has m)
def lo (f : Nat → Nat) (m : Nat) : Nat :=
  (members m).foldl (fun n p => min n (f p)) 4
def hi (f : Nat → Nat) (m : Nat) : Nat :=
  (members m).foldl (fun n p => max n (f p)) 0

def hull (m : Nat) : Nat :=
  if m == 0 then 0 else
    mask (points.filter (fun p =>
      decide (lo a m ≤ a p ∧ a p ≤ hi a m ∧
        lo b m ≤ b p ∧ b p ≤ hi b m ∧
        lo diag m ≤ diag p ∧ diag p ≤ hi diag m)))

def shapeOK (h : Nat) : Bool :=
  h != 0 && balancedClosed h && decide (hi diag h ≤ lo diag h + 2)

structure Term where
  point : Nat
  c0 : Int
  c1 : Int
  c2 : Int
  deriving Repr, DecidableEq

structure Step where
  forward : Bool
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  deriving Repr, DecidableEq

structure Certificate where
  mb : Nat
  u : Nat
  k : Nat
  terms : List Term
  steps : List Step
  deriving Repr, DecidableEq


/-- Certificate table, indexed by nonempty grid mask. -/
def cases : Nat → List Certificate
  | 1 => [
    ⟨0, 1, 1, [⟨0, 1, 0, 0⟩], []⟩,
    ⟨1, 0, 0, [], []⟩]
  | 2 => [
    ⟨0, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨2, 0, 0, [], []⟩]
  | 3 => [
    ⟨0, 3, 3, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, 0, 1⟩], []⟩,
    ⟨1, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨2, 1, 1, [⟨0, 1, 0, 0⟩], []⟩,
    ⟨3, 0, 0, [], []⟩]
  | 4 => [
    ⟨0, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨4, 0, 0, [], []⟩]
  | 6 => [
    ⟨0, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨2, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨4, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨6, 0, 0, [], []⟩]
  | 7 => [
    ⟨0, 7, 7, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, 0, 1⟩], [⟨false, 0, 2, 1, 1⟩]⟩,
    ⟨2, 0, 0, [], []⟩,
    ⟨3, 0, 0, [], []⟩,
    ⟨6, 0, 0, [], []⟩,
    ⟨7, 0, 0, [], []⟩]
  | 8 => [
    ⟨0, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨8, 0, 0, [], []⟩]
  | 9 => [
    ⟨0, 9, 9, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨1, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨8, 1, 1, [⟨0, 1, 0, 0⟩], []⟩,
    ⟨9, 0, 0, [], []⟩]
  | 10 => [
    ⟨0, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨2, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨8, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨10, 0, 0, [], []⟩]
  | 11 => [
    ⟨0, 11, 11, [⟨0, 1, (-1), (-1)⟩, ⟨1, 0, 0, 1⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨1, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨2, 9, 9, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨3, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨8, 3, 3, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, 0, 1⟩], []⟩,
    ⟨9, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨10, 1, 1, [⟨0, 1, 0, 0⟩], []⟩,
    ⟨11, 0, 0, [], []⟩]
  | 16 => [
    ⟨0, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 0, 0, [], []⟩]
  | 18 => [
    ⟨0, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨2, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨18, 0, 0, [], []⟩]
  | 20 => [
    ⟨0, 20, 20, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨4, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨20, 0, 0, [], []⟩]
  | 22 => [
    ⟨0, 22, 22, [⟨1, 2, (-1), (-1)⟩, ⟨2, (-1), 0, 1⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨2, 20, 20, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨4, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨6, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨18, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨20, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨22, 0, 0, [], []⟩]
  | 24 => [
    ⟨0, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨8, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨24, 0, 0, [], []⟩]
  | 26 => [
    ⟨0, 26, 26, [⟨1, 1, (-1), 0⟩, ⟨3, 1, 0, (-1)⟩, ⟨4, (-1), 1, 1⟩], []⟩,
    ⟨2, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨8, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨10, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨18, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨24, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨26, 0, 0, [], []⟩]
  | 27 => [
    ⟨0, 27, 27, [⟨0, 1, (-1), (-1)⟩, ⟨1, 0, 0, 1⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 4, 1, 3⟩]⟩,
    ⟨2, 25, 27, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, (-1)⟩, ⟨4, 0, 0, 1⟩], [⟨true, 0, 4, 3, 1⟩]⟩,
    ⟨3, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨8, 19, 27, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, (-1), 1⟩, ⟨4, 0, 1, 0⟩], [⟨true, 0, 4, 1, 3⟩]⟩,
    ⟨9, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨10, 0, 0, [], []⟩,
    ⟨11, 0, 0, [], []⟩,
    ⟨18, 9, 9, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨19, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨24, 3, 3, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, 0, 1⟩], []⟩,
    ⟨25, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨27, 0, 0, [], []⟩]
  | 30 => [
    ⟨0, 30, 30, [⟨1, 2, (-2), (-1)⟩, ⟨2, (-1), 1, 1⟩, ⟨3, 0, 1, 0⟩], [⟨true, 2, 3, 1, 4⟩]⟩,
    ⟨2, 28, 30, [⟨2, 1, (-1), 0⟩, ⟨3, 2, (-1), (-1)⟩, ⟨4, (-2), 2, 1⟩], [⟨true, 2, 3, 4, 1⟩]⟩,
    ⟨6, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨10, 20, 20, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨14, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨16, 14, 30, [⟨1, 2, (-2), (-1)⟩, ⟨2, (-1), 1, 1⟩, ⟨3, 0, 1, 0⟩], [⟨true, 2, 3, 1, 4⟩]⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨20, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨24, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨28, 2, 2, [⟨1, 1, 0, 0⟩], []⟩,
    ⟨30, 0, 0, [], []⟩]
  | 31 => [
    ⟨0, 31, 31, [⟨0, 1, (-1), (-1)⟩, ⟨1, 0, 0, 1⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 2, 1, 1⟩, ⟨false, 0, 4, 1, 3⟩]⟩,
    ⟨2, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨3, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨6, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨7, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨10, 0, 0, [], []⟩,
    ⟨11, 0, 0, [], []⟩,
    ⟨14, 0, 0, [], []⟩,
    ⟨15, 0, 0, [], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨19, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨23, 0, 0, [], []⟩,
    ⟨24, 7, 7, [⟨0, 1, 0, (-1)⟩, ⟨1, 0, 0, 1⟩], [⟨false, 0, 2, 1, 1⟩]⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨27, 0, 0, [], []⟩,
    ⟨30, 0, 0, [], []⟩,
    ⟨31, 0, 0, [], []⟩]
  | 32 => [
    ⟨0, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨32, 0, 0, [], []⟩]
  | 36 => [
    ⟨0, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨4, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨32, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨36, 0, 0, [], []⟩]
  | 48 => [
    ⟨0, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨16, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨32, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨48, 0, 0, [], []⟩]
  | 52 => [
    ⟨0, 52, 52, [⟨2, 1, (-1), 0⟩, ⟨4, 2, 0, (-1)⟩, ⟨5, (-2), 1, 1⟩], []⟩,
    ⟨4, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨16, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨20, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨32, 20, 20, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨36, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨48, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨52, 0, 0, [], []⟩]
  | 54 => [
    ⟨0, 54, 54, [⟨1, 2, (-1), (-1)⟩, ⟨2, (-1), 0, 1⟩, ⟨4, 0, 1, 0⟩], [⟨false, 1, 5, 2, 4⟩]⟩,
    ⟨4, 50, 54, [⟨1, 1, (-1), 0⟩, ⟨4, 1, 1, (-1)⟩, ⟨5, (-1), 0, 1⟩], [⟨true, 1, 5, 4, 2⟩]⟩,
    ⟨6, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨16, 38, 54, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), (-1), 1⟩, ⟨5, 0, 1, 0⟩], [⟨true, 1, 5, 2, 4⟩]⟩,
    ⟨18, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨20, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨36, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨38, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨48, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨50, 4, 4, [⟨2, 1, 0, 0⟩], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨54, 0, 0, [], []⟩]
  | 56 => [
    ⟨0, 56, 56, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], [⟨false, 3, 5, 4, 4⟩]⟩,
    ⟨16, 0, 0, [], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨56, 0, 0, [], []⟩]
  | 62 => [
    ⟨0, 62, 62, [⟨1, 2, (-2), (-1)⟩, ⟨2, (-1), 1, 1⟩, ⟨3, 0, 1, 0⟩], [⟨true, 2, 3, 1, 4⟩, ⟨false, 3, 5, 4, 4⟩]⟩,
    ⟨6, 56, 56, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], [⟨false, 3, 5, 4, 4⟩]⟩,
    ⟨16, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨20, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨24, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨28, 0, 0, [], []⟩,
    ⟨30, 0, 0, [], []⟩,
    ⟨48, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨50, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨54, 0, 0, [], []⟩,
    ⟨56, 6, 6, [⟨1, 2, 0, (-1)⟩, ⟨2, (-1), 0, 1⟩], []⟩,
    ⟨58, 0, 0, [], []⟩,
    ⟨60, 0, 0, [], []⟩,
    ⟨62, 0, 0, [], []⟩]
  | 64 => [
    ⟨0, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨64, 0, 0, [], []⟩]
  | 72 => [
    ⟨0, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨8, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨64, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨72, 0, 0, [], []⟩]
  | 73 => [
    ⟨0, 73, 73, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 6, 3, 3⟩]⟩,
    ⟨8, 0, 0, [], []⟩,
    ⟨9, 0, 0, [], []⟩,
    ⟨72, 0, 0, [], []⟩,
    ⟨73, 0, 0, [], []⟩]
  | 80 => [
    ⟨0, 80, 80, [⟨4, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨16, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨64, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨80, 0, 0, [], []⟩]
  | 84 => [
    ⟨0, 84, 84, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 2, 6, 4, 4⟩]⟩,
    ⟨16, 0, 0, [], []⟩,
    ⟨20, 0, 0, [], []⟩,
    ⟨80, 0, 0, [], []⟩,
    ⟨84, 0, 0, [], []⟩]
  | 88 => [
    ⟨0, 88, 88, [⟨3, 2, (-1), (-1)⟩, ⟨4, 0, 0, 1⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨8, 80, 80, [⟨4, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨16, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨24, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨64, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨72, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨80, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨88, 0, 0, [], []⟩]
  | 90 => [
    ⟨0, 90, 90, [⟨1, 1, (-1), 0⟩, ⟨3, 1, 0, (-1)⟩, ⟨4, (-1), 1, 1⟩], [⟨false, 1, 6, 3, 4⟩]⟩,
    ⟨8, 82, 90, [⟨1, 2, (-1), (-1)⟩, ⟨4, (-2), 1, 2⟩, ⟨6, 1, 0, (-1)⟩], [⟨true, 1, 6, 4, 3⟩]⟩,
    ⟨10, 80, 80, [⟨4, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨16, 74, 90, [⟨1, 0, 0, 1⟩, ⟨3, 2, (-1), (-2)⟩, ⟨6, (-1), 1, 1⟩], [⟨true, 1, 6, 3, 4⟩]⟩,
    ⟨18, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨72, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨74, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨80, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨82, 8, 8, [⟨3, 1, 0, 0⟩], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩]
  | 91 => [
    ⟨0, 91, 91, [⟨0, 1, (-1), (-1)⟩, ⟨1, 0, 0, 1⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 4, 1, 3⟩, ⟨false, 0, 6, 3, 3⟩]⟩,
    ⟨8, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨9, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨10, 0, 0, [], []⟩,
    ⟨11, 0, 0, [], []⟩,
    ⟨18, 73, 73, [⟨0, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 6, 3, 3⟩]⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨25, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨27, 0, 0, [], []⟩,
    ⟨72, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨73, 18, 18, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨74, 0, 0, [], []⟩,
    ⟨75, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨89, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩,
    ⟨91, 0, 0, [], []⟩]
  | 94 => [
    ⟨0, 94, 94, [⟨1, 2, (-2), (-1)⟩, ⟨2, (-1), 1, 1⟩, ⟨3, 0, 1, 0⟩], [⟨true, 2, 3, 1, 4⟩, ⟨false, 2, 6, 4, 4⟩]⟩,
    ⟨10, 84, 84, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 2, 6, 4, 4⟩]⟩,
    ⟨16, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨20, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨28, 0, 0, [], []⟩,
    ⟨30, 0, 0, [], []⟩,
    ⟨80, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨82, 0, 0, [], []⟩,
    ⟨84, 10, 10, [⟨1, 1, (-1), 0⟩, ⟨3, 0, 1, 0⟩], []⟩,
    ⟨86, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩,
    ⟨92, 0, 0, [], []⟩,
    ⟨94, 0, 0, [], []⟩]
  | 95 => [
    ⟨0, 95, 95, [⟨0, 1, (-1), (-1)⟩, ⟨1, 0, 0, 1⟩, ⟨3, 0, 1, 0⟩], [⟨false, 0, 2, 1, 1⟩, ⟨false, 0, 4, 1, 3⟩, ⟨false, 0, 6, 3, 3⟩]⟩,
    ⟨10, 0, 0, [], []⟩,
    ⟨11, 0, 0, [], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨27, 0, 0, [], []⟩,
    ⟨30, 0, 0, [], []⟩,
    ⟨31, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩,
    ⟨91, 0, 0, [], []⟩,
    ⟨94, 0, 0, [], []⟩,
    ⟨95, 0, 0, [], []⟩]
  | 128 => [
    ⟨0, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 0, 0, [], []⟩]
  | 144 => [
    ⟨0, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨16, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨144, 0, 0, [], []⟩]
  | 146 => [
    ⟨0, 146, 146, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 1, 7, 4, 4⟩]⟩,
    ⟨16, 0, 0, [], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨146, 0, 0, [], []⟩]
  | 160 => [
    ⟨0, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨32, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨160, 0, 0, [], []⟩]
  | 176 => [
    ⟨0, 176, 176, [⟨4, 3, (-1), (-1)⟩, ⟨5, (-1), 0, 1⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨16, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨32, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨48, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨144, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨160, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨176, 0, 0, [], []⟩]
  | 180 => [
    ⟨0, 180, 180, [⟨2, 1, (-1), 0⟩, ⟨4, 2, 0, (-1)⟩, ⟨5, (-2), 1, 1⟩], [⟨false, 2, 7, 4, 5⟩]⟩,
    ⟨16, 164, 180, [⟨2, 3, (-1), (-1)⟩, ⟨5, (-4), 1, 2⟩, ⟨7, 2, 0, (-1)⟩], [⟨true, 2, 7, 5, 4⟩]⟩,
    ⟨20, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨32, 148, 180, [⟨2, (-1), 0, 1⟩, ⟨4, 4, (-1), (-2)⟩, ⟨7, (-2), 1, 1⟩], [⟨true, 2, 7, 4, 5⟩]⟩,
    ⟨36, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨144, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨148, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨160, 20, 20, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], []⟩,
    ⟨164, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩]
  | 182 => [
    ⟨0, 182, 182, [⟨1, 2, (-1), (-1)⟩, ⟨2, (-1), 0, 1⟩, ⟨4, 0, 1, 0⟩], [⟨false, 1, 5, 2, 4⟩, ⟨false, 1, 7, 4, 4⟩]⟩,
    ⟨16, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨18, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨20, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨36, 146, 146, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 1, 7, 4, 4⟩]⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨50, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨54, 0, 0, [], []⟩,
    ⟨144, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨146, 36, 36, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], []⟩,
    ⟨148, 0, 0, [], []⟩,
    ⟨150, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨178, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩,
    ⟨182, 0, 0, [], []⟩]
  | 192 => [
    ⟨0, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨64, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨192, 0, 0, [], []⟩]
  | 208 => [
    ⟨0, 208, 208, [⟨4, 2, (-1), 0⟩, ⟨6, 1, 0, (-1)⟩, ⟨7, (-2), 1, 1⟩], []⟩,
    ⟨16, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨64, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨80, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 80, 80, [⟨4, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨144, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨192, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨208, 0, 0, [], []⟩]
  | 216 => [
    ⟨0, 216, 216, [⟨3, 2, (-1), (-1)⟩, ⟨4, 0, 0, 1⟩, ⟨6, (-1), 1, 0⟩], [⟨false, 3, 7, 4, 6⟩]⟩,
    ⟨16, 200, 216, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, (-1)⟩, ⟨7, 0, 0, 1⟩], [⟨true, 3, 7, 6, 4⟩]⟩,
    ⟨24, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨64, 152, 216, [⟨3, 1, 0, (-1)⟩, ⟨4, 1, (-1), 1⟩, ⟨7, (-1), 1, 0⟩], [⟨true, 3, 7, 4, 6⟩]⟩,
    ⟨72, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨80, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨144, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨152, 64, 64, [⟨6, 1, 0, 0⟩], []⟩,
    ⟨192, 24, 24, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], []⟩,
    ⟨200, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨216, 0, 0, [], []⟩]
  | 218 => [
    ⟨0, 218, 218, [⟨1, 1, (-1), 0⟩, ⟨3, 1, 0, (-1)⟩, ⟨4, (-1), 1, 1⟩], [⟨false, 1, 6, 3, 4⟩, ⟨false, 1, 7, 4, 4⟩]⟩,
    ⟨16, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨18, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨72, 146, 146, [⟨1, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 1, 7, 4, 4⟩]⟩,
    ⟨80, 0, 0, [], []⟩,
    ⟨82, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩,
    ⟨144, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨146, 72, 72, [⟨3, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨152, 0, 0, [], []⟩,
    ⟨154, 0, 0, [], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨210, 0, 0, [], []⟩,
    ⟨216, 0, 0, [], []⟩,
    ⟨218, 0, 0, [], []⟩]
  | 240 => [
    ⟨0, 240, 240, [⟨4, 4, (-2), (-1)⟩, ⟨5, (-2), 1, 1⟩, ⟨6, (-1), 1, 0⟩], [⟨true, 5, 6, 4, 7⟩]⟩,
    ⟨16, 224, 240, [⟨5, 2, (-1), 0⟩, ⟨6, 3, (-1), (-1)⟩, ⟨7, (-4), 2, 1⟩], [⟨true, 5, 6, 7, 4⟩]⟩,
    ⟨48, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨80, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨112, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨128, 112, 240, [⟨4, 4, (-2), (-1)⟩, ⟨5, (-2), 1, 1⟩, ⟨6, (-1), 1, 0⟩], [⟨true, 5, 6, 4, 7⟩]⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨160, 80, 80, [⟨4, 2, (-1), 0⟩, ⟨6, (-1), 1, 0⟩], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨192, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨224, 16, 16, [⟨4, 1, 0, 0⟩], []⟩,
    ⟨240, 0, 0, [], []⟩]
  | 244 => [
    ⟨0, 244, 244, [⟨2, 1, (-1), 0⟩, ⟨4, 2, 0, (-1)⟩, ⟨5, (-2), 1, 1⟩], [⟨false, 2, 6, 4, 4⟩, ⟨false, 2, 7, 4, 5⟩]⟩,
    ⟨16, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨20, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨80, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨84, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨112, 0, 0, [], []⟩,
    ⟨116, 0, 0, [], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨148, 0, 0, [], []⟩,
    ⟨160, 84, 84, [⟨2, 1, (-1), 0⟩, ⟨4, 0, 1, 0⟩], [⟨false, 2, 6, 4, 4⟩]⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨212, 0, 0, [], []⟩,
    ⟨240, 0, 0, [], []⟩,
    ⟨244, 0, 0, [], []⟩]
  | 248 => [
    ⟨0, 248, 248, [⟨3, 2, (-1), (-1)⟩, ⟨4, 0, 0, 1⟩, ⟨6, (-1), 1, 0⟩], [⟨false, 3, 5, 4, 4⟩, ⟨false, 3, 7, 4, 6⟩]⟩,
    ⟨16, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨24, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨48, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨56, 192, 192, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], []⟩,
    ⟨80, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨112, 0, 0, [], []⟩,
    ⟨120, 0, 0, [], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨152, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨184, 0, 0, [], []⟩,
    ⟨192, 56, 56, [⟨3, 1, 0, (-1)⟩, ⟨4, 0, 0, 1⟩], [⟨false, 3, 5, 4, 4⟩]⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨216, 0, 0, [], []⟩,
    ⟨240, 0, 0, [], []⟩,
    ⟨248, 0, 0, [], []⟩]
  | 254 => [
    ⟨0, 254, 254, [⟨1, 2, (-2), (-1)⟩, ⟨2, (-1), 1, 1⟩, ⟨3, 0, 1, 0⟩], [⟨true, 2, 3, 1, 4⟩, ⟨false, 2, 6, 4, 4⟩, ⟨false, 3, 5, 4, 4⟩, ⟨false, 3, 7, 4, 6⟩]⟩,
    ⟨16, 0, 0, [], []⟩,
    ⟨18, 0, 0, [], []⟩,
    ⟨20, 0, 0, [], []⟩,
    ⟨22, 0, 0, [], []⟩,
    ⟨24, 0, 0, [], []⟩,
    ⟨26, 0, 0, [], []⟩,
    ⟨28, 0, 0, [], []⟩,
    ⟨30, 0, 0, [], []⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨50, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨54, 0, 0, [], []⟩,
    ⟨56, 0, 0, [], []⟩,
    ⟨58, 0, 0, [], []⟩,
    ⟨60, 0, 0, [], []⟩,
    ⟨62, 0, 0, [], []⟩,
    ⟨80, 0, 0, [], []⟩,
    ⟨82, 0, 0, [], []⟩,
    ⟨84, 0, 0, [], []⟩,
    ⟨86, 0, 0, [], []⟩,
    ⟨88, 0, 0, [], []⟩,
    ⟨90, 0, 0, [], []⟩,
    ⟨92, 0, 0, [], []⟩,
    ⟨94, 0, 0, [], []⟩,
    ⟨112, 0, 0, [], []⟩,
    ⟨114, 0, 0, [], []⟩,
    ⟨116, 0, 0, [], []⟩,
    ⟨118, 0, 0, [], []⟩,
    ⟨120, 0, 0, [], []⟩,
    ⟨122, 0, 0, [], []⟩,
    ⟨124, 0, 0, [], []⟩,
    ⟨126, 0, 0, [], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨146, 0, 0, [], []⟩,
    ⟨148, 0, 0, [], []⟩,
    ⟨150, 0, 0, [], []⟩,
    ⟨152, 0, 0, [], []⟩,
    ⟨154, 0, 0, [], []⟩,
    ⟨156, 0, 0, [], []⟩,
    ⟨158, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨178, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩,
    ⟨182, 0, 0, [], []⟩,
    ⟨184, 0, 0, [], []⟩,
    ⟨186, 0, 0, [], []⟩,
    ⟨188, 0, 0, [], []⟩,
    ⟨190, 0, 0, [], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨210, 0, 0, [], []⟩,
    ⟨212, 0, 0, [], []⟩,
    ⟨214, 0, 0, [], []⟩,
    ⟨216, 0, 0, [], []⟩,
    ⟨218, 0, 0, [], []⟩,
    ⟨220, 0, 0, [], []⟩,
    ⟨222, 0, 0, [], []⟩,
    ⟨240, 0, 0, [], []⟩,
    ⟨242, 0, 0, [], []⟩,
    ⟨244, 0, 0, [], []⟩,
    ⟨246, 0, 0, [], []⟩,
    ⟨248, 0, 0, [], []⟩,
    ⟨250, 0, 0, [], []⟩,
    ⟨252, 0, 0, [], []⟩,
    ⟨254, 0, 0, [], []⟩]
  | 256 => [
    ⟨0, 256, 256, [⟨8, 1, 0, 0⟩], []⟩,
    ⟨256, 0, 0, [], []⟩]
  | 288 => [
    ⟨0, 288, 288, [⟨5, 2, (-1), 0⟩, ⟨8, (-1), 1, 0⟩], []⟩,
    ⟨32, 256, 256, [⟨8, 1, 0, 0⟩], []⟩,
    ⟨256, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨288, 0, 0, [], []⟩]
  | 292 => [
    ⟨0, 292, 292, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], [⟨false, 2, 8, 5, 5⟩]⟩,
    ⟨32, 0, 0, [], []⟩,
    ⟨36, 0, 0, [], []⟩,
    ⟨288, 0, 0, [], []⟩,
    ⟨292, 0, 0, [], []⟩]
  | 384 => [
    ⟨0, 384, 384, [⟨7, 2, 0, (-1)⟩, ⟨8, (-1), 0, 1⟩], []⟩,
    ⟨128, 256, 256, [⟨8, 1, 0, 0⟩], []⟩,
    ⟨256, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨384, 0, 0, [], []⟩]
  | 416 => [
    ⟨0, 416, 416, [⟨5, 2, (-1), 0⟩, ⟨7, 2, 0, (-1)⟩, ⟨8, (-3), 1, 1⟩], []⟩,
    ⟨32, 384, 384, [⟨7, 2, 0, (-1)⟩, ⟨8, (-1), 0, 1⟩], []⟩,
    ⟨128, 288, 288, [⟨5, 2, (-1), 0⟩, ⟨8, (-1), 1, 0⟩], []⟩,
    ⟨160, 256, 256, [⟨8, 1, 0, 0⟩], []⟩,
    ⟨256, 160, 160, [⟨5, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨288, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨384, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨416, 0, 0, [], []⟩]
  | 432 => [
    ⟨0, 432, 432, [⟨4, 3, (-1), (-1)⟩, ⟨5, (-1), 0, 1⟩, ⟨7, (-1), 1, 0⟩], [⟨false, 4, 8, 5, 7⟩]⟩,
    ⟨32, 400, 432, [⟨4, 2, (-1), 0⟩, ⟨7, 0, 1, (-1)⟩, ⟨8, (-1), 0, 1⟩], [⟨true, 4, 8, 7, 5⟩]⟩,
    ⟨48, 384, 384, [⟨7, 2, 0, (-1)⟩, ⟨8, (-1), 0, 1⟩], []⟩,
    ⟨128, 304, 432, [⟨4, 2, 0, (-1)⟩, ⟨5, 0, (-1), 1⟩, ⟨8, (-1), 1, 0⟩], [⟨true, 4, 8, 5, 7⟩]⟩,
    ⟨144, 288, 288, [⟨5, 2, (-1), 0⟩, ⟨8, (-1), 1, 0⟩], []⟩,
    ⟨160, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨288, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨304, 128, 128, [⟨7, 1, 0, 0⟩], []⟩,
    ⟨384, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨400, 32, 32, [⟨5, 1, 0, 0⟩], []⟩,
    ⟨416, 0, 0, [], []⟩,
    ⟨432, 0, 0, [], []⟩]
  | 436 => [
    ⟨0, 436, 436, [⟨2, 1, (-1), 0⟩, ⟨4, 2, 0, (-1)⟩, ⟨5, (-2), 1, 1⟩], [⟨false, 2, 7, 4, 5⟩, ⟨false, 2, 8, 5, 5⟩]⟩,
    ⟨32, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨36, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨144, 292, 292, [⟨2, 1, (-1), 0⟩, ⟨5, 0, 1, 0⟩], [⟨false, 2, 8, 5, 5⟩]⟩,
    ⟨160, 0, 0, [], []⟩,
    ⟨164, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩,
    ⟨288, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨292, 144, 144, [⟨4, 2, (-1), 0⟩, ⟨7, (-1), 1, 0⟩], []⟩,
    ⟨304, 0, 0, [], []⟩,
    ⟨308, 0, 0, [], []⟩,
    ⟨416, 0, 0, [], []⟩,
    ⟨420, 0, 0, [], []⟩,
    ⟨432, 0, 0, [], []⟩,
    ⟨436, 0, 0, [], []⟩]
  | 448 => [
    ⟨0, 448, 448, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], [⟨false, 6, 8, 7, 7⟩]⟩,
    ⟨128, 0, 0, [], []⟩,
    ⟨192, 0, 0, [], []⟩,
    ⟨384, 0, 0, [], []⟩,
    ⟨448, 0, 0, [], []⟩]
  | 496 => [
    ⟨0, 496, 496, [⟨4, 4, (-2), (-1)⟩, ⟨5, (-2), 1, 1⟩, ⟨6, (-1), 1, 0⟩], [⟨true, 5, 6, 4, 7⟩, ⟨false, 6, 8, 7, 7⟩]⟩,
    ⟨48, 448, 448, [⟨6, 1, 0, (-1)⟩, ⟨7, 0, 0, 1⟩], [⟨false, 6, 8, 7, 7⟩]⟩,
    ⟨128, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨160, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨192, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨224, 0, 0, [], []⟩,
    ⟨240, 0, 0, [], []⟩,
    ⟨384, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨400, 0, 0, [], []⟩,
    ⟨416, 0, 0, [], []⟩,
    ⟨432, 0, 0, [], []⟩,
    ⟨448, 48, 48, [⟨4, 2, 0, (-1)⟩, ⟨5, (-1), 0, 1⟩], []⟩,
    ⟨464, 0, 0, [], []⟩,
    ⟨480, 0, 0, [], []⟩,
    ⟨496, 0, 0, [], []⟩]
  | 500 => [
    ⟨0, 500, 500, [⟨2, 1, (-1), 0⟩, ⟨4, 2, 0, (-1)⟩, ⟨5, (-2), 1, 1⟩], [⟨false, 2, 6, 4, 4⟩, ⟨false, 2, 7, 4, 5⟩, ⟨false, 2, 8, 5, 5⟩]⟩,
    ⟨48, 0, 0, [], []⟩,
    ⟨52, 0, 0, [], []⟩,
    ⟨144, 0, 0, [], []⟩,
    ⟨160, 0, 0, [], []⟩,
    ⟨176, 0, 0, [], []⟩,
    ⟨180, 0, 0, [], []⟩,
    ⟨208, 0, 0, [], []⟩,
    ⟨240, 0, 0, [], []⟩,
    ⟨244, 0, 0, [], []⟩,
    ⟨416, 0, 0, [], []⟩,
    ⟨432, 0, 0, [], []⟩,
    ⟨436, 0, 0, [], []⟩,
    ⟨496, 0, 0, [], []⟩,
    ⟨500, 0, 0, [], []⟩]
  | _ => []

/-- The basis weights are checked at every anchor, over the integers. -/
def weightsOK (c : Certificate) : Bool :=
  decide (c.terms.length ≤ 3) &&
  decide ((c.terms.map Term.point).Nodup) &&
  c.terms.all (fun t => has c.k t.point && !has c.mb t.point &&
    c.terms.all (fun v =>
      (v.c0 + v.c1 * (a t.point : Int) + v.c2 * (b t.point : Int)) ==
        (if t.point == v.point then 1 else 0)))

def stepOK (c : Certificate) (f : Nat) (t : Step) : Bool :=
  let (r,s) := bal t.p t.q
  subset (mask [t.p,t.q,t.r,t.s]) c.k &&
    ((r == t.r && s == t.s) || (s == t.r && r == t.s)) &&
    (if t.forward then
      has f t.p && has f t.q && has f t.r && !has c.mb t.r
    else
      has f t.p && has f t.r && has f t.s && !has c.mb t.r && !has c.mb t.s)

def replay (c : Certificate) : List Step → Nat → Option Nat
  | [], f => some f
  | t :: ts, f =>
    if stepOK c f t then
      replay c ts (f ||| bit (if t.forward then t.s else t.q))
    else none

def checkCase (h : Nat) (ms : List Nat) (c : Certificate) : Bool :=
  c.u == (ms.filter (fun m => m &&& c.mb == 0)).foldl (fun u m => u ||| m) 0 &&
  c.k == hull c.u && subset c.k h && subset c.u c.k && c.u &&& c.mb == 0 &&
  weightsOK c && replay c c.steps (mask (c.terms.map Term.point)) == some c.k

/-- Independently verify the list of admissible masks before using it. -/
def checkShape (h : Nat) : Bool :=
  let cs := cases h
  let ms := cs.map Certificate.mb
  (List.range 512).all (fun m => admissible h m == ms.contains m) &&
  cs.all (checkCase h ms)


def shapeMasks : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 16, 18, 20, 22, 24, 26, 27, 30, 31, 32, 36, 48, 52, 54, 56, 62, 64, 72, 73, 80, 84, 88, 90, 91, 94, 95, 128, 144, 146, 160, 176, 180, 182, 192, 208, 216, 218, 240, 244, 248, 254, 256, 288, 292, 384, 416, 432, 436, 448, 496, 500]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_coverage : (List.range 512).all (fun h => shapeOK h == shapeMasks.contains h) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed_is_hull_check : (List.range 512).all (fun h => !balancedClosed h || hull h == h) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_1_checked : checkShape 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_2_checked : checkShape 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_3_checked : checkShape 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_4_checked : checkShape 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_6_checked : checkShape 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_7_checked : checkShape 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_8_checked : checkShape 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_9_checked : checkShape 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_10_checked : checkShape 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_11_checked : checkShape 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_16_checked : checkShape 16 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_18_checked : checkShape 18 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_20_checked : checkShape 20 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_22_checked : checkShape 22 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_24_checked : checkShape 24 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_26_checked : checkShape 26 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_27_checked : checkShape 27 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_30_checked : checkShape 30 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_31_checked : checkShape 31 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_32_checked : checkShape 32 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_36_checked : checkShape 36 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_48_checked : checkShape 48 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_52_checked : checkShape 52 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_54_checked : checkShape 54 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_56_checked : checkShape 56 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_62_checked : checkShape 62 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_64_checked : checkShape 64 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_72_checked : checkShape 72 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_73_checked : checkShape 73 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_80_checked : checkShape 80 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_84_checked : checkShape 84 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_88_checked : checkShape 88 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_90_checked : checkShape 90 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_91_checked : checkShape 91 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_94_checked : checkShape 94 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_95_checked : checkShape 95 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_128_checked : checkShape 128 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_144_checked : checkShape 144 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_146_checked : checkShape 146 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_160_checked : checkShape 160 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_176_checked : checkShape 176 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_180_checked : checkShape 180 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_182_checked : checkShape 182 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_192_checked : checkShape 192 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_208_checked : checkShape 208 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_216_checked : checkShape 216 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_218_checked : checkShape 218 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_240_checked : checkShape 240 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_244_checked : checkShape 244 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_248_checked : checkShape 248 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_254_checked : checkShape 254 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_256_checked : checkShape 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_288_checked : checkShape 288 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_292_checked : checkShape 292 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_384_checked : checkShape 384 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_416_checked : checkShape 416 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_432_checked : checkShape 432 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_436_checked : checkShape 436 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_448_checked : checkShape 448 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_496_checked : checkShape 496 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_500_checked : checkShape 500 = true := by decide

/-- Dispatch to the individual kernel checks. -/
theorem checkShape_of_mem (h : Nat) (hm : h ∈ shapeMasks) : checkShape h = true := by
  simp only [shapeMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shape_1_checked
  · exact shape_2_checked
  · exact shape_3_checked
  · exact shape_4_checked
  · exact shape_6_checked
  · exact shape_7_checked
  · exact shape_8_checked
  · exact shape_9_checked
  · exact shape_10_checked
  · exact shape_11_checked
  · exact shape_16_checked
  · exact shape_18_checked
  · exact shape_20_checked
  · exact shape_22_checked
  · exact shape_24_checked
  · exact shape_26_checked
  · exact shape_27_checked
  · exact shape_30_checked
  · exact shape_31_checked
  · exact shape_32_checked
  · exact shape_36_checked
  · exact shape_48_checked
  · exact shape_52_checked
  · exact shape_54_checked
  · exact shape_56_checked
  · exact shape_62_checked
  · exact shape_64_checked
  · exact shape_72_checked
  · exact shape_73_checked
  · exact shape_80_checked
  · exact shape_84_checked
  · exact shape_88_checked
  · exact shape_90_checked
  · exact shape_91_checked
  · exact shape_94_checked
  · exact shape_95_checked
  · exact shape_128_checked
  · exact shape_144_checked
  · exact shape_146_checked
  · exact shape_160_checked
  · exact shape_176_checked
  · exact shape_180_checked
  · exact shape_182_checked
  · exact shape_192_checked
  · exact shape_208_checked
  · exact shape_216_checked
  · exact shape_218_checked
  · exact shape_240_checked
  · exact shape_244_checked
  · exact shape_248_checked
  · exact shape_254_checked
  · exact shape_256_checked
  · exact shape_288_checked
  · exact shape_292_checked
  · exact shape_384_checked
  · exact shape_416_checked
  · exact shape_432_checked
  · exact shape_436_checked
  · exact shape_448_checked
  · exact shape_496_checked
  · exact shape_500_checked

/-- Select the certificate with the given multiplicity mask. -/
def lookup (h mb : Nat) : Option Certificate := (cases h).find? (fun c => c.mb == mb)

end CongruencyTUProof.M06.Geometry
end -- M06_Geometry.lean


section -- Lean/Proofs/M06_Choose.lean
open Matrix CongruencyTU

namespace CongruencyTUProof.M06

inductive Cell where
  | out
  | single (r : ℕ)
  | multi
  deriving DecidableEq

noncomputable def cellOf (F : Form1) (ℓ u : Fin 3 → ℤ) (a b : Fin 3) : Cell := open Classical in
  if ((ℓ 1 + a, ℓ 2 + b) : ℤ × ℤ) ∈ F.narrowed ℓ u then
    if h : (F.pattern (ℓ 1 + a, ℓ 2 + b)).card = 1 then
      .single ((F.pattern (ℓ 1 + a, ℓ 2 + b)).min' (by
        exact Finset.card_pos.mp (by omega)))
    else .multi
  else .out

abbrev Output := (Fin 3 → ℤ) × (Fin 3 → ℤ) × ℤ × ℤ × ℤ

-- All point indices used by the geometry table are < 9. Modulo 3
-- makes these accessors total even for indices outside the table.
def atPoint (cells : Fin 3 → Fin 3 → Cell) (p : Nat) : Cell :=
  cells ⟨Geometry.a p % 3, Nat.mod_lt _ (by decide)⟩
        ⟨Geometry.b p, Nat.mod_lt _ (by decide)⟩

def supportMask (cells : Fin 3 → Fin 3 → Cell) : Nat :=
  Geometry.mask (Geometry.points.filter (fun p =>
    match atPoint cells p with
    | .out => false
    | _ => true))

def multiMask (cells : Fin 3 → Fin 3 → Cell) : Nat :=
  Geometry.mask (Geometry.points.filter (fun p =>
    match atPoint cells p with
    | .multi => true
    | _ => false))

def fallback : Output := (![1, 0, 0], ![0, 0, 0], 0, 0, 0)

/-- Evaluate precomputed integer interpolation weights. None if an anchor is
    not a singleton. The certificate has at most three terms. -/
def localCoeffs (cells : Fin 3 → Fin 3 → Cell) :
    List Geometry.Term → Option (ℤ × ℤ × ℤ)
  | [] => some (0, 0, 0)
  | t :: ts =>
    match atPoint cells t.point, localCoeffs cells ts with
    | .single r, some (v0, v1, v2) =>
      some (v0 + t.c0 * (r : ℤ), v1 + t.c1 * (r : ℤ), v2 + t.c2 * (r : ℤ))
    | _, _ => none

/-- The nonempty certificate hull, translated to the absolute grid. -/
def hullBounds (ℓ : Fin 3 → ℤ) (k : Nat) : (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
  (![ℓ 1 + ℓ 2 + (Geometry.lo Geometry.diag k : ℤ),
     ℓ 1 + (Geometry.lo Geometry.a k : ℤ),
     ℓ 2 + (Geometry.lo Geometry.b k : ℤ)],
   ![ℓ 1 + ℓ 2 + (Geometry.hi Geometry.diag k : ℤ),
     ℓ 1 + (Geometry.hi Geometry.a k : ℤ),
     ℓ 2 + (Geometry.hi Geometry.b k : ℤ)])

/-- Fixed-size lookup, interpolation, and translation; no residue search. -/
def choose (m : ℕ) (ℓ _u : Fin 3 → ℤ) (cells : Fin 3 → Fin 3 → Cell) : Output :=
  match Geometry.lookup (supportMask cells) (multiMask cells) with
  | none => fallback
  | some c =>
    if c.k = 0 then fallback else
      match localCoeffs cells c.terms with
      | none => fallback
      | some (v0, v1, v2) =>
        let (l', u') := hullBounds ℓ c.k
        (l', u', (v0 - v1 * ℓ 1 - v2 * ℓ 2) % (m : ℤ),
          v1 % (m : ℤ), v2 % (m : ℤ))

end CongruencyTUProof.M06
end -- M06_Choose.lean


section -- Lean/Proofs/M06_Transfer.lean
/-! # M06: balanced pairs and sum transfer (from the accepted M04, Lemma 57) -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

/-- The balanced pair of `p, q ∈ ℤ²`; matches `Geometry.bal` on grid offsets. -/
def intBal (p q : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let x := p.1 + q.1
  let y := p.2 + q.2
  if x % 2 = 1 ∧ y % 2 = 1 then ((x / 2, (y + 1) / 2), ((x + 1) / 2, y / 2))
  else ((x / 2, y / 2), ((x + 1) / 2, (y + 1) / 2))

theorem floor_half (u : ℤ) : ⌊((u : ℤ) : ℚ) / 2⌋ = u / 2 := by
  have h := Rat.floor_intCast_div_natCast u 2
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h; exact h

theorem ceil_half (u : ℤ) : ⌈((u : ℤ) : ℚ) / 2⌉ = -((-u) / 2) := by
  have h := Rat.ceil_intCast_div_natCast u 2
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h; exact h

theorem intBal_eq (p q : ℤ × ℤ) :
    intBal p q = if (p.1 + q.1) % 2 = 1 ∧ (p.2 + q.2) % 2 = 1 then
      (((p.1 + q.1) / 2, (p.2 + q.2 + 1) / 2), ((p.1 + q.1 + 1) / 2, (p.2 + q.2) / 2))
    else (((p.1 + q.1) / 2, (p.2 + q.2) / 2), ((p.1 + q.1 + 1) / 2, (p.2 + q.2 + 1) / 2)) := rfl

/-- Two points with the M04 floor/ceiling constraints form the balanced pair, in some order. -/
theorem balanced_unique {U V α₃ β₃ α₄ β₄ : ℤ}
    (hα : U = α₃ + α₄) (hβ : V = β₃ + β₄)
    (a3 : α₃ ≤ -((-U) / 2)) (a3' : U / 2 ≤ α₃) (a4 : α₄ ≤ -((-U) / 2)) (a4' : U / 2 ≤ α₄)
    (b3 : β₃ ≤ -((-V) / 2)) (b3' : V / 2 ≤ β₃) (b4 : β₄ ≤ -((-V) / 2)) (b4' : V / 2 ≤ β₄)
    (c3 : α₃ + β₃ ≤ -((-(U + V)) / 2)) (c3' : (U + V) / 2 ≤ α₃ + β₃)
    (c4 : α₄ + β₄ ≤ -((-(U + V)) / 2)) (c4' : (U + V) / 2 ≤ α₄ + β₄) :
    (if U % 2 = 1 ∧ V % 2 = 1 then
      (α₃ = U / 2 ∧ β₃ = (V + 1) / 2 ∧ α₄ = (U + 1) / 2 ∧ β₄ = V / 2) ∨
      (α₄ = U / 2 ∧ β₄ = (V + 1) / 2 ∧ α₃ = (U + 1) / 2 ∧ β₃ = V / 2)
    else
      (α₃ = U / 2 ∧ β₃ = V / 2 ∧ α₄ = (U + 1) / 2 ∧ β₄ = (V + 1) / 2) ∨
      (α₄ = U / 2 ∧ β₄ = V / 2 ∧ α₃ = (U + 1) / 2 ∧ β₃ = (V + 1) / 2)) := by
  rcases Int.emod_two_eq_zero_or_one U with hU | hU <;>
  rcases Int.emod_two_eq_zero_or_one V with hV | hV <;> simp only [hU, hV] <;> simp <;> omega

theorem relaxed_for_iff (F : Form1) (α β : ℤ) (xA : Fin F.nA → ℤ) (xB : Fin F.nB → ℤ) :
    (F.Relaxed xA xB ∧ F.For α β xA xB) ↔ (F.RelA α β xA ∧ F.RelB α β xB) := by
  unfold Form1.Relaxed Form1.For Form1.RelA Form1.RelB
  constructor
  · rintro ⟨⟨h1, h2⟩, hf, hh⟩
    refine ⟨⟨fun i => ?_, hh⟩, ⟨fun i => ?_, hf⟩⟩
    · have := h1 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf] at this ⊢
      linarith
    · have := h2 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hh] at this ⊢
      linarith
  · rintro ⟨⟨h1, hh⟩, ⟨h2, hf⟩⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, hf, hh⟩
    · have := h1 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf] at this ⊢
      linarith
    · have := h2 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hh] at this ⊢
      linarith

/-- **Sum transfer.** Solutions at `p` and `q` recombine into solutions at the balanced pair. -/
theorem transfer (F : Form1) (hF : F.Valid) {p q : ℤ × ℤ}
    {x₁A x₂A : Fin F.nA → ℤ} {x₁B x₂B : Fin F.nB → ℤ}
    (h₁A : F.RelA p.1 p.2 x₁A) (h₁B : F.RelB p.1 p.2 x₁B)
    (h₂A : F.RelA q.1 q.2 x₂A) (h₂B : F.RelB q.1 q.2 x₂B) :
    ∃ (y₁A y₂A : Fin F.nA → ℤ) (y₁B y₂B : Fin F.nB → ℤ),
      F.RelA (intBal p q).1.1 (intBal p q).1.2 y₁A ∧ F.RelB (intBal p q).1.1 (intBal p q).1.2 y₁B ∧
      F.RelA (intBal p q).2.1 (intBal p q).2.2 y₂A ∧ F.RelB (intBal p q).2.1 (intBal p q).2.2 y₂B ∧
      x₁A + x₂A = y₁A + y₂A ∧ x₁B + x₂B = y₁B + y₂B := by
  obtain ⟨r₁, f₁⟩ := (relaxed_for_iff F _ _ _ _).mpr ⟨h₁A, h₁B⟩
  obtain ⟨r₂, f₂⟩ := (relaxed_for_iff F _ _ _ _).mpr ⟨h₂A, h₂B⟩
  obtain ⟨α₃, β₃, α₄, β₄, x₃A, x₃B, x₄A, x₄B, r₃, f₃, r₄, f₄, eA, eB,
    ⟨a3', a3⟩, ⟨a4', a4⟩, ⟨b3', b3⟩, ⟨b4', b4⟩, ⟨c3', c3⟩, ⟨c4', c4⟩⟩ :=
    CongruencyTUProof.lemma57 F hF p.1 p.2 q.1 q.2 x₁A x₁B x₂A x₂B r₁ f₁ r₂ f₂
  simp only [floor_half, ceil_half] at a3' a3 a4' a4 b3' b3 b4' b4 c3' c3 c4' c4
  have hα : p.1 + q.1 = α₃ + α₄ := by
    have := congrArg (F.f ⬝ᵥ ·) eB
    simp only [dotProduct_add] at this
    rw [f₁.1, f₂.1, f₃.1, f₄.1] at this; exact this
  have hβ : p.2 + q.2 = β₃ + β₄ := by
    have := congrArg (F.h ⬝ᵥ ·) eA
    simp only [dotProduct_add] at this
    rw [f₁.2, f₂.2, f₃.2, f₄.2] at this; exact this
  obtain ⟨A₃, B₃⟩ := (relaxed_for_iff F _ _ _ _).mp ⟨r₃, f₃⟩
  obtain ⟨A₄, B₄⟩ := (relaxed_for_iff F _ _ _ _).mp ⟨r₄, f₄⟩
  have c3x : α₃ + β₃ ≤ -((-((p.1 + q.1) + (p.2 + q.2))) / 2) := by
    rw [show (p.1 + q.1) + (p.2 + q.2) = p.1 + p.2 + q.1 + q.2 by ring]; exact c3
  have c3x' : ((p.1 + q.1) + (p.2 + q.2)) / 2 ≤ α₃ + β₃ := by
    rw [show (p.1 + q.1) + (p.2 + q.2) = p.1 + p.2 + q.1 + q.2 by ring]; exact c3'
  have c4x : α₄ + β₄ ≤ -((-((p.1 + q.1) + (p.2 + q.2))) / 2) := by
    rw [show (p.1 + q.1) + (p.2 + q.2) = p.1 + p.2 + q.1 + q.2 by ring]; exact c4
  have c4x' : ((p.1 + q.1) + (p.2 + q.2)) / 2 ≤ α₄ + β₄ := by
    rw [show (p.1 + q.1) + (p.2 + q.2) = p.1 + p.2 + q.1 + q.2 by ring]; exact c4'
  have key := balanced_unique hα hβ a3 a3' a4 a4' b3 b3' b4 b4' c3x c3x' c4x c4x'
  rw [intBal_eq]
  split_ifs at key ⊢ with hc
  · rcases key with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · simp only; rw [← e1, ← e2, ← e3, ← e4]
      exact ⟨x₃A, x₄A, x₃B, x₄B, A₃, B₃, A₄, B₄, eA, eB⟩
    · simp only; rw [← e1, ← e2, ← e3, ← e4]
      exact ⟨x₄A, x₃A, x₄B, x₃B, A₄, B₄, A₃, B₃, by rw [eA, add_comm], by rw [eB, add_comm]⟩
  · rcases key with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · simp only; rw [← e1, ← e2, ← e3, ← e4]
      exact ⟨x₃A, x₄A, x₃B, x₄B, A₃, B₃, A₄, B₄, eA, eB⟩
    · simp only; rw [← e1, ← e2, ← e3, ← e4]
      exact ⟨x₄A, x₃A, x₄B, x₃B, A₄, B₄, A₃, B₃, by rw [eA, add_comm], by rw [eB, add_comm]⟩

/-- The balanced pair of two hexagon points lies in the hexagon. -/
theorem intBal_hexagon {ℓ u : Fin 3 → ℤ} {p q : ℤ × ℤ} (hp : p ∈ hexagon ℓ u)
    (hq : q ∈ hexagon ℓ u) : (intBal p q).1 ∈ hexagon ℓ u ∧ (intBal p q).2 ∈ hexagon ℓ u := by
  unfold hexagon at *
  simp only [Set.mem_ofPred_eq] at *
  rw [intBal_eq]
  split_ifs <;> simp only <;> omega

/-- The balanced pair of two narrowed points is narrowed. -/
theorem intBal_narrowed (F : Form1) (hF : F.Valid) {ℓ u : Fin 3 → ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ F.narrowed ℓ u) (hq : q ∈ F.narrowed ℓ u) :
    (intBal p q).1 ∈ F.narrowed ℓ u ∧ (intBal p q).2 ∈ F.narrowed ℓ u := by
  obtain ⟨⟨⟨x₁A, h₁A⟩, ⟨x₁B, h₁B⟩⟩, hp'⟩ := hp
  obtain ⟨⟨⟨x₂A, h₂A⟩, ⟨x₂B, h₂B⟩⟩, hq'⟩ := hq
  obtain ⟨y₁A, y₂A, y₁B, y₂B, a1, b1, a2, b2, -, -⟩ := transfer F hF h₁A h₁B h₂A h₂B
  obtain ⟨H1, H2⟩ := intBal_hexagon hp' hq'
  exact ⟨⟨⟨⟨y₁A, a1⟩, ⟨y₁B, b1⟩⟩, H1⟩, ⟨⟨⟨y₂A, a2⟩, ⟨y₂B, b2⟩⟩, H2⟩⟩

/-- A-residues and B-residues at a point, as integers (to be reduced mod `m`). -/
def AVal (F : Form1) (p : ℤ × ℤ) (z : ℤ) : Prop := ∃ xA, F.RelA p.1 p.2 xA ∧ F.γA ⬝ᵥ xA = z
def BVal (F : Form1) (p : ℤ × ℤ) (z : ℤ) : Prop := ∃ xB, F.RelB p.1 p.2 xB ∧ F.γB ⬝ᵥ xB = z

/-- Sum transfer for the B-values: needs A-witnesses at `p, q` (both in `Π`). -/
theorem transferB (F : Form1) (hF : F.Valid) {p q : ℤ × ℤ} (hp : p ∈ F.PiSet) (hq : q ∈ F.PiSet)
    {x y : ℤ} (hx : BVal F p x) (hy : BVal F q y) :
    ∃ z w, BVal F (intBal p q).1 z ∧ BVal F (intBal p q).2 w ∧ x + y = z + w := by
  obtain ⟨xB, hxB, rfl⟩ := hx
  obtain ⟨yB, hyB, rfl⟩ := hy
  obtain ⟨xA, hxA⟩ := hp.1
  obtain ⟨yA, hyA⟩ := hq.1
  obtain ⟨-, -, y₁B, y₂B, -, b1, -, b2, -, e⟩ := transfer F hF hxA hxB hyA hyB
  exact ⟨_, _, ⟨y₁B, b1, rfl⟩, ⟨y₂B, b2, rfl⟩, by rw [← dotProduct_add, e, dotProduct_add]⟩

/-- Sum transfer for the A-values: needs B-witnesses at `p, q`. -/
theorem transferA (F : Form1) (hF : F.Valid) {p q : ℤ × ℤ} (hp : p ∈ F.PiSet) (hq : q ∈ F.PiSet)
    {x y : ℤ} (hx : AVal F p x) (hy : AVal F q y) :
    ∃ z w, AVal F (intBal p q).1 z ∧ AVal F (intBal p q).2 w ∧ x + y = z + w := by
  obtain ⟨xA, hxA, rfl⟩ := hx
  obtain ⟨yA, hyA, rfl⟩ := hy
  obtain ⟨xB, hxB⟩ := hp.2
  obtain ⟨yB, hyB⟩ := hq.2
  obtain ⟨y₁A, y₂A, -, -, a1, -, a2, -, e, -⟩ := transfer F hF hxA hxB hyA hyB
  exact ⟨_, _, ⟨y₁A, a1, rfl⟩, ⟨y₂A, a2, rfl⟩, by rw [← dotProduct_add, e, dotProduct_add]⟩

end CongruencyTUProof.M06
end -- M06_Transfer.lean


section -- Lean/Proofs/M06_Bits.lean
/-! # M06: semantics of the Boolean geometry checker (bitmasks, hull, balanced pairs) -/

set_option autoImplicit false

namespace CongruencyTUProof.M06.Geometry

theorem has_eq (m p : Nat) : has m p = m.testBit p := by
  unfold has bit
  cases h : m.testBit p
  · have : m &&& 2 ^ p = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases e : p = i
      · subst e; simp [h]
      · simp [e]
    simp [this]
  · have : (m &&& 2 ^ p).testBit p = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow, h]; simp
    have hne : m &&& 2 ^ p ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at this; exact absurd this (by simp)
    simp [hne]

theorem subset_iff (m n : Nat) : subset m n = true ↔ ∀ i, m.testBit i = true → n.testBit i = true := by
  unfold subset
  simp only [beq_iff_eq]
  constructor
  · intro h i hi
    have := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_and, hi] at this
    simpa using this
  · intro h
    exact Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and]
      cases hm : m.testBit i
      · simp
      · simp [h i hm]

theorem and_eq_zero_iff (m n : Nat) : m &&& n = 0 ↔ ∀ i, m.testBit i = true → n.testBit i = false := by
  constructor
  · intro h i hi
    have := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_and, hi, Nat.zero_testBit, Bool.true_and] at this
    exact this
  · intro h
    exact Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hm : m.testBit i
      · simp
      · simp [h i hm]

theorem foldl_bit_testBit (ps : List Nat) (acc i : Nat) :
    (ps.foldl (fun m p => m ||| bit p) acc).testBit i = (acc.testBit i || decide (i ∈ ps)) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, bit, Nat.testBit_two_pow]
    by_cases e : p = i
    · subst e; simp
    · simp [e, Ne.symm e]

theorem mask_testBit (ps : List Nat) (i : Nat) : (mask ps).testBit i = decide (i ∈ ps) := by
  unfold mask; rw [foldl_bit_testBit]; simp

theorem foldl_or_testBit (ms : List Nat) (acc i : Nat) :
    (ms.foldl (fun u m => u ||| m) acc).testBit i = (acc.testBit i || ms.any (fun m => m.testBit i)) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih => rw [List.foldl_cons, ih, Nat.testBit_or]; simp [Bool.or_assoc]

/-! ## Grid coordinates -/

theorem a_lt {p : Nat} (hp : p < 9) : a p < 3 := by unfold a; omega
theorem b_lt (p : Nat) : b p < 3 := by unfold b; omega
theorem pt_eq {p : Nat} : 3 * a p + b p = p := by unfold a b; omega

theorem a_mk {i j : Nat} (hj : j < 3) : a (3 * i + j) = i := by unfold a; omega
theorem b_mk {i j : Nat} (hj : j < 3) : b (3 * i + j) = j := by unfold b; omega

/-- `bal` preserves coordinate sums and is given by halves. -/
theorem bal_spec {p q : Nat} (hp : p < 9) (hq : q < 9) :
    let x := a p + a q
    let y := b p + b q
    (if x % 2 = 1 ∧ y % 2 = 1 then
      a (bal p q).1 = x / 2 ∧ b (bal p q).1 = (y + 1) / 2 ∧
      a (bal p q).2 = (x + 1) / 2 ∧ b (bal p q).2 = y / 2
    else
      a (bal p q).1 = x / 2 ∧ b (bal p q).1 = y / 2 ∧
      a (bal p q).2 = (x + 1) / 2 ∧ b (bal p q).2 = (y + 1) / 2) ∧
    (bal p q).1 < 9 ∧ (bal p q).2 < 9 := by
  have ha := a_lt hp; have hb := b_lt p; have ha' := a_lt hq; have hb' := b_lt q
  by_cases h : (a p + a q) % 2 = 1 ∧ (b p + b q) % 2 = 1
  · have hb : ((a p + a q) % 2 == 1 && (b p + b q) % 2 == 1) = true := by simp [h.1, h.2]
    simp only [bal, hb, if_true, if_pos h]
    refine ⟨⟨a_mk ?_, b_mk ?_, a_mk ?_, b_mk ?_⟩, ?_, ?_⟩ <;> omega
  · have hb : ((a p + a q) % 2 == 1 && (b p + b q) % 2 == 1) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    simp only [bal, hb, if_neg h, Bool.false_eq_true, if_false]
    refine ⟨⟨a_mk ?_, b_mk ?_, a_mk ?_, b_mk ?_⟩, ?_, ?_⟩ <;> omega

/-! ## Hull -/

theorem members_mem {m p : Nat} : p ∈ members m ↔ p < 9 ∧ m.testBit p = true := by
  unfold members points; simp [has_eq]

theorem lo_le {f : Nat → Nat} {m p : Nat} (hp : p ∈ members m) : lo f m ≤ f p := by
  unfold lo
  suffices ∀ (l : List Nat) (acc : Nat), p ∈ l → l.foldl (fun n q => min n (f q)) acc ≤ f p from
    this _ _ hp
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro acc h
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · suffices ∀ (l : List Nat) (acc : Nat), l.foldl (fun n q => min n (f q)) acc ≤ acc from
        (this l _).trans (Nat.min_le_right _ _)
      intro l; induction l with
      | nil => intro; simp
      | cons y l ih' => intro acc; rw [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
    · exact ih _ h

theorem le_hi {f : Nat → Nat} {m p : Nat} (hp : p ∈ members m) : f p ≤ hi f m := by
  unfold hi
  suffices ∀ (l : List Nat) (acc : Nat), p ∈ l → f p ≤ l.foldl (fun n q => max n (f q)) acc from
    this _ _ hp
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro acc h
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · suffices ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl (fun n q => max n (f q)) acc from
        (Nat.le_max_right _ _).trans (this l _)
      intro l; induction l with
      | nil => intro; simp
      | cons y l ih' => intro acc; rw [List.foldl_cons]; exact (Nat.le_max_left _ _).trans (ih' _)
    · exact ih _ h

theorem hi_le {f : Nat → Nat} {m c : Nat} (h : ∀ p ∈ members m, f p ≤ c) : hi f m ≤ c := by
  unfold hi
  suffices ∀ (l : List Nat) (acc : Nat), acc ≤ c → (∀ p ∈ l, f p ≤ c) →
      l.foldl (fun n q => max n (f q)) acc ≤ c from this _ 0 (Nat.zero_le _) h
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons x l ih =>
    intro acc hacc hl
    rw [List.foldl_cons]
    exact ih _ (max_le hacc (hl x (by simp))) (fun p hp => hl p (by simp [hp]))

/-- Membership in the hull of a nonzero mask. -/
theorem hull_testBit {m p : Nat} (hm : m ≠ 0) :
    (hull m).testBit p = true ↔ p < 9 ∧ lo a m ≤ a p ∧ a p ≤ hi a m ∧ lo b m ≤ b p ∧ b p ≤ hi b m ∧
      lo diag m ≤ diag p ∧ diag p ≤ hi diag m := by
  unfold hull
  simp only [beq_iff_eq, hm, if_false, mask_testBit, decide_eq_true_eq, List.mem_filter, points,
    List.mem_range]

set_option maxRecDepth 100000 in
theorem hull_idem_check : (List.range 512).all (fun u => hull (hull u) == hull u) = true := by decide

theorem hull_idem {u : Nat} (hu : u < 512) : hull (hull u) = hull u := by
  have := List.all_eq_true.mp hull_idem_check u (List.mem_range.mpr hu)
  simpa using this

end CongruencyTUProof.M06.Geometry
end -- M06_Bits.lean


section -- Lean/Proofs/M06_Forcing.lean
namespace CongruencyTUProof.M06.Forcing

/-- Abstract sum-transfer interface: residue membership is a predicate to
    avoid requiring any finset/pointwise-addition API in these lemmas. -/
def Transfer {P G : Type*} [Add G] (B : P → G → Prop) (p q r s : P) : Prop :=
  ∀ x y, B p x → B q y → ∃ z w, B r z ∧ B s w ∧ x + y = z + w

section
variable {P G : Type*} [AddCommGroup G]
variable {B : P → G → Prop} {f : P → G} {p q r s : P}

/-- A forward step requires the *known* balanced summand to be a singleton.
    The newly forced cell may be multi. -/
theorem forward (ht : Transfer B p q r s)
    (hf : f p + f q = f r + f s)
    (hp : B p (f p)) (hq : B q (f q))
    (hr : ∀ z, B r z → z = f r) : B s (f s) := by
  obtain ⟨z, w, hz, hw, he⟩ := ht (f p) (f q) hp hq
  rw [hr z hz, hf] at he
  have hw' : f s = w := add_left_cancel he
  rwa [hw']

/-- Backward propagation actually proves uniqueness at the target. -/
theorem backward_unique (ht : Transfer B p q r s)
    (hf : f p + f q = f r + f s)
    (hp : B p (f p))
    (hr : ∀ z, B r z → z = f r)
    (hs : ∀ w, B s w → w = f s) : ∀ y, B q y → y = f q := by
  intro y hy
  obtain ⟨z, w, hz, hw, he⟩ := ht (f p) y hp hy
  rw [hr z hz, hs w hw, ← hf] at he
  exact add_left_cancel he

theorem backward (ht : Transfer B p q r s)
    (hf : f p + f q = f r + f s)
    (hp : B p (f p))
    (hr : ∀ z, B r z → z = f r)
    (hs : ∀ w, B s w → w = f s)
    (hq : ∃ y, B q y) : B q (f q) := by
  obtain ⟨y, hy⟩ := hq
  have he := backward_unique ht hf hp hr hs y hy
  rwa [← he]

/-- Multiplicity cannot disappear from both balanced summands. This is
    cancellation only; Cauchy–Davenport is unnecessary here. -/
theorem multiplicity (ht : Transfer B p q r s)
    (hp : ∃ x x', B p x ∧ B p x' ∧ x ≠ x')
    (hq : ∃ y, B q y)
    (hr : ∀ z z', B r z → B r z' → z = z')
    (hs : ∀ w w', B s w → B s w' → w = w') : False := by
  obtain ⟨x, x', hx, hx', hn⟩ := hp
  obtain ⟨y, hy⟩ := hq
  obtain ⟨z, w, hz, hw, he⟩ := ht x y hx hy
  obtain ⟨z', w', hz', hw', he'⟩ := ht x' y hx' hy
  rw [hr z z' hz hz', hs w w' hw hw', ← he'] at he
  exact hn (add_right_cancel he)

end
end CongruencyTUProof.M06.Forcing
end -- M06_Forcing.lean


section -- Lean/Proofs/M06_Main1.lean
/-! # M06 bridge, stage 1: grid, cells, residues -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

open Geometry (a b has)

/-- Grid offset `p < 9` as a point of `ℤ²`. -/
def pt (ℓ : Fin 3 → ℤ) (p : ℕ) : ℤ × ℤ := (ℓ 1 + (Geometry.a p : ℤ), ℓ 2 + (Geometry.b p : ℤ))

/-- `cellOf` at an arbitrary point. -/
noncomputable def cellAt (F : Form1) (ℓ u : Fin 3 → ℤ) (q : ℤ × ℤ) : Cell := open Classical in
  if q ∈ F.narrowed ℓ u then
    if h : (F.pattern q).card = 1 then
      .single ((F.pattern q).min' (Finset.card_pos.mp (by omega)))
    else .multi
  else .out

theorem atPoint_eq (F : Form1) (ℓ u : Fin 3 → ℤ) {p : ℕ} (hp : p < 9) :
    atPoint (cellOf F ℓ u) p = cellAt F ℓ u (pt ℓ p) := by
  have h3 : Geometry.a p % 3 = Geometry.a p := Nat.mod_eq_of_lt (Geometry.a_lt hp)
  unfold atPoint cellOf cellAt pt
  have e : (((Geometry.a p % 3 : ℕ)) : ℤ) = (Geometry.a p : ℤ) := by rw [h3]
  simp only [h3]
  split_ifs with c1 c2 c3 c4 c5 <;> simp only [e] at * <;> first | rfl | contradiction

theorem widths (F : Form1) (ℓ u : Fin 3 → ℤ) (hF : F.Valid) (hR : F.m - 2 ≤ F.R.card)
    (h16 : F.Lemma16Bounds ℓ u) (i : Fin 3) : u i - ℓ i ≤ 2 := by
  have := h16.1 i
  have hm := hF.2.2.1
  omega

/-- Every point of the hexagon `ℓ u` (widths ≤ 2) is a grid point. -/
theorem hexagon_grid {ℓ u : Fin 3 → ℤ} (hw : ∀ i, u i - ℓ i ≤ 2) {q : ℤ × ℤ}
    (hq : q ∈ hexagon ℓ u) : ∃ p < 9, q = pt ℓ p := by
  obtain ⟨-, -, h1, h1', h2, h2'⟩ := hq
  have w1 := hw 1; have w2 := hw 2
  refine ⟨3 * (q.1 - ℓ 1).toNat + (q.2 - ℓ 2).toNat, by omega, ?_⟩
  unfold pt
  rw [Geometry.a_mk (by omega), Geometry.b_mk (by omega)]
  ext <;> simp <;> omega

/-! ## Residues -/

/-- B-residues at a point, in `ZMod m`. -/
def Bres (F : Form1) (q : ℤ × ℤ) (z : ZMod F.m) : Prop :=
  ∃ xB, F.RelB q.1 q.2 xB ∧ ((F.γB ⬝ᵥ xB : ℤ) : ZMod F.m) = z

/-- A-residues at a point, in `ZMod m`. -/
def Ares (F : Form1) (q : ℤ × ℤ) (z : ZMod F.m) : Prop :=
  ∃ xA, F.RelA q.1 q.2 xA ∧ ((F.γA ⬝ᵥ xA : ℤ) : ZMod F.m) = z

theorem mem_pattern (F : Form1) (hm : 0 < F.m) (q : ℤ × ℤ) (r : ℕ) :
    r ∈ F.pattern q ↔ r < F.m ∧ Bres F q (r : ZMod F.m) := by
  unfold Form1.pattern Bres
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, xB, h, e⟩
    exact ⟨hr, xB, h, by rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]; exact e⟩
  · rintro ⟨hr, xB, h, e⟩
    exact ⟨hr, xB, h, by rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff] at e; exact e⟩

/-- The residue `z` of `ZMod m` as an element of `{0,…,m-1}`. -/
theorem val_mem_pattern (F : Form1) (hm : 0 < F.m) {q : ℤ × ℤ} {z : ZMod F.m} (hz : Bres F q z) :
    z.val ∈ F.pattern q := by
  have : NeZero F.m := ⟨by omega⟩
  rw [mem_pattern F hm]
  exact ⟨ZMod.val_lt z, by rwa [ZMod.natCast_zmod_val]⟩

theorem Bres_of_mem (F : Form1) (hm : 0 < F.m) {q : ℤ × ℤ} {r : ℕ} (hr : r ∈ F.pattern q) :
    Bres F q (r : ZMod F.m) := ((mem_pattern F hm q r).mp hr).2

/-- A pattern of card one determines the residue. -/
theorem Bres_unique (F : Form1) (hm : 0 < F.m) {q : ℤ × ℤ} (h1 : (F.pattern q).card = 1)
    {z w : ZMod F.m} (hz : Bres F q z) (hw : Bres F q w) : z = w := by
  have : NeZero F.m := ⟨by omega⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
  have e1 := val_mem_pattern F hm hz
  have e2 := val_mem_pattern F hm hw
  rw [hr, Finset.mem_singleton] at e1 e2
  exact ZMod.val_injective _ (e1.trans e2.symm)

/-- A pattern of card at least two has two distinct residues. -/
theorem Bres_two (F : Form1) (hm : 0 < F.m) {q : ℤ × ℤ} (h2 : 2 ≤ (F.pattern q).card) :
    ∃ z w, Bres F q z ∧ Bres F q w ∧ z ≠ w := by
  have : NeZero F.m := ⟨by omega⟩
  obtain ⟨r, hr, s, hs, hne⟩ := Finset.one_lt_card.mp h2
  refine ⟨r, s, Bres_of_mem F hm hr, Bres_of_mem F hm hs, fun e => hne ?_⟩
  have hr' := ((mem_pattern F hm q r).mp hr).1
  have hs' := ((mem_pattern F hm q s).mp hs).1
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt hr', ZMod.val_natCast_of_lt hs'] at this

/-- On `Π` the pattern is nonempty. -/
theorem pattern_nonempty (F : Form1) (hm : 0 < F.m) {q : ℤ × ℤ} (hq : q ∈ F.PiSet) :
    (F.pattern q).Nonempty := by
  obtain ⟨xB, hxB⟩ := hq.2
  exact ⟨_, val_mem_pattern F hm (z := ((F.γB ⬝ᵥ xB : ℤ) : ZMod F.m)) ⟨xB, hxB, rfl⟩⟩

end CongruencyTUProof.M06
end -- M06_Main1.lean


section -- Lean/Proofs/M06_Main2.lean
/-! # M06 bridge, stage 2: masks of the actual pattern, shape and admissibility -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

open Geometry (a b has)

theorem Geometry.lo_ge {f : ℕ → ℕ} {m c : ℕ} (hc : c ≤ 4) (h : ∀ p ∈ Geometry.members m, c ≤ f p) :
    c ≤ Geometry.lo f m := by
  unfold Geometry.lo
  suffices ∀ (l : List ℕ) (acc : ℕ), c ≤ acc → (∀ p ∈ l, c ≤ f p) →
      c ≤ l.foldl (fun n q => min n (f q)) acc from this _ 4 hc h
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons x l ih =>
    intro acc hacc hl
    rw [List.foldl_cons]
    exact ih _ (le_min hacc (hl x (by simp))) (fun p hp => hl p (by simp [hp]))

section
variable (F : Form1) (ℓ u : Fin 3 → ℤ)

theorem support_testBit (p : ℕ) :
    (supportMask (cellOf F ℓ u)).testBit p = true ↔ p < 9 ∧ pt ℓ p ∈ F.narrowed ℓ u := by
  unfold supportMask
  rw [Geometry.mask_testBit]
  simp only [decide_eq_true_eq, List.mem_filter, Geometry.points, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rw [atPoint_eq F ℓ u hp] at h
    unfold cellAt at h
    split_ifs at h with h1 <;> simp_all
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rw [atPoint_eq F ℓ u hp]
    unfold cellAt
    split_ifs <;> simp_all

theorem multi_testBit (p : ℕ) :
    (multiMask (cellOf F ℓ u)).testBit p = true ↔
      p < 9 ∧ pt ℓ p ∈ F.narrowed ℓ u ∧ (F.pattern (pt ℓ p)).card ≠ 1 := by
  unfold multiMask
  rw [Geometry.mask_testBit]
  simp only [decide_eq_true_eq, List.mem_filter, Geometry.points, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rw [atPoint_eq F ℓ u hp] at h
    unfold cellAt at h
    split_ifs at h with h1 h2 <;> simp_all
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp, ?_⟩
    rw [atPoint_eq F ℓ u hp]
    unfold cellAt
    split_ifs <;> simp_all

end

/-- Grid balanced pairs are integer balanced pairs. -/
theorem pt_bal (ℓ : Fin 3 → ℤ) {p q : ℕ} (hp : p < 9) (hq : q < 9) :
    pt ℓ (Geometry.bal p q).1 = (intBal (pt ℓ p) (pt ℓ q)).1 ∧
    pt ℓ (Geometry.bal p q).2 = (intBal (pt ℓ p) (pt ℓ q)).2 := by
  obtain ⟨h, -, -⟩ := Geometry.bal_spec hp hq
  have ha := Geometry.a_lt hp; have ha' := Geometry.a_lt hq
  have hb := Geometry.b_lt p; have hb' := Geometry.b_lt q
  rw [intBal_eq]
  unfold pt
  simp only
  generalize Geometry.a (Geometry.bal p q).1 = A1 at h ⊢
  generalize Geometry.a (Geometry.bal p q).2 = A2 at h ⊢
  generalize Geometry.b (Geometry.bal p q).1 = B1 at h ⊢
  generalize Geometry.b (Geometry.bal p q).2 = B2 at h ⊢
  generalize Geometry.a p = x1 at *
  generalize Geometry.a q = x2 at *
  generalize Geometry.b p = y1 at *
  generalize Geometry.b q = y2 at *
  split_ifs at h ⊢ with c1 c2 c2
  · obtain ⟨e1, e2, e3, e4⟩ := h
    subst e1 e2 e3 e4
    simp only [Prod.mk.injEq]; omega
  · omega
  · omega
  · obtain ⟨e1, e2, e3, e4⟩ := h
    subst e1 e2 e3 e4
    simp only [Prod.mk.injEq]; omega

theorem intBal_comm (p q : ℤ × ℤ) : intBal q p = intBal p q := by
  rw [intBal_eq, intBal_eq, add_comm q.1, add_comm q.2]

/-- Sum transfer for `Bres`. -/
theorem transfer_Bres (F : Form1) (hF : F.Valid) {p q : ℤ × ℤ} (hp : p ∈ F.PiSet) (hq : q ∈ F.PiSet) :
    Forcing.Transfer (Bres F) p q (intBal p q).1 (intBal p q).2 := by
  intro x y hx hy
  obtain ⟨xB, hxB, rfl⟩ := hx
  obtain ⟨yB, hyB, rfl⟩ := hy
  obtain ⟨xA, hxA⟩ := hp.1
  obtain ⟨yA, hyA⟩ := hq.1
  obtain ⟨-, -, y₁B, y₂B, -, b1, -, b2, -, e⟩ := transfer F hF hxA hxB hyA hyB
  refine ⟨_, _, ⟨y₁B, b1, rfl⟩, ⟨y₂B, b2, rfl⟩, ?_⟩
  rw [← Int.cast_add, ← Int.cast_add, ← dotProduct_add, ← dotProduct_add, e]

/-- Sum transfer for `Ares`. -/
theorem transfer_Ares (F : Form1) (hF : F.Valid) {p q : ℤ × ℤ} (hp : p ∈ F.PiSet) (hq : q ∈ F.PiSet) :
    Forcing.Transfer (Ares F) p q (intBal p q).1 (intBal p q).2 := by
  intro x y hx hy
  obtain ⟨xA, hxA, rfl⟩ := hx
  obtain ⟨yA, hyA, rfl⟩ := hy
  obtain ⟨xB, hxB⟩ := hp.2
  obtain ⟨yB, hyB⟩ := hq.2
  obtain ⟨y₁A, y₂A, -, -, a1, -, a2, -, e, -⟩ := transfer F hF hxA hxB hyA hyB
  refine ⟨_, _, ⟨y₁A, a1, rfl⟩, ⟨y₂A, a2, rfl⟩, ?_⟩
  rw [← Int.cast_add, ← Int.cast_add, ← dotProduct_add, ← dotProduct_add, e]

end CongruencyTUProof.M06
end -- M06_Main2.lean


section -- Lean/Proofs/M06_Main3.lean
/-! # M06 bridge, stage 3: Boolean admissibility/closure, the shape of `H`, the certified case -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

open Geometry (a b has)

namespace Geometry

theorem lt_512 {m : ℕ} (h : ∀ p, m.testBit p = true → p < 9) : m < 512 := by
  have := Nat.lt_pow_two_of_testBit (n := 9) m (fun i hi => by
    cases e : m.testBit i
    · rfl
    · exact absurd (h i e) (by omega))
  simpa using this

theorem admissible_of {h m : ℕ} (hs : ∀ p, m.testBit p = true → h.testBit p = true)
    (prop : ∀ p q, p < 9 → q < 9 → h.testBit p = true → h.testBit q = true →
      (m.testBit p = true ∨ m.testBit q = true) →
      m.testBit (bal p q).1 = true ∨ m.testBit (bal p q).2 = true) :
    admissible h m = true := by
  unfold admissible allPairs points
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, has_eq]
  refine ⟨(subset_iff _ _).mpr hs, fun p hp q hq => ?_⟩
  have := prop p q hp hq
  revert this
  cases h.testBit p <;> cases h.testBit q <;> cases m.testBit p <;> cases m.testBit q <;>
    cases m.testBit (bal p q).1 <;> cases m.testBit (bal p q).2 <;> simp

theorem admissible_mono {h m : ℕ} (hadm : admissible h m = true) {p q : ℕ} (hp : p < 9) (hq : q < 9)
    (hh : h.testBit p = true) (hh' : h.testBit q = true) (hm : m.testBit p = true ∨ m.testBit q = true) :
    m.testBit (bal p q).1 = true ∨ m.testBit (bal p q).2 = true := by
  unfold admissible allPairs points at hadm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, has_eq] at hadm
  have := hadm.2 p hp q hq
  revert this
  rcases hm with hm | hm <;> simp [hh, hh', hm]

theorem admissible_subset {h m : ℕ} (hadm : admissible h m = true) :
    ∀ p, m.testBit p = true → h.testBit p = true := by
  unfold admissible at hadm
  simp only [Bool.and_eq_true] at hadm
  exact (subset_iff _ _).mp hadm.1

theorem balancedClosed_of {h : ℕ}
    (prop : ∀ p q, p < 9 → q < 9 → h.testBit p = true → h.testBit q = true →
      h.testBit (bal p q).1 = true ∧ h.testBit (bal p q).2 = true) :
    balancedClosed h = true := by
  unfold balancedClosed allPairs points
  simp only [List.all_eq_true, List.mem_range, has_eq]
  intro p hp q hq
  have := prop p q hp hq
  revert this
  cases h.testBit p <;> cases h.testBit q <;>
    cases h.testBit (bal p q).1 <;> cases h.testBit (bal p q).2 <;> simp

end Geometry

section
variable (F : Form1) (ℓ u : Fin 3 → ℤ)

/-- The support mask `H` and multiplicity mask `M_B` of the actual pattern. -/
noncomputable abbrev Hm : ℕ := supportMask (cellOf F ℓ u)
noncomputable abbrev MBm : ℕ := multiMask (cellOf F ℓ u)

theorem H_lt (p : ℕ) (h : (Hm F ℓ u).testBit p = true) : p < 9 :=
  ((support_testBit F ℓ u p).mp h).1

theorem MB_sub (p : ℕ) (h : (MBm F ℓ u).testBit p = true) : (Hm F ℓ u).testBit p = true := by
  obtain ⟨hp, hn, -⟩ := (multi_testBit F ℓ u p).mp h
  exact (support_testBit F ℓ u p).mpr ⟨hp, hn⟩

variable {F ℓ u}

theorem bal_narrowed (hF : F.Valid) {p q : ℕ} (hp : p < 9) (hq : q < 9)
    (h1 : pt ℓ p ∈ F.narrowed ℓ u) (h2 : pt ℓ q ∈ F.narrowed ℓ u) :
    pt ℓ (Geometry.bal p q).1 ∈ F.narrowed ℓ u ∧ pt ℓ (Geometry.bal p q).2 ∈ F.narrowed ℓ u := by
  obtain ⟨e1, e2⟩ := pt_bal ℓ hp hq
  rw [e1, e2]
  exact intBal_narrowed F hF h1 h2

/-- Multiplicity of B-residues propagates along balanced pairs. -/
theorem multB_false (hF : F.Valid) {P Q : ℤ × ℤ} (hP : P ∈ F.narrowed ℓ u) (hQ : Q ∈ F.narrowed ℓ u)
    (h2 : 2 ≤ (F.pattern P).card) (hr : (F.pattern (intBal P Q).1).card = 1)
    (hs : (F.pattern (intBal P Q).2).card = 1) : False := by
  have hm := hF.2.2.1
  obtain ⟨y, hy⟩ := pattern_nonempty F hm hQ.1
  exact Forcing.multiplicity (transfer_Bres F hF hP.1 hQ.1) (Bres_two F hm h2)
    ⟨_, Bres_of_mem F hm hy⟩ (fun z z' h h' => Bres_unique F hm hr h h')
    (fun z z' h h' => Bres_unique F hm hs h h')

theorem MB_admissible (hF : F.Valid) : Geometry.admissible (Hm F ℓ u) (MBm F ℓ u) = true := by
  have hm := hF.2.2.1
  refine Geometry.admissible_of (MB_sub F ℓ u) fun p q hp hq hHp hHq hM => ?_
  rw [support_testBit] at hHp hHq
  obtain ⟨hr9, hs9⟩ := (Geometry.bal_spec hp hq).2
  obtain ⟨nr, ns⟩ := bal_narrowed hF hp hq hHp.2 hHq.2
  by_contra hcon
  simp only [not_or, Bool.not_eq_true] at hcon
  have card1 : ∀ x, x < 9 → pt ℓ x ∈ F.narrowed ℓ u → (MBm F ℓ u).testBit x = false →
      (F.pattern (pt ℓ x)).card = 1 := fun x hx hn hb => by
    by_contra hc
    have := (multi_testBit F ℓ u x).mpr ⟨hx, hn, hc⟩
    rw [hb] at this; exact absurd this (by simp)
  have cr := card1 _ hr9 nr hcon.1
  have cs := card1 _ hs9 ns hcon.2
  obtain ⟨e1, e2⟩ := pt_bal ℓ hp hq
  rw [e1] at cr; rw [e2] at cs
  have two : ∀ x, (MBm F ℓ u).testBit x = true → 2 ≤ (F.pattern (pt ℓ x)).card := fun x hx => by
    obtain ⟨-, hn, hc⟩ := (multi_testBit F ℓ u x).mp hx
    have := (pattern_nonempty F hm hn.1).card_pos
    omega
  rcases hM with hM | hM
  · exact multB_false hF hHp.2 hHq.2 (two p hM) cr cs
  · rw [← intBal_comm] at cr cs
    exact multB_false hF hHq.2 hHp.2 (two q hM) cr cs

theorem H_shape (hF : F.Valid) (hw : ∀ i, u i - ℓ i ≤ 2) {p₀ : ℕ} (hp₀ : p₀ < 9)
    (hn₀ : pt ℓ p₀ ∈ F.narrowed ℓ u) : Geometry.shapeOK (Hm F ℓ u) = true := by
  unfold Geometry.shapeOK
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  refine ⟨⟨fun h0 => ?_, ?_⟩, ?_⟩
  · have := (support_testBit F ℓ u p₀).mpr ⟨hp₀, hn₀⟩
    unfold Hm at h0
    rw [h0, Nat.zero_testBit] at this; exact absurd this (by simp)
  · refine Geometry.balancedClosed_of fun p q hp hq hHp hHq => ?_
    rw [support_testBit] at hHp hHq ⊢
    rw [support_testBit]
    obtain ⟨hr9, hs9⟩ := (Geometry.bal_spec hp hq).2
    obtain ⟨nr, ns⟩ := bal_narrowed hF hp hq hHp.2 hHq.2
    exact ⟨⟨hr9, nr⟩, ⟨hs9, ns⟩⟩
  · -- every member has `ℓ 0 ≤ ℓ 1 + ℓ 2 + diag ≤ u 0`
    have mem : ∀ x ∈ Geometry.members (Hm F ℓ u),
        ℓ 0 ≤ ℓ 1 + ℓ 2 + (Geometry.diag x : ℤ) ∧ ℓ 1 + ℓ 2 + (Geometry.diag x : ℤ) ≤ u 0 := by
      intro x hx
      rw [Geometry.members_mem, support_testBit] at hx
      obtain ⟨h0, h0', -, -, -, -⟩ := hx.2.2.2
      unfold pt at h0 h0'; unfold Geometry.diag; push_cast; simp only at h0 h0'
      constructor <;> linarith
    have w0 := hw 0
    let c : ℕ := (max (ℓ 0 - ℓ 1 - ℓ 2) 0).toNat
    have hmem₀ : p₀ ∈ Geometry.members (Hm F ℓ u) :=
      Geometry.members_mem.mpr ⟨hp₀, (support_testBit F ℓ u p₀).mpr ⟨hp₀, hn₀⟩⟩
    have dlt : ∀ x, x < 9 → Geometry.diag x ≤ 4 := fun x hx => by
      have := Geometry.a_lt hx; have := Geometry.b_lt x; unfold Geometry.diag; omega
    have hlo : c ≤ Geometry.lo Geometry.diag (Hm F ℓ u) := by
      apply Geometry.lo_ge
      · have := mem p₀ hmem₀; have := dlt p₀ hp₀; omega
      · intro x hx; have := mem x hx; omega
    have hhi : Geometry.hi Geometry.diag (Hm F ℓ u) ≤ c + 2 :=
      Geometry.hi_le fun x hx => by have := mem x hx; omega
    omega

end

end CongruencyTUProof.M06
end -- M06_Main3.lean


section -- Lean/Proofs/M06_Main4.lean
/-! # M06 bridge, stage 4: the certified case, replay soundness, interpolation -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

namespace Geometry

/-- Balanced output pair of a step, up to order. -/
def IsBal (p q r s : ℕ) : Prop :=
  (r = (bal p q).1 ∧ s = (bal p q).2) ∨ (r = (bal p q).2 ∧ s = (bal p q).1)

theorem stepOK_spec {c : Certificate} {f : ℕ} {t : Step} (h : stepOK c f t = true) :
    (∀ x ∈ [t.p, t.q, t.r, t.s], c.k.testBit x = true) ∧ IsBal t.p t.q t.r t.s ∧
    (if t.forward then f.testBit t.p = true ∧ f.testBit t.q = true ∧ f.testBit t.r = true ∧
        c.mb.testBit t.r = false
     else f.testBit t.p = true ∧ f.testBit t.r = true ∧ f.testBit t.s = true ∧
        c.mb.testBit t.r = false ∧ c.mb.testBit t.s = false) := by
  unfold stepOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsub, hbal⟩, hrest⟩ := h
  refine ⟨fun x hx => (subset_iff _ _).mp hsub x (by rw [mask_testBit]; simpa using hx), ?_, ?_⟩
  · unfold IsBal; omega
  · cases hf : t.forward <;> simp only [hf, Bool.false_eq_true, if_false, if_true,
      Bool.and_eq_true, Bool.not_eq_true', has_eq] at hrest ⊢
    · exact ⟨hrest.1.1.1.1, hrest.1.1.1.2, hrest.1.1.2, hrest.1.2, hrest.2⟩
    · exact ⟨hrest.1.1.1, hrest.1.1.2, hrest.1.2, hrest.2⟩

/-- Abstract soundness of the forcing replay. -/
theorem replay_sound (c : Certificate) (Good : ℕ → Prop)
    (fwd : ∀ p q r s, IsBal p q r s → (∀ x ∈ [p, q, r, s], c.k.testBit x = true) →
      Good p → Good q → Good r → c.mb.testBit r = false → Good s)
    (bwd : ∀ p q r s, IsBal p q r s → (∀ x ∈ [p, q, r, s], c.k.testBit x = true) →
      Good p → Good r → Good s → c.mb.testBit r = false → c.mb.testBit s = false → Good q) :
    ∀ (steps : List Step) (f k : ℕ), replay c steps f = some k →
      (∀ x, f.testBit x = true → Good x) → ∀ x, k.testBit x = true → Good x := by
  intro steps
  induction steps with
  | nil => intro f k h hf; simp only [replay, Option.some.injEq] at h; subst h; exact hf
  | cons t ts ih =>
    intro f k h hf
    simp only [replay] at h
    by_cases hok : stepOK c f t = true
    · rw [if_pos hok] at h
      obtain ⟨hk, hb, hr⟩ := stepOK_spec hok
      cases hfw : t.forward <;>
        simp only [hfw, Bool.false_eq_true, if_false, if_true] at hr h
      · refine ih _ k h fun x hx => ?_
        rw [Nat.testBit_or, bit, Nat.testBit_two_pow] at hx
        cases hfx : f.testBit x
        · rw [hfx, Bool.false_or, decide_eq_true_eq] at hx
          subst hx
          exact bwd _ _ _ _ hb hk (hf _ hr.1) (hf _ hr.2.1) (hf _ hr.2.2.1) hr.2.2.2.1 hr.2.2.2.2
        · exact hf x hfx
      · refine ih _ k h fun x hx => ?_
        rw [Nat.testBit_or, bit, Nat.testBit_two_pow] at hx
        cases hfx : f.testBit x
        · rw [hfx, Bool.false_or, decide_eq_true_eq] at hx
          subst hx
          exact fwd _ _ _ _ hb hk (hf _ hr.1) (hf _ hr.2.1) (hf _ hr.2.2.1) hr.2.2.2
        · exact hf x hfx
    · rw [if_neg hok] at h; exact absurd h (by simp)

/-- Unpacking `checkCase`. -/
theorem checkCase_spec {h : ℕ} {ms : List ℕ} {c : Certificate} (hc : checkCase h ms c = true) :
    c.u = (ms.filter (fun m => m &&& c.mb == 0)).foldl (fun u m => u ||| m) 0 ∧
    c.k = hull c.u ∧ subset c.k h = true ∧ subset c.u c.k = true ∧ c.u &&& c.mb = 0 ∧
    weightsOK c = true ∧ replay c c.steps (mask (c.terms.map Term.point)) = some c.k := by
  unfold checkCase at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The certified case for an admissible `M_B` of a valid shape. -/
theorem lookup_spec {h mb : ℕ} (hsh : shapeOK h = true) (hh : h < 512) (hadm : admissible h mb = true)
    (hmb : mb < 512) :
    ∃ c, lookup h mb = some c ∧ c.mb = mb ∧ checkCase h ((cases h).map Certificate.mb) c = true := by
  have hmem : h ∈ shapeMasks := by
    have := List.all_eq_true.mp shape_coverage h (List.mem_range.mpr hh)
    simp only [hsh, beq_iff_eq] at this
    exact List.contains_iff_mem.mp this.symm
  have hcs := checkShape_of_mem h hmem
  unfold checkShape at hcs
  simp only [Bool.and_eq_true, List.all_eq_true] at hcs
  have hc := hcs.1 mb (List.mem_range.mpr hmb)
  simp only [hadm, beq_iff_eq] at hc
  have hin : mb ∈ (cases h).map Certificate.mb := List.contains_iff_mem.mp hc.symm
  unfold lookup
  cases hf : (cases h).find? (fun c => c.mb == mb) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hin
    exact absurd (by simp) (hf c hc')
  | some c =>
    refine ⟨c, rfl, by simpa using List.find?_some hf, hcs.2 c (List.mem_of_find?_eq_some hf)⟩

end Geometry

end CongruencyTUProof.M06
end -- M06_Main4.lean


section -- Lean/Proofs/M06_Main5.lean
/-! # M06 bridge, stage 5: interpolation and forcing on the actual pattern -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

/-- The residue a cell contributes to interpolation. -/
def rv (cells : Fin 3 → Fin 3 → Cell) (t : Geometry.Term) : ℤ :=
  match atPoint cells t.point with
  | .single r => (r : ℤ)
  | _ => 0

theorem localCoeffs_eval (cells : Fin 3 → Fin 3 → Cell) :
    ∀ (ts : List Geometry.Term) (v0 v1 v2 : ℤ), localCoeffs cells ts = some (v0, v1, v2) →
      ∀ x y : ℤ, v0 + v1 * x + v2 * y =
        (ts.map fun t => rv cells t * (t.c0 + t.c1 * x + t.c2 * y)).sum := by
  intro ts
  induction ts with
  | nil => intro v0 v1 v2 h x y; simp [localCoeffs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons t ts ih =>
    intro v0 v1 v2 h x y
    simp only [localCoeffs] at h
    split at h
    · rename_i r w0 w1 w2 hat hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [List.map_cons, List.sum_cons, ← ih w0 w1 w2 hrest x y]
      simp only [rv, hat]
      ring
    · exact absurd h (by simp)

theorem localCoeffs_some (cells : Fin 3 → Fin 3 → Cell) :
    ∀ (ts : List Geometry.Term), (∀ t ∈ ts, ∃ r, atPoint cells t.point = .single r) →
      ∃ v0 v1 v2, localCoeffs cells ts = some (v0, v1, v2) := by
  intro ts
  induction ts with
  | nil => intro; exact ⟨0, 0, 0, rfl⟩
  | cons t ts ih =>
    intro h
    obtain ⟨r, hr⟩ := h t (by simp)
    obtain ⟨w0, w1, w2, hw⟩ := ih fun t' ht' => h t' (by simp [ht'])
    exact ⟨_, _, _, by simp only [localCoeffs, hr, hw]; rfl⟩

theorem sum_delta (cells : Fin 3 → Fin 3 → Cell) :
    ∀ (l : List Geometry.Term) (t : Geometry.Term), (l.map Geometry.Term.point).Nodup → t ∈ l →
      (l.map fun v => rv cells v * (if t.point = v.point then 1 else 0)).sum = rv cells t := by
  intro l
  induction l with
  | nil => intro t _ h; simp at h
  | cons v l ih =>
    intro t hnd ht
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · have zero : ∀ w ∈ l, t.point ≠ w.point := fun w hw e =>
        hnd.1 (List.mem_map.mpr ⟨w, hw, e.symm⟩)
      have : (l.map fun w => rv cells w * (if t.point = w.point then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        simp [zero w hw]
      rw [this]; simp
    · have hne : t.point ≠ v.point := fun e => hnd.1 (List.mem_map.mpr ⟨t, ht, e⟩)
      rw [ih t hnd.2 ht]; simp [hne]

section
variable {F : Form1} {ℓ u : Fin 3 → ℤ}

/-- A non-multi support point has a single residue, and `atPoint` reports it. -/
theorem single_of (hm : 0 < F.m) {p : ℕ} (hH : (Hm F ℓ u).testBit p = true)
    (hmb : (MBm F ℓ u).testBit p = false) :
    (F.pattern (pt ℓ p)).card = 1 ∧ ∃ r, atPoint (cellOf F ℓ u) p = .single r ∧
      r ∈ F.pattern (pt ℓ p) := by
  obtain ⟨hp, hn⟩ := (support_testBit F ℓ u p).mp hH
  have h1 : (F.pattern (pt ℓ p)).card = 1 := by
    by_contra hc
    have := (multi_testBit F ℓ u p).mpr ⟨hp, hn, hc⟩
    rw [hmb] at this; exact absurd this (by simp)
  refine ⟨h1, _, ?_, Finset.min'_mem _ (Finset.card_pos.mp (by omega))⟩
  rw [atPoint_eq F ℓ u hp]
  unfold cellAt
  rw [if_pos hn, dif_pos h1]

theorem transfer_swap {P G : Type*} [AddCommGroup G] {B : P → G → Prop} {p q r s : P}
    (h : Forcing.Transfer B p q r s) : Forcing.Transfer B p q s r := fun x y hx hy => by
  obtain ⟨z, w, hz, hw, e⟩ := h x y hx hy
  exact ⟨w, z, hw, hz, by rw [e, add_comm]⟩

theorem bal_sums {p q : ℕ} (hp : p < 9) (hq : q < 9) :
    Geometry.a (Geometry.bal p q).1 + Geometry.a (Geometry.bal p q).2 = Geometry.a p + Geometry.a q ∧
    Geometry.b (Geometry.bal p q).1 + Geometry.b (Geometry.bal p q).2 = Geometry.b p + Geometry.b q := by
  obtain ⟨h, -, -⟩ := Geometry.bal_spec hp hq
  split_ifs at h <;> omega

/-- **All of `K` is forced.** -/
theorem case_good (hF : F.Valid) {c : Geometry.Certificate}
    (hc : Geometry.checkCase (Hm F ℓ u) ((Geometry.cases (Hm F ℓ u)).map Geometry.Certificate.mb) c = true)
    (hmb : c.mb = MBm F ℓ u) {v0 v1 v2 : ℤ}
    (hv : localCoeffs (cellOf F ℓ u) c.terms = some (v0, v1, v2)) :
    ∀ p, c.k.testBit p = true → p < 9 ∧ pt ℓ p ∈ F.narrowed ℓ u ∧
      Bres F (pt ℓ p) (((v0 + v1 * Geometry.a p + v2 * Geometry.b p : ℤ)) : ZMod F.m) := by
  have hm := hF.2.2.1
  obtain ⟨-, -, hkH, -, -, hw, hrep⟩ := Geometry.checkCase_spec hc
  have kH := (Geometry.subset_iff _ _).mp hkH
  have inH : ∀ p, c.k.testBit p = true → p < 9 ∧ pt ℓ p ∈ F.narrowed ℓ u := fun p hp =>
    (support_testBit F ℓ u p).mp (kH p hp)
  let Fv : ℕ → ℤ := fun p => v0 + v1 * Geometry.a p + v2 * Geometry.b p
  let Good : ℕ → Prop := fun p => c.k.testBit p = true ∧ Bres F (pt ℓ p) ((Fv p : ℤ) : ZMod F.m)
  -- uniqueness at non-multi support points
  have uniq : ∀ r, c.k.testBit r = true → c.mb.testBit r = false → ∀ z, Bres F (pt ℓ r) z →
      Good r → z = ((Fv r : ℤ) : ZMod F.m) := fun r hk hb z hz hg => by
    rw [hmb] at hb
    exact Bres_unique F hm (single_of hm (kH r hk) hb).1 hz hg.2
  have affine : ∀ p q r s, Geometry.IsBal p q r s → p < 9 → q < 9 →
      ((Fv p : ℤ) : ZMod F.m) + (Fv q : ℤ) = (Fv r : ℤ) + (Fv s : ℤ) := fun p q r s hb hp hq => by
    obtain ⟨sa, sb⟩ := bal_sums hp hq
    have : Fv p + Fv q = Fv r + Fv s := by
      simp only [Fv]
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have e1 : (Geometry.a p : ℤ) + Geometry.a q =
            Geometry.a (Geometry.bal p q).1 + Geometry.a (Geometry.bal p q).2 := by exact_mod_cast sa.symm
        have e2 : (Geometry.b p : ℤ) + Geometry.b q =
            Geometry.b (Geometry.bal p q).1 + Geometry.b (Geometry.bal p q).2 := by exact_mod_cast sb.symm
        linear_combination v1 * e1 + v2 * e2
      · have e1 : (Geometry.a p : ℤ) + Geometry.a q =
            Geometry.a (Geometry.bal p q).1 + Geometry.a (Geometry.bal p q).2 := by exact_mod_cast sa.symm
        have e2 : (Geometry.b p : ℤ) + Geometry.b q =
            Geometry.b (Geometry.bal p q).1 + Geometry.b (Geometry.bal p q).2 := by exact_mod_cast sb.symm
        linear_combination v1 * e1 + v2 * e2
    rw [← Int.cast_add, ← Int.cast_add, this]
  have tr : ∀ p q r s, Geometry.IsBal p q r s → (∀ x ∈ [p, q, r, s], c.k.testBit x = true) →
      Forcing.Transfer (Bres F) (pt ℓ p) (pt ℓ q) (pt ℓ r) (pt ℓ s) := fun p q r s hb hk => by
    obtain ⟨hp, np⟩ := inH p (hk p (by simp))
    obtain ⟨hq, nq⟩ := inH q (hk q (by simp))
    obtain ⟨e1, e2⟩ := pt_bal ℓ hp hq
    have := transfer_Bres F hF np.1 nq.1
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e1, e2]; exact this
    · rw [e1, e2]; exact transfer_swap this
  have good := Geometry.replay_sound c Good
    (fun p q r s hb hk gp gq gr hr => by
      obtain ⟨hp, -⟩ := inH p (hk p (by simp))
      obtain ⟨hq, -⟩ := inH q (hk q (by simp))
      refine ⟨hk s (by simp), ?_⟩
      exact Forcing.forward (f := fun x => ((Fv x : ℤ) : ZMod F.m) ) (B := fun x z => Bres F (pt ℓ x) z)
        (tr p q r s hb hk) (affine p q r s hb hp hq) gp.2 gq.2
        (fun z hz => uniq r (hk r (by simp)) hr z hz gr))
    (fun p q r s hb hk gp gr gs hr hs => by
      obtain ⟨hp, -⟩ := inH p (hk p (by simp))
      obtain ⟨hq, nq⟩ := inH q (hk q (by simp))
      refine ⟨hk q (by simp), ?_⟩
      obtain ⟨y, hy⟩ := pattern_nonempty F hm nq.1
      exact Forcing.backward (f := fun x => ((Fv x : ℤ) : ZMod F.m)) (B := fun x z => Bres F (pt ℓ x) z)
        (tr p q r s hb hk) (affine p q r s hb hp hq) gp.2
        (fun z hz => uniq r (hk r (by simp)) hr z hz gr)
        (fun z hz => uniq s (hk s (by simp)) hs z hz gs) ⟨_, Bres_of_mem F hm hy⟩)
    c.steps (Geometry.mask (c.terms.map Geometry.Term.point)) c.k hrep (fun x hx => by
      -- anchors
      rw [Geometry.mask_testBit, decide_eq_true_eq] at hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      unfold Geometry.weightsOK at hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        Geometry.has_eq, beq_iff_eq] at hw
      obtain ⟨⟨-, hnd⟩, hall⟩ := hw
      obtain ⟨⟨hk, hb⟩, hdelta⟩ := hall t ht
      refine ⟨hk, ?_⟩
      have hb' : (MBm F ℓ u).testBit t.point = false := by rw [← hmb]; exact hb
      obtain ⟨-, r, hat, hr⟩ := single_of hm (kH _ hk) hb'
      have hval : Fv t.point = r := by
        simp only [Fv]
        rw [localCoeffs_eval _ _ v0 v1 v2 hv]
        have : (c.terms.map fun v => rv (cellOf F ℓ u) v *
            (v.c0 + v.c1 * (Geometry.a t.point : ℤ) + v.c2 * (Geometry.b t.point : ℤ))) =
            (c.terms.map fun v => rv (cellOf F ℓ u) v * (if t.point = v.point then 1 else 0)) := by
          apply List.map_congr_left
          intro v hv'
          rw [hdelta v hv']
        rw [this, sum_delta _ _ t hnd ht]
        simp [rv, hat]
      rw [hval]
      have := Bres_of_mem F hm hr
      simpa using this)
  intro p hp
  obtain ⟨h9, hn⟩ := inH p hp
  exact ⟨h9, hn, (good p hp).2⟩

end

end CongruencyTUProof.M06
end -- M06_Main5.lean


section -- Lean/Proofs/M06_Main6.lean
/-! # M06 bridge, stage 6: the A side, Cauchy–Davenport, the feasible point -/

open Matrix CongruencyTU
open scoped Pointwise
set_option autoImplicit false

namespace CongruencyTUProof.M06

/-- A mask from a predicate on grid offsets. -/
noncomputable def pmask (P : ℕ → Prop) : ℕ := open Classical in
  Geometry.mask (Geometry.points.filter fun p => decide (P p))

theorem pmask_testBit (P : ℕ → Prop) (p : ℕ) : (pmask P).testBit p = true ↔ p < 9 ∧ P p := by
  classical
  unfold pmask
  rw [Geometry.mask_testBit]
  simp [Geometry.points]

def AMulti (F : Form1) (q : ℤ × ℤ) : Prop := ∃ z w, Ares F q z ∧ Ares F q w ∧ z ≠ w

section
variable {F : Form1} {ℓ u : Fin 3 → ℤ}

/-- Statement (ii) of Lemma 21. -/
def Alt2 (F : Form1) (ℓ u : Fin 3 → ℤ) : Prop :=
  ∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ F.narrowed ℓ u ∧
    2 ≤ (F.pattern (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA)).card

/-- Statement (i) of Lemma 21. -/
def Alt1 (F : Form1) (ℓ u : Fin 3 → ℤ) : Prop :=
  ∃ α β : ℤ, (α, β) ∈ F.narrowed ℓ u ∧ (F.pattern (α, β)).card = 1 ∧
    ∀ xA, F.RelA α β xA → ∃ xB, F.RelB α β xB ∧ F.IsSol xA xB

theorem isSol_of (F : Form1) {P : ℤ × ℤ} {xA : Fin F.nA → ℤ} {xB : Fin F.nB → ℤ}
    (hA : F.RelA P.1 P.2 xA) (hB : F.RelB P.1 P.2 xB) {r : ℕ} (hr : r ∈ F.R)
    (e : (((F.γA ⬝ᵥ xA + F.γB ⬝ᵥ xB : ℤ)) : ZMod F.m) = ((r : ℤ) : ZMod F.m)) : F.IsSol xA xB :=
  ⟨((relaxed_for_iff F _ _ _ _).mpr ⟨hA, hB⟩).1, r, hr, (ZMod.intCast_eq_intCast_iff _ _ _).mp e⟩

theorem point_of (F : Form1) {P : ℤ × ℤ} {xA : Fin F.nA → ℤ} {xB : Fin F.nB → ℤ}
    (hA : F.RelA P.1 P.2 xA) (hB : F.RelB P.1 P.2 xB) : (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) = P := by
  rw [hA.2, hB.2]

/-- **Cauchy–Davenport step.** A- and B-multiplicity at one narrowed point give (ii). -/
theorem alt2_of_double (hF : F.Valid) (hp : F.m.Prime) (hR : F.m - 2 ≤ F.R.card) (hRne : F.R.Nonempty)
    {P : ℤ × ℤ} (hP : P ∈ F.narrowed ℓ u) (hA : AMulti F P) (h2 : 2 ≤ (F.pattern P).card) :
    Alt2 F ℓ u := by
  have hm := hF.2.2.1
  have : NeZero F.m := ⟨by omega⟩
  obtain ⟨z, w, hz, hw, hzw⟩ := hA
  obtain ⟨z', w', hz', hw', hzw'⟩ := Bres_two F hm h2
  classical
  let S : Finset (ZMod F.m) := {z, w}
  let T : Finset (ZMod F.m) := {z', w'}
  have cd := ZMod.cauchy_davenport hp (s := S) (t := T) (by simp [S]) (by simp [T])
  have cS : S.card = 2 := Finset.card_pair hzw
  have cT : T.card = 2 := Finset.card_pair hzw'
  rw [cS, cT] at cd
  let Rz : Finset (ZMod F.m) := F.R.image fun r : ℕ => (r : ZMod F.m)
  have cR : Rz.card = F.R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    have e' := congrArg ZMod.val e
    simp only at e'
    rwa [ZMod.val_natCast_of_lt (hF.2.2.2 x hx), ZMod.val_natCast_of_lt (hF.2.2.2 y hy)] at e'
  have hit : ∃ x ∈ S + T, x ∈ Rz := by
    by_contra hno
    push Not at hno
    have sub : S + T ⊆ Finset.univ \ Rz := fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hno x hx
    have := Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, cR] at this
    have := hRne.card_pos
    have := hp.two_le
    omega
  obtain ⟨x, hx, hxR⟩ := hit
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hxR
  have hsA : Ares F P s := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> assumption
  have htB : Bres F P t := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  obtain ⟨xA, hxA, rfl⟩ := hsA
  obtain ⟨xB, hxB, rfl⟩ := htB
  refine ⟨xA, xB, isSol_of F hxA hxB hr ?_, ?_, ?_⟩
  · push_cast; rw [hrx]
  · rw [point_of F hxA hxB]; exact hP
  · rw [point_of F hxA hxB]; exact h2

/-- Multiplicity of A-residues propagates along balanced pairs. -/
theorem multA_false (hF : F.Valid) {P Q : ℤ × ℤ} (hP : P ∈ F.narrowed ℓ u) (hQ : Q ∈ F.narrowed ℓ u)
    (h2 : AMulti F P) (hr : ¬ AMulti F (intBal P Q).1) (hs : ¬ AMulti F (intBal P Q).2) : False := by
  obtain ⟨xA, hxA⟩ := hQ.1.1
  refine Forcing.multiplicity (transfer_Ares F hF hP.1 hQ.1) h2 ⟨_, xA, hxA, rfl⟩ ?_ ?_
  · intro z z' h h'; by_contra hne; exact hr ⟨z, z', h, h', hne⟩
  · intro z z' h h'; by_contra hne; exact hs ⟨z, z', h, h', hne⟩

/-- The A-multiplicity mask. -/
noncomputable abbrev MAm (F : Form1) (ℓ u : Fin 3 → ℤ) : ℕ :=
  pmask fun p => pt ℓ p ∈ F.narrowed ℓ u ∧ AMulti F (pt ℓ p)

theorem MA_testBit (p : ℕ) : (MAm F ℓ u).testBit p = true ↔
    p < 9 ∧ pt ℓ p ∈ F.narrowed ℓ u ∧ AMulti F (pt ℓ p) :=
  pmask_testBit (fun p => pt ℓ p ∈ F.narrowed ℓ u ∧ AMulti F (pt ℓ p)) p

theorem MA_admissible (hF : F.Valid) : Geometry.admissible (Hm F ℓ u) (MAm F ℓ u) = true := by
  refine Geometry.admissible_of (fun p hp => ?_) fun p q hp hq hHp hHq hM => ?_
  · rw [MA_testBit] at hp
    exact (support_testBit F ℓ u p).mpr ⟨hp.1, hp.2.1⟩
  · rw [support_testBit] at hHp hHq
    obtain ⟨hr9, hs9⟩ := (Geometry.bal_spec hp hq).2
    obtain ⟨nr, ns⟩ := bal_narrowed hF hp hq hHp.2 hHq.2
    by_contra hcon
    simp only [not_or, Bool.not_eq_true] at hcon
    have nm : ∀ x, x < 9 → pt ℓ x ∈ F.narrowed ℓ u → (MAm F ℓ u).testBit x = false →
        ¬ AMulti F (pt ℓ x) := fun x hx hn hb ha => by
      have := (MA_testBit x).mpr ⟨hx, hn, ha⟩
      rw [hb] at this; exact absurd this (by simp)
    have cr := nm _ hr9 nr hcon.1
    have cs := nm _ hs9 ns hcon.2
    obtain ⟨e1, e2⟩ := pt_bal ℓ hp hq
    rw [e1] at cr; rw [e2] at cs
    rcases hM with hM | hM
    · exact multA_false hF hHp.2 hHq.2 ((MA_testBit p).mp hM).2.2 cr cs
    · rw [← intBal_comm] at cr cs
      exact multA_false hF hHq.2 hHp.2 ((MA_testBit q).mp hM).2.2 cr cs

/-- Without (ii), the A- and B-multiplicity masks are disjoint. -/
theorem MA_MB_disjoint (hF : F.Valid) (hp : F.m.Prime) (hR : F.m - 2 ≤ F.R.card)
    (hRne : F.R.Nonempty) (h2 : ¬ Alt2 F ℓ u) : MAm F ℓ u &&& MBm F ℓ u = 0 := by
  rw [Geometry.and_eq_zero_iff]
  intro x hx
  cases hb : (MBm F ℓ u).testBit x
  · rfl
  · exfalso
    obtain ⟨-, hn, ha⟩ := (MA_testBit x).mp hx
    obtain ⟨-, -, hc⟩ := (multi_testBit F ℓ u x).mp hb
    have := (pattern_nonempty F hF.2.2.1 hn.1).card_pos
    exact h2 (alt2_of_double hF hp hR hRne hn ha (by omega))

/-- The feasible point given by Lemma 16. -/
theorem feasible_point (hF : F.Valid) (hfeas : F.Feasible) (hR : F.m - 2 ≤ F.R.card)
    (h16 : F.Lemma16Bounds ℓ u) :
    ∃ p₀ < 9, ∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) = pt ℓ p₀ ∧
      pt ℓ p₀ ∈ F.narrowed ℓ u := by
  obtain ⟨xA, xB, hs, hhex⟩ := h16.2 hfeas
  obtain ⟨p₀, hp₀, e⟩ := hexagon_grid (widths F ℓ u hF hR h16) hhex
  obtain ⟨hA, hB⟩ := (relaxed_for_iff F _ _ xA xB).mp ⟨hs.1, rfl, rfl⟩
  refine ⟨p₀, hp₀, xA, xB, hs, e, ?_⟩
  rw [← e]
  exact ⟨⟨⟨xA, hA⟩, ⟨xB, hB⟩⟩, hhex⟩

/-- Without (i) and (ii), a feasible point is a B-singleton and lies in `M_A`. -/
theorem feasible_in_MA (hF : F.Valid) {p₀ : ℕ} (hp₀ : p₀ < 9) {xA₀ : Fin F.nA → ℤ}
    {xB₀ : Fin F.nB → ℤ} (hs : F.IsSol xA₀ xB₀) (e : (F.f ⬝ᵥ xB₀, F.h ⬝ᵥ xA₀) = pt ℓ p₀)
    (hn : pt ℓ p₀ ∈ F.narrowed ℓ u) (h1 : ¬ Alt1 F ℓ u) (h2 : ¬ Alt2 F ℓ u) :
    (F.pattern (pt ℓ p₀)).card = 1 ∧ (MAm F ℓ u).testBit p₀ = true := by
  have hm := hF.2.2.1
  have c1 : (F.pattern (pt ℓ p₀)).card = 1 := by
    by_contra hc
    have := (pattern_nonempty F hm hn.1).card_pos
    exact h2 ⟨xA₀, xB₀, hs, by rw [e]; exact hn, by rw [e]; omega⟩
  refine ⟨c1, (MA_testBit p₀).mpr ⟨hp₀, hn, ?_⟩⟩
  obtain ⟨hA₀, hB₀⟩ := (relaxed_for_iff F (pt ℓ p₀).1 (pt ℓ p₀).2 xA₀ xB₀).mp
    ⟨hs.1, by rw [← e], by rw [← e]⟩
  have : ¬ ∀ xA, F.RelA (pt ℓ p₀).1 (pt ℓ p₀).2 xA → ∃ xB, F.RelB (pt ℓ p₀).1 (pt ℓ p₀).2 xB ∧
      F.IsSol xA xB := fun h => h1 ⟨_, _, hn, c1, h⟩
  push Not at this
  obtain ⟨xA, hA, hno⟩ := this
  refine ⟨_, _, ⟨xA, hA, rfl⟩, ⟨xA₀, hA₀, rfl⟩, fun heq => hno xB₀ hB₀ ?_⟩
  obtain ⟨r, hr, hmod⟩ := hs.2
  refine isSol_of F hA hB₀ hr ?_
  rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod]
  push_cast
  rw [heq]

end

end CongruencyTUProof.M06
end -- M06_Main6.lean


section -- Lean/Proofs/M06_Core.lean
/-! # M06 core: `choose_correct` -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTUProof.M06

theorem Geometry.adm_mem {h m : ℕ} (hsh : Geometry.shapeOK h = true) (hh : h < 512)
    (hadm : Geometry.admissible h m = true) (hm : m < 512) :
    m ∈ (Geometry.cases h).map Geometry.Certificate.mb := by
  have hmem : h ∈ Geometry.shapeMasks := by
    have := List.all_eq_true.mp Geometry.shape_coverage h (List.mem_range.mpr hh)
    simp only [hsh, beq_iff_eq] at this
    exact List.contains_iff_mem.mp this.symm
  have hcs := Geometry.checkShape_of_mem h hmem
  unfold Geometry.checkShape at hcs
  simp only [Bool.and_eq_true, List.all_eq_true] at hcs
  have hc := hcs.1 m (List.mem_range.mpr hm)
  simp only [hadm, beq_iff_eq] at hc
  exact List.contains_iff_mem.mp hc.symm

theorem fallback_empty : hexagon fallback.1 fallback.2.1 = ∅ := by
  ext P
  simp only [fallback, hexagon, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  simp at h
  omega

section
variable {F : Form1} {ℓ u : Fin 3 → ℤ}

theorem hull_bits {c : Geometry.Certificate}
    (hc : Geometry.checkCase (Hm F ℓ u) ((Geometry.cases (Hm F ℓ u)).map Geometry.Certificate.mb) c = true)
    (hk0 : c.k ≠ 0) {p : ℕ} :
    c.k.testBit p = true ↔ p < 9 ∧ Geometry.lo Geometry.a c.k ≤ Geometry.a p ∧
      Geometry.a p ≤ Geometry.hi Geometry.a c.k ∧ Geometry.lo Geometry.b c.k ≤ Geometry.b p ∧
      Geometry.b p ≤ Geometry.hi Geometry.b c.k ∧ Geometry.lo Geometry.diag c.k ≤ Geometry.diag p ∧
      Geometry.diag p ≤ Geometry.hi Geometry.diag c.k := by
  obtain ⟨-, hku, hkH, huk, -, -, -⟩ := Geometry.checkCase_spec hc
  have u9 : c.u < 512 := Geometry.lt_512 fun p hp =>
    H_lt F ℓ u p ((Geometry.subset_iff _ _).mp hkH p ((Geometry.subset_iff _ _).mp huk p hp))
  have : c.k = Geometry.hull c.k := by rw [hku, Geometry.hull_idem u9]
  conv_lhs => rw [this]
  exact Geometry.hull_testBit hk0

theorem hexagon_hull {c : Geometry.Certificate}
    (hc : Geometry.checkCase (Hm F ℓ u) ((Geometry.cases (Hm F ℓ u)).map Geometry.Certificate.mb) c = true)
    (hk0 : c.k ≠ 0) (P : ℤ × ℤ) :
    P ∈ hexagon (hullBounds ℓ c.k).1 (hullBounds ℓ c.k).2 ↔ ∃ p, c.k.testBit p = true ∧ P = pt ℓ p := by
  have a2 : Geometry.hi Geometry.a c.k ≤ 2 := Geometry.hi_le fun p hp => by
    have := (Geometry.members_mem.mp hp).1; have := Geometry.a_lt this; omega
  have b2 : Geometry.hi Geometry.b c.k ≤ 2 := Geometry.hi_le fun p _ => by
    have := Geometry.b_lt p; omega
  simp only [hexagon, hullBounds, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h0', h1, h1', h2, h2'⟩
    refine ⟨3 * (P.1 - ℓ 1).toNat + (P.2 - ℓ 2).toNat, ?_, ?_⟩
    · have ha := Geometry.a_mk (i := (P.1 - ℓ 1).toNat) (j := (P.2 - ℓ 2).toNat) (by omega)
      have hb := Geometry.b_mk (i := (P.1 - ℓ 1).toNat) (j := (P.2 - ℓ 2).toNat) (by omega)
      have hd : Geometry.diag (3 * (P.1 - ℓ 1).toNat + (P.2 - ℓ 2).toNat) =
          (P.1 - ℓ 1).toNat + (P.2 - ℓ 2).toNat := by
        unfold Geometry.diag; rw [ha, hb]
      rw [hull_bits hc hk0, ha, hb, hd]
      omega
    · unfold pt
      rw [Geometry.a_mk (by omega), Geometry.b_mk (by omega)]
      ext <;> simp <;> omega
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, l1, u1, l2, u2, l0, u0⟩ := (hull_bits hc hk0).mp hp
    unfold pt Geometry.diag at *
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

theorem linPat_pt (hm : 0 < F.m) (v0 v1 v2 : ℤ) (p : ℕ) :
    linPat F.m ((v0 - v1 * ℓ 1 - v2 * ℓ 2) % (F.m : ℤ)) (v1 % (F.m : ℤ)) (v2 % (F.m : ℤ)) (pt ℓ p) =
      {(((v0 + v1 * Geometry.a p + v2 * Geometry.b p : ℤ)) : ZMod F.m).val} := by
  have : NeZero F.m := ⟨by omega⟩
  unfold linPat pt
  congr 1
  have key : ((v0 - v1 * ℓ 1 - v2 * ℓ 2) % (F.m : ℤ) + v1 % (F.m : ℤ) * (ℓ 1 + Geometry.a p) +
      v2 % (F.m : ℤ) * (ℓ 2 + Geometry.b p)) % F.m = (v0 + v1 * Geometry.a p + v2 * Geometry.b p) % F.m := by
    have h1 := Int.mod_modEq (v0 - v1 * ℓ 1 - v2 * ℓ 2) (F.m : ℤ)
    have h2 := Int.mod_modEq v1 (F.m : ℤ)
    have h3 := Int.mod_modEq v2 (F.m : ℤ)
    have := (h1.add (h2.mul_right (ℓ 1 + (Geometry.a p : ℤ)))).add (h3.mul_right (ℓ 2 + (Geometry.b p : ℤ)))
    rw [show v0 - v1 * ℓ 1 - v2 * ℓ 2 + v1 * (ℓ 1 + (Geometry.a p : ℤ)) + v2 * (ℓ 2 + (Geometry.b p : ℤ)) =
      v0 + v1 * Geometry.a p + v2 * Geometry.b p by ring] at this
    exact this
  simp only
  rw [key]
  have h := ZMod.val_intCast (n := F.m) (v0 + v1 * Geometry.a p + v2 * Geometry.b p)
  omega

end

theorem choose_correct (F : Form1) (ℓ u : Fin 3 → ℤ)
    (hF : F.Valid) (hfeas : F.Feasible) (hp : F.m.Prime) (hR : F.m - 2 ≤ F.R.card)
    (h16 : F.Lemma16Bounds ℓ u) :
    let o := choose F.m ℓ u (cellOf F ℓ u)
    F.IsSubPattern ℓ u (hexagon o.1 o.2.1) (linPat F.m o.2.2.1 o.2.2.2.1 o.2.2.2.2) ∧
    ((∃ α β : ℤ, (α, β) ∈ F.narrowed ℓ u ∧ (F.pattern (α, β)).card = 1 ∧
        ∀ xA, F.RelA α β xA → ∃ xB, F.RelB α β xB ∧ F.IsSol xA xB) ∨
     (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ F.narrowed ℓ u ∧
        2 ≤ (F.pattern (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA)).card) ∨
     (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ hexagon o.1 o.2.1 ∧
        linPat F.m o.2.2.1 o.2.2.2.1 o.2.2.2.2 (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) =
          {((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat})) := by
  intro o
  have hm := hF.2.2.1
  have : NeZero F.m := ⟨by omega⟩
  obtain ⟨p₀, hp₀, xA₀, xB₀, hs₀, e₀, hn₀⟩ := feasible_point hF hfeas hR h16
  have hRne : F.R.Nonempty := by obtain ⟨r, hr, -⟩ := hs₀.2; exact ⟨r, hr⟩
  have hw := widths F ℓ u hF hR h16
  have hsh := H_shape hF hw hp₀ hn₀
  have H512 : Hm F ℓ u < 512 := Geometry.lt_512 (H_lt F ℓ u)
  have MB512 : MBm F ℓ u < 512 := Geometry.lt_512 fun p hp => H_lt F ℓ u p (MB_sub F ℓ u p hp)
  have MA512 : MAm F ℓ u < 512 := Geometry.lt_512 fun p hp => ((MA_testBit p).mp hp).1
  obtain ⟨c, hlk, hcmb, hcc⟩ := Geometry.lookup_spec hsh H512 (MB_admissible hF) MB512
  obtain ⟨hcu, -, hkH, huk, -, hwt, -⟩ := Geometry.checkCase_spec hcc
  -- without (i) and (ii), the feasible point lies in K
  have inK : ¬ Alt1 F ℓ u → ¬ Alt2 F ℓ u → c.k.testBit p₀ = true := fun h1 h2 => by
    obtain ⟨-, hA⟩ := feasible_in_MA hF hp₀ hs₀ e₀ hn₀ h1 h2
    have hmem := Geometry.adm_mem hsh H512 (MA_admissible hF) MA512
    have hdis := MA_MB_disjoint hF hp hR hRne h2
    have hu : c.u.testBit p₀ = true := by
      rw [hcu, Geometry.foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
      refine ⟨MAm F ℓ u, List.mem_filter.mpr ⟨hmem, ?_⟩, hA⟩
      rw [hcmb]; simp [hdis]
    exact (Geometry.subset_iff _ _).mp huk p₀ hu
  -- anchors are singletons
  have hanch : ∀ t ∈ c.terms, ∃ r, atPoint (cellOf F ℓ u) t.point = .single r := fun t ht => by
    unfold Geometry.weightsOK at hwt
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Geometry.has_eq, beq_iff_eq] at hwt
    obtain ⟨⟨hk, hb⟩, -⟩ := hwt.2 t ht
    have hb' : (MBm F ℓ u).testBit t.point = false := by rw [← hcmb]; exact hb
    obtain ⟨-, r, hat, -⟩ := single_of hm ((Geometry.subset_iff _ _).mp hkH _ hk) hb'
    exact ⟨r, hat⟩
  obtain ⟨v0, v1, v2, hv⟩ := localCoeffs_some _ c.terms hanch
  have hchoose : o = if c.k = 0 then fallback else
      ((hullBounds ℓ c.k).1, (hullBounds ℓ c.k).2, (v0 - v1 * ℓ 1 - v2 * ℓ 2) % (F.m : ℤ),
        v1 % (F.m : ℤ), v2 % (F.m : ℤ)) := by
    show choose F.m ℓ u (cellOf F ℓ u) = _
    unfold choose
    rw [hlk]
    simp only
    split_ifs
    · rfl
    · rw [hv]
  split_ifs at hchoose with hk0
  · -- fallback: (iii) is impossible, so (i) or (ii)
    rw [hchoose]
    refine ⟨⟨by rw [fallback_empty]; exact Set.empty_subset _, ⟨_, _, rfl⟩,
      fun P hP => by rw [fallback_empty] at hP; exact hP.elim⟩, ?_⟩
    by_cases h1 : Alt1 F ℓ u
    · exact .inl h1
    by_cases h2 : Alt2 F ℓ u
    · exact .inr (.inl h2)
    have := inK h1 h2
    rw [hk0, Nat.zero_testBit] at this
    exact absurd this (by simp)
  · rw [hchoose]
    have good := case_good hF hcc hcmb hv
    simp only
    refine ⟨⟨fun P hP => ?_, ⟨_, _, rfl⟩, fun P hP => ?_⟩, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (hexagon_hull hcc hk0 P).mp hP
      exact (good p hp).2.1
    · obtain ⟨p, hp, rfl⟩ := (hexagon_hull hcc hk0 P).mp hP
      rw [linPat_pt hm, Finset.singleton_subset_iff]
      exact val_mem_pattern F hm (good p hp).2.2
    · by_cases h1 : Alt1 F ℓ u
      · exact .inl h1
      by_cases h2 : Alt2 F ℓ u
      · exact .inr (.inl h2)
      refine .inr (.inr ⟨xA₀, xB₀, hs₀, ?_, ?_⟩)
      · rw [e₀, hexagon_hull hcc hk0]; exact ⟨p₀, inK h1 h2, rfl⟩
      · rw [e₀, linPat_pt hm]
        obtain ⟨c1, -⟩ := feasible_in_MA hF hp₀ hs₀ e₀ hn₀ h1 h2
        obtain ⟨-, hB₀⟩ := (relaxed_for_iff F (pt ℓ p₀).1 (pt ℓ p₀).2 xA₀ xB₀).mp
          ⟨hs₀.1, by rw [← e₀], by rw [← e₀]⟩
        have eq := Bres_unique F hm c1 (good p₀ (inK h1 h2)).2.2 ⟨xB₀, hB₀, rfl⟩
        rw [eq]
        congr 1
        have h := ZMod.val_intCast (n := F.m) (F.γB ⬝ᵥ xB₀)
        omega

end CongruencyTUProof.M06
end -- M06_Core.lean


section -- Lean/Ram/Core.lean
/-! # Verified RAM toolkit, part 1: iteration, halting, cost, and the glue theorem

Reusable for every algorithmic target of the CongruencyTU mission. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

variable (P : Program) (O : Oracle) (c : ℕ → Bool)

/-- `n` machine steps from an arbitrary state. -/
def iter (n : ℕ) (s : State) : State := (step P O c)^[n] s

theorem iter_zero (s : State) : iter P O c 0 s = s := rfl

theorem iter_succ (n : ℕ) (s : State) : iter P O c (n + 1) s = iter P O c n (step P O c s) :=
  Function.iterate_succ_apply _ _ _

theorem iter_succ' (n : ℕ) (s : State) : iter P O c (n + 1) s = step P O c (iter P O c n s) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_add (a b : ℕ) (s : State) : iter P O c (a + b) s = iter P O c b (iter P O c a s) := by
  unfold iter; rw [add_comm, Function.iterate_add_apply]

theorem run_eq_iter (I : List ℤ) (t : ℕ) : run P O c I t = iter P O c t (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ', ← ih]; rfl

variable {P O c}

theorem step_of_halted {s : State} (h : isHalted P s = true) : step P O c s = s := by
  unfold isHalted at h
  unfold step
  split <;> simp_all

theorem iter_of_halted {s : State} (h : isHalted P s = true) (n : ℕ) : iter P O c n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, step_of_halted h, ih]

theorem cost_step_of_not_halted {s : State} (h : isHalted P s = false) :
    s.cost + 1 ≤ (step P O c s).cost := by
  unfold isHalted at h
  unfold step
  split <;> simp_all [State.setNext] <;> omega

theorem cost_step_le (s : State) : s.cost ≤ (step P O c s).cost := by
  cases h : isHalted P s
  · exact le_of_lt (cost_step_of_not_halted h)
  · rw [step_of_halted h]

theorem cost_iter_le (n : ℕ) (s : State) : s.cost ≤ (iter P O c n s).cost := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iter_succ']; exact ih.trans (cost_step_le _)

/-- Either some state among the first `t` halted, or `t` units of cost were paid. -/
theorem halted_or_cost (s : State) (t : ℕ) :
    (∃ t' ≤ t, isHalted P (iter P O c t' s) = true) ∨ s.cost + t ≤ (iter P O c t s).cost := by
  induction t with
  | zero => right; simp [iter_zero]
  | succ t ih =>
    rcases ih with ⟨t', ht', h⟩ | h
    · exact .inl ⟨t', by omega, h⟩
    · cases hh : isHalted P (iter P O c t s)
      · right; rw [iter_succ']; have := cost_step_of_not_halted (O := O) (c := c) hh; omega
      · exact .inl ⟨t, by omega, hh⟩

theorem iter_stable {s : State} {t : ℕ} (h : isHalted P (iter P O c t s) = true) {t' : ℕ}
    (ht : t ≤ t') : iter P O c t' s = iter P O c t s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [iter_add, iter_of_halted h]

/-- Before the first halting index every step pays one unit. -/
theorem cost_before_halt (s : State) (t : ℕ)
    (h : ∀ t' < t, isHalted P (iter P O c t' s) = false) : s.cost + t ≤ (iter P O c t s).cost := by
  induction t with
  | zero => simp [iter_zero]
  | succ t ih =>
    have := ih (fun t' ht' => h t' (by omega))
    rw [iter_succ']
    have := cost_step_of_not_halted (O := O) (c := c) (h t (by omega))
    omega

/-- If the run from `s` halts at step `n` with total cost at most `B` above `s.cost`, then the
state after `B` steps is the halting state. -/
theorem iter_budget {s : State} {n B : ℕ} (hh : isHalted P (iter P O c n s) = true)
    (hc : (iter P O c n s).cost ≤ s.cost + B) : iter P O c B s = iter P O c n s := by
  classical
  have ex : ∃ t, isHalted P (iter P O c t s) = true := ⟨n, hh⟩
  let n0 := Nat.find ex
  have h0 : isHalted P (iter P O c n0 s) = true := Nat.find_spec ex
  have hn0 : n0 ≤ n := Nat.find_min' ex hh
  have before : ∀ t' < n0, isHalted P (iter P O c t' s) = false := fun t' ht' => by
    cases e : isHalted P (iter P O c t' s)
    · rfl
    · exact absurd e (Nat.find_min ex ht')
  have c0 := cost_before_halt (O := O) (c := c) s n0 before
  rw [iter_stable h0 hn0] at hc ⊢
  exact iter_stable h0 (by omega)

end CongruencyTURam
end -- Core.lean


section -- Lean/Ram/Spec.lean
/-! # Verified RAM toolkit, part 2: segment specifications and the glue theorem

`Spec P O c Inv pre post k`: from every state satisfying `pre` and the global invariant `Inv`,
the machine reaches a state satisfying `post`, every intermediate state satisfies `Inv`, and the
cost grows by at most `k`. The invariant carries the register bit-length bound. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

variable {P : Program} {O : Oracle} {c : ℕ → Bool}

def Spec (P : Program) (O : Oracle) (c : ℕ → Bool) (Inv pre post : State → Prop) (k : ℕ) :
    Prop :=
  ∀ s, pre s → Inv s → ∃ n, (∀ i ≤ n, Inv (iter P O c i s)) ∧ post (iter P O c n s) ∧
    (iter P O c n s).cost ≤ s.cost + k

variable {Inv : State → Prop}

theorem Spec.weaken {pre pre' post post' : State → Prop} {k k' : ℕ}
    (h : Spec P O c Inv pre post k) (hpre : ∀ s, pre' s → pre s) (hpost : ∀ s, post s → post' s)
    (hk : k ≤ k') : Spec P O c Inv pre' post' k' := fun s hs hi => by
  obtain ⟨n, h1, h2, h3⟩ := h s (hpre s hs) hi
  exact ⟨n, h1, hpost _ h2, by omega⟩

theorem Spec.refl {pre : State → Prop} : Spec P O c Inv pre pre 0 :=
  fun s hs hi => ⟨0, fun i hi' => by rw [Nat.le_zero.mp hi']; exact hi, hs, le_refl _⟩

theorem Spec.seq {pre mid post : State → Prop} {k₁ k₂ : ℕ}
    (h₁ : Spec P O c Inv pre mid k₁) (h₂ : Spec P O c Inv mid post k₂) :
    Spec P O c Inv pre post (k₁ + k₂) := fun s hs hi => by
  obtain ⟨n₁, a₁, b₁, c₁⟩ := h₁ s hs hi
  obtain ⟨n₂, a₂, b₂, c₂⟩ := h₂ _ b₁ (a₁ n₁ le_rfl)
  refine ⟨n₁ + n₂, fun i hi' => ?_, by rwa [iter_add], by rw [iter_add]; omega⟩
  rcases le_total i n₁ with h | h
  · exact a₁ i h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [iter_add]; exact a₂ d (by omega)

/-- One machine step. -/
theorem Spec.step {pre post : State → Prop} {k : ℕ}
    (h : ∀ s, pre s → Inv s → Inv (CongruencyTU.step P O c s) ∧ post (CongruencyTU.step P O c s) ∧
      (CongruencyTU.step P O c s).cost ≤ s.cost + k) :
    Spec P O c Inv pre post k := fun s hs hi => by
  obtain ⟨a, b, d⟩ := h s hs hi
  refine ⟨1, fun i hi' => ?_, b, d⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi' with rfl | rfl
  · exact hi
  · exact a

/-- Case split on a decidable property of the starting state. -/
theorem Spec.cases {pre post : State → Prop} {k : ℕ} (q : State → Prop)
    (h₁ : Spec P O c Inv (fun s => pre s ∧ q s) post k)
    (h₂ : Spec P O c Inv (fun s => pre s ∧ ¬ q s) post k) : Spec P O c Inv pre post k :=
  fun s hs hi => by
  by_cases hq : q s
  · exact h₁ s ⟨hs, hq⟩ hi
  · exact h₂ s ⟨hs, hq⟩ hi

/-- Existentially quantified preconditions. -/
theorem Spec.exists {α : Type*} {pre : α → State → Prop} {post : State → Prop} {k : ℕ}
    (h : ∀ a, Spec P O c Inv (pre a) post k) : Spec P O c Inv (fun s => ∃ a, pre a s) post k :=
  fun s ⟨a, hs⟩ hi => h a s hs hi

/-- A counted loop: `I v` holds at the loop head with `v` iterations left. -/
theorem Spec.loop (I : ℕ → State → Prop) {k : ℕ}
    (body : ∀ v, Spec P O c Inv (I (v + 1)) (I v) k) (v : ℕ) :
    Spec P O c Inv (I v) (I 0) (v * k) := by
  induction v with
  | zero => simpa using (Spec.refl (P := P) (O := O) (c := c) (Inv := Inv) (pre := I 0))
  | succ v ih => exact ((body v).seq ih).weaken (fun _ h => h) (fun _ h => h) (by ring_nf; omega)

theorem eval_mono (q : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : q.eval x ≤ q.eval y := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-- **Glue.** A specification of the whole deterministic run yields `DetRunOK` and the output. -/
theorem detRun_of_spec {I : List ℤ} {p q : Polynomial ℕ} {out : List ℤ} {k : ℕ}
    (hspec : Spec P noOracle noCoins Inv (fun s => s = initState I)
      (fun s => isHalted P s = true ∧ outputOf s = out) k)
    (hinit : Inv (initState I)) (hk : k ≤ p.eval I.length)
    (hInv : ∀ s, Inv s → ∀ j, Nat.size (s.reg j).natAbs ≤ q.eval (bitSize I + 0 + s.ansBits)) :
    DetRunOK P I p q ∧ detOut P I p = out := by
  obtain ⟨n, hI, ⟨hh, hout⟩, hc⟩ := hspec _ rfl hinit
  have c0 : (initState I).cost = 0 := rfl
  refine ⟨⟨⟨n, ?_, ?_⟩, fun t j => ?_⟩, ?_⟩
  · rw [run_eq_iter]; exact hh
  · rw [run_eq_iter]; omega
  · rw [run_eq_iter]
    rcases le_total t n with h | h
    · exact hInv _ (hI t h) j
    · rw [iter_stable hh h]; exact hInv _ (hI n le_rfl) j
  · unfold detOut outputAfter
    rw [run_eq_iter, iter_budget hh (by omega)]
    exact hout

end CongruencyTURam
end -- Spec.lean


section -- Lean/Ram/Lang.lean
/-! # Verified RAM toolkit, part 3: a structured language and its verified compiler

Statements: basic instructions, sequencing, `if R[a] ≤ R[b]` and `while R[a] ≤ R[b]`. A big-step
semantics `Exec` with exact cost and an invariant on every intermediate register file; `comp_spec`
shows that the compiled code realises it on the RAM. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

/-- Register effect of a basic (non-control, non-coin, non-query) instruction. -/
def basicEval : Instr → (ℕ → ℤ) → (ℕ → ℤ)
  | .const d v, r => Function.update r d v
  | .copy d a, r => Function.update r d (r a)
  | .add d a b, r => Function.update r d (r a + r b)
  | .sub d a b, r => Function.update r d (r a - r b)
  | .mul d a b, r => Function.update r d (r a * r b)
  | .div d a b, r => Function.update r d (r a / r b)
  | .mod d a b, r => Function.update r d (r a % r b)
  | .load d a, r => Function.update r d (r (r a).toNat)
  | .store a v, r => Function.update r (r a).toNat (r v)
  | _, r => r

def IsBasic : Instr → Prop
  | .const .. | .copy .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .load .. | .store .. =>
    True
  | _ => False

inductive Stmt where
  | op (i : Instr)
  | seq (s₁ s₂ : Stmt)
  | ite (a b : ℕ) (s₁ s₂ : Stmt)
  | loop (a b : ℕ) (body : Stmt)

namespace Stmt

def len : Stmt → ℕ
  | op _ => 1
  | seq s₁ s₂ => s₁.len + s₂.len
  | ite _ _ s₁ s₂ => s₁.len + s₂.len + 2
  | loop _ _ s => s.len + 3

/-- Code for `s` placed at address `o`. Unconditional jumps are `jle 0 0 t`. -/
def comp : Stmt → ℕ → List Instr
  | op i, _ => [i]
  | seq s₁ s₂, o => s₁.comp o ++ s₂.comp (o + s₁.len)
  | ite a b s₁ s₂, o => [.jle a b (o + s₂.len + 2)] ++ s₂.comp (o + 1) ++
      [.jle 0 0 (o + s₂.len + 2 + s₁.len)] ++ s₁.comp (o + s₂.len + 2)
  | loop a b s, o => [.jle a b (o + 2), .jle 0 0 (o + s.len + 3)] ++ s.comp (o + 2) ++ [.jle 0 0 o]

theorem comp_length (s : Stmt) (o : ℕ) : (s.comp o).length = s.len := by
  induction s generalizing o <;> simp [comp, len, *] <;> omega

end Stmt

/-- Big-step semantics with exact cost; every intermediate register file satisfies `Inv`. -/
inductive Exec (Inv : (ℕ → ℤ) → Prop) : Stmt → (ℕ → ℤ) → (ℕ → ℤ) → ℕ → Prop
  | op {i r} : IsBasic i → Inv (basicEval i r) → Exec Inv (.op i) r (basicEval i r) 1
  | seq {s₁ s₂ r r₁ r₂ k₁ k₂} : Exec Inv s₁ r r₁ k₁ → Exec Inv s₂ r₁ r₂ k₂ →
      Exec Inv (.seq s₁ s₂) r r₂ (k₁ + k₂)
  | iteT {a b s₁ s₂ r r' k} : r a ≤ r b → Exec Inv s₁ r r' k → Exec Inv (.ite a b s₁ s₂) r r' (k + 1)
  | iteF {a b s₁ s₂ r r' k} : ¬ r a ≤ r b → Exec Inv s₂ r r' k →
      Exec Inv (.ite a b s₁ s₂) r r' (k + 2)
  | loopT {a b s r r₁ r₂ k₁ k₂} : r a ≤ r b → Exec Inv s r r₁ k₁ → Exec Inv (.loop a b s) r₁ r₂ k₂ →
      Exec Inv (.loop a b s) r r₂ (k₁ + k₂ + 2)
  | loopF {a b s r} : ¬ r a ≤ r b → Exec Inv (.loop a b s) r r 2

/-- `l` sits in `P` at address `o`. -/
def CodeAt (P : Program) (o : ℕ) (l : List Instr) : Prop :=
  ∀ i (h : i < l.length), P[o + i]? = some l[i]

theorem CodeAt.left {P : Program} {o : ℕ} {l₁ l₂ : List Instr} (h : CodeAt P o (l₁ ++ l₂)) :
    CodeAt P o l₁ := fun i hi => by
  have := h i (by simp; omega)
  rw [this]; simp [List.getElem_append_left hi]

theorem CodeAt.right {P : Program} {o : ℕ} {l₁ l₂ : List Instr} (h : CodeAt P o (l₁ ++ l₂)) :
    CodeAt P (o + l₁.length) l₂ := fun i hi => by
  have := h (l₁.length + i) (by simp; omega)
  rw [← add_assoc] at this; rw [this]; simp

theorem CodeAt.get {P : Program} {o : ℕ} {l : List Instr} (h : CodeAt P o l) {i : ℕ}
    (hi : i < l.length) : P[o + i]? = some l[i] := h i hi

theorem CodeAt.head {P : Program} {o : ℕ} {x : Instr} {l : List Instr} (h : CodeAt P o (x :: l)) :
    P[o]? = some x := by have := h 0 (by simp); rw [Nat.add_zero] at this; exact this

variable {P : Program} {O : Oracle} {c : ℕ → Bool}

theorem step_basic {s : State} {i : Instr} (hP : P[s.pc]? = some i) (hb : IsBasic i) :
    CongruencyTU.step P O c s =
      { s with reg := basicEval i s.reg, pc := s.pc + 1, cost := s.cost + 1 } := by
  unfold CongruencyTU.step
  rw [hP]
  cases i <;> simp_all [IsBasic, basicEval, State.setNext]

theorem step_jle {s : State} {a b t : ℕ} (hP : P[s.pc]? = some (.jle a b t)) :
    CongruencyTU.step P O c s =
      { s with pc := if s.reg a ≤ s.reg b then t else s.pc + 1, cost := s.cost + 1 } := by
  unfold CongruencyTU.step
  rw [hP]

/-- The register-only view of a run of compiled code. -/
def At (o : ℕ) (r : ℕ → ℤ) (s : State) : Prop := s.pc = o ∧ s.reg = r

/-- **Compiler correctness.** -/
theorem comp_spec {Inv : (ℕ → ℤ) → Prop} {st : Stmt} {r r' : ℕ → ℤ} {k : ℕ}
    (hx : Exec Inv st r r' k) :
    ∀ o, CodeAt P o (st.comp o) →
      Spec P O c (fun s => Inv s.reg) (At o r) (At (o + st.len) r') k := by
  induction hx with
  | @op i r hb hinv =>
    intro o hc
    refine Spec.step fun s ⟨hpc, hr⟩ _ => ?_
    have hP : P[s.pc]? = some i := by rw [hpc]; simpa [Stmt.comp] using hc.head
    rw [step_basic hP hb]
    exact ⟨by simpa [hr] using hinv, ⟨by simp [hpc, Stmt.len], by simp [hr]⟩, by simp⟩
  | @seq s₁ s₂ r r₁ r₂ k₁ k₂ _ _ ih₁ ih₂ =>
    intro o hc
    have h₁ := ih₁ o hc.left
    have h₂ := ih₂ (o + s₁.len) (by
      have := hc.right; rwa [Stmt.comp_length] at this)
    exact (h₁.seq h₂).weaken (fun _ h => h) (fun s h => by
      simpa [At, Stmt.len, add_assoc] using h) le_rfl
  | @iteT a b s₁ s₂ r r' k hab _ ih =>
    intro o hc
    simp only [Stmt.comp] at hc
    have hj : P[o]? = some (.jle a b (o + s₂.len + 2)) := by
      have := hc.left.left.left; simpa using this.head
    have hcode : CodeAt P (o + s₂.len + 2) (s₁.comp (o + s₂.len + 2)) := by
      have := hc.right; simpa [Stmt.comp_length, add_assoc] using this
    have jump : Spec P O c (fun s => Inv s.reg) (At o r) (At (o + s₂.len + 2) r) 1 :=
      Spec.step fun s ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj)]
        refine ⟨hi, ⟨?_, hr⟩, by simp⟩
        simp [hr, hab]
    exact (jump.seq (ih _ hcode)).weaken (fun _ h => h)
      (fun s h => by simpa [At, Stmt.len, add_comm, add_left_comm, add_assoc] using h) (by omega)
  | @iteF a b s₁ s₂ r r' k hab _ ih =>
    intro o hc
    simp only [Stmt.comp] at hc
    have hj : P[o]? = some (.jle a b (o + s₂.len + 2)) := by
      have := hc.left.left.left; simpa using this.head
    have hcode : CodeAt P (o + 1) (s₂.comp (o + 1)) := by
      have := hc.left.left.right; simpa using this
    have hj2 : P[o + 1 + s₂.len]? = some (.jle 0 0 (o + s₂.len + 2 + s₁.len)) := by
      have := hc.left.right; rw [show o + 1 + s₂.len = o + (s₂.len + 1) by omega]
      simpa [Stmt.comp_length, add_assoc] using this.head
    have jump : Spec P O c (fun s => Inv s.reg) (At o r) (At (o + 1) r) 1 :=
      Spec.step fun s ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj)]
        exact ⟨hi, ⟨by simp [hr, hab, hpc], hr⟩, by simp⟩
    have jump2 : Spec P O c (fun s => Inv s.reg) (At (o + 1 + s₂.len) r')
        (At (o + (s₁.len + s₂.len + 2)) r') 1 :=
      Spec.step fun s ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj2)]
        exact ⟨hi, ⟨by simp; omega, hr⟩, by simp⟩
    exact ((jump.seq (ih _ hcode)).seq jump2).weaken (fun _ h => h)
      (fun s h => by simpa [Stmt.len] using h) (by omega)
  | @loopT a b s r r₁ r₂ k₁ k₂ hab _ _ ihb ihl =>
    intro o hc
    have hc' := hc
    simp only [Stmt.comp] at hc
    have hj : P[o]? = some (.jle a b (o + 2)) := by
      have := hc.left.left; simpa using this.head
    have hcode : CodeAt P (o + 2) (s.comp (o + 2)) := by
      have := hc.left.right; simpa using this
    have hback : P[o + 2 + s.len]? = some (.jle 0 0 o) := by
      have := hc.right; rw [show o + 2 + s.len = o + (s.len + 2) by omega]
      simpa [Stmt.comp_length, add_assoc] using this.head
    have jump : Spec P O c (fun s => Inv s.reg) (At o r) (At (o + 2) r) 1 :=
      Spec.step fun s ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj)]
        exact ⟨hi, ⟨by simp [hr, hab], hr⟩, by simp⟩
    have back : Spec P O c (fun s => Inv s.reg) (At (o + 2 + s.len) r₁) (At o r₁) 1 :=
      Spec.step fun s' ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hback)]
        exact ⟨hi, ⟨by simp, hr⟩, by simp⟩
    exact (((jump.seq (ihb _ hcode)).seq back).seq (ihl o hc')).weaken (fun _ h => h)
      (fun _ h => h) (by omega)
  | @loopF a b s r hab =>
    intro o hc
    simp only [Stmt.comp] at hc
    have hj : P[o]? = some (.jle a b (o + 2)) := by
      have := hc.left.left; simpa using this.head
    have hj2 : P[o + 1]? = some (.jle 0 0 (o + s.len + 3)) := by
      have := hc.left.left; simpa using this.get (i := 1) (by simp)
    have jump : Spec P O c (fun s => Inv s.reg) (At o r) (At (o + 1) r) 1 :=
      Spec.step fun s' ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj)]
        exact ⟨hi, ⟨by simp [hr, hab, hpc], hr⟩, by simp⟩
    have exit : Spec P O c (fun s => Inv s.reg) (At (o + 1) r) (At (o + (s.len + 3)) r) 1 :=
      Spec.step fun s' ⟨hpc, hr⟩ hi => by
        rw [step_jle (by rw [hpc]; exact hj2)]
        exact ⟨hi, ⟨by simp; omega, hr⟩, by simp⟩
    exact (jump.seq exit).weaken (fun _ h => h) (fun _ h => by simpa [Stmt.len] using h) le_rfl

/-- The whole program: compiled statement followed by `halt`. -/
def Stmt.prog (st : Stmt) : Program := st.comp 0 ++ [.halt]

/-- **Top-level glue for structured programs.** -/
theorem detRun_of_exec {st : Stmt} {I : List ℤ} {p q : Polynomial ℕ} {Inv : (ℕ → ℤ) → Prop}
    {r' : ℕ → ℤ} {k : ℕ}
    (hx : Exec Inv st (initState I).reg r' k) (hinit : Inv (initState I).reg)
    (hk : k ≤ p.eval I.length)
    (hInv : ∀ r, Inv r → ∀ j, Nat.size (r j).natAbs ≤ q.eval (bitSize I)) :
    DetRunOK st.prog I p q ∧ detOut st.prog I p = readBlock r' 0 (r' 0).toNat := by
  have hc : CodeAt st.prog 0 (st.comp 0) := fun i hi => by
    simp only [Nat.zero_add, Stmt.prog]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have sp := comp_spec (O := noOracle) (c := noCoins) hx 0 hc
  refine detRun_of_spec (Inv := fun s => Inv s.reg) (k := k) ?_ hinit hk
    (fun s hs j => (hInv _ hs j).trans (eval_mono q (by omega)))
  refine (sp.weaken (fun s h => ⟨by rw [h]; rfl, by rw [h]⟩) (fun s ⟨hpc, hr⟩ => ⟨?_, ?_⟩) le_rfl)
  · unfold isHalted
    have : st.prog[s.pc]? = some .halt := by
      rw [hpc]; simp [Stmt.prog, ← Stmt.comp_length st 0]
    rw [this]
  · simp [outputOf, hr]

end CongruencyTURam
end -- Lang.lean


section -- Lean/Ram/Block.lean
/-! # Verified RAM toolkit, part 4: straight-line blocks and register frames -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

/-- Sequential composition of a list of statements (`skip` is an empty block). -/
def Stmt.seqs : List Stmt → Stmt
  | [] => .op (.const 0 0)  -- never used on an empty list in practice
  | [s] => s
  | s :: ss => .seq s (Stmt.seqs ss)

/-- A straight-line block of basic instructions. -/
def Stmt.block (l : List Instr) : Stmt := Stmt.seqs (l.map .op)

/-- Effect of a list of basic instructions. -/
def evalList (l : List Instr) (r : ℕ → ℤ) : ℕ → ℤ := l.foldl (fun r i => basicEval i r) r

/-- Every prefix-state of a run of `l` from `r` satisfies `Inv`. -/
def InvAlong (Inv : (ℕ → ℤ) → Prop) : List Instr → (ℕ → ℤ) → Prop
  | [], _ => True
  | i :: l, r => Inv (basicEval i r) ∧ InvAlong Inv l (basicEval i r)

theorem exec_block {Inv : (ℕ → ℤ) → Prop} :
    ∀ (l : List Instr) (r : ℕ → ℤ), l ≠ [] → (∀ i ∈ l, IsBasic i) → InvAlong Inv l r →
      Exec Inv (Stmt.block l) r (evalList l r) l.length := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons i l ih =>
    intro r _ hb hinv
    obtain ⟨h1, h2⟩ := hinv
    cases l with
    | nil =>
      simpa [Stmt.block, Stmt.seqs, evalList] using Exec.op (hb i (by simp)) h1
    | cons j l =>
      have := ih (basicEval i r) (by simp) (fun x hx => hb x (by simp [hx])) h2
      have e := Exec.seq (Exec.op (Inv := Inv) (r := r) (hb i (by simp)) h1) this
      simpa [Stmt.block, Stmt.seqs, evalList, Nat.add_comm] using e

theorem evalList_append (l₁ l₂ : List Instr) (r : ℕ → ℤ) :
    evalList (l₁ ++ l₂) r = evalList l₂ (evalList l₁ r) := by
  simp [evalList, List.foldl_append]

theorem evalList_cons (i : Instr) (l : List Instr) (r : ℕ → ℤ) :
    evalList (i :: l) r = evalList l (basicEval i r) := rfl

theorem evalList_nil (r : ℕ → ℤ) : evalList [] r = r := rfl

theorem InvAlong_append {Inv : (ℕ → ℤ) → Prop} (l₁ l₂ : List Instr) (r : ℕ → ℤ) :
    InvAlong Inv (l₁ ++ l₂) r ↔ InvAlong Inv l₁ r ∧ InvAlong Inv l₂ (evalList l₁ r) := by
  induction l₁ generalizing r with
  | nil => simp [InvAlong, evalList]
  | cons i l ih => simp [InvAlong, ih, evalList_cons, and_assoc]

/-- Registers a basic instruction may write. -/
def destOf (r : ℕ → ℤ) : Instr → ℕ
  | .const d _ | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ | .mod d _ _
  | .load d _ => d
  | .store a _ => (r a).toNat
  | _ => 0

theorem basicEval_frame (i : Instr) (r : ℕ → ℤ) (j : ℕ) (h : j ≠ destOf r i) :
    basicEval i r j = r j := by
  cases i <;> simp_all [basicEval, destOf, Function.update_of_ne]

theorem basicEval_dest (i : Instr) (hb : IsBasic i) (r : ℕ → ℤ) :
    ∃ v, basicEval i r = Function.update r (destOf r i) v := by
  cases i <;> simp_all [IsBasic, basicEval, destOf] <;> exact ⟨_, rfl⟩

/-- A statement that never stores and writes only registers in `[1, K]` preserves registers
above `K`. Proved for blocks; statements are handled by `Exec.frame` below. -/
def WritesLE (K : ℕ) : Stmt → Prop
  | .op i => IsBasic i ∧ (∀ a s, i ≠ .store a s) ∧ ∀ r, destOf r i ≤ K
  | .seq s₁ s₂ => WritesLE K s₁ ∧ WritesLE K s₂
  | .ite _ _ s₁ s₂ => WritesLE K s₁ ∧ WritesLE K s₂
  | .loop _ _ s => WritesLE K s

theorem Exec.frame {Inv : (ℕ → ℤ) → Prop} {K : ℕ} {st : Stmt} {r r' : ℕ → ℤ} {k : ℕ}
    (hx : Exec Inv st r r' k) (hw : WritesLE K st) : ∀ j, K < j → r' j = r j := by
  induction hx with
  | @op i r hb _ =>
    intro j hj
    exact basicEval_frame i r j (by have := hw.2.2 r; omega)
  | seq _ _ ih₁ ih₂ => intro j hj; rw [ih₂ hw.2 j hj, ih₁ hw.1 j hj]
  | iteT _ _ ih => exact ih hw.1
  | iteF _ _ ih => exact ih hw.2
  | loopT _ _ _ ih₁ ih₂ => intro j hj; rw [ih₂ hw j hj, ih₁ hw j hj]
  | loopF _ => intro _ _; rfl

end CongruencyTURam
end -- Block.lean


section -- Lean/Ram/Prologue.lean
/-! # Verified RAM toolkit, part 5: the prologue that frees working registers `1..K`

The input occupies `R[0..n]`. With `D = 2^t * n > K` (for `n ≥ 1`), the prologue saves `R[i]` at
`R[D*i]` for `1 ≤ i ≤ K`, stores `D` in register `regD`, and restores `R0 = n`. Afterwards input
cell `j` (1-based) is at `D*j` if `j ≤ K` and at `j` otherwise. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

/-- Save step for register `i`: `R1 := i; R1 := R1 * R0; R[R1] := R[i]`. -/
def saveStep (i : ℕ) : List Instr := [.const 1 i, .mul 1 1 0, .store 1 i]

def saves : ℕ → ℕ → List Instr
  | _, 0 => []
  | i, c + 1 => saveStep i ++ saves (i + 1) c

/-- The prologue instruction list. -/
def prologueList (K t regD : ℕ) : List Instr :=
  List.replicate t (.add 0 0 0) ++ [.store 0 1] ++ saves 2 (K - 1) ++
    [.copy regD 0, .const 1 ((2 : ℤ) ^ t), .div 0 0 1]

theorem eval_doublings (s : ℕ) (r : ℕ → ℤ) :
    evalList (List.replicate s (.add 0 0 0)) r = Function.update r 0 (2 ^ s * r 0) := by
  induction s generalizing r with
  | zero => simp [evalList_nil]
  | succ s ih =>
    rw [List.replicate_succ, evalList_cons, ih]
    funext j
    by_cases h : j = 0
    · subst h; simp [basicEval, pow_succ]; ring
    · simp [basicEval, Function.update_of_ne h]

theorem eval_saveStep (i : ℕ) (hi : i ≠ 1) (r : ℕ → ℤ) (D : ℕ) (hD : r 0 = D) :
    evalList (saveStep i) r =
      Function.update (Function.update r 1 ((i : ℤ) * D)) (i * D) (r i) := by
  simp only [saveStep, evalList_cons, evalList_nil, basicEval]
  have h01 : (0 : ℕ) ≠ 1 := by omega
  simp only [Function.update_self, Function.update_of_ne h01, hD, Function.update_of_ne hi,
    Function.update_idem]
  congr 1

/-- State invariant during the saves: registers `D*j` for `start ≤ j < i` hold `orig j`. -/
theorem eval_saves (D : ℕ) (K : ℕ) (hDK : K < D) (orig : ℕ → ℤ) :
    ∀ (c i : ℕ) (r : ℕ → ℤ), 2 ≤ i → i + c ≤ K + 1 → r 0 = D →
      (∀ j, i ≤ j → j ≤ K → r j = orig j) →
      let r' := evalList (saves i c) r
      r' 0 = D ∧ (∀ j, i ≤ j → j < i + c → r' (D * j) = orig j) ∧
        (∀ x, x ≠ 1 → (∀ j, i ≤ j → j < i + c → x ≠ D * j) → r' x = r x) := by
  intro c
  induction c with
  | zero => intro i r _ _ h0 _; simp [saves, evalList_nil, h0]; omega
  | succ c ih =>
    intro i r hi hc h0 horig
    simp only [saves]
    rw [evalList_append, eval_saveStep i (by omega) r D h0]
    set r₁ := Function.update (Function.update r 1 ((i : ℤ) * (D : ℤ))) (i * D) (r i)
    have hiD : i * D ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have r₁0 : r₁ 0 = D := by
      simp only [r₁]
      rw [Function.update_of_ne (Ne.symm hiD), Function.update_of_ne (by omega), h0]
    have r₁x : ∀ x, x ≠ 1 → x ≠ D * i → r₁ x = r x := fun x h1 h2 => by
      simp only [r₁]
      rw [Function.update_of_ne (by rw [mul_comm]; exact h2), Function.update_of_ne h1]
    have r₁orig : ∀ j, i + 1 ≤ j → j ≤ K → r₁ j = orig j := fun j h1 h2 => by
      rw [r₁x j (by omega) (by
        intro e
        have : D * i ≥ D * 2 := Nat.mul_le_mul_left _ hi
        omega)]
      exact horig j (by omega) h2
    have r₁Di : r₁ (D * i) = orig i := by
      simp only [r₁]
      rw [mul_comm D i, Function.update_self]
      exact horig i le_rfl (by omega)
    obtain ⟨a0, a1, a2⟩ := ih (i + 1) r₁ (by omega) (by omega) r₁0 r₁orig
    refine ⟨a0, fun j hj1 hj2 => ?_, fun x hx1 hx2 => ?_⟩
    · rcases Nat.eq_or_lt_of_le hj1 with rfl | hj1
      · rw [a2 (D * i) (by
            intro e
            have : D * i ≥ D * 2 := Nat.mul_le_mul_left _ hi
            omega) (fun j' h1 _ e => by
            have : D * i < D * j' := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega)]
        exact r₁Di
      · exact a1 j (by omega) (by omega)
    · rw [a2 x hx1 (fun j' h1 h2 => hx2 j' (by omega) (by omega))]
      exact r₁x x hx1 (hx2 i le_rfl (by omega))

end CongruencyTURam

namespace CongruencyTURam

/-- All registers bounded by `B`. -/
def Bounded (B : ℤ) (r : ℕ → ℤ) : Prop := ∀ j, |r j| ≤ B

theorem Bounded.update {B : ℤ} {r : ℕ → ℤ} (h : Bounded B r) (d : ℕ) {v : ℤ} (hv : |v| ≤ B) :
    Bounded B (Function.update r d v) := fun j => by
  by_cases e : j = d
  · subst e; simpa using hv
  · rw [Function.update_of_ne e]; exact h j

/-- Input cell `j` (1-based) after the prologue. -/
def inAddr (K D j : ℕ) : ℕ := if j ≤ K then D * j else j

def InputAt (K D : ℕ) (I : List ℤ) (r : ℕ → ℤ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ I.length → r (inAddr K D j) = I.getD (j - 1) 0

theorem invAlong_doublings (B : ℤ) (s : ℕ) (r : ℕ → ℤ) (hr : Bounded B r) (h0 : 0 ≤ r 0)
    (hB : 2 ^ s * r 0 ≤ B) : InvAlong (Bounded B) (List.replicate s (.add 0 0 0)) r := by
  induction s generalizing r with
  | zero => trivial
  | succ s ih =>
    rw [List.replicate_succ]
    have hv : |r 0 + r 0| ≤ B := by
      rw [abs_of_nonneg (by omega)]
      have : (2 : ℤ) ≤ 2 ^ (s + 1) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    refine ⟨hr.update 0 hv, ih _ (hr.update 0 hv) (by simp [basicEval]; omega) ?_⟩
    simp only [basicEval, Function.update_self]
    calc 2 ^ s * (r 0 + r 0) = 2 ^ (s + 1) * r 0 := by ring
      _ ≤ B := hB

theorem invAlong_saves (B : ℤ) (D : ℕ) (hD1 : 1 ≤ D) :
    ∀ (c i : ℕ) (r : ℕ → ℤ), Bounded B r → r 0 = D → i ≠ 1 → 1 ≤ i →
      ((i + c : ℕ) : ℤ) * D ≤ B → InvAlong (Bounded B) (saves i c) r := by
  intro c
  induction c with
  | zero => intros; trivial
  | succ c ih =>
    intro i r hr h0 hi hi1 hB
    simp only [saves]
    rw [InvAlong_append]
    have hD : (0 : ℤ) ≤ D := by positivity
    have b1 : |(i : ℤ)| ≤ B := by
      rw [abs_of_nonneg (by positivity)]
      have : (i : ℤ) ≤ ((i + (c + 1) : ℕ) : ℤ) := by push_cast; omega
      have : (1 : ℤ) ≤ D := by exact_mod_cast hD1
      nlinarith
    have b2 : |(i : ℤ) * D| ≤ B := by
      rw [abs_of_nonneg (by positivity)]
      have : (i : ℤ) ≤ ((i + (c + 1) : ℕ) : ℤ) := by push_cast; omega
      nlinarith
    refine ⟨?_, ?_⟩
    · simp only [saveStep, InvAlong, basicEval, Function.update_self, Function.update_of_ne
        (show (0 : ℕ) ≠ 1 by omega), h0]
      refine ⟨hr.update 1 b1, (hr.update 1 b1).update 1 b2, ?_, trivial⟩
      apply ((hr.update 1 b1).update 1 b2).update
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact hr i
    · rw [eval_saveStep i hi r D h0]
      refine ih (i + 1) _ ((hr.update 1 b2).update _ (hr i)) ?_ (by omega) (by omega)
        (by push_cast at hB ⊢; linarith)
      rw [Function.update_of_ne (Ne.symm (Nat.mul_ne_zero (by omega) (by omega))),
        Function.update_of_ne (by omega), h0]

end CongruencyTURam

namespace CongruencyTURam

theorem saves_basic : ∀ (c i : ℕ), ∀ x ∈ saves i c, IsBasic x := by
  intro c
  induction c with
  | zero => intro i x hx; simp [saves] at hx
  | succ c ih =>
    intro i x hx
    simp only [saves, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [saveStep, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> trivial
    · exact ih _ x hx

theorem initState_reg (I : List ℤ) (j : ℕ) (hj : j ≠ 0) : (initState I).reg j = I.getD (j - 1) 0 := by
  simp [initState, hj]

theorem InvAlong.last {Inv : (ℕ → ℤ) → Prop} :
    ∀ (l : List Instr) (r : ℕ → ℤ), InvAlong Inv l r → Inv r → Inv (evalList l r) := by
  intro l
  induction l with
  | nil => intro r _ h; exact h
  | cons i l ih => intro r h _; exact ih _ h.2 h.1

/-- **The prologue.** -/
theorem prologue_spec (K t regD : ℕ) (hK : 1 ≤ K) (hreg2 : 2 ≤ regD) (hregK : regD ≤ K)
    (hKt : K < 2 ^ t) (I : List ℤ) (hn : 1 ≤ I.length) (D : ℕ) (hDdef : D = 2 ^ t * I.length)
    (B : ℤ) (hB : Bounded B (initState I).reg) (hBD : ((D * (K + 1) : ℕ) : ℤ) ≤ B) :
    ∃ r', Exec (Bounded B) (Stmt.block (prologueList K t regD)) (initState I).reg r'
        (prologueList K t regD).length ∧
      r' 0 = I.length ∧ r' regD = D ∧ InputAt K D I r' := by
  have hDK : K < D := by
    have : 2 ^ t ≤ D := hDdef ▸ Nat.le_mul_of_pos_right _ hn
    omega
  have hDn : I.length < D := by
    have : 2 ≤ 2 ^ t := by
      calc 2 ≤ K + 1 := by omega
        _ ≤ 2 ^ t := hKt
    rw [hDdef]
    calc I.length < 2 * I.length := by omega
      _ ≤ 2 ^ t * I.length := Nat.mul_le_mul_right _ this
  have bD : (D : ℤ) ≤ B := le_trans (by push_cast; nlinarith) hBD
  have bDK : ((D * (K + 1) : ℕ) : ℤ) ≤ B := hBD
  have hDz : ((2 : ℤ) ^ t * (I.length : ℤ)) = (D : ℤ) := by rw [hDdef]; push_cast; ring
  have b2t : |(2 : ℤ) ^ t| ≤ B := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ bD
    rw [← hDz]
    have : (1 : ℤ) ≤ I.length := by exact_mod_cast hn
    nlinarith [show (0 : ℤ) ≤ 2 ^ t by positivity]
  let init := (initState I).reg
  have init0 : init 0 = I.length := by simp [init, initState]
  -- stage 1
  have r1e : evalList (List.replicate t (.add 0 0 0)) init = Function.update init 0 (D : ℤ) := by
    rw [eval_doublings, init0, hDz]
  -- stage 2
  let r2 := Function.update (Function.update init 0 (D : ℤ)) D (init 1)
  have r2e : basicEval (.store 0 1) (Function.update init 0 (D : ℤ)) = r2 := by
    simp only [basicEval, Function.update_self, Function.update_of_ne (show (1 : ℕ) ≠ 0 by omega),
      Int.toNat_natCast, r2]
  have r2j : ∀ j, j ≠ 0 → j ≠ D → r2 j = init j := fun j h0 hD => by
    simp only [r2]; rw [Function.update_of_ne hD, Function.update_of_ne h0]
  have r20 : r2 0 = D := by
    simp only [r2]; rw [Function.update_of_ne (by omega), Function.update_self]
  have bInit : Bounded B init := hB
  have b2 : Bounded B r2 :=
    (bInit.update 0 (by rw [abs_of_nonneg (by positivity)]; exact bD)).update D (hB 1)
  -- stage 3
  obtain ⟨r30, r3D, r3x⟩ := eval_saves D K hDK init (K - 1) 2 r2 le_rfl (by omega) r20
    (fun j hj1 hj2 => r2j j (by omega) (by omega))
  have inv3 := invAlong_saves B D (by omega) (K - 1) 2 r2 b2 r20 (by omega) (by omega)
    (by refine le_trans ?_ bDK
        have : 2 + (K - 1) = K + 1 := by omega
        rw [this]; push_cast; nlinarith)
  have b3 : Bounded B (evalList (saves 2 (K - 1)) r2) := InvAlong.last _ _ inv3 b2
  generalize hr3 : evalList (saves 2 (K - 1)) r2 = r3 at r30 r3D r3x b3
  -- stage 4
  let fin : List Instr := [.copy regD 0, .const 1 ((2 : ℤ) ^ t), .div 0 0 1]
  have hreg0 : regD ≠ 0 := by omega
  have hreg1 : regD ≠ 1 := by omega
  have r4e : evalList fin r3 = Function.update (Function.update (Function.update r3 regD D) 1
      ((2 : ℤ) ^ t)) 0 I.length := by
    simp only [fin, evalList_cons, evalList_nil, basicEval, r30]
    rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega), Function.update_of_ne (Ne.symm hreg0),
      r30, Function.update_self]
    congr 1
    rw [← hDz, Int.mul_ediv_cancel_left _ (by positivity)]
  have total : evalList (prologueList K t regD) init = evalList fin r3 := by
    simp only [prologueList, evalList_append, r1e, evalList_cons, evalList_nil, r2e, hr3]
    rfl
  refine ⟨evalList fin r3, ?_, ?_, ?_, ?_⟩
  · rw [← total]
    refine exec_block _ _ (by simp [prologueList]) ?_ ?_
    · intro x hx
      simp only [prologueList, List.mem_append, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ((⟨-, rfl⟩ | rfl) | hx) | (rfl | rfl | rfl)
      · trivial
      · trivial
      · exact saves_basic _ _ x hx
      all_goals trivial
    · rw [prologueList, InvAlong_append, InvAlong_append, InvAlong_append]
      refine ⟨⟨⟨invAlong_doublings B t init hB (by rw [init0]; positivity)
        (by rw [init0, hDz]; exact bD), ?_⟩, ?_⟩, ?_⟩
      · rw [r1e]
        refine ⟨?_, trivial⟩
        rw [r2e]; exact b2
      · rw [evalList_append, r1e, evalList_cons, evalList_nil, r2e]
        exact inv3
      · rw [evalList_append, evalList_append, r1e, evalList_cons, evalList_nil, r2e, hr3]
        simp only [InvAlong, basicEval, r30, Function.update_self]
        have c1 := b3.update regD (show |((D : ℕ) : ℤ)| ≤ B by
          rw [abs_of_nonneg (by positivity)]; exact bD)
        have c2 := c1.update 1 b2t
        refine ⟨c1, c2, ?_, trivial⟩
        apply c2.update
        rw [Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega), Function.update_of_ne (Ne.symm hreg0),
          r30, ← hDz, Int.mul_ediv_cancel_left _ (by positivity), abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast hDn.le) bD
  · rw [r4e, Function.update_self]
  · rw [r4e, Function.update_of_ne hreg0, Function.update_of_ne hreg1, Function.update_self]
  · intro j hj1 hjn
    unfold inAddr
    rw [r4e]
    split_ifs with hjK
    · have hne : ∀ x, x ≤ K → D * j ≠ x := fun x hx => by
        have : D ≤ D * j := Nat.le_mul_of_pos_right _ hj1; omega
      rw [Function.update_of_ne (hne 0 (by omega)), Function.update_of_ne (hne 1 hK),
        Function.update_of_ne (hne regD hregK)]
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
      · rw [mul_one, r3x D (by omega) (fun j' h1 _ e => by
          have : D * 2 ≤ D * j' := Nat.mul_le_mul_left _ h1; omega)]
        simp only [r2]; rw [Function.update_self]
        simp [init, initState]
      · rw [r3D j hj2 (by omega)]
        exact initState_reg I j (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), r3x j (by omega) (fun j' h1 _ e => by
          have : D * 2 ≤ D * j' := Nat.mul_le_mul_left _ h1; omega),
        r2j j (by omega) (by omega)]
      exact initState_reg I j (by omega)

end CongruencyTURam
end -- Prologue.lean


section -- Lean/Ram/Runs.lean
/-! # Verified RAM toolkit, part 6: postcondition-style reasoning (`Runs`) and input reads -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

/-- `st` run from `r` terminates within cost `c` in a state satisfying `P`. -/
def Runs (Inv : (ℕ → ℤ) → Prop) (st : Stmt) (r : ℕ → ℤ) (P : (ℕ → ℤ) → Prop) (c : ℕ) : Prop :=
  ∃ r' k, Exec Inv st r r' k ∧ k ≤ c ∧ P r'

variable {Inv : (ℕ → ℤ) → Prop}

theorem Runs.mono {st : Stmt} {r : ℕ → ℤ} {P Q : (ℕ → ℤ) → Prop} {c c' : ℕ}
    (h : Runs Inv st r P c) (hPQ : ∀ r', P r' → Q r') (hc : c ≤ c') : Runs Inv st r Q c' := by
  obtain ⟨r', k, hx, hk, hp⟩ := h
  exact ⟨r', k, hx, by omega, hPQ _ hp⟩

theorem Runs.seq {s₁ s₂ : Stmt} {r : ℕ → ℤ} {P Q : (ℕ → ℤ) → Prop} {c₁ c₂ : ℕ}
    (h₁ : Runs Inv s₁ r P c₁) (h₂ : ∀ r', P r' → Runs Inv s₂ r' Q c₂) :
    Runs Inv (.seq s₁ s₂) r Q (c₁ + c₂) := by
  obtain ⟨r₁, k₁, x₁, hk₁, p₁⟩ := h₁
  obtain ⟨r₂, k₂, x₂, hk₂, p₂⟩ := h₂ r₁ p₁
  exact ⟨r₂, k₁ + k₂, .seq x₁ x₂, by omega, p₂⟩

theorem Runs.ite {a b : ℕ} {s₁ s₂ : Stmt} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} {c : ℕ}
    (h₁ : r a ≤ r b → Runs Inv s₁ r P c) (h₂ : ¬ r a ≤ r b → Runs Inv s₂ r P c) :
    Runs Inv (.ite a b s₁ s₂) r P (c + 2) := by
  by_cases hab : r a ≤ r b
  · obtain ⟨r', k, x, hk, p⟩ := h₁ hab
    exact ⟨r', k + 1, .iteT hab x, by omega, p⟩
  · obtain ⟨r', k, x, hk, p⟩ := h₂ hab
    exact ⟨r', k + 2, .iteF hab x, by omega, p⟩

theorem Runs.op {i : Instr} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (hb : IsBasic i)
    (hinv : Inv (basicEval i r)) (hp : P (basicEval i r)) : Runs Inv (.op i) r P 1 :=
  ⟨_, 1, .op hb hinv, le_rfl, hp⟩

theorem Runs.block {l : List Instr} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (hne : l ≠ [])
    (hb : ∀ i ∈ l, IsBasic i) (hinv : InvAlong Inv l r) (hp : P (evalList l r)) :
    Runs Inv (Stmt.block l) r P l.length :=
  ⟨_, _, exec_block l r hne hb hinv, le_rfl, hp⟩

/-- A no-op (`copy x x`). -/
def skip (x : ℕ) : Stmt := .op (.copy x x)

theorem basicEval_skip (x : ℕ) (r : ℕ → ℤ) : basicEval (.copy x x) r = r := by
  simp [basicEval]

theorem Runs.skip {x : ℕ} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (hi : Inv r) (hp : P r) :
    Runs Inv (skip x) r P 1 :=
  Runs.op trivial (by rw [basicEval_skip]; exact hi) (by rw [basicEval_skip]; exact hp)

/-! ## Reading input cells after the prologue -/

/-- `d := input[R[jr]]` (1-based), using `R[regD] = D` and `R[regK] = K`. -/
def readStmt (regD regK tmp jr d : ℕ) : Stmt :=
  .ite jr regK (Stmt.block [.mul tmp regD jr, .load d tmp]) (.op (.load d jr))

theorem readStmt_runs {B : ℤ} {K D : ℕ} {I : List ℤ} {regD regK tmp jr d : ℕ} {r : ℕ → ℤ}
    (hr : Bounded B r) (hD : r regD = D) (hK : r regK = K) (hin : InputAt K D I r)
    (htmp : tmp ≤ K) (hd : d ≤ K) (htd : tmp ≠ d) {j : ℕ} (hj : r jr = j) (hj1 : 1 ≤ j)
    (hjn : j ≤ I.length) (hDK : K < D) (hB : ((D * K : ℕ) : ℤ) ≤ B) :
    Runs (Bounded B) (readStmt regD regK tmp jr d) r
      (fun r' => r' d = I.getD (j - 1) 0 ∧ ∀ x, x ≠ d → x ≠ tmp → r' x = r x) 4 := by
  unfold readStmt
  have hin' := hin j hj1 hjn
  unfold inAddr at hin'
  refine Runs.ite (fun hle => ?_) (fun hgt => ?_)
  · rw [hj, hK] at hle
    have hjK : j ≤ K := by exact_mod_cast hle
    rw [if_pos hjK] at hin'
    have hv : |r regD * r jr| ≤ B := by
      rw [hD, hj, abs_of_nonneg (by positivity)]
      refine le_trans ?_ hB
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjK) (by positivity)
    have hDj : D * j ≠ d := by have : D ≤ D * j := Nat.le_mul_of_pos_right _ hj1; omega
    have hDj' : D * j ≠ tmp := by have : D ≤ D * j := Nat.le_mul_of_pos_right _ hj1; omega
    have val : (r regD * r jr).toNat = D * j := by rw [hD, hj]; push_cast; rfl
    refine (Runs.block (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial)
      ?_ ?_).mono (fun _ h => h) (by simp)
    · simp only [InvAlong, basicEval, Function.update_self]
      refine ⟨hr.update tmp hv, ?_, trivial⟩
      apply (hr.update tmp hv).update
      rw [val, Function.update_of_ne hDj']
      exact hr _
    · simp only [evalList_cons, evalList_nil, basicEval, Function.update_self, val]
      refine ⟨by rw [Function.update_of_ne hDj']; exact hin', fun x h1 h2 => ?_⟩
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · rw [hj, hK] at hgt
    have hjK : ¬ j ≤ K := fun h => hgt (by exact_mod_cast h)
    rw [if_neg hjK] at hin'
    have val : (r jr).toNat = j := by rw [hj]; rfl
    refine (Runs.op (i := .load d jr) trivial ?_ ?_).mono (fun _ h => h) (by omega)
    · simp only [basicEval]; exact hr.update d (hr _)
    · simp only [basicEval, val, Function.update_self]
      refine ⟨hin', fun x h1 _ => Function.update_of_ne h1 _ _⟩

end CongruencyTURam

namespace CongruencyTURam

/-- No loops. -/
def LoopFree : Stmt → Prop
  | .op _ => True
  | .seq s₁ s₂ => LoopFree s₁ ∧ LoopFree s₂
  | .ite _ _ s₁ s₂ => LoopFree s₁ ∧ LoopFree s₂
  | .loop _ _ _ => False

theorem Exec.cost_le {Inv : (ℕ → ℤ) → Prop} {st : Stmt} {r r' : ℕ → ℤ} {k : ℕ}
    (hx : Exec Inv st r r' k) (hl : LoopFree st) : k ≤ st.len := by
  induction hx with
  | op => simp [Stmt.len]
  | seq _ _ ih₁ ih₂ => simp only [Stmt.len]; have := ih₁ hl.1; have := ih₂ hl.2; omega
  | iteT _ _ ih => simp only [Stmt.len]; have := ih hl.1; omega
  | iteF _ _ ih => simp only [Stmt.len]; have := ih hl.2; omega
  | loopT => exact hl.elim
  | loopF => exact hl.elim

/-- Cost-free reachability: `st` from `r` terminates in a state satisfying `P`. -/
def Reach (Inv : (ℕ → ℤ) → Prop) (st : Stmt) (r : ℕ → ℤ) (P : (ℕ → ℤ) → Prop) : Prop :=
  ∃ r' k, Exec Inv st r r' k ∧ P r'

variable {Inv : (ℕ → ℤ) → Prop}

theorem Reach.mono {st : Stmt} {r : ℕ → ℤ} {P Q : (ℕ → ℤ) → Prop}
    (h : Reach Inv st r P) (hPQ : ∀ r', P r' → Q r') : Reach Inv st r Q := by
  obtain ⟨r', k, hx, hp⟩ := h
  exact ⟨r', k, hx, hPQ _ hp⟩

theorem Reach.seq {s₁ s₂ : Stmt} {r : ℕ → ℤ} {P Q : (ℕ → ℤ) → Prop}
    (h₁ : Reach Inv s₁ r P) (h₂ : ∀ r', P r' → Reach Inv s₂ r' Q) :
    Reach Inv (.seq s₁ s₂) r Q := by
  obtain ⟨r₁, k₁, x₁, p₁⟩ := h₁
  obtain ⟨r₂, k₂, x₂, p₂⟩ := h₂ r₁ p₁
  exact ⟨r₂, k₁ + k₂, .seq x₁ x₂, p₂⟩

theorem Reach.ite {a b : ℕ} {s₁ s₂ : Stmt} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop}
    (h₁ : r a ≤ r b → Reach Inv s₁ r P) (h₂ : ¬ r a ≤ r b → Reach Inv s₂ r P) :
    Reach Inv (.ite a b s₁ s₂) r P := by
  by_cases hab : r a ≤ r b
  · obtain ⟨r', k, x, p⟩ := h₁ hab
    exact ⟨r', k + 1, .iteT hab x, p⟩
  · obtain ⟨r', k, x, p⟩ := h₂ hab
    exact ⟨r', k + 2, .iteF hab x, p⟩

theorem Reach.op {i : Instr} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (hb : IsBasic i)
    (hinv : Inv (basicEval i r)) (hp : P (basicEval i r)) : Reach Inv (.op i) r P :=
  ⟨_, 1, .op hb hinv, hp⟩

theorem Reach.block {l : List Instr} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (hne : l ≠ [])
    (hb : ∀ i ∈ l, IsBasic i) (hinv : InvAlong Inv l r) (hp : P (evalList l r)) :
    Reach Inv (Stmt.block l) r P :=
  ⟨_, _, exec_block l r hne hb hinv, hp⟩

theorem Runs.reach {st : Stmt} {r : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} {c : ℕ}
    (h : Runs Inv st r P c) : Reach Inv st r P := by
  obtain ⟨r', k, hx, -, hp⟩ := h
  exact ⟨r', k, hx, hp⟩

end CongruencyTURam
end -- Runs.lean


section -- Lean/Ram/M06Prog.lean
/-! # The M06 RAM program (loop-free)

Register map (all working registers are `≤ K = 63`):
* 1 tmp (address computation), 2 D, 3 the constant K, 4/5/6 the constants 0/1/2
* 7 pos, 8 read value, 9 m, 10 ℓ₁, 11 ℓ₂, 12 W₁ = u₁ - ℓ₁, 13 W₂ = u₂ - ℓ₂, 14 S, 15 M
* 16 + p single flag of grid point p, 25 + p its residue
* 34..37 kA nA kB nB, 38 E (header length), 39 scratch, 44 alt index, 55 scratch constant
* 40/41/42 v₀ v₁ v₂, 43 key, 45..53 the nine output values -/

open CongruencyTU CongruencyTUProof.M06
set_option autoImplicit false

namespace CongruencyTURam.M06P

def K : ℕ := 63
def tBits : ℕ := 6

/-- `d := input[R[jr]]`. -/
def rd (jr d : ℕ) : Stmt := readStmt 2 3 1 jr d

def S (l : List Stmt) : Stmt := Stmt.seqs l
def B (l : List Instr) : Stmt := Stmt.block l

/-- Read input cell `E + off` into `d` (uses 39 and pos 7). -/
def rdOff (off : ℤ) (d : ℕ) : Stmt :=
  S [B [.const 39 off, .add 7 38 39], rd 7 d]

def header : Stmt := S [
  B [.const 3 K, .const 4 0, .const 5 1, .const 6 2, .const 7 1],
  rd 7 34, B [.const 7 2], rd 7 35, B [.const 7 3], rd 7 36, B [.const 7 4], rd 7 37,
  B [.const 7 5], rd 7 9,
  -- position of |R|: 6 + kA nA + kB nB + 2 (kA + kB + nA + nB)
  B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
     .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38],
  rd 7 8, B [.add 38 38 8],
  rdOff 2 10, rdOff 3 11, rdOff 5 12, B [.sub 12 12 10], rdOff 6 13, B [.sub 13 13 11],
  B [.const 39 7, .add 7 38 39],
  B ([.const 14 0, .const 15 0] ++ (List.range 9).flatMap fun p => [.const (16 + p) 0,
    .const (25 + p) 0])]

/-- Process grid cell `p = 3a + b` (`a, b < 3`). -/
def cell (a b : ℕ) : Stmt :=
  let p := 3 * a + b
  .ite (4 + a) 12
    (.ite (4 + b) 13
      (S [rd 7 8, B [.add 44 7 5], rd 44 39,
        .ite 39 4 (skip 0)
          (S [B [.add 44 44 5], rd 44 39, B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55],
            .ite 39 5
              (.ite 5 39 (S [B [.add 44 44 5], rd 44 (25 + p), B [.const (16 + p) 1]])
                (B [.add 15 15 55]))
              (B [.add 15 15 55])]),
        B [.add 7 7 8, .add 7 7 5]])
      (skip 0))
    (skip 0)

def walk : Stmt := S ((List.range 9).map fun p => cell (p / 3) (p % 3))

/-- Grid index of `atPoint`'s cell for a term point. -/
def gp (q : ℕ) : ℕ := 3 * (Geometry.a q % 3) + Geometry.b q

/-- Output registers 45..53. -/
def setOut (vals : List ℤ) : Stmt := B ((List.range 9).map fun i => .const (45 + i) (vals.getD i 0))

def fallbackS : Stmt := setOut [1, 0, 0, 0, 0, 0, 0, 0, 0]

def accTerm (t : Geometry.Term) : Stmt :=
  let v := 25 + gp t.point
  B [.const 55 t.c0, .mul 55 55 v, .add 40 40 55,
     .const 55 t.c1, .mul 55 55 v, .add 41 41 55,
     .const 55 t.c2, .mul 55 55 v, .add 42 42 55]

def finalS (k : ℕ) : Stmt := B [
  .const 55 (Geometry.lo Geometry.diag k : ℤ), .add 45 10 11, .add 45 45 55,
  .const 55 (Geometry.lo Geometry.a k : ℤ), .add 46 10 55,
  .const 55 (Geometry.lo Geometry.b k : ℤ), .add 47 11 55,
  .const 55 (Geometry.hi Geometry.diag k : ℤ), .add 48 10 11, .add 48 48 55,
  .const 55 (Geometry.hi Geometry.a k : ℤ), .add 49 10 55,
  .const 55 (Geometry.hi Geometry.b k : ℤ), .add 50 11 55,
  .mul 55 41 10, .sub 51 40 55, .mul 55 42 11, .sub 51 51 55, .mod 51 51 9,
  .mod 52 41 9, .mod 53 42 9]

def terms : List Geometry.Term → Stmt → Stmt
  | [], fin => fin
  | t :: ts, fin => .ite 5 (16 + gp t.point) (.seq (accTerm t) (terms ts fin)) fallbackS

def cert (c : Geometry.Certificate) : Stmt :=
  if c.k = 0 then fallbackS else
    .seq (B [.const 40 0, .const 41 0, .const 42 0]) (terms c.terms (finalS c.k))

def entries : List (ℕ × Geometry.Certificate) :=
  Geometry.shapeMasks.flatMap fun h => (Geometry.cases h).map fun c => (h, c)

def chain : List (ℕ × Geometry.Certificate) → Stmt
  | [] => fallbackS
  | (h, c) :: es => .seq (B [.const 55 ((h * 512 + c.mb : ℕ) : ℤ), .sub 39 43 55, .mul 39 39 39])
      (.ite 39 4 (cert c) (chain es))

def lookupS : Stmt :=
  .seq (B [.const 55 512, .mul 43 14 55, .add 43 43 15]) (chain entries)

def output : Stmt := B (((List.range 9).map fun i => .copy (1 + i) (45 + i)) ++ [.const 0 9])

def prologue : Stmt := Stmt.block (prologueList K tBits 2)

def main : Stmt := S [prologue, header, walk, lookupS, output]

def prog : Program := main.prog

end CongruencyTURam.M06P
end -- M06Prog.lean


section -- Lean/Ram/Straight.lean
/-! A fixed basic, loop-free RAM program has constant instruction cost and
linear register bit growth, including indirect loads and stores. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam

def Fits (n : ℕ) (r : ℕ → ℤ) := ∀ j, (r j).natAbs < 2 ^ n

theorem Fits.mono {n m : ℕ} {r : ℕ → ℤ} (h : Fits n r) (le : n ≤ m) : Fits m r :=
  fun j => (h j).trans_le (Nat.pow_le_pow_right (by decide) le)

theorem Fits.update {n : ℕ} {r : ℕ → ℤ} (h : Fits n r) (d : ℕ) {v : ℤ}
    (hv : v.natAbs < 2 ^ n) : Fits n (Function.update r d v) := by
  intro j
  by_cases e : j = d
  · simpa [e] using hv
  · simpa [e] using h j
def factor : Instr → ℕ
  | .const _ z => z.natAbs.size + 2
  | _ => 2

theorem factor_two (i : Instr) : 2 ≤ factor i := by
  cases i <;> simp [factor]

theorem basic_fits {n : ℕ} (hn : 1 ≤ n) {r : ℕ → ℤ} (h : Fits n r) (i : Instr) :
    Fits (factor i * n) (basicEval i r) := by
  have grow : 2 ^ n * 2 ^ n ≤ 2 ^ (factor i * n) := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (factor_two i))
  have sum (a b : ℕ) : (r a).natAbs + (r b).natAbs < 2 ^ (factor i * n) :=
    (Nat.add_lt_add (h a) (h b)).trans_le (by
      rw [← mul_two]
      exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans grow)
  have old := h.mono (show n ≤ factor i * n from Nat.le_mul_of_pos_left _ (by have := factor_two i; omega))
  cases i <;> simp only [basicEval] <;> first | exact old | apply old.update
  all_goals try exact old _
  case mod d a b =>
    by_cases hz : r b = 0
    · simpa [hz] using old a
    · have hlt := Int.emod_lt (r a) hz
      have hpos := Int.emod_nonneg (r a) hz
      exact lt_trans (by omega) (old b)
  case mul d a b =>
    rw [Int.natAbs_mul]
    exact (Nat.mul_lt_mul_of_lt_of_lt (h a) (h b)).trans_le grow
  case div d a b => exact (Int.natAbs_ediv_le_natAbs _ _).trans_lt (old a)
  case add d a b => exact (Int.natAbs_add_le _ _).trans_lt (sum a b)
  case sub d a b => exact (Int.natAbs_sub_le _ _).trans_lt (sum a b)
  case const d z =>
    exact Nat.size_le.mp (le_trans (show z.natAbs.size ≤ factor (.const d z) by simp [factor])
      (Nat.le_mul_of_pos_right _ hn))
def basicB : Instr → Bool
  | .const .. | .copy .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .load .. | .store .. =>
    true
  | _ => false

theorem basicB_spec (i : Instr) : basicB i = true ↔ IsBasic i := by
  cases i <;> simp [basicB, IsBasic]

/-- Boolean test that excludes loops, coins, oracle calls and unstructured control flow. -/
def Stmt.straight : Stmt → Bool
  | .op i => basicB i
  | .seq x y | .ite _ _ x y => x.straight && y.straight
  | .loop .. => false

/-- Functional semantics used only for statements satisfying `straight`. -/
def Stmt.value : Stmt → (ℕ → ℤ) → (ℕ → ℤ)
  | .op i, r => basicEval i r
  | .seq x y, r => y.value (x.value r)
  | .ite a b x y, r => if r a ≤ r b then x.value r else y.value r
  | .loop .., r => r

theorem straight_exec {s : Stmt} (hs : s.straight = true) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (n B : ℕ) (r : ℕ → ℤ), 1 ≤ n → Fits n r → C * n ≤ B →
      Fits (C * n) (s.value r) ∧ ∃ k, Exec (Fits B) s r (s.value r) k ∧ k ≤ s.len := by
  induction s with
  | loop => simp [Stmt.straight] at hs
  | op i =>
    have hc : 1 ≤ factor i := le_trans (by decide) (factor_two i)
    refine ⟨factor i, hc, fun n B r hn hr hb => ?_⟩
    have hu := basic_fits hn hr i
    exact ⟨hu, 1, .op ((basicB_spec i).mp hs) (hu.mono hb), le_rfl⟩
  | seq x y ihx ihy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp hs
    obtain ⟨A,hA,hx'⟩ := ihx hx
    obtain ⟨D,hD,hy'⟩ := ihy hy
    refine ⟨D * A, Nat.mul_pos hD hA, fun n B r hn hr hb => ?_⟩
    rw [Nat.mul_assoc] at hb ⊢
    obtain ⟨rx,kx,ex,lx⟩ := hx' n B r hn hr ((Nat.le_mul_of_pos_left _ hD).trans hb)
    obtain ⟨ry,ky,ey,ly⟩ := hy' _ B _ (Nat.mul_pos hA hn) rx hb
    exact ⟨ry, kx+ky, .seq ex ey, Nat.add_le_add lx ly⟩
  | ite a b x y ihx ihy =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp hs
    obtain ⟨A,hA,hx'⟩ := ihx hx
    obtain ⟨D,hD,hy'⟩ := ihy hy
    refine ⟨A+D, by omega, fun n B r hn hr hb => ?_⟩
    rw [Nat.add_mul] at hb ⊢
    simp only [Stmt.value, Stmt.len]
    split_ifs with h
    · obtain ⟨rx,kx,ex,lx⟩ := hx' n B r hn hr (by omega)
      exact ⟨rx.mono (by omega), _, .iteT h ex, by omega⟩
    · obtain ⟨ry,ky,ey,ly⟩ := hy' n B r hn hr (by omega)
      exact ⟨ry.mono (by omega), _, .iteF h ey, by omega⟩

theorem input_size (I : List ℤ) :
    I.length ≤ bitSize I ∧ ∀ j, (I.getD j 0).natAbs.size ≤ bitSize I := by
  induction I with
  | nil => simp [bitSize]
  | cons a l ih =>
    rw [show bitSize (a :: l) = 1 + a.natAbs.size + bitSize l by simp [bitSize]]
    obtain ⟨hl,hh⟩ := ih
    refine ⟨by simp; omega, ?_⟩
    rintro (_|j)
    · change a.natAbs.size ≤ _
      omega
    · change (l.getD j 0).natAbs.size ≤ _
      have := hh j
      omega

theorem init_fits (I : List ℤ) : Fits (bitSize I + 1) (initState I).reg := by
  intro j
  obtain ⟨hl,hh⟩ := input_size I
  simp only [initState]
  split
  · simp only [Int.natAbs_natCast]
    exact lt_of_le_of_lt (by omega : I.length ≤ bitSize I + 1) (Nat.lt_two_pow_self)
  · exact Nat.size_le.mp ((hh _).trans (by omega))

/-- Each fixed loop-free basic statement gives a deterministic RAM program with
constant cost bound and an affine bound on the bit length at every time. -/
theorem straight_run {s : Stmt} (hs : s.straight = true) :
    ∃ C : ℕ, ∀ I : List ℤ,
      DetRunOK s.prog I (Polynomial.C s.len) (Polynomial.C C * (Polynomial.X + 1)) ∧
      detOut s.prog I (Polynomial.C s.len) =
        let r := s.value (initState I).reg
        readBlock r 0 (r 0).toNat := by
  obtain ⟨C,hC,h⟩ := straight_exec hs
  refine ⟨C, fun I => ?_⟩
  obtain ⟨_, k, he, hk⟩ := h _ _ _ (by omega) (init_fits I) le_rfl
  exact detRun_of_exec he ((init_fits I).mono (Nat.le_mul_of_pos_left _ hC)) (by simpa using hk)
    (fun r hr j => by simpa using Nat.size_le.mpr (hr j))

theorem Exec.value_eq {Inv : (ℕ → ℤ) → Prop} {s : Stmt} {r r' : ℕ → ℤ} {k : ℕ}
    (h : Exec Inv s r r' k) (hs : s.straight = true) : s.value r = r' := by
  induction h <;> simp only [Stmt.straight, Bool.and_eq_true, Bool.false_eq_true] at hs
  case op => rfl
  case seq ih₁ ih₂ => rw [Stmt.value, ih₁ hs.1, ih₂ hs.2]
  case iteT h _ ih => rw [Stmt.value, if_pos h, ih hs.1]
  case iteF h _ ih => rw [Stmt.value, if_neg h, ih hs.2]

theorem block_value (l : List Instr) (hl : l ≠ []) (r : ℕ → ℤ) :
    (Stmt.block l).value r = evalList l r := by
  induction l generalizing r with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      exact ih (by simp) (basicEval i r)

end CongruencyTURam
end -- Straight.lean


section -- Lean/Ram/M06Bounds.lean
/-! Complexity and functional semantics of the concrete M06 certificate program. -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam.M06P

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem main_straight : main.straight = true := by decide +kernel

/-- This covers every input string, including malformed ones. The program and
both bounds are fixed before the input is quantified. -/
theorem program_bounds :
    ∃ C : ℕ, ∀ I : List ℤ,
      DetRunOK prog I (Polynomial.C main.len) (Polynomial.C C * (Polynomial.X + 1)) ∧
      detOut prog I (Polynomial.C main.len) =
        let r := main.value (initState I).reg
        readBlock r 0 (r 0).toNat :=
  straight_run main_straight

end CongruencyTURam.M06P
end -- M06Bounds.lean


section -- Lean/Ram/M06Bridge.lean
/-! The precise remaining functional correctness obligation for Lemma 21. -/

open Matrix CongruencyTU CongruencyTUProof.M06
set_option autoImplicit false

namespace CongruencyTURam.M06P

def encodeOutput (o : Output) : List ℤ :=
  encVec o.1 ++ encVec o.2.1 ++ [o.2.2.1, o.2.2.2.1, o.2.2.2.2]

noncomputable def input (F : Form1) (ℓ u : Fin 3 → ℤ) : List ℤ :=
  F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u

/-- At the end of lookup, the nine output registers store the components
of the answer in order. -/
def Registers (r : ℕ → ℤ) (o : Output) : Prop :=
  [r 45,r 46,r 47,r 48,r 49,r 50,r 51,r 52,r 53] = encodeOutput o

theorem output_value (r : ℕ → ℤ) :
    let t := output.value r
    readBlock t 0 (t 0).toNat = [r 45,r 46,r 47,r 48,r 49,r 50,r 51,r 52,r 53] := by
  rfl

def preOutput (I : List ℤ) : ℕ → ℤ :=
  lookupS.value (walk.value (header.value (prologue.value (initState I).reg)))

/-- Functional condition only. All machine costs, intermediate bit lengths
and geometric postconditions are handled independently. -/
def ImplementsChoose : Prop :=
  ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
    F.Valid → F.Feasible → F.m.Prime → F.m - 2 ≤ F.R.card → F.Lemma16Bounds ℓ u →
    Registers (preOutput (input F ℓ u)) (choose F.m ℓ u (cellOf F ℓ u))

theorem main_output (I : List ℤ) (o : Output) (h : Registers (preOutput I) o) :
    let r := main.value (initState I).reg
    readBlock r 0 (r 0).toNat = encodeOutput o :=
  (output_value (preOutput I)).trans h

theorem lemma21_of_value (h : ImplementsChoose) :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Feasible → F.m.Prime → F.m - 2 ≤ F.R.card → F.Lemma16Bounds ℓ u →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u) p q ∧
      ∃ (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ),
        detOut P (F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u) p =
          encVec ℓ' ++ encVec u' ++ [r₀, r₁, r₂] ∧
        F.IsSubPattern ℓ u (hexagon ℓ' u') (linPat F.m r₀ r₁ r₂) ∧
        ((∃ α β : ℤ, (α, β) ∈ F.narrowed ℓ u ∧ (F.pattern (α, β)).card = 1 ∧
            ∀ xA, F.RelA α β xA → ∃ xB, F.RelB α β xB ∧ F.IsSol xA xB) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ F.narrowed ℓ u ∧
            2 ≤ (F.pattern (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA)).card) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ hexagon ℓ' u' ∧
            linPat F.m r₀ r₁ r₂ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) =
              {((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat})) := by
  obtain ⟨C,hb⟩ := program_bounds
  refine ⟨prog, Polynomial.C main.len, Polynomial.C C * (Polynomial.X + 1), ?_⟩
  intro F ℓ u hF hf hp hR h16
  let o := choose F.m ℓ u (cellOf F ℓ u)
  obtain ⟨hok,he⟩ := hb (input F ℓ u)
  have hout := main_output (input F ℓ u) o (h F ℓ u hF hf hp hR h16)
  exact ⟨hok, o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2, he.trans hout,
    choose_correct F ℓ u hF hf hp hR h16⟩

/-- State at the end of the grid scan. Only the registers read by lookup matter. -/
structure Loaded (m : ℕ) (ℓ : Fin 3 → ℤ) (cs : Fin 3 → Fin 3 → Cell) (r : ℕ → ℤ) : Prop where
  zero : r 4 = 0
  one : r 5 = 1
  modulus : r 9 = m
  lo1 : r 10 = ℓ 1
  lo2 : r 11 = ℓ 2
  flags : ∀ p : ℕ, r (16 + gp p) =
    match atPoint cs p with
    | .single _ => 1
    | _ => 0
  residues : ∀ p v, atPoint cs p = .single v → r (25 + gp p) = (v : ℤ)

theorem gp_lt (p : ℕ) : gp p < 9 := by
  unfold gp Geometry.b
  omega

variable {m : ℕ} {ℓ : Fin 3 → ℤ} {cs : Fin 3 → Fin 3 → Cell} {r : ℕ → ℤ}

theorem Loaded.frame {s : ℕ → ℤ} (h : Loaded m ℓ cs r) (he : ∀ i, i < 34 → s i = r i) :
    Loaded m ℓ cs s := by
  refine ⟨(he 4 (by decide)).trans h.zero, (he 5 (by decide)).trans h.one,
    (he 9 (by decide)).trans h.modulus, (he 10 (by decide)).trans h.lo1,
    (he 11 (by decide)).trans h.lo2, fun p => ?_, fun p v hv => ?_⟩
  · exact (he _ (by have := gp_lt p; omega)).trans (h.flags p)
  · exact (he _ (by have := gp_lt p; omega)).trans (h.residues p v hv)

theorem fallback_value (r : ℕ → ℤ) : Registers (fallbackS.value r) fallback := by
  rfl

def finish (m : ℕ) (ℓ : Fin 3 → ℤ) (k : ℕ) (x y z : ℤ) : Output :=
  ((hullBounds ℓ k).1, (hullBounds ℓ k).2, (x - y * ℓ 1 - z * ℓ 2) % (m : ℤ),
    y % (m : ℤ), z % (m : ℤ))

set_option maxRecDepth 4096 in
theorem final_value (h : Loaded m ℓ cs r) (k : ℕ) :
    Registers ((finalS k).value r) (finish m ℓ k (r 40) (r 41) (r 42)) := by
  change [r 10 + r 11 + (Geometry.lo Geometry.diag k : ℤ),
    r 10 + (Geometry.lo Geometry.a k : ℤ), r 11 + (Geometry.lo Geometry.b k : ℤ),
    r 10 + r 11 + (Geometry.hi Geometry.diag k : ℤ),
    r 10 + (Geometry.hi Geometry.a k : ℤ), r 11 + (Geometry.hi Geometry.b k : ℤ),
    (r 40 - r 41 * r 10 - r 42 * r 11) % r 9, r 41 % r 9, r 42 % r 9] = _
  rw [h.lo1,h.lo2,h.modulus]
  rfl

theorem acc_value (t : Geometry.Term) (r : ℕ → ℤ) :
    let s := (accTerm t).value r
    (∀ i, i < 34 → s i = r i) ∧
    s 40 = r 40 + t.c0 * r (25 + gp t.point) ∧
    s 41 = r 41 + t.c1 * r (25 + gp t.point) ∧
    s 42 = r 42 + t.c2 * r (25 + gp t.point) := by
  unfold accTerm B
  dsimp only
  rw [block_value _ (by simp)]
  have ht := gp_lt t.point
  generalize gp t.point = p at *
  have h40 : 25 + p ≠ 40 := by omega
  have h41 : 25 + p ≠ 41 := by omega
  have h55 : 25 + p ≠ 55 := by omega
  simp [evalList_cons,evalList_nil,basicEval,Function.update_apply,h40,h41,h55]
  intro i hi
  split_ifs <;> omega

theorem terms_value (h : Loaded m ℓ cs r) (ts : List Geometry.Term) (k : ℕ) :
    Registers ((terms ts (finalS k)).value r)
      (match localCoeffs cs ts with
       | none => fallback
       | some (x,y,z) => finish m ℓ k (r 40 + x) (r 41 + y) (r 42 + z)) := by
  induction ts generalizing r with
  | nil => simpa [terms,localCoeffs] using final_value h k
  | cons t ts ih =>
    rw [terms, Stmt.value, h.one, h.flags, localCoeffs]
    cases e : atPoint cs t.point with
    | out | multi => exact fallback_value r
    | single v =>
      obtain ⟨he,hx,hy,hz⟩ := acc_value t r
      have hh := ih (h.frame he)
      rw [hx,hy,hz,h.residues _ _ e] at hh
      rcases hc : localCoeffs cs ts with _ | ⟨x,y,z⟩ <;> rw [hc] at hh
      · exact hh
      · simp only [add_assoc,add_comm] at hh ⊢
        exact hh

def result (m : ℕ) (ℓ : Fin 3 → ℤ) (cs : Fin 3 → Fin 3 → Cell) (c : Geometry.Certificate) : Output :=
  if c.k = 0 then fallback else
    match localCoeffs cs c.terms with
    | none => fallback
    | some (x,y,z) => finish m ℓ c.k x y z

theorem cert_value (h : Loaded m ℓ cs r) (c : Geometry.Certificate) :
    Registers ((cert c).value r) (result m ℓ cs c) := by
  unfold cert result
  split_ifs
  · exact fallback_value r
  let s := (B [.const 40 0,.const 41 0,.const 42 0]).value r
  have he : ∀ i, i < 34 → s i = r i := by
    intro i hi
    simp [s,B,Stmt.block,Stmt.seqs,Stmt.value,basicEval,
      show i ≠ 40 by omega,show i ≠ 41 by omega,show i ≠ 42 by omega]
  have ht := terms_value (h.frame he) c.terms c.k
  simp only [show s 40 = 0 by rfl,show s 41 = 0 by rfl,show s 42 = 0 by rfl,zero_add] at ht
  exact ht

set_option maxHeartbeats 1500000 in
theorem table_checked : entries.all (fun e =>
    decide (e.2.mb < 512 ∧ Geometry.lookup e.1 e.2.mb = some e.2)) = true := by
  decide +kernel

abbrev key (h mb : ℕ) := h * 512 + mb

theorem chain_value (hr : Loaded m ℓ cs r) (es : List (ℕ × Geometry.Certificate))
    (h b : ℕ) (hb : b < 512) (hk : r 43 = key h b)
    (ht : ∀ e ∈ es, e.2.mb < 512 ∧ Geometry.lookup e.1 e.2.mb = some e.2)
    (hex : ∃ c, (h,c) ∈ es ∧ c.mb = b) (u : Fin 3 → ℤ)
    (hh : supportMask cs = h) (hm : multiMask cs = b) :
    Registers ((chain es).value r) (choose m ℓ u cs) := by
  induction es generalizing r with
  | nil => simp at hex
  | cons e es ih =>
    obtain ⟨a,c⟩ := e
    let s := (B [.const 55 (↑(key a c.mb)), .sub 39 43 55, .mul 39 39 39]).value r
    have hs : Loaded m ℓ cs s := hr.frame (by
      intro i hi
      simp [s,B,Stmt.block,Stmt.seqs,Stmt.value,basicEval,show i ≠ 55 by omega,show i ≠ 39 by omega])
    change Registers (if s 39 ≤ s 4 then (cert c).value s else (chain es).value s) _
    rw [hs.zero,show s 39 = (r 43 - ↑(key a c.mb)) * (r 43 - ↑(key a c.mb)) by rfl,hk]
    split_ifs with he
    · have eq := le_antisymm he (mul_self_nonneg _)
      have hd := sub_eq_zero.mp (mul_self_eq_zero.mp eq)
      obtain ⟨hl,hlk⟩ := ht (a,c) (by simp)
      change c.mb < 512 at hl
      unfold key at hd
      have ha : a = h := by omega
      have hc : c.mb = b := by omega
      unfold choose
      rw [hh,hm,← ha,← hc,show Geometry.lookup a c.mb = some c from hlk]
      exact cert_value hs c
    · apply ih hs (show s 43 = r 43 by rfl |>.trans hk) (fun e he' => ht e (List.mem_cons_of_mem _ he'))
      obtain ⟨d,hmem,hd⟩ := hex
      refine ⟨d, ?_, hd⟩
      rcases List.mem_cons.mp hmem with heq | hm'
      · cases heq
        exact (he (by simp [hd])).elim
      · exact hm'

structure Scanned (m : ℕ) (ℓ : Fin 3 → ℤ) (cs : Fin 3 → Fin 3 → Cell) (r : ℕ → ℤ) : Prop
    extends Loaded m ℓ cs r where
  supp : r 14 = supportMask cs
  mult : r 15 = multiMask cs

theorem lookup_value (F : Form1) (ℓ u : Fin 3 → ℤ)
    (hF : F.Valid) (hf : F.Feasible) (hR : F.m - 2 ≤ F.R.card) (h16 : F.Lemma16Bounds ℓ u)
    (hr : Scanned F.m ℓ (cellOf F ℓ u) r) :
    Registers (lookupS.value r) (choose F.m ℓ u (cellOf F ℓ u)) := by
  obtain ⟨p,hp,_,_,_,_,hn⟩ := feasible_point hF hf hR h16
  have hsh := H_shape hF (widths F ℓ u hF hR h16) hp hn
  have ha : Hm F ℓ u < 512 := Geometry.lt_512 (H_lt F ℓ u)
  have hb : MBm F ℓ u < 512 := Geometry.lt_512 fun p hp => H_lt F ℓ u p (MB_sub F ℓ u p hp)
  obtain ⟨c,hlk,hc,-⟩ := Geometry.lookup_spec hsh ha (MB_admissible hF) hb
  have hm : Hm F ℓ u ∈ Geometry.shapeMasks := by
    have := List.all_eq_true.mp Geometry.shape_coverage _ (List.mem_range.mpr ha)
    simp only [hsh,beq_iff_eq] at this
    exact List.contains_iff_mem.mp this.symm
  let s := (B [.const 55 512,.mul 43 14 55,.add 43 43 15]).value r
  have hs : Loaded F.m ℓ (cellOf F ℓ u) s := hr.toLoaded.frame (by
    intro i hi
    simp [s,B,Stmt.block,Stmt.seqs,Stmt.value,basicEval,show i ≠ 55 by omega,show i ≠ 43 by omega])
  refine chain_value hs entries (Hm F ℓ u) (MBm F ℓ u) hb ?_ ?_ ?_ u rfl rfl
  · change r 14 * 512 + r 15 = _
    rw [hr.supp, hr.mult]
    simp [key,Hm,MBm]
  · exact fun e he => of_decide_eq_true (List.all_eq_true.mp table_checked e he)
  · exact ⟨c, List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr
      ⟨c,List.mem_of_find?_eq_some hlk,rfl⟩⟩,hc⟩

def scan (I : List ℤ) := walk.value (header.value (prologue.value (initState I).reg))

def ScanCorrect : Prop :=
  ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
    F.Valid → F.Feasible → F.m.Prime → F.m - 2 ≤ F.R.card → F.Lemma16Bounds ℓ u →
    Scanned F.m ℓ (cellOf F ℓ u) (scan (input F ℓ u))

theorem implements_of_scan (h : ScanCorrect) : ImplementsChoose :=
  fun F ℓ u hF hf hp hR h16 =>
    lookup_value F ℓ u hF hf hR h16 (h F ℓ u hF hf hp hR h16)

end CongruencyTURam.M06P
end -- M06Bridge.lean


section -- Lean/Ram/M06Layout.lean
/-! # Input layout facts for the M06 program -/

open CongruencyTU
set_option autoImplicit false

namespace CongruencyTURam.Layout

/-- Offset of block `k` inside `pack bl`. -/
def off (bl : List (List ℤ)) (k : ℕ) : ℕ := ((bl.take k).map (·.length + 1)).sum

theorem off_succ (bl : List (List ℤ)) (k : ℕ) (hk : k < bl.length) :
    off bl (k + 1) = off bl k + bl[k].length + 1 := by
  unfold off
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [List.map_append, List.sum_append, Option.toList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem pack_append (l : List (List ℤ)) (l' : List (List ℤ)) :
    pack (l ++ l') = pack l ++ pack l' := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [pack, ih]

theorem pack_length (l : List (List ℤ)) : (pack l).length = (l.map (·.length + 1)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [pack, ih]; omega

theorem getD_app_right (l1 l2 : List ℤ) (i : ℕ) : (l1 ++ l2).getD (l1.length + i) 0 = l2.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_app_left (l1 l2 : List ℤ) (i : ℕ) (h : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pack_mid (L1 L2 : List (List ℤ)) (x : List ℤ) (i : ℕ) (hi : i ≤ x.length) :
    (pack (L1 ++ x :: L2)).getD ((pack L1).length + i) 0 = ((x.length : ℤ) :: x).getD i 0 := by
  rw [pack_append, getD_app_right]
  simp only [pack]
  rw [getD_app_left _ _ _ (by simp; omega)]

theorem pack_get (bl : List (List ℤ)) (k : ℕ) (hk : k < bl.length) (i : ℕ)
    (hi : i ≤ bl[k].length) :
    (pack bl).getD (off bl k + i) 0 = ((bl[k].length : ℤ) :: bl[k]).getD i 0 := by
  have hsplit : bl.take k ++ (bl[k] :: bl.drop (k + 1)) = bl := by
    conv_rhs => rw [← List.take_append_drop k bl]
    rw [List.drop_eq_getElem_cons hk]
  have hoff : off bl k = (pack (bl.take k)).length := by rw [pack_length]; rfl
  have := pack_mid (bl.take k) (bl.drop (k + 1)) bl[k] i hi
  rw [hsplit] at this
  rw [hoff]; exact this

/-- Row-major indexing of a `flatMap` over `range`. -/
theorem flatMap_range_get {α : Type} (w1 w2 : ℕ) (f : ℕ → ℕ → α) (a b : ℕ) (ha : a < w1)
    (hb : b < w2) :
    ((List.range w1).flatMap fun a => (List.range w2).map (f a))[a * w2 + b]? = some (f a b) := by
  induction w1 generalizing a with
  | zero => omega
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range w).flatMap fun a => (List.range w2).map (f a)).length = w * w2 := by
      simp [List.length_flatMap]
    by_cases haw : a < w
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith)]
      exact ih a haw
    · have : a = w := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega)]
      simp [hlen, hb]

theorem flatMap_range_length {α : Type} (w1 w2 : ℕ) (f : ℕ → ℕ → α) :
    ((List.range w1).flatMap fun a => (List.range w2).map (f a)).length = w1 * w2 := by
  simp [List.length_flatMap]

theorem encMat_length {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) : (encMat T).length = k * n := by
  simp [encMat, List.length_flatten, Function.comp_def]

theorem encVec_length {n : ℕ} (v : Fin n → ℤ) : (encVec v).length = n := by simp [encVec]

theorem encVec_getD {n : ℕ} (v : Fin n → ℤ) (i : ℕ) (hi : i < n) : (encVec v).getD i 0 = v ⟨i, hi⟩ := by
  simp [encVec, hi]

end CongruencyTURam.Layout
end -- M06Layout.lean


section -- Lean/Ram/M06Scan.lean
/-! Reading the canonical packed input of Lemma 21. -/

open CongruencyTU CongruencyTUProof.M06
set_option autoImplicit false

namespace CongruencyTURam.M06P

/-- 1-based position in the original input. -/
def Read (I : List ℤ) (j v : ℤ) : Prop :=
  ∃ k : ℕ, j = (k : ℤ) + 1 ∧ k < I.length ∧ I.getD k 0 = v

structure Mem (I : List ℤ) (r : ℕ → ℤ) : Prop where
  regK : r 3 = K
  regD : r 2 = ↑(2 ^ tBits * I.length : ℕ)
  mem : InputAt K (2 ^ tBits * I.length) I r

variable {I : List ℤ} {r : ℕ → ℤ} {j v : ℤ}

theorem Mem.write (h : Mem I r) {i : ℕ} (x : ℤ) (hi : i ≤ 63) (h2 : i ≠ 2) (h3 : i ≠ 3) :
    Mem I (Function.update r i x) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm h3), h.regK],
    by rw [Function.update_of_ne (Ne.symm h2), h.regD], fun k hk hk' => ?_⟩
  rw [Function.update_of_ne _]
  · exact h.mem k hk hk'
  unfold inAddr K tBits
  have hm := Nat.le_mul_of_pos_right (2^6 * I.length) hk
  split_ifs <;> omega

theorem Mem.read (h : Mem I r) {a d : ℕ} (hj : r a = j) (hv : Read I j v) :
    ∃ tmp, (rd a d).value r = Function.update (Function.update r 1 tmp) d v := by
  obtain ⟨k,hk,hkn,hget⟩ := hv
  have ha : r a = ((k+1 : ℕ) : ℤ) := by omega
  have hv' := h.mem (k+1) (by omega) hkn
  rw [Nat.add_sub_cancel,hget] at hv'
  unfold rd readStmt
  rw [Stmt.value]
  unfold inAddr at hv'
  split_ifs with hle
  · have hs : k + 1 ≤ K := by rw [ha,h.regK] at hle; exact_mod_cast hle
    rw [if_pos hs] at hv'
    refine ⟨r 2 * r a, ?_⟩
    change Function.update (Function.update r 1 (r 2 * r a)) d
      (Function.update r 1 (r 2 * r a) (r 2 * r a).toNat) = _
    have he : (r 2 * r a).toNat = 2 ^ tBits * I.length * (k+1) := by
      rw [h.regD,ha,← Nat.cast_mul]; rfl
    have hn : 2 ^ tBits * I.length * (k+1) ≠ 1 := by
      have := Nat.le_mul_of_pos_right (2^6 * I.length) (Nat.succ_pos k)
      unfold tBits; norm_num at this ⊢
    rw [he,Function.update_of_ne hn,hv']
  · have hs : ¬ k + 1 ≤ K := by rw [ha,h.regK] at hle; exact_mod_cast hle
    rw [if_neg hs] at hv'
    refine ⟨r 1, ?_⟩
    change Function.update r d (r (r a).toNat) = _
    simp [ha,hv']

theorem prologue_mem (I : List ℤ) (hn : 1 ≤ I.length) :
    Mem I (Function.update (prologue.value (initState I).reg) 3 K) := by
  let D := 2 ^ tBits * I.length
  let B : ℤ := max (↑(D * (K+1) : ℕ)) (↑(2 ^ (bitSize I + 1) : ℕ))
  have hb : Bounded B (initState I).reg := by
    intro i
    have h := init_fits I i
    rw [← Int.natCast_natAbs]
    apply le_trans _ (le_max_right _ _)
    omega
  obtain ⟨s,he,_,hd,hi⟩ := prologue_spec K tBits 2 (by decide) le_rfl (by decide)
    (by decide) I hn D rfl B hb (le_max_left _ _)
  have heq : prologue.value (initState I).reg = s := he.value_eq (by decide +kernel)
  rw [heq]
  refine ⟨by simp, by simpa [D] using hd, fun k hk hk' => ?_⟩
  rw [Function.update_of_ne _]
  · exact hi k hk hk'
  unfold inAddr K tBits
  have hm := Nat.le_mul_of_pos_right (2^6 * I.length) hk
  split_ifs <;> omega

theorem Read.append (h : Read I j v) (L : List ℤ) : Read (I ++ L) j v := by
  obtain ⟨k,hk,hl,he⟩ := h
  exact ⟨k,hk,by simp; omega,(Layout.getD_app_left _ _ k hl).trans he⟩

theorem Read.prepend (L : List ℤ) (h : Read I j v) : Read (L ++ I) (L.length + j) v := by
  obtain ⟨k,hk,hl,he⟩ := h
  exact ⟨L.length + k,by omega,by simpa using hl,(Layout.getD_app_right _ _ k).trans he⟩

def addr (a b c d : ℤ) := 6 + a*b + c*d + (a+c+b+d) + (a+c+b+d)

structure Header (I : List ℤ) (a b c d m n : ℕ) (ℓ u : Fin 3 → ℤ) : Prop where
  a1 : Read I 1 a
  a2 : Read I 2 b
  a3 : Read I 3 c
  a4 : Read I 4 d
  a5 : Read I 5 m
  count : Read I (addr a b c d) n
  l1 : Read I (addr a b c d + n + 2) (ℓ 1)
  l2 : Read I (addr a b c d + n + 3) (ℓ 2)
  u1 : Read I (addr a b c d + n + 5) (u 1)
  u2 : Read I (addr a b c d + n + 6) (u 2)

open Layout

theorem enc_length (F : Form1) :
    (F.enc.length : ℤ) = addr F.kA F.nA F.kB F.nB + F.R.card := by
  simp [Form1.enc,encRes,encMat_length,encVec_length,addr]
  ring

theorem read_vec (f : Fin 3 → ℤ) (i : Fin 3) : Read (encVec f) ((i.val : ℤ)+1) (f i) :=
  ⟨i.val,rfl,by rw [encVec_length]; exact i.isLt,encVec_getD _ _ i.isLt⟩

theorem first_five (a b c d e : ℤ) (l : List ℤ) :
    let x := a::b::c::d::e::l
    Read x 1 a ∧ Read x 2 b ∧ Read x 3 c ∧ Read x 4 d ∧ Read x 5 e :=
  ⟨⟨0,rfl,by simp,rfl⟩,⟨1,rfl,by simp,rfl⟩,⟨2,rfl,by simp,rfl⟩,⟨3,rfl,by simp,rfl⟩,⟨4,rfl,by simp,rfl⟩⟩

set_option maxHeartbeats 600000 in
theorem header_data (F : Form1) (ℓ u : Fin 3 → ℤ) :
    Header (input F ℓ u) F.kA F.nA F.kB F.nB F.m F.R.card ℓ u := by
  have hc : Read F.enc (addr F.kA F.nA F.kB F.nB) F.R.card := by
    unfold Form1.enc
    have h : Read (encRes F.R) 1 F.R.card := ⟨0,rfl,Nat.succ_pos _,rfl⟩
    convert h.prepend _ using 1
    simp [encVec_length,encMat_length,addr]
    ring
  have hl := fun i => (((read_vec ℓ i).prepend F.enc).append (encVec u)).append (F.patternTable ℓ u)
  have hu := fun i => ((read_vec u i).prepend (F.enc ++ encVec ℓ)).append (F.patternTable ℓ u)
  simp only [List.length_append,encVec_length,Nat.cast_add,enc_length] at hl hu
  have h5 : Read (input F ℓ u) 1 F.kA ∧ Read (input F ℓ u) 2 F.nA ∧
      Read (input F ℓ u) 3 F.kB ∧ Read (input F ℓ u) 4 F.nB ∧ Read (input F ℓ u) 5 F.m := by
    simp only [input,Form1.enc,List.append_assoc,List.cons_append,List.nil_append]
    exact first_five _ _ _ _ _ _
  obtain ⟨ha,hb,hc',hd,hm⟩ := h5
  refine ⟨ha,hb,hc',hd,hm,((hc.append _).append _).append _,?_,?_,?_,?_⟩
  · exact hl 1
  · exact hl 2
  · convert hu 1 using 1
    all_goals norm_num [input] <;> ring
  · convert hu 2 using 1
    all_goals norm_num [input] <;> ring

structure Ready (I : List ℤ) (m : ℕ) (ℓ u : Fin 3 → ℤ) (pos : ℤ) (r : ℕ → ℤ)
    extends Mem I r where
  small : ∀ i : ℕ, i < 3 → r (4+i) = i
  cursor : r 7 = pos
  modulus : r 9 = m
  lo1 : r 10 = ℓ 1
  lo2 : r 11 = ℓ 2
  diff1 : r 12 = u 1 - ℓ 1
  diff2 : r 13 = u 2 - ℓ 2

def init (I : List ℤ) := Function.update (prologue.value (initState I).reg) 3 (↑K : ℤ)

def safe (i : Instr) : Bool :=
  match i with
  | .store .. => false
  | _ => Nat.ble 4 (destOf (fun _ => 0) i) && Nat.ble (destOf (fun _ => 0) i) 63

theorem Mem.step (h : Mem I r) {i : Instr} (hs : safe i = true) : Mem I (basicEval i r) := by
  cases i with
  | const d _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | copy d _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | add d _ _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | sub d _ _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | mul d _ _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | div d _ _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | mod d _ _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | load d _ =>
    have hd : 4 ≤ d ∧ d ≤ 63 := by simpa [safe, destOf, Nat.ble_eq] using hs
    exact h.write _ (by omega) (by omega) (by omega)
  | store => simp [safe] at hs
  | jle => exact h
  | coin => exact h
  | query => exact h
  | halt => exact h

theorem Mem.bl (h : Mem I r) (l : List Instr) (hn : l ≠ []) (hs : l.all safe = true) :
    Mem I ((B l).value r) := by
  unfold B
  rw [block_value _ hn]
  clear hn
  induction l generalizing r with
  | nil => exact h
  | cons i l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hs
    exact ih (h.step hs.1) hs.2

theorem Mem.pair (h : Mem I r) (x y : ℤ) {d : ℕ} (hd : 4 ≤ d ∧ d ≤ 63) :
    Mem I (Function.update (Function.update r 1 x) d y) :=
  (h.write x (by decide) (by decide) (by decide)).write y hd.2 (by omega) (by omega)

/-! ## Syntactic write sets -/

def _root_.CongruencyTURam.Stmt.writes : Stmt → List ℕ
  | .op i => [destOf (fun _ => 0) i]
  | .seq x y | .ite _ _ x y => x.writes ++ y.writes
  | .loop _ _ x => x.writes

def noSt : Instr → Bool
  | .store .. => false
  | _ => true

def _root_.CongruencyTURam.Stmt.noStore : Stmt → Bool
  | .op i => noSt i
  | .seq x y | .ite _ _ x y => x.noStore && y.noStore
  | .loop _ _ x => x.noStore

def okW (x : ℕ) : Bool := Nat.ble x 63 && x != 2 && x != 3

theorem destOf_indep (i : Instr) (h : noSt i = true) (r : ℕ → ℤ) :
    destOf r i = destOf (fun _ => 0) i := by
  cases i <;> simp_all [noSt, destOf]

theorem value_frame {st : Stmt} (hs : st.noStore = true) {j : ℕ} (hj : j ∉ st.writes)
    (r : ℕ → ℤ) : st.value r j = r j := by
  induction st generalizing r with
  | op i =>
    simp only [Stmt.writes, List.mem_singleton] at hj
    exact basicEval_frame i r j (by rw [destOf_indep i hs]; exact hj)
  | seq x y ihx ihy =>
    simp only [Stmt.noStore, Bool.and_eq_true, Stmt.writes, List.mem_append, not_or] at hs hj
    simp only [Stmt.value]; rw [ihy hs.2 hj.2, ihx hs.1 hj.1]
  | ite a b x y ihx ihy =>
    simp only [Stmt.noStore, Bool.and_eq_true, Stmt.writes, List.mem_append, not_or] at hs hj
    simp only [Stmt.value]; split_ifs
    · exact ihx hs.1 hj.1 r
    · exact ihy hs.2 hj.2 r
  | loop => rfl

theorem Mem.value {st : Stmt} (hs : st.noStore = true) (hw : st.writes.all okW = true)
    (h : Mem I r) : Mem I (st.value r) := by
  induction st generalizing r with
  | op i =>
    simp only [Stmt.writes, List.all_cons, List.all_nil, Bool.and_true, okW, Bool.and_eq_true,
      Nat.ble_eq, bne_iff_ne, ne_eq] at hw
    simp only [Stmt.value]
    cases i with
    | store => simp [Stmt.noStore, noSt] at hs
    | jle => exact h
    | coin => exact h
    | query => exact h
    | halt => exact h
    | _ => exact h.write _ hw.1.1 hw.1.2 hw.2
  | seq x y ihx ihy =>
    simp only [Stmt.noStore, Bool.and_eq_true, Stmt.writes, List.all_append] at hs hw
    exact ihy hs.2 hw.2 (ihx hs.1 hw.1 h)
  | ite a b x y ihx ihy =>
    simp only [Stmt.noStore, Bool.and_eq_true, Stmt.writes, List.all_append] at hs hw
    simp only [Stmt.value]; split_ifs
    · exact ihx hs.1 hw.1 h
    · exact ihy hs.2 hw.2 h
  | loop => exact h

theorem rd_val (h : Mem I r) {a d : ℕ} (hj : r a = j) (hv : Read I j v) :
    (rd a d).value r d = v := by
  obtain ⟨t, e⟩ := h.read (d := d) hj hv
  rw [e, Function.update_self]

theorem seqs_cons (x y : Stmt) (l : List Stmt) (r : ℕ → ℤ) :
    (S (x :: y :: l)).value r = (S (y :: l)).value (x.value r) := rfl

theorem seqs_one (x : Stmt) (r : ℕ → ℤ) : (S [x]).value r = x.value r := rfl


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem header_value {a b c d m n : ℕ} {ℓ u : Fin 3 → ℤ} (h : Header I a b c d m n ℓ u) :
    let s := header.value (prologue.value (initState I).reg)
    Ready I m ℓ u (addr a b c d + n + 7) s ∧ s 14 = 0 ∧ s 15 = 0 ∧
      ∀ p : ℕ, p < 9 → s (16+p) = 0 := by
  have h0 : Mem I (init I) := prologue_mem I (by obtain ⟨k,_,hk,_⟩ := h.a1; omega)
  intro s
  have hs : s = (S [rd 7 34, B [.const 7 2], rd 7 35, B [.const 7 3], rd 7 36, B [.const 7 4],
      rd 7 37, B [.const 7 5], rd 7 9,
      B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
        .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38],
      rd 7 8, B [.add 38 38 8],
      rdOff 2 10, rdOff 3 11, rdOff 5 12, B [.sub 12 12 10], rdOff 6 13, B [.sub 13 13 11],
      B [.const 39 7, .add 7 38 39],
      B ([.const 14 0, .const 15 0] ++ (List.range 9).flatMap fun p => [.const (16 + p) 0,
        .const (25 + p) 0])]).value
      ((B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I)) := rfl
  rw [hs]; clear hs s
  -- initial constants
  have M := h0.value (st := B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]) (by decide)
    (by decide)
  have f4 : (B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I) 4 = 0 := rfl
  have f5 : (B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I) 5 = 1 := rfl
  have f6 : (B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I) 6 = 2 := rfl
  have f7 : (B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I) 7 = 1 := rfl
  generalize (B [.const 4 0, .const 5 1, .const 6 2, .const 7 1]).value (init I) = r at *
  -- read kA
  rw [seqs_cons]
  have fa := rd_val (d := 34) M f7 h.a1
  replace M := M.value (st := rd 7 34) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 34)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 34)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 34)) (by decide) (by decide) _).trans f6
  generalize (rd 7 34).value r = r at *
  -- the next four header fields
  rw [seqs_cons]
  have f7 : (B [.const 7 2]).value r 7 = 2 := rfl
  replace M := M.value (st := B [.const 7 2]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 7 2])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.const 7 2])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.const 7 2])) (by decide) (by decide) _).trans f6
  replace fa := (value_frame (st := (B [.const 7 2])) (by decide) (by decide) _).trans fa
  generalize (B [.const 7 2]).value r = r at *
  rw [seqs_cons]
  have fb := rd_val (d := 35) M f7 h.a2
  replace M := M.value (st := rd 7 35) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 35)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 35)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 35)) (by decide) (by decide) _).trans f6; replace fa := (value_frame (st := (rd 7 35)) (by decide) (by decide) _).trans fa
  generalize (rd 7 35).value r = r at *
  rw [seqs_cons]
  have f7 : (B [.const 7 3]).value r 7 = 3 := rfl
  replace M := M.value (st := B [.const 7 3]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 7 3])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.const 7 3])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.const 7 3])) (by decide) (by decide) _).trans f6
  replace fa := (value_frame (st := (B [.const 7 3])) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (B [.const 7 3])) (by decide) (by decide) _).trans fb
  generalize (B [.const 7 3]).value r = r at *
  rw [seqs_cons]
  have fc := rd_val (d := 36) M f7 h.a3
  replace M := M.value (st := rd 7 36) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 36)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 36)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 36)) (by decide) (by decide) _).trans f6; replace fa := (value_frame (st := (rd 7 36)) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (rd 7 36)) (by decide) (by decide) _).trans fb
  generalize (rd 7 36).value r = r at *
  rw [seqs_cons]
  have f7 : (B [.const 7 4]).value r 7 = 4 := rfl
  replace M := M.value (st := B [.const 7 4]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans f6
  replace fa := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans fb; replace fc := (value_frame (st := (B [.const 7 4])) (by decide) (by decide) _).trans fc
  generalize (B [.const 7 4]).value r = r at *
  rw [seqs_cons]
  have fd := rd_val (d := 37) M f7 h.a4
  replace M := M.value (st := rd 7 37) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans f6; replace fa := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans fb
  replace fc := (value_frame (st := (rd 7 37)) (by decide) (by decide) _).trans fc
  generalize (rd 7 37).value r = r at *
  rw [seqs_cons]
  have f7 : (B [.const 7 5]).value r 7 = 5 := rfl
  replace M := M.value (st := B [.const 7 5]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans f6
  replace fa := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans fb; replace fc := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans fc
  replace fd := (value_frame (st := (B [.const 7 5])) (by decide) (by decide) _).trans fd
  generalize (B [.const 7 5]).value r = r at *
  rw [seqs_cons]
  have fm := rd_val (d := 9) M f7 h.a5
  replace M := M.value (st := rd 7 9) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans f6; replace fa := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans fa; replace fb := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans fb
  replace fc := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans fc; replace fd := (value_frame (st := (rd 7 9)) (by decide) (by decide) _).trans fd
  generalize (rd 7 9).value r = r at *
  -- address of |R|
  rw [seqs_cons]
  have f7 : (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
        .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39,
        .copy 7 38]).value r 7 = addr a b c d := by
    change 6 + r 34 * r 35 + r 36 * r 37 + (r 34 + r 36 + r 35 + r 37) +
      (r 34 + r 36 + r 35 + r 37) = _
    rw [fa, fb, fc, fd]; rfl
  have f38 : (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
        .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39,
        .copy 7 38]).value r 38 = addr a b c d := f7
  replace M := M.value (st := B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37,
    .add 38 38 39, .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39,
    .copy 7 38]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
    .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38])) (by decide) (by decide) _).trans f4
  replace f5 := (value_frame (st := (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
    .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38])) (by decide) (by decide) _).trans f5
  replace f6 := (value_frame (st := (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
    .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38])) (by decide) (by decide) _).trans f6
  replace fm := (value_frame (st := (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
    .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39, .copy 7 38])) (by decide) (by decide) _).trans fm
  clear fa fb fc fd
  generalize (B [.const 38 6, .mul 39 34 35, .add 38 38 39, .mul 39 36 37, .add 38 38 39,
    .add 39 34 36, .add 39 39 35, .add 39 39 37, .add 38 38 39, .add 38 38 39,
    .copy 7 38]).value r = r at *
  -- |R|
  rw [seqs_cons]
  have fn := rd_val (d := 8) M f7 h.count
  replace M := M.value (st := rd 7 8) (by decide) (by decide)
  replace f4 := (value_frame (st := (rd 7 8)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rd 7 8)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rd 7 8)) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (rd 7 8)) (by decide) (by decide) _).trans fm; replace f38 := (value_frame (st := (rd 7 8)) (by decide) (by decide) _).trans f38
  generalize (rd 7 8).value r = r at *
  rw [seqs_cons]
  have fE : (B [.add 38 38 8]).value r 38 = addr a b c d + n := by
    change r 38 + r 8 = _; rw [f38, fn]
  replace M := M.value (st := B [.add 38 38 8]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.add 38 38 8])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.add 38 38 8])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.add 38 38 8])) (by decide) (by decide) _).trans f6
  replace fm := (value_frame (st := (B [.add 38 38 8])) (by decide) (by decide) _).trans fm
  clear f38 fn f7
  generalize (B [.add 38 38 8]).value r = r at *
  -- the bounds ℓ₁ ℓ₂ u₁ u₂
  have rdOff_val : ∀ (off : ℤ) (dd : ℕ) (v : ℤ) (r : ℕ → ℤ), Mem I r →
      r 38 = addr a b c d + n → Read I (addr a b c d + n + off) v →
      (rdOff off dd).value r dd = v := by
    intro off d' v r M hE hv
    change (rd 7 d').value ((B [.const 39 off, .add 7 38 39]).value r) d' = v
    refine rd_val (M.value (st := B [.const 39 off, .add 7 38 39]) rfl rfl)
      ?_ hv
    change r 38 + off = _; rw [hE]
  rw [seqs_cons]
  have fl1 := rdOff_val 2 10 (ℓ 1) r M fE h.l1
  replace M := M.value (st := rdOff 2 10) (by decide) (by decide)
  replace f4 := (value_frame (st := (rdOff 2 10)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rdOff 2 10)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rdOff 2 10)) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (rdOff 2 10)) (by decide) (by decide) _).trans fm
  replace fE := (value_frame (st := (rdOff 2 10)) (by decide) (by decide) _).trans fE
  generalize (rdOff 2 10).value r = r at *
  rw [seqs_cons]
  have fl2 := rdOff_val 3 11 (ℓ 2) r M fE h.l2
  replace M := M.value (st := rdOff 3 11) (by decide) (by decide)
  replace f4 := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans fm
  replace fE := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans fE; replace fl1 := (value_frame (st := (rdOff 3 11)) (by decide) (by decide) _).trans fl1
  generalize (rdOff 3 11).value r = r at *
  rw [seqs_cons]
  have fu1 := rdOff_val 5 12 (u 1) r M fE h.u1
  replace M := M.value (st := rdOff 5 12) (by decide) (by decide)
  replace f4 := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans fm
  replace fE := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans fE; replace fl1 := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans fl1; replace fl2 := (value_frame (st := (rdOff 5 12)) (by decide) (by decide) _).trans fl2
  generalize (rdOff 5 12).value r = r at *
  rw [seqs_cons]
  have fw1 : (B [.sub 12 12 10]).value r 12 = u 1 - ℓ 1 := by
    change r 12 - r 10 = _; rw [fu1, fl1]
  replace M := M.value (st := B [.sub 12 12 10]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans f6
  replace fm := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans fm; replace fE := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans fE; replace fl1 := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans fl1
  replace fl2 := (value_frame (st := (B [.sub 12 12 10])) (by decide) (by decide) _).trans fl2
  clear fu1
  generalize (B [.sub 12 12 10]).value r = r at *
  rw [seqs_cons]
  have fu2 := rdOff_val 6 13 (u 2) r M fE h.u2
  replace M := M.value (st := rdOff 6 13) (by decide) (by decide)
  replace f4 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans fm
  replace fE := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans fE; replace fl1 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans fl1; replace fl2 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans fl2; replace fw1 := (value_frame (st := (rdOff 6 13)) (by decide) (by decide) _).trans fw1
  generalize (rdOff 6 13).value r = r at *
  rw [seqs_cons]
  have fw2 : (B [.sub 13 13 11]).value r 13 = u 2 - ℓ 2 := by
    change r 13 - r 11 = _; rw [fu2, fl2]
  replace M := M.value (st := B [.sub 13 13 11]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans f5; replace f6 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans f6
  replace fm := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans fm; replace fE := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans fE; replace fl1 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans fl1
  replace fl2 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans fl2; replace fw1 := (value_frame (st := (B [.sub 13 13 11])) (by decide) (by decide) _).trans fw1
  clear fu2
  generalize (B [.sub 13 13 11]).value r = r at *
  rw [seqs_cons]
  have fp : (B [.const 39 7, .add 7 38 39]).value r 7 = addr a b c d + n + 7 := by
    change r 38 + 7 = _; rw [fE]
  replace M := M.value (st := B [.const 39 7, .add 7 38 39]) (by decide) (by decide)
  replace f4 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans f4; replace f5 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans f5
  replace f6 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans f6; replace fm := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans fm
  replace fl1 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans fl1; replace fl2 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans fl2
  replace fw1 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans fw1; replace fw2 := (value_frame (st := (B [.const 39 7, .add 7 38 39])) (by decide) (by decide) _).trans fw2
  clear fE
  generalize (B [.const 39 7, .add 7 38 39]).value r = r at *
  -- clearing the scan registers
  rw [seqs_one]
  refine ⟨⟨M.value (by decide) (by decide), fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl,
    fun p hp => ?_⟩
  · interval_cases i
    · exact (value_frame (by decide) (by decide) _).trans f4
    · exact (value_frame (by decide) (by decide) _).trans f5
    · exact (value_frame (by decide) (by decide) _).trans f6
  · exact (value_frame (by decide) (by decide) _).trans fp
  · exact (value_frame (by decide) (by decide) _).trans fm
  · exact (value_frame (by decide) (by decide) _).trans fl1
  · exact (value_frame (by decide) (by decide) _).trans fl2
  · exact (value_frame (by decide) (by decide) _).trans fw1
  · exact (value_frame (by decide) (by decide) _).trans fw2
  · interval_cases p <;> rfl

end CongruencyTURam.M06P
end -- M06Scan.lean


section -- Lean/Ram/M06Walk.lean
/-! The table walk of the M06 program. -/

open CongruencyTU CongruencyTUProof.M06
set_option autoImplicit false

namespace CongruencyTURam.M06P

variable {I : List ℤ} {r : ℕ → ℤ}

/-- The cell interpretation the program implements. -/
def blkCell (l : List ℤ) : Cell :=
  if l.headD 0 ≤ 0 then .out
  else if l.getD 1 0 ≤ 1 ∧ 1 ≤ l.getD 1 0 then .single (l.getD 2 0).toNat else .multi

def WellBlk (l : List ℤ) : Prop :=
  1 ≤ l.length ∧ (0 < l.headD 0 → 2 ≤ l.length ∧
    (l.getD 1 0 = 1 → 3 ≤ l.length ∧ 0 ≤ l.getD 2 0))

def single_ (p : ℕ) : Stmt := S [B [.add 44 44 5], rd 44 (25 + p), B [.const (16 + p) 1]]

def inside (p : ℕ) : Stmt :=
  S [B [.add 44 44 5], rd 44 39, B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55],
    .ite 39 5 (.ite 5 39 (single_ p) (B [.add 15 15 55])) (B [.add 15 15 55])]

def inner (p : ℕ) : Stmt :=
  S [rd 7 8, B [.add 44 7 5], rd 44 39, .ite 39 4 (skip 0) (inside p), B [.add 7 7 8, .add 7 7 5]]

theorem cell_eq (a b : ℕ) :
    cell a b = .ite (4 + a) 12 (.ite (4 + b) 13 (inner (3 * a + b)) (skip 0)) (skip 0) := rfl

theorem skip_value (r : ℕ → ℤ) : (skip 0).value r = r := by
  simp [skip, Stmt.value, basicEval]

theorem ite_value (a b : ℕ) (x y : Stmt) (r : ℕ → ℤ) :
    (Stmt.ite a b x y).value r = if r a ≤ r b then x.value r else y.value r := rfl



theorem inside_value (p : ℕ) (hp : p < 9) (M : Mem I r) (h5 : r 5 = 1) {pos : ℤ}
    (h44 : r 44 = pos + 1) (c v : ℤ) (hc : Read I (pos + 2) c)
    (hv : c = 1 → Read I (pos + 3) v) :
    (inside p).value r 14 = r 14 + 2 ^ p ∧
      (inside p).value r 15 = r 15 + (if c ≤ 1 ∧ 1 ≤ c then 0 else 2 ^ p) ∧
      (inside p).value r (16 + p) = (if c ≤ 1 ∧ 1 ≤ c then 1 else r (16 + p)) ∧
      (c ≤ 1 ∧ 1 ≤ c → (inside p).value r (25 + p) = v) := by
  unfold inside; rw [seqs_cons]
  have f44 : (B [.add 44 44 5]).value r 44 = pos + 2 := by
    change r 44 + r 5 = _; rw [h44, h5]; ring
  have M1 := M.value (st := B [.add 44 44 5]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  have f5 := h5; have f14 : r 14 = r 14 := rfl; have f15 : r 15 = r 15 := rfl
  have f16 : r (16 + p) = r (16 + p) := rfl
  replace f5 := (value_frame (st := (B [.add 44 44 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5; replace f14 := (value_frame (st := (B [.add 44 44 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f14; replace f15 := (value_frame (st := (B [.add 44 44 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15
  replace f16 := (value_frame (st := (B [.add 44 44 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16
  generalize (B [.add 44 44 5]).value r = t at *
  rw [seqs_cons]
  have f39 := rd_val (d := 39) M1 f44 hc
  have M2 := M1.value (st := rd 44 39) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  replace f5 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5; replace f14 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f14; replace f15 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15; replace f16 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16
  replace f44 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f44
  generalize (rd 44 39).value t = t at *
  rw [seqs_cons]
  have g14 : (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55]).value t 14 = r 14 + 2 ^ p := by
    change t 14 + 2 ^ p = _; rw [f14]
  have g55 : (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55]).value t 55 = 2 ^ p := rfl
  have M3 := M2.value (st := B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  replace f5 := (value_frame (st := (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5
  replace f15 := (value_frame (st := (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15
  replace f16 := (value_frame (st := (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16
  replace f39 := (value_frame (st := (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f39
  replace f44 := (value_frame (st := (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f44
  generalize (B [.const 55 ((2 : ℤ) ^ p), .add 14 14 55]).value t = t at *
  rw [seqs_one, ite_value, f39, f5]
  by_cases h1 : c ≤ 1
  · rw [if_pos h1, ite_value, f5, f39]
    by_cases h2 : 1 ≤ c
    · rw [if_pos h2]
      have hc1 : c = 1 := le_antisymm h1 h2
      simp only [h1, h2, and_self, if_true, true_implies]
      have hv' := hv hc1
      have M4 := M3.value (st := B [.add 44 44 5]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
      have k44 : (B [.add 44 44 5]).value t 44 = pos + 3 := by
        change t 44 + t 5 = _; rw [f44, f5]; ring
      have k25 := rd_val (d := 25 + p) M4 k44 hv'
      have e : (single_ p).value t = (B [.const (16 + p) 1]).value
          ((rd 44 (25 + p)).value ((B [.add 44 44 5]).value t)) := rfl
      refine ⟨(value_frame (st := single_ p) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans g14, ?_, ?_, ?_⟩
      · rw [value_frame (st := single_ p) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _, f15]; simp
      · rw [e]; simp [B, Stmt.block, Stmt.seqs, Stmt.value, basicEval]
      · rw [e, value_frame (st := B [.const (16 + p) 1]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _, k25]
    · rw [if_neg h2]
      have h12 : ¬ (c ≤ 1 ∧ 1 ≤ c) := fun h => h2 h.2
      simp only [h12, if_false, false_implies, and_true]
      refine ⟨(value_frame (st := B [.add 15 15 55]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans g14, ?_,
        (value_frame (st := B [.add 15 15 55]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16⟩
      change t 15 + t 55 = _; rw [f15, g55]
  · rw [if_neg h1]
    have h12 : ¬ (c ≤ 1 ∧ 1 ≤ c) := fun h => h1 h.1
    simp only [h12, if_false, false_implies, and_true]
    refine ⟨(value_frame (st := B [.add 15 15 55]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans g14, ?_,
      (value_frame (st := B [.add 15 15 55]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16⟩
    change t 15 + t 55 = _; rw [f15, g55]

set_option maxHeartbeats 4000000 in
theorem inner_value (p : ℕ) (hp : p < 9) (M : Mem I r) (h4 : r 4 = 0) (h5 : r 5 = 1)
    {pos : ℤ} (h7 : r 7 = pos) (l : List ℤ) (hw : WellBlk l)
    (hr : ∀ i : ℕ, i ≤ l.length → Read I (pos + i) (((l.length : ℤ) :: l).getD i 0)) :
    (inner p).value r 7 = pos + l.length + 1 ∧
      (inner p).value r 14 = r 14 + (match blkCell l with | .out => 0 | _ => 2 ^ p) ∧
      (inner p).value r 15 = r 15 + (match blkCell l with | .multi => 2 ^ p | _ => 0) ∧
      (inner p).value r (16 + p) = (match blkCell l with | .single _ => 1 | _ => r (16 + p)) ∧
      (∀ v, blkCell l = .single v → (inner p).value r (25 + p) = v) := by
  obtain ⟨x0, xs, rfl⟩ : ∃ x0 xs, l = x0 :: xs := by
    cases l with
    | nil => simp [WellBlk] at hw
    | cons x xs => exact ⟨x, xs, rfl⟩
  have r0 := hr 0 (by simp); simp at r0
  have r1 := hr 1 (by simp); simp at r1
  unfold inner; rw [seqs_cons]
  have f8 := rd_val (d := 8) M h7 r0
  have M1 := M.value (st := rd 7 8) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  have f4 := h4; have f5 := h5; have f7 := h7
  have f14 : r 14 = r 14 := rfl; have f15 : r 15 = r 15 := rfl
  have f16 : r (16 + p) = r (16 + p) := rfl
  replace f4 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f4; replace f5 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5; replace f7 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f7; replace f14 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f14
  replace f15 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15; replace f16 := (value_frame (st := (rd 7 8)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16
  generalize (rd 7 8).value r = t at *
  rw [seqs_cons]
  have f44 : (B [.add 44 7 5]).value t 44 = pos + 1 := by
    change t 7 + t 5 = _; rw [f7, f5]
  have M2 := M1.value (st := B [.add 44 7 5]) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  replace f4 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f4; replace f5 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5; replace f7 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f7
  replace f8 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f8; replace f14 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f14; replace f15 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15
  replace f16 := (value_frame (st := (B [.add 44 7 5])) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16
  generalize (B [.add 44 7 5]).value t = t at *
  rw [seqs_cons]
  have f39 := rd_val (d := 39) M2 f44 r1
  have M3 := M2.value (st := rd 44 39) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega))
  replace f4 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f4; replace f5 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f5; replace f7 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f7; replace f8 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f8
  replace f14 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f14; replace f15 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f15; replace f16 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f16; replace f44 := (value_frame (st := (rd 44 39)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans f44
  generalize (rd 44 39).value t = t at *
  rw [seqs_cons, ite_value, f39, f4]
  have fin : ∀ w : ℕ → ℤ, w 7 = pos → w 8 = ((x0 :: xs).length : ℤ) → w 5 = 1 →
      (B [.add 7 7 8, .add 7 7 5]).value w 7 = pos + (x0 :: xs).length + 1 := by
    intro w a b c; change w 7 + w 8 + w 5 = _; rw [a, b, c]
  have fr : ∀ (w : ℕ → ℤ) (x : ℕ), x ≠ 7 →
      (B [.add 7 7 8, .add 7 7 5]).value w x = w x := fun w x hx =>
    value_frame (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) w
  rw [seqs_one]
  by_cases hf : x0 ≤ 0
  · have hb : blkCell (x0 :: xs) = .out := by simp [blkCell, hf]
    rw [if_pos hf, skip_value, hb]
    refine ⟨fin t f7 f8 f5, ?_, ?_, ?_, fun v h => by simp at h⟩
    · rw [fr t 14 (by omega), f14]; simp
    · rw [fr t 15 (by omega), f15]; simp
    · rw [fr t (16 + p) (by omega), f16]
  · rw [if_neg hf]
    have hpos : 0 < (x0 :: xs).headD 0 := by simp; omega
    obtain ⟨hl2, hl3⟩ := hw.2 hpos
    obtain ⟨c, ys, rfl⟩ : ∃ c ys, xs = c :: ys := by
      cases xs with
      | nil => simp at hl2
      | cons c ys => exact ⟨c, ys, rfl⟩
    have r2 := hr 2 (by simp); simp at r2
    have hv : c = 1 → Read I (pos + 3) (ys.getD 0 0) := fun h => by
      have := (hl3 (by simpa using h)).1
      have r3 := hr 3 (by simpa using this)
      simpa using r3
    obtain ⟨i14, i15, i16, i25⟩ := inside_value p hp M3 f5 f44 c (ys.getD 0 0) r2 hv
    have k7 := f7; have k8 := f8; have k5 := f5
    replace k7 := (value_frame (st := (inside p)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans k7; replace k8 := (value_frame (st := (inside p)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans k8; replace k5 := (value_frame (st := (inside p)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) _).trans k5
    refine ⟨fin _ k7 k8 k5, ?_, ?_, ?_, ?_⟩
    · rw [fr _ 14 (by omega), i14, f14]
      simp only [blkCell, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hf, if_false]; split_ifs <;> rfl
    · rw [fr _ 15 (by omega), i15, f15]
      simp only [blkCell, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hf, if_false]
      split_ifs with hc <;> simp_all
    · rw [fr _ (16 + p) (by omega), i16, f16]
      simp only [blkCell, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hf, if_false]
      split_ifs with hc <;> simp_all
    · intro v hv'
      simp only [blkCell, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, hf, if_false] at hv'
      split_ifs at hv' with hc
      · cases hv'
        rw [fr _ (25 + p) (by omega), i25 hc]
        have hc1 : c = 1 := le_antisymm hc.1 hc.2
        have := (hl3 (by simpa using hc1)).2
        simp only [List.getD_cons_succ] at this
        rw [Int.toNat_of_nonneg this]

/-! ## Masks as sums -/

def psum (f : ℕ → Bool) (k : ℕ) : ℕ := ((List.range k).map fun q => if f q then 2 ^ q else 0).sum

theorem psum_succ (f : ℕ → Bool) (k : ℕ) :
    psum f (k + 1) = psum f k + (if f k then 2 ^ k else 0) := by
  simp [psum, List.range_succ, List.sum_append]

theorem psum_lt (f : ℕ → Bool) (k : ℕ) : psum f k < 2 ^ k := by
  induction k with
  | zero => simp [psum]
  | succ k ih => rw [psum_succ, pow_succ]; split_ifs <;> omega

theorem mask_filter (f : ℕ → Bool) (k : ℕ) :
    Geometry.mask ((List.range k).filter f) = psum f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, psum_succ, ← ih]
    unfold Geometry.mask
    rw [List.foldl_append]
    by_cases h : f k
    · simp only [List.filter_cons, h, if_true, List.filter_nil, List.foldl_cons, List.foldl_nil]
      unfold Geometry.bit
      apply Nat.or_two_pow_eq_add_of_lt
      have := psum_lt f k
      rw [← ih] at this; exact this
    · simp [h]

def inS (cs : Fin 3 → Fin 3 → Cell) (q : ℕ) : Bool :=
  match atPoint cs q with
  | .out => false
  | _ => true

def inM (cs : Fin 3 → Fin 3 → Cell) (q : ℕ) : Bool :=
  match atPoint cs q with
  | .multi => true
  | _ => false

def flagOf : Cell → ℤ
  | .single _ => 1
  | _ => 0

theorem supportMask_eq (cs : Fin 3 → Fin 3 → Cell) : supportMask cs = psum (inS cs) 9 := by
  rw [← mask_filter]; rfl

theorem multiMask_eq (cs : Fin 3 → Fin 3 → Cell) : multiMask cs = psum (inM cs) 9 := by
  rw [← mask_filter]; rfl

theorem atPoint_gp (cs : Fin 3 → Fin 3 → Cell) (p : ℕ) : atPoint cs (gp p) = atPoint cs p := by
  unfold atPoint gp Geometry.a Geometry.b
  congr 2 <;> omega

/-! ## The walk, given the table facts -/

def cnt (w1 w2 k : ℕ) : ℕ := ((List.range k).filter fun q => q / 3 < w1 ∧ q % 3 < w2).length

theorem cnt_succ (w1 w2 k : ℕ) :
    cnt w1 w2 (k + 1) = cnt w1 w2 k + (if k / 3 < w1 ∧ k % 3 < w2 then 1 else 0) := by
  unfold cnt; rw [List.range_succ, List.filter_append]
  by_cases h : k / 3 < w1 ∧ k % 3 < w2 <;> simp [h]

theorem cnt_at_check : ∀ w1 < 4, ∀ w2 < 4, ∀ k < 9, k / 3 < w1 → k % 3 < w2 →
    cnt w1 w2 k = k / 3 * w2 + k % 3 := by decide

structure TableSpec (I : List ℤ) (T W1 W2 : ℤ) (bl : List (List ℤ)) (w1 w2 : ℕ)
    (cs : Fin 3 → Fin 3 → Cell) : Prop where
  w1le : w1 ≤ 3
  w2le : w2 ≤ 3
  c1 : ∀ a : ℕ, (a : ℤ) ≤ W1 ↔ a < w1
  c2 : ∀ b : ℕ, (b : ℤ) ≤ W2 ↔ b < w2
  len : bl.length = w1 * w2
  blk : ∀ a b : ℕ, a < 3 → b < 3 → a < w1 → b < w2 → ∀ h : a * w2 + b < bl.length,
    WellBlk bl[a * w2 + b] ∧ blkCell bl[a * w2 + b] = atPoint cs (3 * a + b)
  out : ∀ a b : ℕ, a < 3 → b < 3 → ¬ (a < w1 ∧ b < w2) → atPoint cs (3 * a + b) = .out
  read : ∀ k (h : k < bl.length), ∀ i : ℕ, i ≤ bl[k].length →
    Read I (T + (Layout.off bl k : ℤ) + i) (((bl[k].length : ℤ) :: bl[k]).getD i 0)

structure WInv (I : List ℤ) (m : ℕ) (ℓ : Fin 3 → ℤ) (T W1 W2 : ℤ) (bl : List (List ℤ))
    (w1 w2 : ℕ) (cs : Fin 3 → Fin 3 → Cell) (k : ℕ) (r : ℕ → ℤ) : Prop extends Mem I r where
  small : ∀ i : ℕ, i < 3 → r (4 + i) = i
  modulus : r 9 = m
  lo1 : r 10 = ℓ 1
  lo2 : r 11 = ℓ 2
  d1 : r 12 = W1
  d2 : r 13 = W2
  cursor : r 7 = T + Layout.off bl (cnt w1 w2 k)
  supp : r 14 = psum (inS cs) k
  mult : r 15 = psum (inM cs) k
  flags : ∀ q, q < 9 → r (16 + q) = if q < k then flagOf (atPoint cs q) else 0
  residues : ∀ q, q < k → ∀ v, atPoint cs q = .single v → r (25 + q) = v

set_option maxHeartbeats 4000000 in
theorem cell_step {m : ℕ} {ℓ : Fin 3 → ℤ} {T W1 W2 : ℤ} {bl : List (List ℤ)} {w1 w2 : ℕ}
    {cs : Fin 3 → Fin 3 → Cell} (ts : TableSpec I T W1 W2 bl w1 w2 cs) (k : ℕ) (hk : k < 9)
    (h : WInv I m ℓ T W1 W2 bl w1 w2 cs k r) :
    WInv I m ℓ T W1 W2 bl w1 w2 cs (k + 1) ((cell (k / 3) (k % 3)).value r) := by
  have hka : k / 3 < 3 := by omega
  have hkb : k % 3 < 3 := Nat.mod_lt _ (by decide)
  have hpk : 3 * (k / 3) + k % 3 = k := by omega
  rw [cell_eq, ite_value, h.small _ hka, h.d1, ite_value, h.small _ hkb, h.d2, hpk]
  by_cases hin : k / 3 < w1 ∧ k % 3 < w2
  · rw [if_pos ((ts.c1 _).mpr hin.1), if_pos ((ts.c2 _).mpr hin.2)]
    have hc := cnt_at_check w1 (by have := ts.w1le; omega) w2 (by have := ts.w2le; omega) k hk
      hin.1 hin.2
    have hlt : k / 3 * w2 + k % 3 < bl.length := by
      rw [ts.len]
      calc k / 3 * w2 + k % 3 < k / 3 * w2 + w2 := by omega
        _ = (k / 3 + 1) * w2 := by ring
        _ ≤ w1 * w2 := Nat.mul_le_mul_right _ hin.1
    obtain ⟨hwb, hbc⟩ := ts.blk _ _ hka hkb hin.1 hin.2 hlt
    rw [hpk] at hbc
    have hrd : ∀ i : ℕ, i ≤ bl[k / 3 * w2 + k % 3].length →
        Read I (T + Layout.off bl (cnt w1 w2 k) + i)
          (((bl[k / 3 * w2 + k % 3].length : ℤ) :: bl[k / 3 * w2 + k % 3]).getD i 0) := by
      intro i hi; rw [hc]; exact ts.read _ hlt i hi
    obtain ⟨i7, i14, i15, i16, i25⟩ := inner_value k hk h.toMem (by simpa using h.small 0 (by decide))
      (by simpa using h.small 1 (by decide)) h.cursor _ hwb hrd
    rw [hbc] at i14 i15 i16 i25
    have fr : ∀ x, x ≠ 0 → x ≠ 1 → x ≠ 7 → x ≠ 8 → x ≠ 14 → x ≠ 15 → x ≠ 16 + k →
        x ≠ 25 + k → x ≠ 39 → x ≠ 44 → x ≠ 55 → (inner k).value r x = r x :=
      fun x h0 h1 h7 h8 h14 h15 h16 h25 h39 h44 h55 => value_frame (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) r
    refine ⟨h.toMem.value (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)) (by (simp [Stmt.writes, Stmt.noStore, single_, inside, inner, rd, readStmt, S, B, Stmt.block, Stmt.seqs, skip, destOf, noSt, okW, Nat.ble_eq] <;> omega)), fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun q hq => ?_, fun q hq v hv => ?_⟩
    · rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.small i hi
    · rw [fr 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.modulus
    · rw [fr 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.lo1
    · rw [fr 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.lo2
    · rw [fr 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.d1
    · rw [fr 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h.d2
    · rw [i7, cnt_succ, if_pos hin, hc, Layout.off_succ bl _ hlt]; push_cast; ring
    · rw [i14, h.supp, psum_succ]; unfold inS; cases atPoint cs k <;> simp
    · rw [i15, h.mult, psum_succ]; unfold inM; cases atPoint cs k <;> simp
    · by_cases hqk : q = k
      · subst hqk; rw [i16, if_pos (by omega)]
        have h0 := h.flags q hq; rw [if_neg (lt_irrefl _)] at h0
        unfold flagOf; cases atPoint cs q <;> simp [h0]
      · rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), h.flags q hq]
        by_cases hqk' : q < k
        · rw [if_pos hqk', if_pos (by omega)]
        · rw [if_neg hqk', if_neg (by omega)]
    · by_cases hqk : q = k
      · subst hqk; exact i25 v hv
      · rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact h.residues q (by omega) v hv
  · have hout := ts.out _ _ hka hkb hin
    rw [hpk] at hout
    have hval : (if ((k / 3 : ℕ) : ℤ) ≤ W1 then
        (if ((k % 3 : ℕ) : ℤ) ≤ W2 then (inner k).value r else (skip 0).value r) else
          (skip 0).value r) = r := by
      split_ifs with h1 h2
      · exact absurd ⟨(ts.c1 _).mp h1, (ts.c2 _).mp h2⟩ hin
      · exact skip_value r
      · exact skip_value r
    rw [hval]
    refine ⟨h.toMem, h.small, h.modulus, h.lo1, h.lo2, h.d1, h.d2, ?_, ?_, ?_, fun q hq => ?_,
      fun q hq v hv => ?_⟩
    · rw [h.cursor, cnt_succ, if_neg hin, Nat.add_zero]
    · rw [h.supp, psum_succ]; simp [inS, hout]
    · rw [h.mult, psum_succ]; simp [inM, hout]
    · rw [h.flags q hq]
      by_cases hqk : q = k
      · subst hqk; simp [hout, flagOf]
      · by_cases hqk' : q < k
        · rw [if_pos hqk', if_pos (by omega)]
        · rw [if_neg hqk', if_neg (by omega)]
    · by_cases hqk : q = k
      · subst hqk; rw [hout] at hv; cases hv
      · exact h.residues q (by omega) v hv

theorem seqs_value : ∀ (l : List Stmt), l ≠ [] → ∀ r : ℕ → ℤ,
    (S l).value r = l.foldl (fun r s => s.value r) r
  | [], h, _ => absurd rfl h
  | [x], _, r => rfl
  | x :: y :: l, _, r => by
    rw [seqs_cons, seqs_value (y :: l) (by simp)]; rfl

theorem walk_value {m : ℕ} {ℓ : Fin 3 → ℤ} {T W1 W2 : ℤ} {bl : List (List ℤ)} {w1 w2 : ℕ}
    {cs : Fin 3 → Fin 3 → Cell} (ts : TableSpec I T W1 W2 bl w1 w2 cs)
    (h0 : WInv I m ℓ T W1 W2 bl w1 w2 cs 0 r) : Scanned m ℓ cs (walk.value r) := by
  have key : ∀ k, k ≤ 9 → WInv I m ℓ T W1 W2 bl w1 w2 cs k
      (((List.range k).map fun p => cell (p / 3) (p % 3)).foldl (fun r s => s.value r) r) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.foldl_append]
      exact cell_step ts k (by omega) (ih (by omega))
  have h9 := key 9 le_rfl
  unfold walk
  rw [seqs_value _ (by simp)]
  refine ⟨⟨by simpa using h9.small 0 (by decide), by simpa using h9.small 1 (by decide),
    h9.modulus, h9.lo1, h9.lo2, fun p => ?_, fun p v hv => ?_⟩, ?_, ?_⟩
  · rw [h9.flags _ (gp_lt p), if_pos (gp_lt p), atPoint_gp]
    unfold flagOf; cases atPoint cs p <;> rfl
  · exact h9.residues _ (gp_lt p) v (by rw [atPoint_gp]; exact hv)
  · rw [h9.supp, supportMask_eq]
  · rw [h9.mult, multiMask_eq]

end CongruencyTURam.M06P
end -- M06Walk.lean


section -- Lean/Ram/M06Data.lean
/-! The pattern table of the canonical input satisfies `TableSpec`; hence `ScanCorrect`. -/

open Matrix CongruencyTU CongruencyTUProof.M06
set_option autoImplicit false

namespace CongruencyTURam.M06P

open Classical in
noncomputable def blkF (F : Form1) (ℓ u : Fin 3 → ℤ) (a b : ℕ) : List ℤ :=
  if ((ℓ 1 + a, ℓ 2 + b) : ℤ × ℤ) ∈ F.narrowed ℓ u then
    1 :: encRes (F.pattern ((ℓ 1 + a, ℓ 2 + b) : ℤ × ℤ))
  else [0]

noncomputable def bls (F : Form1) (ℓ u : Fin 3 → ℤ) : List (List ℤ) :=
  (List.range (u 1 - ℓ 1 + 1).toNat).flatMap fun a =>
    (List.range (u 2 - ℓ 2 + 1).toNat).map (blkF F ℓ u a)

theorem table_eq (F : Form1) (ℓ u : Fin 3 → ℤ) : F.patternTable ℓ u = pack (bls F ℓ u) := by
  unfold Form1.patternTable bls blkF
  congr 1
  have hc : ∀ l : List ℕ, (l >>= fun a => pure (a : ℤ) : List ℤ) =
      l.map (fun a : ℕ => (Nat.cast a : ℤ)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, ← ih]; rfl
  rw [hc, hc]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]

theorem sort_single (S : Finset ℕ) (h : S.card = 1) (hne : S.Nonempty) :
    ((S.sort (· ≤ ·)).map fun r : ℕ => (r : ℤ)).getD 0 0 = ((S.min' hne : ℕ) : ℤ) := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  simp

theorem blk_single (P : Finset ℕ) (hc : P.card = 1) (h : P.Nonempty) :
    WellBlk (1 :: encRes P) ∧ blkCell (1 :: encRes P) = .single (P.min' h) := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
  refine ⟨⟨by simp, fun _ => ⟨by simp [encRes], fun _ => ⟨by simp [encRes], by simp [encRes]⟩⟩⟩, ?_⟩
  simp [blkCell, encRes]

theorem blkF_spec (F : Form1) (ℓ u : Fin 3 → ℤ) (a b : ℕ) (ha : a < 3) (hb : b < 3) :
    WellBlk (blkF F ℓ u a b) ∧ blkCell (blkF F ℓ u a b) = atPoint (cellOf F ℓ u) (3 * a + b) := by
  have hp : 3 * a + b < 9 := by omega
  rw [atPoint_eq F ℓ u hp]
  have hpt : pt ℓ (3 * a + b) = ((ℓ 1 + a, ℓ 2 + b) : ℤ × ℤ) := by
    unfold pt Geometry.a Geometry.b
    congr 3 <;> omega
  rw [hpt]
  unfold blkF cellAt
  split_ifs with hn hc
  · exact blk_single _ hc _
  · refine ⟨⟨by simp, fun _ => ⟨by simp [encRes], fun h1 => ?_⟩⟩, ?_⟩
    · simp [encRes] at h1; omega
    · simp only [blkCell, encRes, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
      rw [if_neg (by norm_num), if_neg (by omega)]
  · exact ⟨⟨by simp, fun h => by simp at h⟩, by simp [blkCell]⟩

theorem off_le_length (bl : List (List ℤ)) (k : ℕ) : Layout.off bl k ≤ (pack bl).length := by
  rw [Layout.pack_length, Layout.off, List.map_take]
  rw [← List.sum_take_add_sum_drop (bl.map (·.length + 1)) k]
  omega

theorem tableSpec (F : Form1) (ℓ u : Fin 3 → ℤ) (hw : ∀ i, u i - ℓ i ≤ 2) :
    TableSpec (input F ℓ u) (addr F.kA F.nA F.kB F.nB + F.R.card + 7) (u 1 - ℓ 1) (u 2 - ℓ 2)
      (bls F ℓ u) (u 1 - ℓ 1 + 1).toNat (u 2 - ℓ 2 + 1).toNat (cellOf F ℓ u) := by
  have hw1 := hw 1
  have hw2 := hw 2
  refine ⟨by omega, by omega, fun a => by omega, fun b => by omega, ?_, ?_, ?_, ?_⟩
  · exact Layout.flatMap_range_length _ _ _
  · intro a b ha hb ha' hb' hlt
    have he := Layout.flatMap_range_get _ _ (blkF F ℓ u) a b ha' hb'
    have : (bls F ℓ u)[a * (u 2 - ℓ 2 + 1).toNat + b] = blkF F ℓ u a b := by
      unfold bls at hlt ⊢
      exact (List.getElem?_eq_some_iff.mp he).2
    rw [this]
    exact blkF_spec F ℓ u a b ha hb
  · intro a b ha hb hn
    have hp : 3 * a + b < 9 := by omega
    rw [atPoint_eq F ℓ u hp]
    have hpt : pt ℓ (3 * a + b) = ((ℓ 1 + a, ℓ 2 + b) : ℤ × ℤ) := by
      unfold pt Geometry.a Geometry.b
      congr 3 <;> omega
    rw [hpt]
    unfold cellAt
    rw [if_neg]
    intro hmem
    obtain ⟨-, hx⟩ := hmem
    simp only [hexagon, Set.mem_ofPred_eq] at hx
    omega
  · intro k hk i hi
    have hlen : Layout.off (bls F ℓ u) k + i < (pack (bls F ℓ u)).length := by
      have h1 := Layout.off_succ _ k hk
      have h2 := off_le_length (bls F ℓ u) (k + 1)
      omega
    have hr : Read (pack (bls F ℓ u)) ((Layout.off (bls F ℓ u) k + i : ℕ) + 1)
        ((((bls F ℓ u)[k].length : ℤ) :: (bls F ℓ u)[k]).getD i 0) :=
      ⟨_, rfl, hlen, Layout.pack_get _ k hk i hi⟩
    have hr' := hr.prepend (F.enc ++ encVec ℓ ++ encVec u)
    have hL : ((F.enc ++ encVec ℓ ++ encVec u).length : ℤ) =
        addr F.kA F.nA F.kB F.nB + F.R.card + 6 := by
      simp only [List.length_append, Layout.encVec_length, Nat.cast_add, enc_length]
      push_cast; ring
    rw [hL] at hr'
    unfold input
    rw [table_eq]
    convert hr' using 1
    push_cast; ring

theorem winv0 (F : Form1) (ℓ u : Fin 3 → ℤ) :
    WInv (input F ℓ u) F.m ℓ (addr F.kA F.nA F.kB F.nB + F.R.card + 7) (u 1 - ℓ 1) (u 2 - ℓ 2)
      (bls F ℓ u) (u 1 - ℓ 1 + 1).toNat (u 2 - ℓ 2 + 1).toNat (cellOf F ℓ u) 0
      (header.value (prologue.value (initState (input F ℓ u)).reg)) := by
  obtain ⟨hr, h14, h15, h16⟩ := header_value (header_data F ℓ u)
  refine ⟨hr.toMem, hr.small, hr.modulus, hr.lo1, hr.lo2, hr.diff1, hr.diff2, ?_, ?_, ?_,
    fun q hq => ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  · rw [hr.cursor]; simp [cnt, Layout.off]
  · rw [h14]; rfl
  · rw [h15]; rfl
  · rw [h16 q hq, if_neg (Nat.not_lt_zero _)]

theorem scan_correct : ScanCorrect := by
  intro F ℓ u hF hf hp hR h16
  exact walk_value (tableSpec F ℓ u (widths F ℓ u hF hR h16)) (winv0 F ℓ u)

end CongruencyTURam.M06P
end -- M06Data.lean


open Matrix CongruencyTU



/-- **Lemma 21** (Nägele–Santiago–Zenklusen, *Congruency-Constrained TU Problems Beyond the Bimodular Case*, arXiv:2109.03148v3 (preprint), pp.12–13, PDF pp.13–14): "Let π : Π_narrowed → 2^{0,…,m−1} be a narrowed
pattern associated to a feasible R-CCTUF problem of the form in (1) with prime modulus m and
|R| ≥ m − 2. Then, we can in strongly polynomial time determine a linear sub-pattern π̃ of π such
that one of the following holds: (i) There are (α, β) ∈ Π_narrowed with |π(α, β)| = 1 so that for
any x_A solving the relaxation of the A-problem with respect to (α, β), there is an x_B solving the
relaxation of the B-problem such that the combination (x_A, x_B) is feasible for the R-CCTUF
problem. (ii) There is a feasible solution for some pair (α, β) ∈ Π_narrowed with |π(α, β)| ≥ 2.
(iii) There is a feasible solution (x_A, x_B) for some pair (α, β) ∈ dom(π̃) such that
π̃(α, β) = {γ_B⊤x_B}."

One deterministic strongly polynomial program that, on `enc(problem) ++ ℓ ++ u ++ table(π)`,
outputs bounds `ℓ', u'` and residues `r₀, r₁, r₂` describing the linear sub-pattern
`π̃(α, β) = {(r₀ + r₁α + r₂β) mod m}` on the domain `{ℓ'₀ ≤ α + β ≤ u'₀, ℓ'₁ ≤ α ≤ u'₁,
ℓ'₂ ≤ β ≤ u'₂}`, such that (i), (ii) or (iii) holds.

**Formalization Note.** The narrowed pattern is that of the bounds `ℓ, u` of Lemma 16
(`Lemma16Bounds`), given to the program as the finite table `patternTable`. A linear sub-pattern
(Definitions 17 and 61) has a hexagonal domain inside `Π_narrowed` and one residue
`r(α, β) ∈ π(α, β)` per point with `r(α, β) ≡ r₀ + r₁α + r₂β (mod m)`; every such sub-pattern is
`linPat m r₀ r₁ r₂` on its domain. In (iii), `{γ_B⊤x_B}` is read modulo `m`. -/
theorem solution :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ (F : Form1) (ℓ u : Fin 3 → ℤ),
      F.Valid → F.Feasible → F.m.Prime → F.m - 2 ≤ F.R.card → F.Lemma16Bounds ℓ u →
      DetRunOK P (F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u) p q ∧
      ∃ (ℓ' u' : Fin 3 → ℤ) (r₀ r₁ r₂ : ℤ),
        detOut P (F.enc ++ encVec ℓ ++ encVec u ++ F.patternTable ℓ u) p =
          encVec ℓ' ++ encVec u' ++ [r₀, r₁, r₂] ∧
        F.IsSubPattern ℓ u (hexagon ℓ' u') (linPat F.m r₀ r₁ r₂) ∧
        ((∃ α β : ℤ, (α, β) ∈ F.narrowed ℓ u ∧ (F.pattern (α, β)).card = 1 ∧
            ∀ xA, F.RelA α β xA → ∃ xB, F.RelB α β xB ∧ F.IsSol xA xB) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ F.narrowed ℓ u ∧
            2 ≤ (F.pattern (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA)).card) ∨
         (∃ xA xB, F.IsSol xA xB ∧ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) ∈ hexagon ℓ' u' ∧
            linPat F.m r₀ r₁ r₂ (F.f ⬝ᵥ xB, F.h ⬝ᵥ xA) =
              {((F.γB ⬝ᵥ xB) % (F.m : ℤ)).toNat})) :=
  CongruencyTURam.M06P.lemma21_of_value (CongruencyTURam.M06P.implements_of_scan CongruencyTURam.M06P.scan_correct)
