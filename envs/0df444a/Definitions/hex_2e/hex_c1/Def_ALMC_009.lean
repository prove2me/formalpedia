-- Prove2me | Definitions.hex_2e.hex_c1.Def_ALMC_009
-- name    : ALMC_009
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:40:07.602545+00:00
-- url     : https://prove2.me/theorems/2ec18d52-6400-424f-8814-2dd8446ff3c3
-- title:
--   Almost-linear modular composition library, part 009
-- statement:
--   Part `ALMC_009` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.CyclicNormalization`, `Solutions.DF.Fourier.CyclotomicNormalization` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace DivisionFree.Fourier
open DivisionFree
open scoped BigOperators
private theorem cyclicTotal_ne_zero (p m : ℕ) [NeZero m] :
    (p + 1) * m ≠ 0 := by
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos p) (NeZero.pos m))
def cyclicBlocksEquiv (p m : ℕ) [NeZero m] :
    (Fin (p + 1) × Fin m) ≃ ZMod ((p + 1) * m) := by
  letI : NeZero ((p + 1) * m) := ⟨cyclicTotal_ne_zero p m⟩
  exact finProdFinEquiv.trans (cyclicIndexEquiv ((p + 1) * m))
def cyclicNormalize (p m : ℕ) [NeZero m] :
    Circuit (ZMod ((p + 1) * m)) (ZMod ((p + 1) * m)) := by
  letI : NeZero ((p + 1) * m) := ⟨cyclicTotal_ne_zero p m⟩
  exact .comp
    (.comp
      (.wire (fun ij : Fin (p + 1) × Fin m => cyclicBlocksEquiv p m ij))
      (blockNormalize p m))
    (.wire (fun z : ZMod ((p + 1) * m) =>
      (cyclicBlocksEquiv p m).symm z))
theorem cyclicNormalize_cost (p m : ℕ) [NeZero m] :
    (cyclicNormalize p m).cost = 2 * p * m := by
  simp [cyclicNormalize, blockNormalize_cost]
theorem cyclicNormalize_multiplications (p m : ℕ) [NeZero m] :
    (cyclicNormalize p m).multiplications = 0 := by
  simp [cyclicNormalize, blockNormalize, blockReduction_multiplications,
    blockPadding_multiplications]
theorem cyclicNormalize_constantBits (p m : ℕ) [NeZero m] :
    (cyclicNormalize p m).constantBits = 0 := by
  simp [cyclicNormalize, blockNormalize, blockReduction_constantBits,
    blockPadding_constantBits, Circuit.constantBits]
private noncomputable def cyclicBlocks {R : Type*} (p m : ℕ) [NeZero m]
    (x : ZMod ((p + 1) * m) → R) : Fin (p + 1) × Fin m → R :=
  fun ij => x (cyclicBlocksEquiv p m ij)
@[simp] theorem cyclicNormalize_eval_blocks {R : Type*} [Ring R]
    (p m : ℕ) [NeZero m] (x : ZMod ((p + 1) * m) → R)
    (ij : Fin (p + 1) × Fin m) :
    (cyclicNormalize p m).eval x (cyclicBlocksEquiv p m ij) =
      (blockNormalize p m).eval (cyclicBlocks p m x) ij := by
  classical
  unfold cyclicNormalize
  simp only [Circuit.eval_comp, Circuit.eval_wire, Equiv.symm_apply_apply]
  rfl
@[simp] theorem cyclicNormalize_eval_last {R : Type*} [Ring R]
    (p m : ℕ) [NeZero m] (x : ZMod ((p + 1) * m) → R) (j : Fin m) :
    (cyclicNormalize p m).eval x
      (cyclicBlocksEquiv p m (Fin.last p, j)) = 0 := by
  rw [cyclicNormalize_eval_blocks]
  simp
@[simp] theorem cyclicNormalize_eval_castSucc {R : Type*} [Ring R]
    (p m : ℕ) [NeZero m] (x : ZMod ((p + 1) * m) → R)
    (i : Fin p) (j : Fin m) :
    (cyclicNormalize p m).eval x
      (cyclicBlocksEquiv p m (i.castSucc, j)) =
        x (cyclicBlocksEquiv p m (i.castSucc, j)) -
          x (cyclicBlocksEquiv p m (Fin.last p, j)) := by
  rw [cyclicNormalize_eval_blocks]
  simp [cyclicBlocks]
private theorem cyclicSum_eq_blockEval {R S : Type*} [CommRing R] [CommRing S]
    (p m : ℕ) [NeZero m] (f : R →+* S) (w : S)
    (x : ZMod ((p + 1) * m) → R) :
    (∑ z : ZMod ((p + 1) * m), f (x z) * w ^ z.val) =
      blockEval f w (cyclicBlocks p m x) := by
  classical
  letI : NeZero ((p + 1) * m) := ⟨cyclicTotal_ne_zero p m⟩
  rw [← (cyclicBlocksEquiv p m).sum_comp
    (fun z : ZMod ((p + 1) * m) => f (x z) * w ^ z.val)]
  simp only [cyclicBlocksEquiv, Equiv.trans_apply, finProdFinEquiv_apply_val,
    cyclicIndexEquiv_apply, cyclicBlocks, blockEval]
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro j
  have hlt : j.val + m * i.val < (p + 1) * m := by
    nlinarith [i.isLt, j.isLt]
  simp only [ZMod.val_natCast_of_lt hlt, pow_add]
  ring
theorem cyclicNormalize_correct {R S : Type*} [CommRing R] [CommRing S]
    (p m : ℕ) [NeZero m] (f : R →+* S) (w : S)
    (hw : ∑ i : Fin (p + 1), w ^ (m * i.val) = 0)
    (x : ZMod ((p + 1) * m) → R) :
    (∑ z : ZMod ((p + 1) * m),
      f ((cyclicNormalize p m).eval x z) * w ^ z.val) =
    ∑ z : ZMod ((p + 1) * m), f (x z) * w ^ z.val := by
  calc
    (∑ z : ZMod ((p + 1) * m),
        f ((cyclicNormalize p m).eval x z) * w ^ z.val) =
        blockEval f w (cyclicBlocks p m ((cyclicNormalize p m).eval x)) :=
      cyclicSum_eq_blockEval p m f w ((cyclicNormalize p m).eval x)
    _ = blockEval f w (cyclicBlocks p m x) := by
      have heval : cyclicBlocks p m ((cyclicNormalize p m).eval x) =
          (blockNormalize p m).eval (cyclicBlocks p m x) := by
        funext ij
        exact cyclicNormalize_eval_blocks p m x ij
      rw [heval]
      exact blockNormalize_correct p m f w hw (cyclicBlocks p m x)
    _ = ∑ z : ZMod ((p + 1) * m), f (x z) * w ^ z.val :=
      (cyclicSum_eq_blockEval p m f w x).symm
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open DivisionFree
open scoped BigOperators
private theorem primeNormalization_index (p q : ℕ) (hp : p.Prime) :
    ((p - 1) + 1) * p ^ q = p ^ (q + 1) := by
  rw [Nat.sub_add_cancel hp.one_le]
  rw [pow_succ]
  ring
private theorem transported_cost {n m : ℕ} (h : n = m)
    (C : Circuit (ZMod n) (ZMod n)) : (h ▸ C).cost = C.cost := by
  cases h
  rfl
private theorem transported_constantBits {n m : ℕ} (h : n = m)
    (C : Circuit (ZMod n) (ZMod n)) : (h ▸ C).constantBits = C.constantBits := by
  cases h
  rfl
private theorem transported_eval {n m : ℕ} {R : Type*} [Ring R]
    (h : n = m) (C : Circuit (ZMod n) (ZMod n))
    (x : ZMod m → R) (z : ZMod m) :
    (h ▸ C).eval x z = C.eval (h.symm ▸ x) (h.symm ▸ z) := by
  cases h
  rfl
private theorem transported_eval_fun {n m : ℕ} {R : Type*} [Ring R]
    (h : n = m) (C : Circuit (ZMod n) (ZMod n))
    (x : ZMod m → R) :
    (h ▸ C).eval x = h ▸ (C.eval (h.symm ▸ x)) := by
  cases h
  rfl
private theorem transported_cast_back {n m : ℕ} {R : Type*}
    (h : n = m) (x : ZMod m → R) : h ▸ (h.symm ▸ x) = x := by
  cases h
  rfl
private theorem transported_val {n m : ℕ} (h : n = m) (z : ZMod m) :
    (h.symm ▸ z).val = z.val := by
  cases h
  rfl
private theorem transported_toCyclotomic {n m : ℕ}
    [NeZero n] [NeZero m] {R : Type*} [CommRing R]
    (h : n = m) (x : ZMod n → R) :
    toCyclotomic (h ▸ x) = h ▸ toCyclotomic x := by
  cases h
  rfl
noncomputable def primeNormalize (p q : ℕ) (hp : p.Prime) :
    Circuit (ZMod (p ^ (q + 1))) (ZMod (p ^ (q + 1))) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hidx := primeNormalization_index p q hp
  exact hidx ▸ cyclicNormalize (p - 1) (p ^ q)
theorem primeNormalize_cost (p q : ℕ) (hp : p.Prime) :
    (primeNormalize p q hp).cost = 2 * (p - 1) * p ^ q := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [primeNormalize]
  exact (transported_cost (primeNormalization_index p q hp)
    (cyclicNormalize (p - 1) (p ^ q))).trans (cyclicNormalize_cost _ _)
theorem primeNormalize_constantBits (p q : ℕ) (hp : p.Prime) :
    (primeNormalize p q hp).constantBits = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [primeNormalize]
  exact (transported_constantBits (primeNormalization_index p q hp)
    (cyclicNormalize (p - 1) (p ^ q))).trans (cyclicNormalize_constantBits _ _)
theorem primeNormalize_correct {R : Type*} [CommRing R]
    (p q : ℕ) [NeZero (p ^ (q + 1))] (hp : p.Prime) (x : ZMod (p ^ (q + 1)) → R) :
    toCyclotomic ((primeNormalize p q hp).eval x) = toCyclotomic x := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ q) := ⟨Nat.ne_of_gt (pow_pos hp.pos q)⟩
  letI : NeZero ((p - 1 + 1) * p ^ q) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos q))⟩
  have hidx := primeNormalization_index p q hp
  let x₀ : ZMod ((p - 1 + 1) * p ^ q) → R := hidx.symm ▸ x
  have hgeom := cyclotomicRoot_geom_sum (R := R) p q hp
  have hgeomSource : ∑ i : Fin p,
      cyclotomicRoot R ((p - 1 + 1) * p ^ q) ^ (p ^ q * i.val) = 0 := by
    have hgeomTarget := hgeom
    rw [← primeNormalization_index p q hp] at hgeomTarget
    exact hgeomTarget
  have hgeomBlock : ∑ i : Fin ((p - 1) + 1),
      cyclotomicRoot R ((p - 1 + 1) * p ^ q) ^ (p ^ q * i.val) = 0 := by
    let hFin : (p - 1) + 1 = p := Nat.sub_add_cancel hp.one_le
    let eFin : Fin p ≃ Fin ((p - 1) + 1) := (finCongr hFin).symm
    calc
      (∑ i : Fin ((p - 1) + 1),
          cyclotomicRoot R ((p - 1 + 1) * p ^ q) ^ (p ^ q * i.val)) =
        ∑ i : Fin p, cyclotomicRoot R ((p - 1 + 1) * p ^ q) ^
          (p ^ q * (eFin i).val) := (eFin.sum_comp _).symm
      _ = ∑ i : Fin p, cyclotomicRoot R ((p - 1 + 1) * p ^ q) ^ (p ^ q * i.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [eFin, finCongr_apply]
      _ = 0 := hgeomSource
  have hnorm := cyclicNormalize_correct (p - 1) (p ^ q)
    (AdjoinRoot.of _) (cyclotomicRoot R ((p - 1 + 1) * p ^ q)) hgeomBlock x₀
  have hnormC : toCyclotomic ((cyclicNormalize (p - 1) (p ^ q)).eval x₀) =
      toCyclotomic x₀ := by
    simpa [toCyclotomic, cyclicEval, cyclotomicCharacter,
      AddChar.zmodChar_apply] using hnorm
  have heval : (primeNormalize p q hp).eval x =
      hidx ▸ ((cyclicNormalize (p - 1) (p ^ q)).eval x₀) := by
    rw [primeNormalize]
    simpa [x₀] using transported_eval_fun hidx
      (cyclicNormalize (p - 1) (p ^ q)) x
  calc
    toCyclotomic ((primeNormalize p q hp).eval x) =
        toCyclotomic (hidx ▸ ((cyclicNormalize (p - 1) (p ^ q)).eval x₀)) := by
      rw [heval]
    _ = hidx ▸ toCyclotomic ((cyclicNormalize (p - 1) (p ^ q)).eval x₀) :=
      transported_toCyclotomic hidx _
    _ = hidx ▸ toCyclotomic x₀ := congrArg (fun z => hidx ▸ z) hnormC
    _ = toCyclotomic (hidx ▸ x₀) := (transported_toCyclotomic hidx x₀).symm
    _ = toCyclotomic x := by
      dsimp [x₀]
      rw [transported_cast_back hidx x]
theorem primeNormalize_tail {R : Type*} [CommRing R]
    (p q : ℕ) [NeZero (p ^ (q + 1))] (hp : p.Prime) (x : ZMod (p ^ (q + 1)) → R)
    (j : ZMod (p ^ (q + 1)))
    (hj : (p - 1) * p ^ q ≤ j.val) :
    (primeNormalize p q hp).eval x j = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ q) := ⟨Nat.ne_of_gt (pow_pos hp.pos q)⟩
  letI : NeZero (p ^ (q + 1)) := ⟨Nat.ne_of_gt (pow_pos hp.pos (q + 1))⟩
  have hidx := primeNormalization_index p q hp
  let x₀ : ZMod ((p - 1 + 1) * p ^ q) → R := hidx.symm ▸ x
  let j₀ : ZMod ((p - 1 + 1) * p ^ q) := hidx.symm ▸ j
  have hjval : j₀.val = j.val := transported_val hidx j
  let e := cyclicBlocksEquiv (p - 1) (p ^ q)
  let ij := e.symm j₀
  have hval : j₀.val = ij.2.val + p ^ q * ij.1.val := by
    have heq : cyclicIndexEquiv ((p - 1 + 1) * p ^ q)
        (finProdFinEquiv (ij.1, ij.2)) = j₀ := by
      change e ij = j₀
      exact Equiv.apply_symm_apply e j₀
    have fi := finProdFinEquiv (ij.1, ij.2)
    have hvaleq := congrArg (fun z : ZMod ((p - 1 + 1) * p ^ q) => z.val) heq
    change ((finProdFinEquiv (ij.1, ij.2)).val :
      ZMod ((p - 1 + 1) * p ^ q)).val = j₀.val at hvaleq
    rw [ZMod.val_natCast_of_lt (finProdFinEquiv (ij.1, ij.2)).isLt] at hvaleq
    rw [finProdFinEquiv_apply_val] at hvaleq
    exact hvaleq.symm
  have hi : ij.1 = Fin.last (p - 1) := by
    apply Fin.ext
    by_contra hne
    have hival : ij.1.val < p := by
      simpa [Nat.sub_add_cancel hp.one_le] using ij.1.isLt
    have hlast : (Fin.last (p - 1)).val = p - 1 := rfl
    have hneval : ij.1.val ≠ p - 1 := by simpa [hlast] using hne
    have hi' : ij.1.val < p - 1 := by omega
    have hmul : (ij.1.val + 1) * p ^ q ≤ (p - 1) * p ^ q :=
      Nat.mul_le_mul_right (p ^ q) (Nat.succ_le_iff.mpr hi')
    have hstrict : ij.2.val + p ^ q * ij.1.val <
        (ij.1.val + 1) * p ^ q := by
      calc
        ij.2.val + p ^ q * ij.1.val < p ^ q + p ^ q * ij.1.val :=
          Nat.add_lt_add_right ij.2.isLt _
        _ = (ij.1.val + 1) * p ^ q := by ring
    have hj₀ : (p - 1) * p ^ q ≤ j₀.val := by rw [hjval]; exact hj
    have hbelow : j₀.val < (p - 1) * p ^ q := by
      rw [hval]
      exact Nat.lt_of_lt_of_le hstrict hmul
    omega
  have hpair : ij = (Fin.last (p - 1), ij.2) := Prod.ext hi rfl
  have hblock : j₀ = e (Fin.last (p - 1), ij.2) := by
    calc
      j₀ = e ij := (Equiv.apply_symm_apply e j₀).symm
      _ = e (Fin.last (p - 1), ij.2) := congrArg e hpair
  calc
    (primeNormalize p q hp).eval x j =
        (cyclicNormalize (p - 1) (p ^ q)).eval x₀ j₀ := by
      rw [primeNormalize]
      exact transported_eval hidx _ _ _
    _ = 0 := by
      rw [hblock]
      exact cyclicNormalize_eval_last (p - 1) (p ^ q) x₀ ij.2
end DivisionFree.Fourier
end


