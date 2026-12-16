-- Prove2me | Definitions.hex_37.hex_eb.Def_RNotes_PartII_Chapter03_Entry_3_6_5
-- name    : RNotes_PartII_Chapter03_Entry_3_6_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:41.817437+00:00
-- url     : https://prove2.me/theorems/37eb01fe-3263-5b14-a5e2-f8d6fe37607e
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_5
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 62 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_5 of the rnote repository at ff7e780a.

import Definitions.hex_56.hex_d9.Def_RNotes_PartII_Chapter03_Entry_3_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.6.5

Andrews--Berndt, Part II, Entry 3.6.5, printed page 78, records the
finite-residue identity

```text
  sum j=0..2*k-1, (-1)^j
    * (sum m in Z, q^(k*m^2+j*m))
    * (sum n in Z,
        q^(theta(2*k*n+j)-k*n^2-j*n)/(1+q^(2*k*n+j)))
  = phi(-q)^2 * phi(-(q^k)).
```

The displayed equation (3.6.8) is missing an overall factor `2` on its
left side.  Indeed, at `k=1` its unscaled left side is the auxiliary `S`
from Entry 3.6.4, while the preceding source proof identifies the printed
Entry 3.6.4 left side with `2*S`.

The proof below keeps the unscaled printed residue sum visible.  The affine
change `r=2*k*n+j`, `s=m-n` identifies it with a root-free generalized
source kernel.  Its corrected evaluation is twice that kernel; the false
printed equation is refuted separately on its ordinary punctured-disk
domain.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_5

open RNotes
open scoped Topology BigOperators

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def printedDomain (q : ℂ) (k : ℕ) : Prop :=
  chapterDomain q ∧ 0 < k

def residueVal {k : ℕ} (j : Fin (2 * k)) : ℤ :=
  (j.1 : ℤ)

def residueIndex (k : ℕ) (j : Fin (2 * k)) (n : ℤ) : ℤ :=
  2 * (k : ℤ) * n + residueVal j

def thetaExponent (k : ℕ) (j : Fin (2 * k)) (m : ℤ) : ℤ :=
  (k : ℤ) * m ^ 2 + residueVal j * m

def lambertExponent (k : ℕ) (j : Fin (2 * k)) (n : ℤ) : ℤ :=
  thetaForwardInteger (residueIndex k j n) -
    (k : ℤ) * n ^ 2 - residueVal j * n

noncomputable def thetaTerm (q : ℂ) (k : ℕ)
    (j : Fin (2 * k)) (m : ℤ) : ℂ :=
  q ^ thetaExponent k j m

noncomputable def thetaSeries (q : ℂ) (k : ℕ)
    (j : Fin (2 * k)) : ℂ :=
  ∑' m : ℤ, thetaTerm q k j m

noncomputable def lambertTerm (q : ℂ) (k : ℕ)
    (j : Fin (2 * k)) (n : ℤ) : ℂ :=
  q ^ lambertExponent k j n / (1 + q ^ residueIndex k j n)

noncomputable def lambertSeries (q : ℂ) (k : ℕ)
    (j : Fin (2 * k)) : ℂ :=
  ∑' n : ℤ, lambertTerm q k j n

noncomputable def printedResidueTerm (q : ℂ) (k : ℕ)
    (j : Fin (2 * k)) : ℂ :=
  (-1 : ℂ) ^ j.1 * thetaSeries q k j * lambertSeries q k j

/-- The left side of (3.6.8), retaining the missing-factor normalization. -/
noncomputable def printedResidueSum (q : ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin (2 * k), printedResidueTerm q k j

noncomputable def sourceRhs (q : ℂ) (k : ℕ) : ℂ :=
  Entry_3_6_4.phi (-q) ^ 2 * Entry_3_6_4.phi (-(q ^ k))

noncomputable def printedStatement (q : ℂ) (k : ℕ) : Prop :=
  printedResidueSum q k = sourceRhs q k

noncomputable def literalCorrectedStatement (q : ℂ) (k : ℕ) : Prop :=
  2 * printedResidueSum q k = sourceRhs q k

/-! ## Euclidean residue and affine index equivalences -/

/-- Unique decomposition of an integer into a residue modulo `2*k` and an
integer quotient. -/
def residueQuotEquiv (k : ℕ) (hk : 0 < k) :
    Fin (2 * k) × ℤ ≃ ℤ where
  toFun p := 2 * (k : ℤ) * p.2 + (p.1 : ℤ)
  invFun r :=
    let d : ℤ := 2 * (k : ℤ)
    let rem := r % d
    (⟨rem.toNat, by
      have hd : 0 < d := by simp [d, hk]
      have hrem0 : 0 ≤ rem := Int.emod_nonneg r hd.ne'
      have hremlt : rem < d := Int.emod_lt_of_pos r hd
      exact (Int.toNat_lt hrem0).2 (by simpa [d])⟩, r / d)
  left_inv := by
    rintro ⟨j, n⟩
    let d : ℤ := 2 * (k : ℤ)
    have hd : 0 < d := by simp [d, hk]
    have hj0 : 0 ≤ (j : ℤ) := by omega
    have hjlt : (j : ℤ) < d := by
      dsimp [d]
      exact_mod_cast j.isLt
    have hjmod : (j : ℤ) % d = (j : ℤ) :=
      Int.emod_eq_of_lt hj0 hjlt
    have hjdiv : (j : ℤ) / d = 0 := by
      apply Int.ediv_eq_zero_of_lt_abs hj0
      simpa [abs_of_pos hd] using hjlt
    apply Prod.ext
    · apply Fin.ext
      simp only
      rw [show 2 * (k : ℤ) * n + (j : ℤ) =
          (j : ℤ) + d * n by simp [d]; ring,
        Int.add_mul_emod_self_left, hjmod]
      exact_mod_cast (Int.toNat_of_nonneg hj0)
    · simp only
      rw [show 2 * (k : ℤ) * n + (j : ℤ) =
          (j : ℤ) + d * n by simp [d]; ring,
        Int.add_mul_ediv_left _ n hd.ne', hjdiv, zero_add]
  right_inv := by
    intro r
    let d : ℤ := 2 * (k : ℤ)
    have hd : 0 < d := by simp [d, hk]
    have hrem0 : 0 ≤ r % d := Int.emod_nonneg r hd.ne'
    change d * (r / d) + (((r % d).toNat : ℕ) : ℤ) = r
    rw [Int.toNat_of_nonneg hrem0]
    exact Int.mul_ediv_add_emod r d

/-- The exact source change `r=2*k*n+j`, `s=m-n`. -/
def sourceIndexEquiv (k : ℕ) (hk : 0 < k) :
    ((Fin (2 * k) × ℤ) × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (residueQuotEquiv k hk p.1, p.2 - p.1.2)
  invFun p :=
    let jn := (residueQuotEquiv k hk).symm p.1
    (jn, p.2 + jn.2)
  left_inv := by
    rintro ⟨⟨j, n⟩, m⟩
    let e := residueQuotEquiv k hk
    change (e.symm (e (j, n)), m - n + (e.symm (e (j, n))).2) =
      ((j, n), m)
    simp only [e.symm_apply_apply]
    simp
  right_inv := by
    rintro ⟨r, s⟩
    let e := residueQuotEquiv k hk
    change (e (e.symm r), s + (e.symm r).2 - (e.symm r).2) = (r, s)
    simp only [e.apply_symm_apply]
    simp

theorem sourceExponent_collapse (k : ℕ) (j : Fin (2 * k))
    (n m : ℤ) :
    lambertExponent k j n + thetaExponent k j m =
      thetaForwardInteger (residueIndex k j n) +
        (k : ℤ) * (m - n) ^ 2 +
          residueIndex k j n * (m - n) := by
  unfold lambertExponent thetaExponent residueIndex
  ring

/-- Increasing `k` from one inserts only this additional Gaussian weight. -/
noncomputable def kWeight (q : ℂ) (k : ℕ) (s : ℤ) : ℂ :=
  q ^ (((k : ℤ) - 1) * s ^ 2)

noncomputable def generalizedSourceKernel
    (q : ℂ) (k : ℕ) (p : ℤ × ℤ) : ℂ :=
  Entry_3_6_4.sourceSKernel q p * kWeight q k p.2

noncomputable def generalizedSourceS (q : ℂ) (k : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ, generalizedSourceKernel q k p

/-- Removable extension of the raw source auxiliary at `q=0`. -/
noncomputable def continuedSourceS (q : ℂ) (k : ℕ) : ℂ :=
  if q = 0 then (2 : ℂ)⁻¹ else generalizedSourceS q k

noncomputable def correctedStatement (q : ℂ) (k : ℕ) : Prop :=
  2 * continuedSourceS q k = sourceRhs q k

@[simp] theorem continuedSourceS_zero (k : ℕ) :
    continuedSourceS 0 k = (2 : ℂ)⁻¹ := by
  simp [continuedSourceS]

theorem continuedSourceS_eq_generalizedSourceS
    (q : ℂ) (k : ℕ) (hq0 : q ≠ 0) :
    continuedSourceS q k = generalizedSourceS q k := by
  simp [continuedSourceS, hq0]

noncomputable def sourceTripleKernel
    (q : ℂ) (k : ℕ) (p : (Fin (2 * k) × ℤ) × ℤ) : ℂ :=
  (-1 : ℂ) ^ p.1.1.1 * thetaTerm q k p.1.1 p.2 *
    lambertTerm q k p.1.1 p.1.2

theorem residueSign (k : ℕ) (j : Fin (2 * k)) (n : ℤ) :
    (-1 : ℂ) ^ j.1 = (-1 : ℂ) ^ residueIndex k j n := by
  have hneg :
      (residueIndex k j n).negOnePow = ((j.1 : ℤ)).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    refine ⟨(k : ℤ) * n, ?_⟩
    unfold residueIndex residueVal
    ring
  calc
    (-1 : ℂ) ^ j.1 = (((j.1 : ℤ).negOnePow : ℤ) : ℂ) := by
      symm
      exact Int.cast_negOnePow_natCast ℂ j.1
    _ = (((residueIndex k j n).negOnePow : ℤ) : ℂ) := by rw [hneg]
    _ = (-1 : ℂ) ^ residueIndex k j n :=
      Int.cast_negOnePow ℂ (residueIndex k j n)

theorem sourceTripleKernel_eq_generalizedSourceKernel
    (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) (hk : 0 < k)
    (j : Fin (2 * k)) (n m : ℤ) :
    sourceTripleKernel q k ((j, n), m) =
      generalizedSourceKernel q k (sourceIndexEquiv k hk ((j, n), m)) := by
  change sourceTripleKernel q k ((j, n), m) =
    generalizedSourceKernel q k (residueIndex k j n, m - n)
  let r := residueIndex k j n
  let s := m - n
  have hsign : (-1 : ℂ) ^ j.1 = (-1 : ℂ) ^ r :=
    residueSign k j n
  have hsourcePower :
      q ^ thetaExponent k j m * q ^ lambertExponent k j n =
        q ^ (thetaForwardInteger r + (k : ℤ) * s ^ 2 + r * s) := by
    rw [← zpow_add₀ hq0,
      show thetaExponent k j m + lambertExponent k j n =
          lambertExponent k j n + thetaExponent k j m by ring,
      sourceExponent_collapse]
  have hgeneralizedPower :
      q ^ (s ^ 2 + s * r + thetaForwardInteger r) *
          q ^ (((k : ℤ) - 1) * s ^ 2) =
        q ^ (thetaForwardInteger r + (k : ℤ) * s ^ 2 + r * s) := by
    rw [← zpow_add₀ hq0]
    congr 1
    ring
  unfold sourceTripleKernel thetaTerm lambertTerm generalizedSourceKernel
  unfold Entry_3_6_4.sourceSKernel kWeight
  change (-1 : ℂ) ^ j.1 * q ^ thetaExponent k j m *
      (q ^ lambertExponent k j n / (1 + q ^ r)) =
    ((-1 : ℂ) ^ r * q ^ (s ^ 2 + s * r + thetaForwardInteger r) /
        (1 + q ^ r)) * q ^ (((k : ℤ) - 1) * s ^ 2)
  calc
    (-1 : ℂ) ^ j.1 * q ^ thetaExponent k j m *
          (q ^ lambertExponent k j n / (1 + q ^ r)) =
        (-1 : ℂ) ^ r *
          (q ^ thetaExponent k j m * q ^ lambertExponent k j n) /
            (1 + q ^ r) := by rw [hsign]; ring
    _ = (-1 : ℂ) ^ r *
          q ^ (thetaForwardInteger r + (k : ℤ) * s ^ 2 + r * s) /
            (1 + q ^ r) := by rw [hsourcePower]
    _ = ((-1 : ℂ) ^ r *
          q ^ (s ^ 2 + s * r + thetaForwardInteger r) /
            (1 + q ^ r)) * q ^ (((k : ℤ) - 1) * s ^ 2) := by
      rw [← hgeneralizedPower]
      ring

/-! ## The weighted Entry 3.6.4 kernel -/

@[simp] theorem kWeight_one (q : ℂ) (s : ℤ) :
    kWeight q 1 s = 1 := by
  simp [kWeight]

@[simp] theorem generalizedSourceKernel_one (q : ℂ) (p : ℤ × ℤ) :
    generalizedSourceKernel q 1 p = Entry_3_6_4.sourceSKernel q p := by
  simp [generalizedSourceKernel]

@[simp] theorem generalizedSourceS_one (q : ℂ) :
    generalizedSourceS q 1 = Entry_3_6_4.sourceS q := by
  unfold generalizedSourceS Entry_3_6_4.sourceS
  apply tsum_congr
  intro p
  exact generalizedSourceKernel_one q p

theorem norm_kWeight_le_one (q : ℂ) (k : ℕ)
    (hq : ‖q‖ < 1) (hk : 0 < k) (s : ℤ) :
    ‖kWeight q k s‖ ≤ 1 := by
  have hexp : 0 ≤ ((k : ℤ) - 1) * s ^ 2 := by
    exact mul_nonneg (by omega) (sq_nonneg s)
  unfold kWeight
  rw [norm_zpow, ← Int.toNat_of_nonneg hexp, zpow_natCast]
  exact pow_le_one₀ (norm_nonneg q) hq.le

theorem generalizedSourceKernel_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    Summable (generalizedSourceKernel q k) := by
  have hbase := Entry_3_6_4.sourceSKernel_summable q hq hq0
  apply hbase.norm.of_norm_bounded
  intro p
  unfold generalizedSourceKernel
  rw [norm_mul]
  have hw := norm_kWeight_le_one q k hq hk p.2
  simpa only [norm_norm, mul_one] using mul_le_mul_of_nonneg_left hw
    (norm_nonneg (Entry_3_6_4.sourceSKernel q p))

theorem sourceTripleKernel_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    Summable (sourceTripleKernel q k) := by
  have hgeneralized :=
    generalizedSourceKernel_summable q k hq hq0 hk
  have hcomp : Summable
      (generalizedSourceKernel q k ∘ sourceIndexEquiv k hk) :=
    (sourceIndexEquiv k hk).summable_iff.mpr hgeneralized
  apply hcomp.congr
  rintro ⟨⟨j, n⟩, m⟩
  exact (sourceTripleKernel_eq_generalizedSourceKernel
    q hq0 k hk j n m).symm

noncomputable def sourceGroupedKernel
    (q : ℂ) (k : ℕ) (p : Fin (2 * k) × (ℤ × ℤ)) : ℂ :=
  sourceTripleKernel q k ((p.1, p.2.1), p.2.2)

theorem sourceGroupedKernel_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    Summable (sourceGroupedKernel q k) := by
  let e := Equiv.prodAssoc (Fin (2 * k)) ℤ ℤ
  have htriple := sourceTripleKernel_summable q k hq hq0 hk
  have hcomp : Summable (sourceGroupedKernel q k ∘ e) := by
    apply htriple.congr
    rintro ⟨⟨j, n⟩, m⟩
    rfl
  exact (e.summable_iff (f := sourceGroupedKernel q k)).mp hcomp

noncomputable def sourceProductKernel
    (q : ℂ) (k : ℕ) (j : Fin (2 * k)) (p : ℤ × ℤ) : ℂ :=
  thetaTerm q k j p.1 * lambertTerm q k j p.2

theorem sourceProductKernel_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) (j : Fin (2 * k)) :
    Summable (sourceProductKernel q k j) := by
  have hgrouped := sourceGroupedKernel_summable q k hq hq0 hk
  let includeJ : ℤ × ℤ → Fin (2 * k) × (ℤ × ℤ) :=
    fun p => (j, p)
  have hinj : Function.Injective includeJ := by
    intro a b hab
    exact congrArg Prod.snd hab
  have hslice : Summable (sourceGroupedKernel q k ∘ includeJ) :=
    hgrouped.comp_injective hinj
  have hswapped : Summable
      (fun p : ℤ × ℤ => sourceGroupedKernel q k (j, p.swap)) := by
    simpa [Function.comp_def, includeJ] using hslice.prod_symm
  have hsign : (-1 : ℂ) ^ j.1 ≠ 0 := pow_ne_zero _ (by norm_num)
  have hscaled : Summable
      (fun p : ℤ × ℤ => (-1 : ℂ) ^ j.1 * sourceProductKernel q k j p) := by
    apply hswapped.congr
    rintro ⟨m, n⟩
    simp [sourceGroupedKernel, sourceTripleKernel, sourceProductKernel,
      mul_assoc]
  exact (summable_mul_left_iff hsign).mp hscaled

theorem lambertTerm_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) (j : Fin (2 * k)) :
    Summable (lambertTerm q k j) := by
  have hproduct := sourceProductKernel_summable q k hq hq0 hk j
  let includeZero : ℤ → ℤ × ℤ := fun n => (0, n)
  have hinj : Function.Injective includeZero := by
    intro a b hab
    exact congrArg Prod.snd hab
  have hslice := hproduct.comp_injective hinj
  simpa [Function.comp_def, includeZero, sourceProductKernel,
    thetaTerm, thetaExponent] using hslice

theorem thetaTerm_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) (j : Fin (2 * k)) :
    Summable (thetaTerm q k j) := by
  have hproduct := sourceProductKernel_summable q k hq hq0 hk j
  let includeZero : ℤ → ℤ × ℤ := fun m => (m, 0)
  have hinj : Function.Injective includeZero := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hslice : Summable
      (fun m : ℤ => thetaTerm q k j m * lambertTerm q k j 0) := by
    simpa [Function.comp_def, includeZero, sourceProductKernel] using
      hproduct.comp_injective hinj
  have hden : 1 + q ^ residueIndex k j 0 ≠ 0 :=
    Entry_3_6_4.one_add_zpow_ne_zero q hq hq0 _
  have hlambert : lambertTerm q k j 0 ≠ 0 := by
    unfold lambertTerm
    exact div_ne_zero (zpow_ne_zero _ hq0) hden
  exact (summable_mul_right_iff hlambert).mp hslice

theorem thetaSeries_mul_lambertSeries
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) (j : Fin (2 * k)) :
    thetaSeries q k j * lambertSeries q k j =
      ∑' p : ℤ × ℤ, sourceProductKernel q k j p := by
  unfold thetaSeries lambertSeries
  exact (thetaTerm_summable q k hq hq0 hk j).tsum_mul_tsum
    (lambertTerm_summable q k hq hq0 hk j)
    (sourceProductKernel_summable q k hq hq0 hk j)

theorem printedResidueTerm_eq_grouped_tsum
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) (j : Fin (2 * k)) :
    printedResidueTerm q k j =
      ∑' p : ℤ × ℤ, sourceGroupedKernel q k (j, p) := by
  unfold printedResidueTerm
  rw [mul_assoc, thetaSeries_mul_lambertSeries q k hq hq0 hk j,
    ← tsum_mul_left]
  calc
    (∑' p : ℤ × ℤ, (-1 : ℂ) ^ j.1 * sourceProductKernel q k j p) =
        ∑' p : ℤ × ℤ, sourceGroupedKernel q k (j, p.swap) := by
      apply tsum_congr
      rintro ⟨m, n⟩
      simp [sourceGroupedKernel, sourceTripleKernel, sourceProductKernel,
        mul_assoc]
    _ = ∑' p : ℤ × ℤ, sourceGroupedKernel q k (j, p) :=
      (Equiv.prodComm ℤ ℤ).tsum_eq
        (fun p : ℤ × ℤ => sourceGroupedKernel q k (j, p))

theorem printedResidueSum_eq_sourceTriple_tsum
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    printedResidueSum q k =
      ∑' p : (Fin (2 * k) × ℤ) × ℤ, sourceTripleKernel q k p := by
  have hgrouped := sourceGroupedKernel_summable q k hq hq0 hk
  let e := Equiv.prodAssoc (Fin (2 * k)) ℤ ℤ
  unfold printedResidueSum
  calc
    (∑ j : Fin (2 * k), printedResidueTerm q k j) =
        ∑' j : Fin (2 * k), printedResidueTerm q k j := by
      rw [tsum_fintype]
    _ = ∑' j : Fin (2 * k), ∑' p : ℤ × ℤ,
          sourceGroupedKernel q k (j, p) := by
      apply tsum_congr
      intro j
      exact printedResidueTerm_eq_grouped_tsum q k hq hq0 hk j
    _ = ∑' p : Fin (2 * k) × (ℤ × ℤ), sourceGroupedKernel q k p :=
      hgrouped.tsum_prod.symm
    _ = ∑' p : (Fin (2 * k) × ℤ) × ℤ,
          sourceTripleKernel q k p := by
      symm
      calc
        (∑' p : (Fin (2 * k) × ℤ) × ℤ, sourceTripleKernel q k p) =
            ∑' p : (Fin (2 * k) × ℤ) × ℤ,
              sourceGroupedKernel q k (e p) := by
          apply tsum_congr
          rintro ⟨⟨j, n⟩, m⟩
          rfl
        _ = ∑' p : Fin (2 * k) × (ℤ × ℤ),
              sourceGroupedKernel q k p :=
          e.tsum_eq (sourceGroupedKernel q k)

theorem printedResidueSum_eq_generalizedSourceS
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    printedResidueSum q k = generalizedSourceS q k := by
  rw [printedResidueSum_eq_sourceTriple_tsum q k hq hq0 hk]
  unfold generalizedSourceS
  calc
    (∑' p : (Fin (2 * k) × ℤ) × ℤ, sourceTripleKernel q k p) =
        ∑' p : (Fin (2 * k) × ℤ) × ℤ,
          generalizedSourceKernel q k (sourceIndexEquiv k hk p) := by
      apply tsum_congr
      rintro ⟨⟨j, n⟩, m⟩
      exact sourceTripleKernel_eq_generalizedSourceKernel
        q hq0 k hk j n m
    _ = ∑' p : ℤ × ℤ, generalizedSourceKernel q k p :=
      (sourceIndexEquiv k hk).tsum_eq (generalizedSourceKernel q k)

noncomputable def weightedCauchyKernel
    (q : ℂ) (k : ℕ) (p : ℤ × ℤ) : ℂ :=
  kWeight q k p.1 * Entry_3_6_4.cauchyKernel q p

theorem generalizedSourceKernel_eq_weightedCauchyKernel
    (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) (r s : ℤ) :
    generalizedSourceKernel q k (r, s) =
      weightedCauchyKernel q k (Entry_3_6_4.sourceToCauchyEquiv (r, s)) := by
  unfold generalizedSourceKernel weightedCauchyKernel
  rw [Entry_3_6_4.sourceSKernel_eq_cauchyKernel q hq0 r s]
  change Entry_3_6_4.cauchyKernel q (s, r + s) * kWeight q k s =
    kWeight q k s * Entry_3_6_4.cauchyKernel q (s, r + s)
  ring

theorem weightedCauchyKernel_summable
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    Summable (weightedCauchyKernel q k) := by
  have hs := generalizedSourceKernel_summable q k hq hq0 hk
  have hcomp : Summable
      (weightedCauchyKernel q k ∘ Entry_3_6_4.sourceToCauchyEquiv) := by
    apply hs.congr
    rintro ⟨r, s⟩
    exact generalizedSourceKernel_eq_weightedCauchyKernel q hq0 k r s
  exact (Entry_3_6_4.sourceToCauchyEquiv.summable_iff
    (f := weightedCauchyKernel q k)).mp hcomp

theorem generalizedSourceS_eq_weightedCauchyKernel_tsum
    (q : ℂ) (k : ℕ) (hq0 : q ≠ 0) :
    generalizedSourceS q k =
      ∑' p : ℤ × ℤ, weightedCauchyKernel q k p := by
  unfold generalizedSourceS
  calc
    (∑' p : ℤ × ℤ, generalizedSourceKernel q k p) =
        ∑' p : ℤ × ℤ,
          weightedCauchyKernel q k
            (Entry_3_6_4.sourceToCauchyEquiv p) := by
      apply tsum_congr
      rintro ⟨r, s⟩
      exact generalizedSourceKernel_eq_weightedCauchyKernel q hq0 k r s
    _ = ∑' p : ℤ × ℤ, weightedCauchyKernel q k p :=
      Entry_3_6_4.sourceToCauchyEquiv.tsum_eq
        (weightedCauchyKernel q k)

theorem generalizedSourceS_eq_outer_inner
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    generalizedSourceS q k =
      ∑' m : ℤ, kWeight q k m * Entry_3_6_4.outerTerm q m *
        Entry_3_6_4.innerSeries q m := by
  rw [generalizedSourceS_eq_weightedCauchyKernel_tsum q k hq0]
  have hkernel := weightedCauchyKernel_summable q k hq hq0 hk
  calc
    (∑' p : ℤ × ℤ, weightedCauchyKernel q k p) =
        ∑' m : ℤ, ∑' n : ℤ,
          kWeight q k m * Entry_3_6_4.outerTerm q m *
            Entry_3_6_4.innerTerm q m n := by
      simpa [weightedCauchyKernel, Entry_3_6_4.cauchyKernel,
        mul_assoc] using hkernel.tsum_prod
    _ = ∑' m : ℤ, kWeight q k m * Entry_3_6_4.outerTerm q m *
          Entry_3_6_4.innerSeries q m := by
      apply tsum_congr
      intro m
      unfold Entry_3_6_4.innerSeries
      rw [tsum_mul_left]

/-! ## Evaluation of the generalized kernel -/

private theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem thetaInteger_sum (n : ℤ) :
    thetaForwardInteger n + thetaBackwardInteger n = n ^ 2 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem q_zpow_k_mul_square (q : ℂ) (k : ℕ) (m : ℤ) :
    q ^ ((k : ℤ) * m ^ 2) = (q ^ k) ^ (m ^ 2) := by
  calc
    q ^ ((k : ℤ) * m ^ 2) = (q ^ (k : ℤ)) ^ (m ^ 2) :=
      zpow_mul q (k : ℤ) (m ^ 2)
    _ = (q ^ k) ^ (m ^ 2) := by rw [zpow_natCast]

private theorem signedKSquaredSeries_eq_phi
    (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ ((k : ℤ) * m ^ 2)) =
      Entry_3_6_4.phi (-(q ^ k)) := by
  rw [Entry_3_6_4.phi, ramanujanTheta]
  apply tsum_congr
  intro m
  rw [q_zpow_k_mul_square]
  symm
  simpa [thetaInteger_sum] using
    (Entry_3_5_1.ramanujanThetaTerm_neg_powers
      (q ^ k) (pow_ne_zero k hq0) 1 1 m)

theorem generalizedSourceS_closed
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    generalizedSourceS q k =
      (qPochhammerInfinity q q ^ 2 /
        (2 * qPochhammerInfinity (-q) q ^ 2)) *
        Entry_3_6_4.phi (-(q ^ k)) := by
  rw [generalizedSourceS_eq_outer_inner q k hq hq0 hk]
  calc
    (∑' m : ℤ, kWeight q k m * Entry_3_6_4.outerTerm q m *
        Entry_3_6_4.innerSeries q m) =
      ∑' m : ℤ,
        (qPochhammerInfinity q q ^ 2 /
          (2 * qPochhammerInfinity (-q) q ^ 2)) *
          ((-1 : ℂ) ^ m * q ^ ((k : ℤ) * m ^ 2)) := by
      apply tsum_congr
      intro m
      rw [Entry_3_6_4.innerSeries_closed q hq hq0 m]
      unfold kWeight Entry_3_6_4.outerTerm
      have hpower :
          q ^ (((k : ℤ) - 1) * m ^ 2) *
              q ^ thetaBackwardInteger m * q ^ thetaForwardInteger m =
            q ^ ((k : ℤ) * m ^ 2) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        have htheta :
            thetaBackwardInteger m + thetaForwardInteger m = m ^ 2 := by
          simpa [add_comm] using thetaInteger_sum m
        calc
          ((k : ℤ) - 1) * m ^ 2 + thetaBackwardInteger m +
                thetaForwardInteger m =
              ((k : ℤ) - 1) * m ^ 2 +
                (thetaBackwardInteger m + thetaForwardInteger m) := by ring
          _ = ((k : ℤ) - 1) * m ^ 2 + m ^ 2 := by rw [htheta]
          _ = (k : ℤ) * m ^ 2 := by ring
      rw [show
          q ^ (((k : ℤ) - 1) * m ^ 2) *
                ((-1 : ℂ) ^ m * q ^ thetaBackwardInteger m) *
              (qPochhammerInfinity q q ^ 2 /
                  (2 * qPochhammerInfinity (-q) q ^ 2) *
                q ^ thetaForwardInteger m) =
            (qPochhammerInfinity q q ^ 2 /
                (2 * qPochhammerInfinity (-q) q ^ 2)) *
              ((-1 : ℂ) ^ m *
                (q ^ (((k : ℤ) - 1) * m ^ 2) *
                  q ^ thetaBackwardInteger m *
                    q ^ thetaForwardInteger m)) by ring,
        hpower]
    _ = (qPochhammerInfinity q q ^ 2 /
          (2 * qPochhammerInfinity (-q) q ^ 2)) *
        (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ ((k : ℤ) * m ^ 2)) := by
      rw [tsum_mul_left]
    _ = (qPochhammerInfinity q q ^ 2 /
          (2 * qPochhammerInfinity (-q) q ^ 2)) *
        Entry_3_6_4.phi (-(q ^ k)) := by
      rw [signedKSquaredSeries_eq_phi q hq0 k]

theorem two_generalizedSourceS_eq_sourceRhs
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    2 * generalizedSourceS q k = sourceRhs q k := by
  rw [generalizedSourceS_closed q k hq hq0 hk]
  unfold sourceRhs
  change 2 *
      (qPochhammerInfinity q q ^ 2 /
        (2 * qPochhammerInfinity (-q) q ^ 2) *
          Entry_3_6_4.phi (-(q ^ k))) =
    PartII.Chapter01.Entry_1_4_9.phiNeg q ^ 2 *
      Entry_3_6_4.phi (-(q ^ k))
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  rw [PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]
  field_simp [hneg]

@[simp] theorem sourceRhs_zero (k : ℕ) (hk : 0 < k) :
    sourceRhs 0 k = 1 := by
  simp [sourceRhs, zero_pow (Nat.ne_of_gt hk)]

theorem continuedSourceS_closed
    (q : ℂ) (k : ℕ) (hq : chapterDomain q) (hk : 0 < k) :
    2 * continuedSourceS q k = sourceRhs q k := by
  by_cases hq0 : q = 0
  · subst q
    simp [sourceRhs_zero k hk]
  · rw [continuedSourceS_eq_generalizedSourceS q k hq0]
    exact two_generalizedSourceS_eq_sourceRhs q k hq hq0 hk

theorem correctedStatement_iff_literalCorrectedStatement
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    correctedStatement q k ↔ literalCorrectedStatement q k := by
  unfold correctedStatement literalCorrectedStatement
  rw [continuedSourceS_eq_generalizedSourceS q k hq0,
    printedResidueSum_eq_generalizedSourceS q k hq hq0 hk]

theorem correctedIdentity
    (q : ℂ) (k : ℕ) (hq : chapterDomain q) (hk : 0 < k) :
    correctedStatement q k := by
  exact continuedSourceS_closed q k hq hk

theorem sourceRhs_ne_zero
    (q : ℂ) (k : ℕ) (hq : chapterDomain q) (hk : 0 < k) :
    sourceRhs q k ≠ 0 := by
  have hqk : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
  have hphi : PartII.Chapter01.Entry_1_4_9.phiNeg q ≠ 0 := by
    rw [PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]
    exact div_ne_zero
      (eulerPochhammerInfinity_ne_zero q hq)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq)
  have hphik : PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ k) ≠ 0 := by
    rw [PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient (q ^ k) hqk]
    exact div_ne_zero
      (eulerPochhammerInfinity_ne_zero (q ^ k) hqk)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q ^ k)) (q ^ k)
        (by simpa only [norm_neg] using hqk) hqk)
  change PartII.Chapter01.Entry_1_4_9.phiNeg q ^ 2 *
    PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ k) ≠ 0
  exact mul_ne_zero (pow_ne_zero 2 hphi) hphik

theorem printedStatement_false
    (q : ℂ) (k : ℕ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (hk : 0 < k) :
    ¬ printedStatement q k := by
  intro hprinted
  have hcorrected : 2 * printedResidueSum q k = sourceRhs q k := by
    rw [printedResidueSum_eq_generalizedSourceS q k hq hq0 hk]
    exact two_generalizedSourceS_eq_sourceRhs q k hq hq0 hk
  unfold printedStatement at hprinted
  have hrhsZero : sourceRhs q k = 0 := by
    linear_combination hcorrected - 2 * hprinted
  exact sourceRhs_ne_zero q k hq hk hrhsZero

end RNotes.PartII.Chapter03.Entry_3_6_5


