-- Prove2me | solution 1 for CatalyticLib.poly_program
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:43:57.964938+00:00
-- url     : https://prove2.me/submissions/a9e539e1-73a1-473e-94df-1bf5a43ee675

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace PolyProg

open CatalyticMatching.Impl

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- `dst := a * b`, clobbering `cnt` (which ends at `0`). -/
def mulProg (a b dst cnt : Fin R) : Prog R :=
  .seq (.op (.mov cnt a)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero cnt)) (.seq (.op (.add dst b)) (.op (.dec cnt)))))

theorem mulProg_spec (a b dst cnt : Fin R) (h1 : dst ≠ cnt) (h2 : b ≠ dst) (h3 : b ≠ cnt)
    (s : St R) (hv : s.reg a * s.reg b < 2 ^ w) :
    Terminates x w (mulProg a b dst cnt) s (fun s' =>
      s'.reg dst = s.reg a * s.reg b ∧ s'.reg cnt = 0 ∧
      (∀ q, q ≠ dst → q ≠ cnt → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧
      s'.cat = s.cat ∧ s'.out = s.out) (3 * s.reg a + 5) := by
  generalize hA : s.reg a = A at hv ⊢
  generalize hB : s.reg b = B at hv ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero cnt))
    (p := .seq (.op (.add dst b)) (.op (.dec cnt)))
    (fun s' => s'.reg cnt ≤ A ∧ s'.reg dst = (A - s'.reg cnt) * B ∧ s'.reg b = B ∧
      (∀ q, q ≠ dst → q ≠ cnt → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧
      s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => s'.reg cnt) 2
    (by
      rintro s' ⟨hc1, hd, hb, hfr, hih, hch, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hstep : (A - s'.reg cnt) * B + B = (A - (s'.reg cnt - 1)) * B := by
        have : A - (s'.reg cnt - 1) = (A - s'.reg cnt) + 1 := by omega
        rw [this]; ring
      have hle : (A - (s'.reg cnt - 1)) * B ≤ A * B := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hmod : ((A - s'.reg cnt) * B + B) % 2 ^ w = (A - (s'.reg cnt - 1)) * B := by
        rw [hstep]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle hv)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, h1.symm]; omega
      · simp [Op.sem, setReg, h1, h1.symm, hd, hb, hmod]
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hb]
      · intro q hq1 hq2
        simp [Op.sem, setReg, Function.update_apply, hq1, hq2]
        exact hfr q hq1 hq2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hch
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨⟨hc1, hd, hb, hfr, hih, hch, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s))
    ⟨by simp [Op.sem, setReg, h1.symm, hA],
     by simp [Op.sem, setReg, h1.symm, hA],
     by simp [Op.sem, setReg, h2, h3, hB],
     by
      intro q hq1 hq2
      simp [Op.sem, setReg, hq1, hq2],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg],
     by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) he), ⟨?_, hc, hfr, hih, hch, hcat, hout⟩, ?_⟩
  · rw [hd, hc]; simp
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s)).reg cnt = A := by
      simp [Op.sem, setReg, h1.symm, hA]
    rw [h0] at ht
    omega

/-- `k` increments of `r`. -/
def incs (r : Fin R) : ℕ → Prog R
  | 0 => .skip
  | k + 1 => .seq (incs r k) (.op (.inc r))

theorem incs_spec (r : Fin R) (k : ℕ) (s : St R) (hk : s.reg r + k < 2 ^ w) :
    Terminates x w (incs r k) s (fun s' => s' = setReg s r (s.reg r + k)) k := by
  induction k with
  | zero =>
    apply Terminates.skip
    simp [setReg]
  | succ k ih =>
    refine Terminates.seq (ih (by omega)) (fun s' hs' => Terminates.op ?_ le_rfl)
    subst hs'
    have hmod : (s.reg r + k + 1) % 2 ^ w = s.reg r + k + 1 := Nat.mod_eq_of_lt (by omega)
    simp [Op.sem, setReg, Function.update_idem]
    rw [hmod, Nat.add_assoc]

/-- `acc := acc * nreg + c`, clobbering `tmp` and `cnt`. -/
def stepProg (nreg acc tmp cnt : Fin R) (c : ℕ) : Prog R :=
  .seq (mulProg acc nreg tmp cnt) (.seq (.op (.mov acc tmp)) (incs acc c))

theorem stepProg_spec (nreg acc tmp cnt : Fin R) (h1 : acc ≠ tmp) (h2 : acc ≠ cnt)
    (h3 : tmp ≠ cnt) (h4 : nreg ≠ acc) (h5 : nreg ≠ tmp) (h6 : nreg ≠ cnt) (c : ℕ) (s : St R)
    (hreg : ∀ q, s.reg q < 2 ^ w) (hv : s.reg acc * s.reg nreg + c < 2 ^ w) :
    Terminates x w (stepProg nreg acc tmp cnt c) s (fun s' =>
      s'.reg acc = s.reg acc * s.reg nreg + c ∧
      (∀ q, q ≠ acc → q ≠ tmp → q ≠ cnt → s'.reg q = s.reg q) ∧
      (∀ q, s'.reg q < 2 ^ w) ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
      (3 * s.reg acc + 5 + (1 + c)) := by
  refine Terminates.seq (mulProg_spec acc nreg tmp cnt h3 h5 h6 s (by omega)) ?_
  rintro s1 ⟨hd, hcnt0, hfr, hih, hch, hcat, hout⟩
  refine Terminates.seq
    (Terminates.op (Q := fun s2 => s2 = setReg s1 acc (s1.reg tmp)) rfl le_rfl) ?_
  rintro s2 rfl
  have hacc : (setReg s1 acc (s1.reg tmp)).reg acc = s.reg acc * s.reg nreg := by
    simp [setReg, hd]
  refine (incs_spec acc c _ (by rw [hacc]; exact hv)).mono ?_ le_rfl
  rintro s3 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setReg, hd]
  · intro q hqa hqt hqc
    simp [setReg, Function.update_of_ne hqa]
    exact hfr q hqt hqc
  · intro q
    by_cases hqa : q = acc
    · subst hqa
      simp [setReg, hd]
      exact hv
    · simp [setReg, Function.update_of_ne hqa]
      by_cases hqt : q = tmp
      · subst hqt
        rw [hd]
        omega
      · by_cases hqc : q = cnt
        · subst hqc
          rw [hcnt0]
          positivity
        · rw [hfr q hqt hqc]
          exact hreg q
  · simp [setReg, hih]
  · simp [setReg, hch]
  · simp [setReg, hcat]
  · simp [setReg, hout]

/-- Horner value of a coefficient list, lowest degree first. -/
def hv : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: rest, n => hv rest n * n + c

theorem hv_mono_succ (l : List ℕ) (n : ℕ) : hv l n ≤ hv l (n + 1) := by
  induction l with
  | nil => simp [hv]
  | cons c rest ih =>
    simp only [hv]
    have := Nat.mul_le_mul ih (show n ≤ n + 1 by omega)
    omega

theorem hv_cons_le (c : ℕ) (rest : List ℕ) (n : ℕ) : hv rest (n + 1) ≤ hv (c :: rest) (n + 1) := by
  simp only [hv]
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) (Nat.le_add_right _ _)

theorem hv_cons_coeff_le (c : ℕ) (rest : List ℕ) (n : ℕ) : c ≤ hv (c :: rest) (n + 1) := by
  simp only [hv]
  omega

theorem hv_map_range (f : ℕ → ℕ) (m n : ℕ) :
    hv ((List.range m).map f) n = ∑ i ∈ Finset.range m, f i * n ^ i := by
  induction m generalizing f with
  | zero => simp [hv]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [hv]
    rw [ih (f ∘ Nat.succ), Finset.sum_range_succ']
    simp [Finset.sum_mul, pow_succ, mul_assoc]

/-- Horner evaluation program: `acc := hv l nreg`, clobbering `tmp` and `cnt`. -/
def hornerProg (nreg acc tmp cnt : Fin R) : List ℕ → Prog R
  | [] => .op (.clr acc)
  | c :: rest => .seq (hornerProg nreg acc tmp cnt rest) (stepProg nreg acc tmp cnt c)

theorem hornerProg_spec (nreg acc tmp cnt : Fin R) (h1 : acc ≠ tmp) (h2 : acc ≠ cnt)
    (h3 : tmp ≠ cnt) (h4 : nreg ≠ acc) (h5 : nreg ≠ tmp) (h6 : nreg ≠ cnt) (l : List ℕ)
    (s : St R) (hreg : ∀ q, s.reg q < 2 ^ w) (hb : hv l (s.reg nreg + 1) < 2 ^ w) :
    Terminates x w (hornerProg nreg acc tmp cnt l) s (fun s' =>
      s'.reg acc = hv l (s.reg nreg) ∧
      (∀ q, q ≠ acc → q ≠ tmp → q ≠ cnt → s'.reg q = s.reg q) ∧
      (∀ q, s'.reg q < 2 ^ w) ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
      ((6 * l.length + 1) * (hv l (s.reg nreg + 1) + s.reg nreg + 2)) := by
  induction l generalizing s with
  | nil =>
    refine Terminates.op ?_ (by simp [hv])
    refine ⟨by simp [Op.sem, setReg, hv], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hqa _ _
      simp [Op.sem, setReg, Function.update_of_ne hqa]
    · intro q
      by_cases hqa : q = acc
      · subst hqa; simp [Op.sem, setReg]
      · simp [Op.sem, setReg, Function.update_of_ne hqa]; exact hreg q
    · simp [Op.sem, setReg]
    · simp [Op.sem, setReg]
    · simp [Op.sem, setReg]
    · simp [Op.sem, setReg]
  | cons c rest ih =>
    have hle : hv rest (s.reg nreg + 1) ≤ hv (c :: rest) (s.reg nreg + 1) := hv_cons_le c rest _
    have hb' : hv rest (s.reg nreg + 1) < 2 ^ w := lt_of_le_of_lt hle hb
    refine (Terminates.seq (ih s hreg hb')
      (B₂ := 6 * (hv (c :: rest) (s.reg nreg + 1) + s.reg nreg + 2)) ?_).mono (fun s' h => h) ?_
    · rintro s1 ⟨hacc, hfr, hreg1, hih, hch, hcat, hout⟩
      have hn : s1.reg nreg = s.reg nreg := hfr nreg h4 h5 h6
      have hv1 : s1.reg acc * s1.reg nreg + c < 2 ^ w := by
        rw [hacc, hn]
        calc hv rest (s.reg nreg) * s.reg nreg + c = hv (c :: rest) (s.reg nreg) := rfl
          _ ≤ hv (c :: rest) (s.reg nreg + 1) := hv_mono_succ _ _
          _ < 2 ^ w := hb
      refine (stepProg_spec nreg acc tmp cnt h1 h2 h3 h4 h5 h6 c s1 hreg1 hv1).mono ?_ ?_
      · rintro s2 ⟨hacc2, hfr2, hreg2, hih2, hch2, hcat2, hout2⟩
        refine ⟨by rw [hacc2, hacc, hn]; rfl,
          fun q hqa hqt hqc => (hfr2 q hqa hqt hqc).trans (hfr q hqa hqt hqc),
          hreg2, hih2.trans hih, hch2.trans hch, hcat2.trans hcat, hout2.trans hout⟩
      · rw [hacc]
        have ha : hv rest (s.reg nreg) ≤ hv (c :: rest) (s.reg nreg + 1) :=
          (hv_mono_succ _ _).trans hle
        have hc : c ≤ hv (c :: rest) (s.reg nreg + 1) := hv_cons_coeff_le c rest _
        omega
    · calc (6 * rest.length + 1) * (hv rest (s.reg nreg + 1) + s.reg nreg + 2)
          + 6 * (hv (c :: rest) (s.reg nreg + 1) + s.reg nreg + 2)
          ≤ (6 * rest.length + 1) * (hv (c :: rest) (s.reg nreg + 1) + s.reg nreg + 2)
          + 6 * (hv (c :: rest) (s.reg nreg + 1) + s.reg nreg + 2) := by gcongr
        _ = (6 * (c :: rest).length + 1) * (hv (c :: rest) (s.reg nreg + 1) + s.reg nreg + 2) := by
          simp only [List.length_cons]; ring

end PolyProg

theorem solution (p : Polynomial ℕ) (R base : ℕ) (hR : base + 8 ≤ R) :
    ∃ (P : CatalyticMatching.Impl.Prog R) (K : ℕ),
      ∀ (x : List Bool) (W : ℕ) (s : CatalyticMatching.Impl.St R),
        (∀ r, s.reg r < 2 ^ W) →
        p.eval (s.reg ⟨base, by omega⟩ + 1) < 2 ^ W →
        CatalyticMatching.Impl.Terminates x W P s (fun s' =>
          s'.reg ⟨base + 1, by omega⟩ = p.eval (s.reg ⟨base, by omega⟩) ∧
          (∀ r : Fin R, (r.val < base + 1 ∨ base + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
          (∀ r, s'.reg r < 2 ^ W) ∧
          s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
          (K * (p.eval (s.reg ⟨base, by omega⟩ + 1) + s.reg ⟨base, by omega⟩ + 2)) := by
  have hpl : ∀ n, p.eval n = PolyProg.hv ((List.range (p.natDegree + 1)).map p.coeff) n :=
    fun n => by rw [PolyProg.hv_map_range, Polynomial.eval_eq_sum_range]
  refine ⟨PolyProg.hornerProg ⟨base, by omega⟩ ⟨base + 1, by omega⟩ ⟨base + 2, by omega⟩
    ⟨base + 3, by omega⟩ ((List.range (p.natDegree + 1)).map p.coeff),
    6 * ((List.range (p.natDegree + 1)).map p.coeff).length + 1, ?_⟩
  intro x W s hreg hb
  rw [hpl] at hb
  refine (PolyProg.hornerProg_spec ⟨base, by omega⟩ ⟨base + 1, by omega⟩ ⟨base + 2, by omega⟩
    ⟨base + 3, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    ((List.range (p.natDegree + 1)).map p.coeff) s hreg hb).mono ?_ ?_
  · rintro s' ⟨hacc, hfr, hreg', hih, hch, hcat, hout⟩
    refine ⟨by rw [hacc, hpl], ?_, hreg', hih, hch, hcat, hout⟩
    intro r hr
    apply hfr r
    · exact Fin.ne_of_val_ne (by show r.val ≠ base + 1; omega)
    · exact Fin.ne_of_val_ne (by show r.val ≠ base + 2; omega)
    · exact Fin.ne_of_val_ne (by show r.val ≠ base + 3; omega)
  · rw [hpl]
