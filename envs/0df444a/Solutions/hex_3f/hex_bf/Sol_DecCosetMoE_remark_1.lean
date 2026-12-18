-- Prove2me | solution 1 for DecCosetMoE.remark_1
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T11:12:51.098865+00:00
-- url     : https://prove2.me/submissions/fe233c7f-6756-4b44-a3f7-0941f37626f9

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE
open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

namespace D14

/-! ### Matrices of maps on basis strings -/

/-- The matrix `Σ_y |f y⟩⟨y|` of a map on basis vectors. -/
def bmap {α : Type} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y y' => if y = f y' then 1 else 0

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : ℂ) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem bmap_mul {α : Type} [Fintype α] [DecidableEq α] (f g : α → α) :
    bmap f * bmap g = bmap (f ∘ g) := by
  ext y y''
  simp only [Matrix.mul_apply, bmap, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g y'')]
  · simp
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bmap_id {α : Type} [DecidableEq α] : bmap (id : α → α) = 1 := by
  ext y y'; simp [bmap, Matrix.one_apply]

theorem bmap_congr {α : Type} [DecidableEq α] {f g : α → α} (h : ∀ x, f x = g x) :
    bmap f = bmap g := by
  ext y y'; simp [bmap, h]

theorem bmap_conjTranspose {α : Type} [DecidableEq α] {f : α → α} (hf : ∀ x, f (f x) = x) :
    (bmap f)ᴴ = bmap f := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, bmap, Matrix.of_apply]
  by_cases h : y' = f y
  · rw [if_pos h, if_pos (by rw [h, hf])]; simp
  · rw [if_neg h, if_neg (fun hc => h (by rw [hc, hf]))]; simp

theorem bmap_unitary {α : Type} [Fintype α] [DecidableEq α] {f : α → α} (hf : ∀ x, f (f x) = x) :
    bmap f ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, bmap_conjTranspose hf, bmap_mul]
  rw [bmap_congr (f := f ∘ f) (g := id) hf, bmap_id]

/-! ### The gate set `{I, X, CNOT}` -/

/-- Arities: `I` and `X` act on one qubit, `CNOT` on two. -/
def ar : Fin 3 → ℕ := fun i => if i.val = 2 then 2 else 1

theorem ar_pos (i : Fin 3) : 0 < ar i := by unfold ar; split <;> norm_num

theorem ar0 : ar 0 = 1 := rfl
theorem ar1 : ar 1 = 1 := rfl
theorem ar2 : ar 2 = 2 := rfl

/-- The basis-permutation of gate `i`: identity, bit flip, or controlled flip. -/
def gf (i : Fin 3) (y : Fin (ar i) → Bool) : Fin (ar i) → Bool :=
  fun j => if i.val = 1 then !(y j)
    else if j.val = 1 then xor (y j) (y ⟨0, ar_pos i⟩) else y j

theorem gf_invol (i : Fin 3) (y : Fin (ar i) → Bool) : gf i (gf i y) = y := by
  funext j
  by_cases hi : i.val = 1
  · simp [gf, hi]
  · by_cases hj : j.val = 1
    · simp only [gf, hi, if_false, hj, if_true]
      rw [if_neg (show ¬ ((⟨0, ar_pos i⟩ : Fin (ar i)) : ℕ) = 1 by simp)]
      cases y j <;> cases y ⟨0, ar_pos i⟩ <;> simp
    · simp [gf, hi, hj]

/-- The gate set `G₀ = {I, X, CNOT}` (no Hadamard, no phase gate). -/
def G0 : GateSet where
  k := 3
  arity := ar
  mat i := bmap (gf i)
  mat_unitary i := bmap_unitary (gf_invol i)
  gI := 0
  gX := 1
  gCNOT := 2
  arity_gI := ar0
  arity_gX := ar1
  arity_gCNOT := ar2
  mat_gI := by
    rw [show bmap (gf 0) = bmap (id : (Fin (ar 0) → Bool) → Fin (ar 0) → Bool) from
      bmap_congr (fun y => by
        funext j
        have hj : ¬ (j.val = 1) := by
          have h1 : (j : ℕ) < 1 := j.isLt
          omega
        simp [gf, hj]), bmap_id]
  mat_gX := by
    intro y y'
    simp only [bmap, Matrix.of_apply]
    refine ite_iff ⟨fun h j => ?_, fun h => ?_⟩ _ _
    · rw [h]; show gf 1 y' j = !y' j; simp [gf]
    · funext j
      have : gf 1 y' j = !y' j := by simp [gf]
      rw [h j, this]
  mat_gCNOT := by
    intro c t hc ht y y'
    have h21 : ¬ ((2 : Fin 3).val = 1) := by decide
    have hc0 : ¬ ((c : ℕ) = 1) := by omega
    have hc' : (⟨0, ar_pos 2⟩ : Fin (ar 2)) = c := Fin.ext (by simp [hc])
    simp only [bmap, Matrix.of_apply]
    refine ite_iff ⟨fun h => ?_, fun h => ?_⟩ _ _
    · subst h
      refine ⟨?_, ?_⟩
      · show gf 2 y' c = y' c
        simp [gf, h21, hc0]
      · show gf 2 y' t = (y' t ^^ y' c)
        simp [gf, h21, ht, hc']
    · funext j
      have hlt : (j : ℕ) < 2 := j.isLt
      rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj | hj
      · have hjc : j = c := Fin.ext (by rw [hj, hc])
        rw [hjc, h.1]
        show y' c = gf 2 y' c
        simp [gf, h21, hc0]
      · have hjt : j = t := Fin.ext (by rw [hj, ht])
        rw [hjt, h.2]
        show (y' t ^^ y' c) = gf 2 y' t
        simp [gf, h21, ht, hc']
  adj i := i
  arity_adj _ := rfl
  mat_adj i := by
    rw [bmap_conjTranspose (gf_invol i)]
    ext y y'
    rfl

theorem G0_mat (i : Fin G0.k) : G0.mat i = bmap (gf i) := rfl

/-! ### Every circuit over `G₀` permutes the computational basis -/

open Classical in
/-- The action of a gate on all wires: `τ` on the wires in the range of `w`, identity elsewhere. -/
noncomputable def liftMap {W a : ℕ} (w : Fin a ↪ Fin W)
    (τ : (Fin a → Bool) → (Fin a → Bool)) (y : Fin W → Bool) : Fin W → Bool :=
  fun c => if h : ∃ j, w j = c then τ (fun j => y (w j)) h.choose else y c

open Classical in
theorem gateMat_bmap {W : ℕ} (i : Fin 3) (w : Fin (ar i) ↪ Fin W) :
    gateMat (G := G0) ⟨i, w⟩ = bmap (liftMap w (gf i)) := by
  have key : ∀ y y' : Fin W → Bool,
      ((∀ a, a ∉ Set.range w → y a = y' a) ∧
        ((fun j => y (w j)) = gf i (fun j => y' (w j)))) ↔ y = liftMap w (gf i) y' := by
    intro y y'
    constructor
    · rintro ⟨hA, hB⟩
      funext c
      simp only [liftMap]
      by_cases hc : ∃ j, w j = c
      · rw [dif_pos hc]
        have hw : w hc.choose = c := hc.choose_spec
        have h2 := congrFun hB hc.choose
        rw [hw] at h2
        exact h2
      · rw [dif_neg hc]
        exact hA c (fun ⟨j, hj⟩ => hc ⟨j, hj⟩)
    · intro hy
      constructor
      · intro a ha
        have h2 := congrFun hy a
        have hne : ¬ ∃ j, w j = a := fun ⟨j, hj⟩ => ha ⟨j, hj⟩
        simp only [liftMap, dif_neg hne] at h2
        exact h2
      · funext j
        have hc : ∃ j', w j' = w j := ⟨j, rfl⟩
        have hchoose : hc.choose = j := w.injective hc.choose_spec
        have h2 := congrFun hy (w j)
        simp only [liftMap, dif_pos hc, hchoose] at h2
        exact h2
  ext y y'
  have hgm : gateMat (G := G0) ⟨i, w⟩ y y' =
      if (∀ a, a ∉ Set.range w → y a = y' a) then
        (if (fun j => y (w j)) = gf i (fun j => y' (w j)) then (1 : ℂ) else 0) else 0 := rfl
  have hbm : bmap (liftMap w (gf i)) y y' =
      if y = liftMap w (gf i) y' then (1 : ℂ) else 0 := rfl
  rw [hgm, hbm]
  by_cases h : y = liftMap w (gf i) y'
  · obtain ⟨hA, hB⟩ := (key y y').mpr h
    rw [if_pos hA, if_pos h, if_pos hB]
  · rw [if_neg h]
    by_cases hA : ∀ a, a ∉ Set.range w → y a = y' a
    · rw [if_pos hA, if_neg (fun hB => h ((key y y').mp ⟨hA, hB⟩))]
    · rw [if_neg hA]

open Classical in
theorem ogateMat_bmap {W : ℕ} (g : OGate G0 W) : ∃ f, ogateMat noO g = bmap f := by
  cases g with
  | gate g => exact ⟨liftMap g.2 (gf g.1), gateMat_bmap g.1 g.2⟩
  | query m w =>
    refine ⟨id, ?_⟩
    rw [bmap_id]
    show queryMat noO w = 1
    ext y y'
    simp only [queryMat, noO, Bool.xor_false, Matrix.of_apply, Matrix.one_apply]
    by_cases h : y = y'
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      apply h; funext c
      by_cases hc : c ∈ Set.range w
      · obtain ⟨j, rfl⟩ := hc
        cases j using Fin.lastCases with
        | last => exact h3
        | cast j => exact h2 j
      · exact h1 c hc

theorem foldl_bmap {W : ℕ} (l : List (OGate G0 W)) (f : (Fin W → Bool) → Fin W → Bool) :
    ∃ F, l.foldl (fun U g => ogateMat noO g * U) (bmap f) = bmap F := by
  induction l generalizing f with
  | nil => exact ⟨f, rfl⟩
  | cons g l ih =>
    obtain ⟨fg, hg⟩ := ogateMat_bmap g
    obtain ⟨F, hF⟩ := ih (fg ∘ f)
    exact ⟨F, by rw [List.foldl_cons, hg, bmap_mul, hF]⟩

theorem oCircUnitary_bmap (C : OCirc G0) : ∃ F, oCircUnitary noO C = bmap F := by
  obtain ⟨F, hF⟩ := foldl_bmap C.gates (id : (Fin (C.nin + C.nanc) → Bool) → _)
  exact ⟨F, by rw [oCircUnitary, ← bmap_id (α := Fin (C.nin + C.nanc) → Bool)]; exact hF⟩

/-! ### Deterministic runs on the all-zero input -/

/-- The all-zero basis string. -/
def z0 (m : ℕ) : DecCosetMoE.Bits m := fun _ => false

/-- The unique basis string of the empty register. -/
def e0 : DecCosetMoE.Bits 0 := fun i => i.elim0

theorem bits0_eq (a : DecCosetMoE.Bits 0) : a = e0 := funext fun i => i.elim0

open Classical in
theorem fit_zero {m : ℕ} (μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) :
    (fit μ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ) =
      (μ e0 e0) • Matrix.single (z0 m) (z0 m) 1 := by
  ext b b'
  simp only [fit, Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e0]
  · rw [Finset.sum_eq_single e0]
    · by_cases h : b = z0 m ∧ b' = z0 m
      · rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0,
          fun j _ => ⟨by rw [h.1]; rfl, by rw [h.2]; rfl⟩⟩, if_pos ⟨h.1.symm, h.2.symm⟩, mul_one]
      · rw [if_neg, if_neg (fun hc => h ⟨hc.1.symm, hc.2.symm⟩), mul_zero]
        rintro ⟨-, -, h3⟩
        exact h ⟨funext fun j => (h3 j (Nat.zero_le _)).1, funext fun j => (h3 j (Nat.zero_le _)).2⟩
    · intro a' _ ha'; exact absurd (bits0_eq a') ha'
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Finset.sum_eq_zero]
    intro a' _
    exact absurd (bits0_eq a) ha
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
theorem ochan_smul (C : OCirc G0) (c : ℂ) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    ochan noO C (c • τ) = c • ochan noO C τ := by
  ext z z'
  simp only [ochan, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  split_ifs <;> simp

/-- The input embedding `x ↦ x ∥ 0`. -/
def emb (C : OCirc G0) (x : DecCosetMoE.Bits C.nin) : DecCosetMoE.Bits (C.nin + C.nanc) :=
  Fin.append x (fun _ : Fin C.nanc => false)

theorem V_apply (C : OCirc G0) {F : DecCosetMoE.Bits (C.nin + C.nanc) → DecCosetMoE.Bits (C.nin + C.nanc)}
    (hF : oCircUnitary noO C = bmap F) (y : DecCosetMoE.Bits (C.nin + C.nanc))
    (x : DecCosetMoE.Bits C.nin) :
    (oCircUnitary noO C * oInMat C) y x = if y = F (emb C x) then 1 else 0 := by
  rw [hF]
  simp only [Matrix.mul_apply, bmap, oInMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.append x (fun _ : Fin C.nanc => false))]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sigma_single (C : OCirc G0) {F : DecCosetMoE.Bits (C.nin + C.nanc) → DecCosetMoE.Bits (C.nin + C.nanc)}
    (hF : oCircUnitary noO C = bmap F) (x : DecCosetMoE.Bits C.nin) :
    (oCircUnitary noO C * oInMat C) * Matrix.single x x (1:ℂ) *
        ((oCircUnitary noO C * oInMat C))ᴴ =
      Matrix.single (F (emb C x)) (F (emb C x)) (1:ℂ) := by
  set V := oCircUnitary noO C * oInMat C with hV
  ext y y'
  have hstep : (V * Matrix.single x x (1:ℂ)) y x = V y x := by
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (V * Matrix.single x x (1:ℂ) * Vᴴ) y y' = V y x * star (V y' x) := by
    simp only [Matrix.mul_apply (M := V * Matrix.single x x (1:ℂ)), Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single x]
    · rw [hstep]
    · intro b _ hb
      have : (V * Matrix.single x x (1:ℂ)) y b = 0 := by
        simp only [Matrix.mul_apply, Matrix.single_apply]
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [if_neg (fun hc => hb hc.2.symm), mul_zero]
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hV] at h2
  rw [h2, V_apply C hF, V_apply C hF, Matrix.single_apply]
  by_cases h1 : y = F (emb C x) <;> by_cases h2' : y' = F (emb C x) <;>
    simp [h1, h2', eq_comm]

open Classical in
theorem ochan_basis (C : OCirc G0)
    {F : DecCosetMoE.Bits (C.nin + C.nanc) → DecCosetMoE.Bits (C.nin + C.nanc)}
    (hF : oCircUnitary noO C = bmap F) (x : DecCosetMoE.Bits C.nin) :
    ochan noO C (Matrix.single x x (1:ℂ)) =
      Matrix.single (fun j => F (emb C x) (C.out.get j)) (fun j => F (emb C x) (C.out.get j)) 1 := by
  set u := F (emb C x) with hu
  ext z z'
  have hσ := sigma_single C hF x
  simp only [ochan, Matrix.of_apply]
  rw [show (oCircUnitary noO C * oInMat C) * Matrix.single x x (1:ℂ) *
      ((oCircUnitary noO C * oInMat C))ᴴ = Matrix.single u u (1:ℂ) from hσ]
  have hzero : ∀ y y' : DecCosetMoE.Bits (C.nin + C.nanc), ¬ (y = u ∧ y' = u) →
      (if (fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z' ∧
        (∀ a, a ∉ C.out → y a = y' a) then (Matrix.single u u (1:ℂ)) y y' else 0) = 0 := by
    intro y y' hy
    have : (Matrix.single u u (1:ℂ)) y y' = 0 := by
      rw [Matrix.single_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact hy ⟨h1.symm, h2.symm⟩
    rw [this]
    split_ifs <;> rfl
  have inner : ∀ y : DecCosetMoE.Bits (C.nin + C.nanc),
      (∑ y' : DecCosetMoE.Bits (C.nin + C.nanc),
        if (fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z' ∧
          (∀ a, a ∉ C.out → y a = y' a) then (Matrix.single u u (1:ℂ)) y y' else 0) =
      if y = u then (if (fun j => u (C.out.get j)) = z ∧ (fun j => u (C.out.get j)) = z'
        then (1:ℂ) else 0) else 0 := by
    intro y
    by_cases hy : y = u
    · subst hy
      rw [if_pos rfl, Finset.sum_eq_single u]
      · rw [show (Matrix.single u u (1:ℂ)) u u = 1 from by
          rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]]
        by_cases hc : (fun j => u (C.out.get j)) = z ∧ (fun j => u (C.out.get j)) = z'
        · rw [if_pos ⟨hc.1, hc.2, fun _ _ => rfl⟩, if_pos hc]
        · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]
      · intro y' _ hy'; exact hzero u y' (fun hc => hy' hc.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hy]
      exact Finset.sum_eq_zero (fun y' _ => hzero y y' (fun hc => hy hc.1))
  rw [Finset.sum_congr rfl (fun y _ => inner y), Finset.sum_ite_eq' Finset.univ u,
    if_pos (Finset.mem_univ u), Matrix.single_apply]

/-! ### The outcome of a run -/

/-- `join3` as an equivalence. -/
def join3Equiv {k r1 r2 L : ℕ} (hL : L = k + r1 + r2) :
    DecCosetMoE.Bits k × (DecCosetMoE.Bits r1 × DecCosetMoE.Bits r2) ≃ DecCosetMoE.Bits L where
  toFun p := join3 hL p.1 p.2.1 p.2.2
  invFun z := (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨k + i.val, by omega⟩,
    fun i => z ⟨k + r1 + i.val, by omega⟩)
  left_inv p := by
    obtain ⟨y, a, b⟩ := p
    simp only [join3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext i
    · simp [i.isLt]
    · rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp
    · rw [dif_neg (by omega), dif_neg (by omega)]
      congr 1; ext; simp; omega
  right_inv z := by
    funext i
    simp only [join3]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega

theorem sum_join3 {k r1 r2 L : ℕ} (hL : L = k + r1 + r2) (ub : DecCosetMoE.Bits L)
    (y : DecCosetMoE.Bits k) (c : ℂ) :
    (∑ a : DecCosetMoE.Bits r1 × DecCosetMoE.Bits r2,
        if join3 hL y a.1 a.2 = ub then c else 0) =
      if y = (fun i : Fin k => ub ⟨i.val, by omega⟩) then c else 0 := by
  set e := join3Equiv hL with he
  have hiff : ∀ a : DecCosetMoE.Bits r1 × DecCosetMoE.Bits r2,
      (join3 hL y a.1 a.2 = ub) ↔ ((y, a) = e.symm ub) := by
    intro a
    constructor
    · intro h; rw [← h]; exact (e.symm_apply_apply (y, a)).symm
    · intro h; rw [show join3 hL y a.1 a.2 = e (y, a) from rfl, h, e.apply_symm_apply]
  by_cases hy : y = (e.symm ub).1
  · rw [if_pos (by rw [hy]; rfl), Finset.sum_eq_single (e.symm ub).2]
    · rw [if_pos ((hiff _).mpr (by rw [hy]))]
    · intro a _ ha
      rw [if_neg (fun hc => ha (congrArg Prod.snd ((hiff a).mp hc)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun hc => hy (by rw [hc]; rfl))]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg (fun hc => hy (congrArg Prod.fst ((hiff a).mp hc)))]

theorem k_le_L (P : Prog G0) : P.k ≤ P.C.out.length := min_le_right _ _

/-- The classical outcome of the run of `P` on the all-zero input. -/
def outB (P : Prog G0)
    (F : DecCosetMoE.Bits (P.C.nin + P.C.nanc) → DecCosetMoE.Bits (P.C.nin + P.C.nanc)) :
    DecCosetMoE.Bits P.k :=
  fun i => F (z0 (P.C.nin + P.C.nanc)) (P.C.out.get ⟨i.val, lt_of_lt_of_le i.isLt (k_le_L P)⟩)

theorem emb_zero (C : OCirc G0) : emb C (z0 C.nin) = z0 (C.nin + C.nanc) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [emb, Fin.append_left]; rfl
  · rw [emb, Fin.append_right]; rfl

theorem run_trace_det (P : Prog G0)
    {F : DecCosetMoE.Bits (P.C.nin + P.C.nanc) → DecCosetMoE.Bits (P.C.nin + P.C.nanc)}
    (hF : oCircUnitary noO P.C = bmap F) (μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)
    (y : DecCosetMoE.Bits P.k) :
    (P.run noO ⟨0, μ⟩ y).trace = if y = outB P F then μ e0 e0 else 0 := by
  have hfit : (fit μ : Matrix (DecCosetMoE.Bits P.C.nin) (DecCosetMoE.Bits P.C.nin) ℂ) =
      (μ e0 e0) • Matrix.single (z0 P.C.nin) (z0 P.C.nin) 1 := fit_zero μ
  have hoch : ochan noO P.C (fit μ) =
      (μ e0 e0) • Matrix.single (fun j => F (z0 (P.C.nin + P.C.nanc)) (P.C.out.get j))
        (fun j => F (z0 (P.C.nin + P.C.nanc)) (P.C.out.get j)) 1 := by
    rw [hfit, ochan_smul, ochan_basis P.C hF, emb_zero]
  obtain ⟨u, hu⟩ : ∃ u : DecCosetMoE.Bits P.L,
      u = fun j => F (z0 (P.C.nin + P.C.nanc)) (P.C.out.get j) := ⟨_, rfl⟩
  rw [← hu] at hoch
  have htr : (P.run noO ⟨0, μ⟩ y).trace =
      ∑ a : DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2,
        (ochan noO P.C (fit μ)) (join3 P.L_eq y a.1 a.2) (join3 P.L_eq y a.1 a.2) := rfl
  rw [htr, hoch]
  set e := join3Equiv P.L_eq with he
  have hj : ∀ a : DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2,
      (join3 P.L_eq y a.1 a.2 = u) ↔ ((y, a) = e.symm u) := by
    intro a
    constructor
    · intro h; rw [← h]; exact (e.symm_apply_apply (y, a)).symm
    · intro h; rw [show join3 P.L_eq y a.1 a.2 = e (y, a) from rfl, h, e.apply_symm_apply]
  have hy0 : (e.symm u).1 = outB P F := by rw [hu]; rfl
  have hentry : ∀ a : DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2,
      ((μ e0 e0) • Matrix.single u u (1 : ℂ)) (join3 P.L_eq y a.1 a.2) (join3 P.L_eq y a.1 a.2) =
      if join3 P.L_eq y a.1 a.2 = u then μ e0 e0 else 0 := by
    intro a
    rw [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h : join3 P.L_eq y a.1 a.2 = u
    · rw [if_pos h, if_pos ⟨h.symm, h.symm⟩, mul_one]
    · rw [if_neg h, if_neg (fun hc => h hc.1.symm), mul_zero]
  refine Eq.trans (Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hentry a)) ?_
  by_cases hy : y = outB P F
  · rw [if_pos hy, Finset.sum_eq_single (e.symm u).2]
    · rw [if_pos ((hj _).mpr (by rw [hy, ← hy0]))]
    · intro a _ ha
      rw [if_neg (fun hc => ha (congrArg Prod.snd ((hj a).mp hc)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg (fun hc => hy (by rw [← hy0, ← congrArg Prod.fst ((hj a).mp hc)]))]

/-! ### Deterministic algorithms -/

/-- The classical output of a program over `G₀` run on the empty input. -/
noncomputable def progOut (P : Prog G0) : Str :=
  List.ofFn (outB P (oCircUnitary_bmap P.C).choose)

open Classical in
/-- The classical output of `A` on classical input `x`. -/
noncomputable def algOut (A : QAlg G0) (x : Str) : Str :=
  match decProg G0 (A.gen x) with
  | some P => progOut P
  | none => []

theorem trace_unit {c : ℂ} :
    (Matrix.of (fun _ _ => c) :
      Matrix (DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0)
        (DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0) ℂ).trace = c := by
  rw [Matrix.trace]
  rw [show (Finset.univ : Finset (DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0)) = {(e0, e0)} from by
    ext a
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Prod.ext (bits0_eq a.1) (bits0_eq a.2)]
  simp

theorem trace_mu (μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) : μ.trace = μ e0 e0 := by
  rw [Matrix.trace]
  rw [show (Finset.univ : Finset (DecCosetMoE.Bits 0)) = {e0} from by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact bits0_eq a]
  simp

open Classical in
theorem runSplit_det {β : Type} [AddCommMonoid β] (A : QAlg G0) (x : Str)
    (μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) (f : Str → ℂ → β)
    (h0 : ∀ y, f y 0 = 0) :
    A.runSplit noO x ⟨0, μ⟩ (fun y σ => f y σ.mat.trace) = f (algOut A x) (μ e0 e0) := by
  unfold QAlg.runSplit algOut
  split
  next P hP =>
    rw [show (match decProg G0 (A.gen x) with | some P => progOut P | none => []) = progOut P from
      by rw [hP]]
    set F := (oCircUnitary_bmap P.C).choose with hFdef
    have hF : oCircUnitary noO P.C = bmap F := (oCircUnitary_bmap P.C).choose_spec
    rw [Finset.sum_eq_single (outB P F)]
    · show f (List.ofFn (outB P F)) (P.run noO ⟨0, μ⟩ (outB P F)).trace = _
      rw [run_trace_det P hF μ (outB P F), if_pos rfl]
      rfl
    · intro y _ hy
      show f (List.ofFn y) (P.run noO ⟨0, μ⟩ y).trace = 0
      rw [run_trace_det P hF μ y, if_neg hy, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  next h =>
    rw [show (match decProg G0 (A.gen x) with | some P => progOut P | none => []) = [] from by
      rw [h]]
    show f [] (Matrix.of (fun _ _ => μ.trace) :
      Matrix (DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0)
        (DecCosetMoE.Bits 0 × DecCosetMoE.Bits 0) ℂ).trace = _
    rw [trace_unit, trace_mu]

open Classical in
theorem povm_det (A : QAlg G0) (x : Str) (o : Str) :
    A.povm noO x 0 (· = o) =
      if o = algOut A x then (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) else 0 := by
  ext a' a
  rw [QAlg.povm, Matrix.of_apply]
  refine Eq.trans (runSplit_det A x (Matrix.single a a' 1)
    (fun y c => @ite ℂ (y = o) (Classical.propDecidable (y = o)) c 0)
    (fun y => by split_ifs <;> rfl)) ?_
  have hsingle : (Matrix.single a a' (1:ℂ)) e0 e0 = 1 := by
    rw [Matrix.single_apply, if_pos ⟨bits0_eq a, bits0_eq a'⟩]
  by_cases h : o = algOut A x
  · rw [show (@ite ℂ (algOut A x = o) (Classical.propDecidable _) ((Matrix.single a a' (1:ℂ)) e0 e0) 0)
        = (Matrix.single a a' (1:ℂ)) e0 e0 from if_pos h.symm, hsingle,
      if_pos h, Matrix.one_apply, if_pos (by rw [bits0_eq a', bits0_eq a])]
  · rw [show (@ite ℂ (algOut A x = o) (Classical.propDecidable _) ((Matrix.single a a' (1:ℂ)) e0 e0) 0)
        = 0 from if_neg (fun hc => h hc.symm), if_neg h]
    rfl

open Classical in
theorem outDist_det (A : QAlg G0) (x : Str) : A.outDist noO x = Finsupp.single (algOut A x) 1 := by
  refine Eq.trans (runSplit_det A x 1 (fun (y : Str) (c : ℂ) => (Finsupp.single y c.re : FDist))
    (fun y => by simp)) ?_
  rw [show ((1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) e0 e0 = 1 from by
    rw [Matrix.one_apply, if_pos rfl]]
  simp

open Classical in
theorem expect_det (A : QAlg G0) (x : Str) (g : Str → ℝ) : A.expect noO x g = g (algOut A x) := by
  refine Eq.trans (runSplit_det A x 1 (fun (y : Str) (c : ℂ) => g y * c.re) (fun y => by simp)) ?_
  rw [show ((1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) e0 e0 = 1 from by
    rw [Matrix.one_apply, if_pos rfl]]
  simp

/-! ### Program descriptions are uniquely decodable -/

theorem encNat_ne_nil (a : ℕ) : encNat a ≠ [] := by
  cases a <;> simp [encNat, List.replicate_succ]

theorem encNat_prefix : ∀ (a b : ℕ) (r r' : Str), encNat a ++ r = encNat b ++ r' → a = b ∧ r = r'
  | 0, 0, r, r', h => by simpa [encNat] using h
  | 0, b+1, r, r', h => by simp [encNat, List.replicate_succ] at h
  | a+1, 0, r, r', h => by simp [encNat, List.replicate_succ] at h
  | a+1, b+1, r, r', h => by
      have h' : encNat a ++ r = encNat b ++ r' := by
        simpa [encNat, List.replicate_succ] using h
      obtain ⟨h1, h2⟩ := encNat_prefix a b r r' h'
      exact ⟨by omega, h2⟩

theorem encNat_inj {a b : ℕ} (h : encNat a = encNat b) : a = b :=
  (encNat_prefix a b [] [] (by simpa using h)).1

theorem encNatList_inj : ∀ l l' : List ℕ, (l.map encNat).flatten = (l'.map encNat).flatten → l = l'
  | [], [], _ => rfl
  | [], a' :: l', h => by
      simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (encNat_ne_nil a')
  | a :: l, [], h => by
      simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (encNat_ne_nil a)
  | a :: l, a' :: l', h => by
      simp only [List.map_cons, List.flatten_cons] at h
      obtain ⟨h1, h2⟩ := encNat_prefix a a' _ _ h
      rw [h1, encNatList_inj l l' h2]

/-- The natural numbers encoded by a gate occurrence. -/
def gnats {W : ℕ} : OGate G0 W → List ℕ
  | .gate g => [0, g.1.val] ++ List.ofFn (fun j => (g.2 j).val)
  | .query m w => [1, m] ++ List.ofFn (fun j => (w j).val)

theorem encOGate_eq {W : ℕ} (g : OGate G0 W) :
    encOGate g = ((gnats g).map encNat).flatten := by
  cases g with
  | gate g =>
    simp only [encOGate, encGate, gnats, List.map_cons, List.flatten_cons, List.map_append,
      List.flatten_append, List.map_nil, List.flatten_nil, List.append_nil, List.map_ofFn,
      List.append_assoc, Function.comp_def]
  | query m w =>
    simp only [encOGate, gnats, List.map_cons, List.flatten_cons, List.map_append,
      List.flatten_append, List.map_nil, List.flatten_nil, List.append_nil, List.map_ofFn,
      List.append_assoc, Function.comp_def]

/-- All the natural numbers encoded by a circuit description. -/
def cnats (C : OCirc G0) : List ℕ :=
  [C.nin, C.nanc, C.out.length] ++ C.out.map Fin.val ++ [C.gates.length] ++
    C.gates.flatMap gnats

theorem flatten_map_flatMap {α : Type} (f : α → List ℕ) (l : List α) :
    ((l.flatMap f).map encNat).flatten = (l.map (fun a => ((f a).map encNat).flatten)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, ih]

theorem oEncCirc_eq (C : OCirc G0) : oEncCirc C = ((cnats C).map encNat).flatten := by
  simp only [cnats, List.map_append, List.flatten_append, List.map_cons,
    List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil, List.map_map,
    List.append_assoc, Function.comp_def, flatten_map_flatMap]
  simp only [oEncCirc, List.append_assoc]
  congr 2
  congr 1
  congr 2
  exact congrArg List.flatten (List.map_congr_left (fun g _ => encOGate_eq g))

theorem gnats_ne_nil {W : ℕ} (g : OGate G0 W) : gnats g ≠ [] := by
  cases g <;> simp [gnats]

theorem gnats_inj {W : ℕ} : ∀ l l' : List (OGate G0 W),
    l.flatMap gnats = l'.flatMap gnats → l = l'
  | [], [], _ => rfl
  | [], g' :: l', h => by
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (gnats_ne_nil g')
  | g :: l, [], h => by
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (gnats_ne_nil g)
  | g :: l, g' :: l', h => by
      simp only [List.flatMap_cons] at h
      have hg : gnats g = gnats g' ∧ l.flatMap gnats = l'.flatMap gnats := by
        cases g with
        | gate a =>
          cases g' with
          | gate a' =>
            simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h
            obtain ⟨-, hi, hrest⟩ := h
            have hii : a.1 = a'.1 := Fin.ext hi
            have hlen : (List.ofFn (fun j => (a.2 j).val)).length =
                (List.ofFn (fun j => (a'.2 j).val)).length := by
              simp only [List.length_ofFn, hii]
            obtain ⟨hw, ht⟩ := List.append_inj hrest hlen
            refine ⟨?_, ht⟩
            simp only [gnats, hw, hi]
          | query m' w' =>
            simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h
            exact absurd h.1 (by norm_num)
        | query m w =>
          cases g' with
          | gate a' =>
            simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h
            exact absurd h.1 (by norm_num)
          | query m' w' =>
            simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h
            obtain ⟨-, hm, hrest⟩ := h
            subst hm
            have hlen : (List.ofFn (fun j => (w j).val)).length =
                (List.ofFn (fun j => (w' j).val)).length := by simp
            obtain ⟨hw, ht⟩ := List.append_inj hrest hlen
            refine ⟨?_, ht⟩
            simp only [gnats, hw]
      obtain ⟨h1, h2⟩ := hg
      rw [gnats_inj l l' h2]
      congr 1
      cases g with
      | gate a =>
        cases g' with
        | gate a' =>
          simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h1
          obtain ⟨-, hi, hw⟩ := h1
          have hii : a.1 = a'.1 := Fin.ext hi
          obtain ⟨i, w⟩ := a
          obtain ⟨i', w'⟩ := a'
          simp only at hii
          subst hii
          have : w = w' := by
            apply Function.Embedding.ext
            intro j
            have h3 := congrArg (fun L : List ℕ => L.getD j.val 0) hw
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h3
            refine Fin.ext ?_
            simpa [j.isLt] using h3
          rw [this]
        | query m' w' => simp [gnats] at h1
      | query m w =>
        cases g' with
        | gate a' => simp [gnats] at h1
        | query m' w' =>
          simp only [gnats, List.cons_append, List.nil_append, List.cons.injEq] at h1
          obtain ⟨-, hm, hw⟩ := h1
          subst hm
          have hww : w = w' := by
            apply Function.Embedding.ext
            intro j
            have h3 := congrArg (fun L : List ℕ => L.getD j.val 0) hw
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h3
            refine Fin.ext ?_
            simpa [j.isLt] using h3
          rw [hww]

theorem map_val_inj {n : ℕ} : ∀ l l' : List (Fin n), l.map Fin.val = l'.map Fin.val → l = l'
  | [], [], _ => rfl
  | [], a :: l', h => by simp at h
  | a :: l, [], h => by simp at h
  | a :: l, a' :: l', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Fin.ext h.1, map_val_inj l l' h.2]

theorem cnats_inj : ∀ C C' : OCirc G0, cnats C = cnats C' → C = C' := by
  rintro ⟨nin, nanc, gates, out, hnd⟩ ⟨nin', nanc', gates', out', hnd'⟩ h
  simp only [cnats, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1
  subst h2
  have hlen : (out.map Fin.val).length = (out'.map Fin.val).length := by
    simp only [List.length_map]; exact h3
  rw [List.append_assoc, List.append_assoc] at h4
  obtain ⟨ho, hrest⟩ := List.append_inj h4 hlen
  have houts : out = out' := map_val_inj out out' ho
  subst houts
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  have hg : gates = gates' := gnats_inj gates gates' hrest.2
  subst hg
  rfl

theorem oEncCirc_inj {C C' : OCirc G0} (h : oEncCirc C = oEncCirc C') : C = C' :=
  cnats_inj C C' (encNatList_inj _ _ (by rw [← oEncCirc_eq, ← oEncCirc_eq, h]))

/-! #### Tuple decoding -/

/-- One component of `tup`. -/
def encComp (u : Str) : Str := u.flatMap (fun b => [true, b]) ++ [false, false]

theorem encComp_prefix : ∀ (u u' : Str) (r r' : Str), encComp u ++ r = encComp u' ++ r' →
    u = u' ∧ r = r'
  | [], [], r, r', h => by simpa [encComp] using h
  | [], b :: u', r, r', h => by simp [encComp] at h
  | b :: u, [], r, r', h => by simp [encComp] at h
  | b :: u, b' :: u', r, r', h => by
      simp only [encComp, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := h
      have h' : encComp u ++ r = encComp u' ++ r' := by
        simpa [encComp, List.append_assoc] using h
      obtain ⟨h1, h2⟩ := encComp_prefix u u' r r' h'
      exact ⟨by rw [hb, h1], h2⟩

theorem tup_cons (u : Str) (l : List Str) : tup (u :: l) = encComp u ++ tup l := by
  simp [tup, encComp, List.flatMap_cons]

theorem tup_inj : ∀ (l l' : List Str), tup l = tup l' → l = l'
  | [], [], _ => rfl
  | [], u' :: l', h => by
      rw [tup_cons] at h
      simp [tup, encComp] at h
  | u :: l, [], h => by
      rw [tup_cons] at h
      simp [tup, encComp] at h
  | u :: l, u' :: l', h => by
      rw [tup_cons, tup_cons] at h
      obtain ⟨h1, h2⟩ := encComp_prefix u u' _ _ h
      rw [h1, tup_inj l l' h2]

theorem encProg_inj {P P' : Prog G0} (h : encProg P = encProg P') : P = P' := by
  obtain ⟨C, ncl, n1⟩ := P
  obtain ⟨C', ncl', n1'⟩ := P'
  have h2 := tup_inj _ _ h
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨hC, hncl, hn1⟩ := h2
  have h3 : C = C' := oEncCirc_inj hC
  subst h3
  rw [encNat_inj hncl, encNat_inj hn1]

open Classical in
theorem decProg_encProg (P : Prog G0) : decProg G0 (encProg P) = some P := by
  have hex : ∃ P' : Prog G0, encProg P' = encProg P := ⟨P, rfl⟩
  rw [decProg, dif_pos hex]
  exact congrArg some (encProg_inj hex.choose_spec)

open Classical in
theorem algOut_encProg (A : QAlg G0) (x : Str) (P : Prog G0) (h : A.gen x = encProg P) :
    algOut A x = progOut P := by
  rw [algOut, h, decProg_encProg]

/-! ### Concrete programs -/

theorem bmap_inj {α : Type} [DecidableEq α] {f g : α → α} (h : bmap f = bmap g) : f = g := by
  funext y
  have h1 := congrFun (congrFun h (f y)) y
  simp only [bmap, Matrix.of_apply, if_true, eq_self_iff_true] at h1
  by_cases hc : f y = g y
  · exact hc
  · rw [if_neg hc] at h1
    exact absurd h1 one_ne_zero

theorem progOut_eq (P : Prog G0)
    {F : DecCosetMoE.Bits (P.C.nin + P.C.nanc) → DecCosetMoE.Bits (P.C.nin + P.C.nanc)}
    (hF : oCircUnitary noO P.C = bmap F) : progOut P = List.ofFn (outB P F) := by
  have := bmap_inj ((oCircUnitary_bmap P.C).choose_spec.symm.trans hF)
  rw [progOut, this]

/-- The embedding of the single wire of an `X` gate. -/
def xw {W : ℕ} (c : Fin W) : Fin (ar 1) ↪ Fin W :=
  ⟨fun _ => c, fun a b _ => Fin.ext (by
    have ha : (a : ℕ) < 1 := a.isLt
    have hb : (b : ℕ) < 1 := b.isLt
    omega)⟩

/-- The `X` gate on wire `c`. -/
def xGate {W : ℕ} (c : Fin W) : OGate G0 W := OGate.gate ⟨(1 : Fin 3), xw c⟩

/-- Flip the bit on wire `c`. -/
def flip1 {W : ℕ} (c : Fin W) (y : DecCosetMoE.Bits W) : DecCosetMoE.Bits W :=
  Function.update y c (!(y c))

theorem ogate_x {W : ℕ} (c : Fin W) : ogateMat noO (xGate c) = bmap (flip1 c) := by
  show gateMat (G := G0) ⟨(1 : Fin 3), xw c⟩ = _
  rw [gateMat_bmap 1 (xw c)]
  refine bmap_congr (fun y => ?_)
  funext d
  by_cases hd : c = d
  · have hex : ∃ j, xw c j = d := ⟨⟨0, by norm_num [ar]⟩, hd⟩
    rw [liftMap, dif_pos hex]
    have : gf 1 (fun j => y (xw c j)) hex.choose = !(y c) := by
      show (if ((1 : Fin 3) : ℕ) = 1 then !(y (xw c hex.choose)) else _) = _
      rw [if_pos (show ((1 : Fin 3) : ℕ) = 1 from rfl)]
      rfl
    rw [this, flip1, ← hd, Function.update_self]
  · have hex : ¬ ∃ j, xw c j = d := fun ⟨j, hj⟩ => hd hj
    rw [liftMap, dif_neg hex, flip1, Function.update_of_ne (fun hc => hd hc.symm)]

/-- Apply the flips of a list of wires, in order. -/
def flipChain {W : ℕ} : List (Fin W) → DecCosetMoE.Bits W → DecCosetMoE.Bits W
  | [], y => y
  | c :: l, y => flipChain l (flip1 c y)

theorem foldl_flips {W : ℕ} (l : List (Fin W)) (f : DecCosetMoE.Bits W → DecCosetMoE.Bits W) :
    (l.map xGate).foldl (fun U g => ogateMat noO g * U) (bmap f) =
      bmap (fun y => flipChain l (f y)) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons, List.foldl_cons, ogate_x, bmap_mul, ih]
    rfl

/-- The circuit on `n` wires with `X` gates at the listed positions, all wires measured. -/
def pcirc (n : ℕ) (l : List (Fin n)) : OCirc G0 where
  nin := n
  nanc := 0
  gates := l.map xGate
  out := List.finRange (n + 0)
  out_nodup := List.nodup_finRange _

/-- The program of `pcirc`: every wire is a classical output wire. -/
def pprog (n : ℕ) (l : List (Fin n)) : Prog G0 := ⟨pcirc n l, n, 0⟩

theorem pcirc_unitary (n : ℕ) (l : List (Fin n)) :
    oCircUnitary noO (pcirc n l) = bmap (fun y => flipChain l y) := by
  have h1 := foldl_flips (W := n + 0) l id
  rw [bmap_id] at h1
  exact h1

theorem progOut_pprog (n : ℕ) (l : List (Fin n)) :
    progOut (pprog n l) =
      List.ofFn (fun i : Fin (pprog n l).k =>
        flipChain l (z0 (n + 0)) ((pcirc n l).out.get ⟨i.val, lt_of_lt_of_le i.isLt (k_le_L _)⟩)) :=
  progOut_eq (pprog n l) (pcirc_unitary n l)

/-- `A`'s classical output: the four one-bit messages `0, 1, 0, 1`. -/
def y0 : Str := tup [[false], [true], [false], [true]]

theorem y0_eq : y0 = [true, false, false, false, true, true, false, false,
    true, false, false, false, true, true, false, false] := by decide

/-- The program of the adversary `A`. -/
def progA : Prog G0 := pprog 16 [0, 4, 5, 8, 12, 13]

theorem progOut_A : progOut progA = y0 := by
  rw [progA, progOut_pprog, y0_eq]
  decide

/-- The program printing `[true]`. -/
def progT : Prog G0 := pprog 1 [0]
/-- The program printing `[false]`. -/
def progF : Prog G0 := pprog 1 []
/-- The program with no output. -/
def progE : Prog G0 := pprog 0 []

theorem progOut_T : progOut progT = [true] := by
  rw [progT, progOut_pprog]; decide

theorem progOut_F : progOut progF = [false] := by
  rw [progF, progOut_pprog]; decide

theorem progOut_E : progOut progE = [] := by
  rw [progE, progOut_pprog]; decide

/-! ### The algorithms -/

/-- The algorithm that ignores its input and runs the fixed program `P`. -/
noncomputable def algOf (P : Prog G0) : QAlg G0 where
  gen := fun _ => encProg P
  gen_poly := ⟨(OAI.MetricKMedian.Binary.PolyProgram.constant id id (encProg P)).stock⟩

theorem algOut_algOf (P : Prog G0) (x : Str) : algOut (algOf P) x = progOut P :=
  algOut_encProg _ _ P rfl

/-- The parity of the number of `1` bits. -/
def par' (x : Str) : Bool := x.foldl xor false

theorem foldl_xor (q : Bool) : ∀ x : Str, x.foldl xor q = xor q (par' x)
  | [] => by simp [par']
  | b :: x => by
      simp only [List.foldl_cons, par']
      rw [foldl_xor (xor q b) x, foldl_xor (xor false b) x]
      cases q <;> cases b <;> simp [Bool.xor_assoc]

theorem par'_append (x y : Str) : par' (x ++ y) = xor (par' x) (par' y) := by
  rw [par', List.foldl_append, foldl_xor]
  rfl

/-- The transducer computing the generator of the parity algorithm. -/
def parT : OAI.MetricKMedian.Binary.Transducer where
  Q := Bool
  initial := false
  next q b := (xor q b, [])
  finish q := if q then encProg progF else encProg progT

theorem parT_run : ∀ (q : Bool) (x : Str),
    parT.run q x = if x.foldl xor q then encProg progF else encProg progT
  | q, [] => rfl
  | q, b :: x => by
      show [] ++ parT.run (xor q b) x = _
      rw [List.nil_append, parT_run (xor q b) x]
      rfl

/-- The algorithm that outputs `[1]` when its input has an even number of `1`s, else `[0]`. -/
noncomputable def Par : QAlg G0 where
  gen := parT.run parT.initial
  gen_poly := ⟨parT.program.stock⟩

theorem algOut_Par (x : Str) : algOut Par x = if par' x then [false] else [true] := by
  have hgen : Par.gen x = if par' x then encProg progF else encProg progT := by
    show parT.run false x = _
    rw [parT_run, foldl_xor, Bool.false_xor]
  by_cases h : par' x
  · rw [algOut_encProg Par x progF (by rw [hgen, if_pos h]), progOut_F, if_pos h]
  · rw [algOut_encProg Par x progT (by rw [hgen, if_neg h]), progOut_T, if_neg h]

/-! ### Parity of the relevant inputs -/

theorem tup_nil : tup ([] : List Str) = [] := rfl

theorem tup2 (a b : Str) : tup [a, b] = encComp a ++ encComp b := by
  rw [tup_cons, tup_cons, tup_nil, List.append_nil]

theorem tup3 (a b c : Str) : tup [a, b, c] = encComp a ++ (encComp b ++ encComp c) := by
  rw [tup_cons, tup_cons, tup_cons, tup_nil, List.append_nil]

theorem par'_unary : ∀ n : ℕ, par' (encComp (unary n)) = false
  | 0 => by decide
  | n + 1 => by
      have h : encComp (unary (n + 1)) = [true, true] ++ encComp (unary n) := by
        simp [encComp, unary, List.replicate_succ, List.flatMap_cons]
      rw [h, par'_append, par'_unary n]
      decide

theorem par'_bit (b : Bool) : par' (encComp [b]) = !b := by
  cases b <;> decide

theorem par'_nil : par' (encComp []) = false := by decide

theorem par'_y0 : par' (encComp y0) = false := by
  rw [y0_eq]; decide

theorem algOut_Par_enc (lam : ℕ) (b : Bool) :
    algOut Par (tup [unary lam, [], [b]]) = [b] := by
  rw [algOut_Par, tup3, par'_append, par'_append, par'_unary, par'_nil, par'_bit]
  cases b <;> simp

theorem algOut_Par_dec (lam : ℕ) (b : Bool) : algOut Par (tup [unary lam, [b]]) = [b] := by
  rw [algOut_Par, tup2, par'_append, par'_unary, par'_bit]
  cases b <;> simp

theorem algOut_Par_recv (lam : ℕ) (b : Bool) :
    algOut Par (tup [unary lam, y0, [b]]) = [b] := by
  rw [algOut_Par, tup3, par'_append, par'_append, par'_unary, par'_y0, par'_bit]
  cases b <;> simp

/-! ### The scheme -/

theorem z0_e0 : z0 0 = e0 := bits0_eq _

theorem single_e0 : Matrix.single e0 e0 (1 : ℂ) = (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) := by
  ext a b
  rw [Matrix.single_apply, Matrix.one_apply, if_pos ⟨(bits0_eq a).symm, (bits0_eq b).symm⟩,
    if_pos (by rw [bits0_eq a, bits0_eq b])]

theorem trace_one_bits0 : (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ).trace = 1 := by
  rw [trace_mu, Matrix.one_apply, if_pos rfl]

theorem fit_bits0 (μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) :
    (fit μ : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) = μ := by
  rw [fit_zero, z0_e0, single_e0]
  ext a b
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, if_pos (by rw [bits0_eq a, bits0_eq b]),
    mul_one, bits0_eq a, bits0_eq b]

/-- The counterexample scheme: one-bit messages, no quantum key, ciphertext = message. -/
noncomputable def S0 : SDEScheme where
  msgLen := fun _ => 1
  skLen := fun _ => 0
  gen := fun _ => Finsupp.single [] 1
  enc := fun lam pk m => Par.outDist noO (tup [unary lam, pk, m])
  dec := fun lam ct => Finsupp.single (algOut Par (tup [unary lam, ct])) 1

theorem S0_skLen (lam : ℕ) : S0.skLen lam = 0 := rfl
theorem S0_msgLen (lam : ℕ) : S0.msgLen lam = 1 := rfl

theorem S0_enc (lam : ℕ) (pk m : Str) :
    S0.enc lam pk m = Finsupp.single (algOut Par (tup [unary lam, pk, m])) 1 :=
  outDist_det Par _

theorem S0_valid : S0.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam pk
    show ((Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) pk).PosSemidef
    rw [Finsupp.single_apply]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · intro lam
    show (Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).sum
      (fun _ ρ => ρ.trace) = 1
    rw [Finsupp.sum_single_index (by simp), trace_one_bits0]
  · intro lam pk m
    rw [S0_enc]
    constructor
    · intro s
      rw [Finsupp.single_apply]
      split_ifs
      · norm_num
      · exact le_refl 0
    · rw [Finsupp.sum_single_index rfl]
  · intro lam ct m'
    show ((Finsupp.single (algOut Par (tup [unary lam, ct]))
      (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) m').PosSemidef
    rw [Finsupp.single_apply]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · intro lam ct
    show (Finsupp.single (algOut Par (tup [unary lam, ct]))
      (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).sum (fun _ E => E) = 1
    rw [Finsupp.sum_single_index rfl]

theorem negligible_zero : Negligible (fun _ : ℕ => (0 : ℝ)) := by
  refine ⟨fun n => le_refl 0, fun c hc => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  positivity

instance uniqueR1 : Unique (DecCosetMoE.Bits progE.r1) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueR2 : Unique (DecCosetMoE.Bits progE.r2) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueK : Unique (DecCosetMoE.Bits progE.k) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueOut : Unique (Fin progE.C.out.length → Bool) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueNin : Unique (DecCosetMoE.Bits progE.C.nin) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))

theorem run_progE (a b : DecCosetMoE.Bits progE.r1) (c : DecCosetMoE.Bits progE.r2) :
    (progE.run noO QSt.unit e0) (a, c) (b, c) = 1 := by
  have hF : oCircUnitary noO progE.C = bmap (fun y => flipChain [] y) := pcirc_unitary 0 []
  show (ochan noO progE.C (fit QSt.unit.mat))
    (join3 progE.L_eq e0 a c) (join3 progE.L_eq e0 b c) = 1
  have hfitu : (fit (QSt.unit.mat) : Matrix (DecCosetMoE.Bits progE.C.nin)
      (DecCosetMoE.Bits progE.C.nin) ℂ) =
      Matrix.single (z0 progE.C.nin) (z0 progE.C.nin) (1:ℂ) := by
    have h := fit_zero (m := progE.C.nin) (QSt.unit.mat)
    rw [show ((QSt.unit.mat : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) e0 e0) = 1 from by
      show (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) e0 e0 = 1
      rw [Matrix.one_apply, if_pos rfl], one_smul] at h
    exact h
  rw [hfitu, ochan_basis progE.C hF, Matrix.single_apply,
    if_pos ⟨Subsingleton.elim (α := Fin progE.C.out.length → Bool) _ _,
      Subsingleton.elim (α := Fin progE.C.out.length → Bool) _ _⟩]

theorem lmat_progE :
    ((⟨progE.r1, progE.r2, progE.run noO QSt.unit e0⟩ : BiSt)).lmat =
      (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) := by
  ext a b
  show (∑ c : DecCosetMoE.Bits progE.r2, (progE.run noO QSt.unit e0) (a, c) (b, c)) = _
  rw [Fintype.sum_unique (ι := DecCosetMoE.Bits progE.r2), run_progE,
    Subsingleton.elim (α := DecCosetMoE.Bits progE.r1) b a]
  exact (Matrix.one_apply_eq (α := ℂ) a).symm

theorem gen_cond (lam : ℕ) (g : Str → Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) :
    (algOf progE).runSplit noO (unary lam) QSt.unit (fun y σ => reTr (g y * fit σ.lmat)) =
      (Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).sum
        (fun pk ρ => reTr (g pk * ρ)) := by
  have hdec : decProg G0 ((algOf progE).gen (unary lam)) = some progE := decProg_encProg progE
  rw [show ((Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).sum
      (fun pk ρ => reTr (g pk * ρ))) = reTr (g [] * 1) from
    Finsupp.sum_single_index (show reTr (g [] *
      (0 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) = 0 by simp [reTr])]
  unfold QAlg.runSplit
  rw [hdec]
  show (∑ y : DecCosetMoE.Bits 0,
      reTr (g (List.ofFn y) * fit (⟨progE.r1, progE.r2, progE.run noO QSt.unit y⟩ : BiSt).lmat)) = _
  rw [Finset.sum_eq_single (e0 : DecCosetMoE.Bits progE.k)]
  · refine congrArg reTr ?_
    congr 1
    rw [lmat_progE]
    exact fit_bits0 1
  · intro y _ hy; exact absurd (bits0_eq y) hy
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dec_cond (lam : ℕ) (ct m' : Str) :
    Par.povm noO (tup [unary lam, ct]) 0 (· = m') =
      (Finsupp.single (algOut Par (tup [unary lam, ct]))
        (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) m' := by
  rw [povm_det, Finsupp.single_apply]
  by_cases h : m' = algOut Par (tup [unary lam, ct])
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hc => h hc.symm)]

theorem enc_cond (lam : ℕ) (pk m : Str) (gg : Str → ℝ) :
    Par.expect noO (tup [unary lam, pk, m]) gg =
      FDist.exp (Finsupp.single (algOut Par (tup [unary lam, pk, m])) (1 : ℝ)) gg := by
  rw [expect_det]
  show _ = Finsupp.sum (Finsupp.single (algOut Par (tup [unary lam, pk, m])) (1 : ℝ))
    (fun s p => p * gg s)
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem gen_cond' (lam : ℕ)
    (g : Str → Matrix (DecCosetMoE.Bits (S0.skLen lam)) (DecCosetMoE.Bits (S0.skLen lam)) ℂ) :
    (algOf progE).runSplit noO (unary lam) QSt.unit (fun y σ => reTr (g y * fit σ.lmat)) =
      (S0.gen lam).sum (fun pk ρ => reTr (g pk * ρ)) := gen_cond lam g

theorem enc_cond' (lam : ℕ) (pk m : Str) (gg : Str → ℝ) :
    Par.expect noO (tup [unary lam, pk, m]) gg = (S0.enc lam pk m).exp gg := by
  rw [S0_enc]
  exact enc_cond lam pk m gg

theorem dec_cond' (lam : ℕ) (ct m' : Str) :
    Par.povm noO (tup [unary lam, ct]) (S0.skLen lam) (· = m') = (S0.dec lam ct) m' :=
  dec_cond lam ct m'

theorem S0_efficient : S0.Efficient G0 := by
  refine ⟨algOf progE, Par, Par, fun _ => 0, negligible_zero, ?_, ?_, ?_⟩
  · intro lam g hg
    rw [gen_cond' lam g, sub_self, abs_zero]
  · intro lam pk m gg hgg
    rw [enc_cond' lam pk m gg, sub_self, abs_zero]
  · intro lam ct m'
    exact dec_cond' lam ct m'

theorem corr_one (lam : ℕ) (b : Bool) : S0.corrProb lam [b] = 1 := by
  have hdec : (Finsupp.single (algOut Par (tup [unary lam, [b]]))
      (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) [b] = 1 := by
    rw [algOut_Par_dec, Finsupp.single_apply, if_pos rfl]
  have hinner : ∀ sk : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ,
      (Par.outDist noO (tup [unary lam, [], [b]])).exp
        (fun ct => reTr ((Finsupp.single (algOut Par (tup [unary lam, ct]))
          (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) [b] * sk)) = reTr sk := by
    intro sk
    rw [outDist_det, algOut_Par_enc]
    show Finsupp.sum (Finsupp.single [b] (1:ℝ))
      (fun s p => p * reTr ((Finsupp.single (algOut Par (tup [unary lam, s]))
        (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) [b] * sk)) = _
    rw [Finsupp.sum_single_index (by simp), one_mul, hdec, Matrix.one_mul]
  show (Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).sum
    (fun pk sk => (Par.outDist noO (tup [unary lam, pk, [b]])).exp
      (fun ct => reTr ((Finsupp.single (algOut Par (tup [unary lam, ct]))
        (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) [b] * sk))) = 1
  rw [Finsupp.sum_single_index (by rw [hinner]; simp [reTr]), hinner, reTr, trace_one_bits0]
  norm_num

theorem S0_correct : S0.Correct := by
  intro mf hmf
  refine ⟨fun _ => 0, negligible_zero, fun lam => ?_⟩
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (hmf lam)
  rw [hb, corr_one]
  norm_num

theorem S0_isSDE : S0.IsSDE G0 := ⟨S0_valid, S0_efficient, S0_correct⟩

/-! ### The threshold projector of the identity -/

theorem projGE_one (κ : ℝ) (hκ : κ ≤ 1) :
    projGE (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) κ = 1 := by
  have hH : (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ).IsHermitian :=
    Matrix.isHermitian_one
  have hsub : ∀ a b : DecCosetMoE.Bits 0, a = b := fun a b => by rw [bits0_eq a, bits0_eq b]
  rw [projGE, specProj, dif_pos hH]
  rw [Finset.sum_eq_single (default : DecCosetMoE.Bits 0)]
  · set i0 : DecCosetMoE.Bits 0 := default with hi0
    set v : DecCosetMoE.Bits 0 → ℂ := fun j => (hH.eigenvectorBasis i0) j with hv
    have hnorm : ‖(hH.eigenvectorBasis i0 : EuclideanSpace ℂ (DecCosetMoE.Bits 0))‖ = 1 :=
      hH.eigenvectorBasis.orthonormal.1 i0
    have hsq : Complex.normSq (v i0) = 1 := by
      rw [EuclideanSpace.norm_eq] at hnorm
      have h3 := congrArg (fun t : ℝ => t ^ 2) hnorm
      simp only [one_pow] at h3
      rw [Real.sq_sqrt (by positivity)] at h3
      rw [Finset.sum_eq_single i0] at h3
      · rw [hv, Complex.normSq_eq_norm_sq]; exact h3
      · intro b _ hb; exact absurd (hsub b i0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have heig : hH.eigenvalues i0 = 1 := by
      rw [Matrix.IsHermitian.eigenvalues_eq, Matrix.one_mulVec, dotProduct]
      rw [Finset.sum_eq_single i0]
      · simp only [Pi.star_apply, RCLike.star_def]
        rw [← Complex.normSq_eq_conj_mul_self]
        show (Complex.normSq (v i0) : ℂ).re = 1
        rw [Complex.ofReal_re]
        exact hsq
      · intro b _ hb; exact absurd (hsub b i0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have hket : ketbra (fun j => (hH.eigenvectorBasis i0) j) =
        (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) := by
      ext a b
      rw [ketbra, Matrix.of_apply, Matrix.one_apply, if_pos (hsub a b), hsub a i0, hsub b i0]
      show v i0 * star (v i0) = 1
      rw [show star (v i0) = (starRingEnd ℂ) (v i0) from rfl, Complex.mul_conj]
      exact_mod_cast hsq
    split_ifs with hcase
    · exact hket
    · exact absurd (by rw [heig]; exact hκ) hcase
  · intro b _ hb; exact absurd (hsub b default) hb
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### No admissible sampler exists over `G₀` -/

theorem one_ne_zero_bits0 :
    (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h e0) e0
  rw [Matrix.one_apply, if_pos rfl] at this
  exact one_ne_zero this

theorem exp_single_indicator (s : Str) (p : Str → Prop) [DecidablePred p] :
    FDist.exp (Finsupp.single s (1:ℝ)) (fun o => if p o then 1 else 0) = if p s then 1 else 0 := by
  show Finsupp.sum (Finsupp.single s (1:ℝ)) (fun t q => q * (if p t then 1 else 0)) = _
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem no_sampler (Samp : QAlg G0) : ¬ AdmissibleSampler S0 Samp := by
  intro h
  have hpk : ([] : Str) ∈ (S0.gen 0).support := by
    show [] ∈ (Finsupp.single [] (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).support
    rw [Finsupp.support_single_ne_zero _ one_ne_zero_bits0]
    exact Finset.mem_singleton_self _
  have h2 := (h 0 [] hpk).2
  have hf := h2 false
  have ht := h2 true
  rw [outDist_det, exp_single_indicator] at hf ht
  by_cases hc : algOut Samp (tup [unary 0, [], bstr true]) = bstr false
  · rw [if_pos hc] at hf; norm_num at hf
  · rw [if_neg hc] at hf; norm_num at hf

/-- `SDE-CORR` security holds vacuously over `G₀`. -/
theorem S0_corrSecure : SDECorrSecure G0 S0 := by
  intro Samp hSamp
  exact absurd hSamp (no_sampler Samp)

/-! ### The strong-CPA attack -/

theorem untuple_tup (l : List Str) : untuple (tup l) = some l := by
  rw [untuple, dif_pos ⟨l, rfl⟩]
  exact congrArg some (tup_inj _ _ (Exists.choose_spec (⟨l, rfl⟩ : ∃ l', tup l' = tup l)))

theorem comp_y0 (j : ℕ) (hj : j < 4) :
    comp y0 j = if j % 2 = 0 then [false] else [true] := by
  rw [comp, y0, untuple_tup]
  interval_cases j <;> rfl

/-- The adversary: outputs the four messages `0, 1, 0, 1` and no quantum registers. -/
noncomputable def Aadv : QAlg G0 := algOf progA

theorem cpaOp_eq (lam : ℕ) (m0 m1 : Str) (hm0 : m0 = [false]) (hm1 : m1 = [true]) :
    cpaOp S0 Par lam [] y0 m0 m1 0 = 1 := by
  have hb : ∀ b : Bool, (S0.enc lam [] (pick m0 m1 b)).mexp
      (fun ct => rpovm Par lam y0 ct (bstr b) 0) =
      (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) := by
    intro b
    have hpick : pick m0 m1 b = [b] := by cases b <;> simp [pick, hm0, hm1]
    rw [hpick, S0_enc, algOut_Par_enc, FDist.mexp, Finsupp.sum_single_index (by simp)]
    rw [show ((1:ℝ) : ℂ) • (rpovm Par lam y0 [b] (bstr b) 0) = rpovm Par lam y0 [b] (bstr b) 0 from by
      norm_num]
    show Par.povm noO (tup [unary lam, y0, [b]]) 0 (· = bstr b) = 1
    rw [povm_det, algOut_Par_recv, if_pos (show bstr b = [b] from rfl)]
  rw [cpaOp, Fintype.sum_bool, hb false, hb true, ← add_smul]
  norm_num

theorem mat_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (M : Matrix ι ι ℂ) :
    M = M.trace • 1 := by
  ext a b
  rw [Matrix.smul_apply, Matrix.one_apply, if_pos (Subsingleton.elim a b), smul_eq_mul, mul_one,
    Matrix.trace, Finset.sum_eq_single (default : ι)]
  · rw [Matrix.diag_apply, Subsingleton.elim a default, Subsingleton.elim b default]
  · intro c _ hc; exact absurd (Subsingleton.elim c default) hc
  · intro hh; exact absurd (Finset.mem_univ _) hh

noncomputable def Fc :
    DecCosetMoE.Bits (progA.C.nin + progA.C.nanc) → DecCosetMoE.Bits (progA.C.nin + progA.C.nanc) :=
  (oCircUnitary_bmap progA.C).choose

theorem hFc : oCircUnitary noO progA.C = bmap Fc := (oCircUnitary_bmap progA.C).choose_spec

theorem outA : List.ofFn (outB progA Fc) = y0 := progOut_A

instance uniqueAr1 : Unique (DecCosetMoE.Bits progA.r1) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueAr2 : Unique (DecCosetMoE.Bits progA.r2) :=
  (inferInstance : Unique (DecCosetMoE.Bits 0))
instance uniqueApair : Unique (DecCosetMoE.Bits progA.r1 × DecCosetMoE.Bits progA.r2) :=
  ⟨⟨default, default⟩, fun p => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

theorem jointAcc_progA (y : DecCosetMoE.Bits progA.k)
    (MB MC : (n : ℕ) → Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ)
    (hB : MB progA.r1 = 1) (hC : MC progA.r2 = 1) :
    jointAcc ⟨progA.r1, progA.r2, progA.run noO ⟨0, 1⟩ y⟩ MB MC =
      if y = outB progA Fc then 1 else 0 := by
  have htr := run_trace_det progA hFc 1 y
  rw [show ((1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) e0 e0 = 1 from by
    rw [Matrix.one_apply, if_pos rfl]] at htr
  rw [jointAcc]
  show reTr ((MB progA.r1 ⊗ₖ MC progA.r2) * (progA.run noO ⟨0, 1⟩ y)) = _
  rw [hB, hC, Matrix.one_kronecker_one, Matrix.one_mul, reTr, htr]
  by_cases h : y = outB progA Fc
  · rw [if_pos h, if_pos h]; norm_num
  · rw [if_neg h, if_neg h]; norm_num

theorem attack_win (lam : ℕ) : strongCpaWin S0 Aadv Par Par (fun _ => 1 / 2) lam = 1 := by
  have hdecA : decProg G0 (Aadv.gen (tup [unary lam, []])) = some progA := decProg_encProg progA
  have hcpa : ∀ n : ℕ, n = progA.r1 ∨ n = progA.r2 →
      projGE (cpaOp S0 Par lam [] y0 (comp y0 0) (comp y0 1) n) (1 / 2 + 1 / 2) = 1 := by
    intro n hn
    have hn0 : n = 0 := by rcases hn with h | h <;> rw [h] <;> rfl
    subst hn0
    rw [cpaOp_eq lam _ _ (comp_y0 0 (by norm_num)) (comp_y0 1 (by norm_num))]
    exact projGE_one _ (by norm_num)
  have hcpa' : ∀ n : ℕ, n = progA.r1 ∨ n = progA.r2 →
      projGE (cpaOp S0 Par lam [] y0 (comp y0 2) (comp y0 3) n) (1 / 2 + 1 / 2) = 1 := by
    intro n hn
    have hn0 : n = 0 := by rcases hn with h | h <;> rw [h] <;> rfl
    subst hn0
    rw [cpaOp_eq lam _ _ (comp_y0 2 (by norm_num)) (comp_y0 3 (by norm_num))]
    exact projGE_one _ (by norm_num)
  unfold strongCpaWin sdeSplit
  rw [show S0.gen lam = Finsupp.single [] 1 from rfl, Finsupp.sum]
  rw [show (Finsupp.single ([] : Str)
      (1 : Matrix (DecCosetMoE.Bits (S0.skLen lam)) (DecCosetMoE.Bits (S0.skLen lam)) ℂ)).support
      = {[]} from Finsupp.support_single_ne_zero _ one_ne_zero_bits0]
  rw [Finset.sum_singleton, Finsupp.single_eq_same]
  unfold QAlg.runSplit
  rw [hdecA]
  classical
  show (∑ y : DecCosetMoE.Bits progA.k,
      (if ∀ j < 4, S0.IsMsg lam (comp (List.ofFn y) j) then
        jointAcc (⟨progA.r1, progA.r2, progA.run noO ⟨0, 1⟩ y⟩ : BiSt)
          (fun n => projGE (cpaOp S0 Par lam [] (List.ofFn y)
            (comp (List.ofFn y) 0) (comp (List.ofFn y) 1) n) (1 / 2 + 1 / 2))
          (fun n => projGE (cpaOp S0 Par lam [] (List.ofFn y)
            (comp (List.ofFn y) 2) (comp (List.ofFn y) 3) n) (1 / 2 + 1 / 2))
      else 0)) = 1
  rw [Finset.sum_eq_single (outB progA Fc)]
  · rw [outA]
    rw [if_pos (by
      intro j hj
      show (comp y0 j).length = 1
      interval_cases j <;> rw [comp_y0 _ (by norm_num)] <;> norm_num)]
    rw [jointAcc_progA (outB progA Fc) _ _ (hcpa progA.r1 (Or.inl rfl))
      (hcpa' progA.r2 (Or.inr rfl)), if_pos rfl]
  · intro y _ hy
    by_cases hcond : ∀ j < 4, S0.IsMsg lam (comp (List.ofFn y) j)
    · rw [if_pos hcond]
      by_cases hy0 : List.ofFn y = y0
      · rw [hy0, jointAcc_progA y _ _ (hcpa progA.r1 (Or.inl rfl)) (hcpa' progA.r2 (Or.inr rfl)),
          if_neg hy]
      · have htr := run_trace_det progA hFc 1 y
        rw [if_neg hy] at htr
        rw [jointAcc]
        show reTr ((_ ⊗ₖ _) * (progA.run noO ⟨0, 1⟩ y)) = 0
        rw [show progA.run noO ⟨0, 1⟩ y = 0 from by
          rw [mat_eq_trace (progA.run noO ⟨0, 1⟩ y), htr, zero_smul]]
        rw [Matrix.mul_zero, reTr, Matrix.trace_zero]
        rfl
    · rw [if_neg hcond]
  · intro h; exact absurd (Finset.mem_univ _) h

end D14


namespace D14

/-! ### Trace preservation for `G₀` circuits -/

/-- The fitted basis string. -/
def fitF (m : ℕ) {n : ℕ} (a : DecCosetMoE.Bits n) : DecCosetMoE.Bits m :=
  fun j => if h : j.val < n then a ⟨j.val, h⟩ else false

open Classical in
theorem fit_trace {n m : ℕ} (ρ : Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    (fit ρ : Matrix (DecCosetMoE.Bits m) (DecCosetMoE.Bits m) ℂ).trace = ρ.trace := by
  have key : ∀ (a a' : DecCosetMoE.Bits n) (b : DecCosetMoE.Bits m),
      ((∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j ∧ a' i = b j) ∧
        (∀ i : Fin n, m ≤ i.val → a i = a' i) ∧
        (∀ j : Fin m, n ≤ j.val → b j = false ∧ b j = false)) ↔ (a' = a ∧ b = fitF m a) := by
    intro a a' b
    constructor
    · rintro ⟨h1, h2, h3⟩
      constructor
      · funext i
        by_cases hi : m ≤ i.val
        · exact (h2 i hi).symm
        · have := h1 i ⟨i.val, by omega⟩ rfl
          exact this.2.trans this.1.symm
      · funext j
        simp only [fitF]
        split_ifs with hj
        · exact (h1 ⟨j.val, hj⟩ j rfl).1.symm
        · exact (h3 j (by omega)).1
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun i j hij => ?_, fun i _ => rfl, fun j hj => ?_⟩
      · have hj : j.val < n := hij ▸ i.isLt
        simp only [fitF, dif_pos hj]
        have : (⟨j.val, hj⟩ : Fin n) = i := Fin.ext hij.symm
        rw [this]; exact ⟨rfl, rfl⟩
      · simp [fitF, show ¬ j.val < n by omega]
  simp only [Matrix.trace, Matrix.diag, fit, Matrix.of_apply]
  have : ∀ b : DecCosetMoE.Bits m, (∑ a : DecCosetMoE.Bits n, ∑ a' : DecCosetMoE.Bits n,
      if ((∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j ∧ a' i = b j) ∧
        (∀ i : Fin n, m ≤ i.val → a i = a' i) ∧
        (∀ j : Fin m, n ≤ j.val → b j = false ∧ b j = false)) then ρ a a' else 0) =
      ∑ a : DecCosetMoE.Bits n, if b = fitF m a then ρ a a else 0 := by
    intro b
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp_rw [key a _ b]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_ite_eq']
  simp


open Classical in
theorem ochan_traceG (C : OCirc G0) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ)
    (hU : (oCircUnitary noO C)ᴴ * oCircUnitary noO C = 1)
    (hI : (oInMat C)ᴴ * oInMat C = 1) :
    (ochan noO C τ).trace = τ.trace := by
  have hVV : (oCircUnitary noO C * oInMat C)ᴴ * (oCircUnitary noO C * oInMat C) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (oCircUnitary noO C)ᴴ,
      hU, Matrix.one_mul, hI]
  have hσ : (oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ).trace =
      τ.trace := by
    rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
  rw [← hσ]
  simp only [Matrix.trace, Matrix.diag, ochan, Matrix.of_apply]
  set σ := oCircUnitary noO C * oInMat C * τ * (oCircUnitary noO C * oInMat C)ᴴ
  have key : ∀ (z : Fin C.out.length → Bool) (y y' : Fin (C.nin + C.nanc) → Bool),
      ((fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z ∧
        ∀ a, a ∉ C.out → y a = y' a) ↔ (y' = y ∧ (fun j => y (C.out.get j)) = z) := by
    intro z y y'
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1⟩
      funext a
      by_cases ha : a ∈ C.out
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
        have e1 := congrFun h1 j
        have e2 := congrFun h2 j
        rw [e1, e2]
      · exact (h3 a ha).symm
    · rintro ⟨rfl, h⟩; exact ⟨h, h, fun _ _ => rfl⟩
  have : ∀ z : Fin C.out.length → Bool, (∑ y, ∑ y',
      if ((fun j => y (C.out.get j)) = z ∧ (fun j => y' (C.out.get j)) = z ∧
        ∀ a, a ∉ C.out → y a = y' a) then σ y y' else 0) =
      ∑ y, if (fun j => y (C.out.get j)) = z then σ y y else 0 := by
    intro z
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp_rw [key z y]
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

theorem bmap_adj_mul2 {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Injective f) :
    (bmap f)ᴴ * bmap f = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bmap, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos rfl]
    by_cases h : y = y'
    · subst h; simp
    · rw [if_neg (fun hc => h (hf hc)), if_neg h]
      simp
  · intro z _ hz; rw [if_neg (fun hc => hz hc)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem liftMap_invol {W a : ℕ} (w : Fin a ↪ Fin W) (τ : (Fin a → Bool) → (Fin a → Bool))
    (hτ : ∀ y, τ (τ y) = y) (y : Fin W → Bool) : liftMap w τ (liftMap w τ y) = y := by
  funext c
  by_cases hc : ∃ j, w j = c
  · have hrange : ∀ j, liftMap w τ y (w j) = τ (fun j' => y (w j')) j := by
      intro j
      have hex : ∃ j', w j' = w j := ⟨j, rfl⟩
      have hch : hex.choose = j := w.injective hex.choose_spec
      show (if h : ∃ j', w j' = w j then τ (fun j' => y (w j')) h.choose else y (w j)) = _
      rw [dif_pos hex, hch]
    show (if h : ∃ j, w j = c then τ (fun j => liftMap w τ y (w j)) h.choose else liftMap w τ y c) = y c
    rw [dif_pos hc]
    rw [show (fun j => liftMap w τ y (w j)) = τ (fun j' => y (w j')) from funext hrange, hτ]
    exact congrArg y hc.choose_spec
  · show (if h : ∃ j, w j = c then _ else liftMap w τ y c) = y c
    rw [dif_neg hc]
    show (if h : ∃ j, w j = c then _ else y c) = y c
    rw [dif_neg hc]

theorem ogateMat_bmap_inj {W : ℕ} (g : OGate G0 W) :
    ∃ f : (Fin W → Bool) → Fin W → Bool, (∀ y, f (f y) = y) ∧ ogateMat noO g = bmap f := by
  cases g with
  | gate g =>
    exact ⟨liftMap g.2 (gf g.1), liftMap_invol g.2 (gf g.1) (gf_invol g.1), gateMat_bmap g.1 g.2⟩
  | query m w =>
    refine ⟨id, fun y => rfl, ?_⟩
    rw [bmap_id]
    show queryMat noO w = 1
    ext y y'
    simp only [queryMat, noO, Bool.xor_false, Matrix.of_apply, Matrix.one_apply]
    by_cases h : y = y'
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      apply h; funext c
      by_cases hc : c ∈ Set.range w
      · obtain ⟨j, rfl⟩ := hc
        cases j using Fin.lastCases with
        | last => exact h3
        | cast j => exact h2 j
      · exact h1 c hc

theorem foldl_bmap_inj {W : ℕ} (l : List (OGate G0 W)) (f : (Fin W → Bool) → Fin W → Bool)
    (hf : Function.Injective f) :
    ∃ F, Function.Injective F ∧ l.foldl (fun U g => ogateMat noO g * U) (bmap f) = bmap F := by
  induction l generalizing f with
  | nil => exact ⟨f, hf, rfl⟩
  | cons g l ih =>
    obtain ⟨fg, hinv, hg⟩ := ogateMat_bmap_inj g
    have hfginj : Function.Injective fg := fun a b hab => by
      rw [← hinv a, ← hinv b, hab]
    obtain ⟨F, hFinj, hF⟩ := ih (fg ∘ f) (hfginj.comp hf)
    exact ⟨F, hFinj, by rw [List.foldl_cons, hg, bmap_mul, hF]⟩

theorem oCircUnitary_inj (C : OCirc G0) :
    (oCircUnitary noO C)ᴴ * oCircUnitary noO C = 1 := by
  obtain ⟨F, hFinj, hF⟩ := foldl_bmap_inj C.gates
    (id : (Fin (C.nin + C.nanc) → Bool) → _) Function.injective_id
  have h1 : oCircUnitary noO C = bmap F := by
    show C.gates.foldl (fun U g => ogateMat noO g * U) 1 = _
    rw [← bmap_id (α := DecCosetMoE.Bits (C.nin + C.nanc))] at *
    exact hF
  rw [h1, bmap_adj_mul2 hFinj]

open Classical in
theorem oInMat_iso (C : OCirc G0) : (oInMat C)ᴴ * oInMat C = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oInMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.append x (fun _ : Fin C.nanc => false))]
  · simp only [if_true, map_one, one_mul]
    by_cases h : x = x'
    · subst h; simp
    · rw [if_neg h]
      rw [if_neg (fun hc => h (by
        funext i
        have h2 := congrFun hc (Fin.castAdd C.nanc i)
        simpa [Fin.append_left] using h2))]
      simp
  · intro y _ hy; rw [if_neg hy]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ochan_trace0 (C : OCirc G0) (τ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    (ochan noO C τ).trace = τ.trace := ochan_traceG C τ (oCircUnitary_inj C) (oInMat_iso C)

theorem run_trace_sum (P : Prog G0) (ρ : QSt) :
    ∑ y : DecCosetMoE.Bits P.k, (P.run noO ρ y).trace = ρ.mat.trace := by
  have h1 : ∀ y : DecCosetMoE.Bits P.k, (P.run noO ρ y).trace =
      ∑ a : DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2,
        (ochan noO P.C (fit ρ.mat)) (join3 P.L_eq y a.1 a.2) (join3 P.L_eq y a.1 a.2) :=
    fun y => rfl
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => h1 y)]
  rw [← Fintype.sum_prod_type']
  rw [show (∑ p : DecCosetMoE.Bits P.k × (DecCosetMoE.Bits P.r1 × DecCosetMoE.Bits P.r2),
      (ochan noO P.C (fit ρ.mat)) (join3 P.L_eq p.1 p.2.1 p.2.2)
        (join3 P.L_eq p.1 p.2.1 p.2.2)) =
      ∑ z, (ochan noO P.C (fit ρ.mat)) z z from
    (join3Equiv P.L_eq).sum_comp (fun z => (ochan noO P.C (fit ρ.mat)) z z)]
  have h2 := ochan_trace0 P.C (fit ρ.mat)
  rw [show (∑ z, (ochan noO P.C (fit ρ.mat)) z z) = (ochan noO P.C (fit ρ.mat)).trace from rfl]
  rw [h2, fit_trace]

end D14

namespace D14

/-! ### `Par` always outputs a bit -/

theorem jointAcc_zero (σ : BiSt) (h : σ.mat = 0)
    (MB MC : (n : ℕ) → Matrix (DecCosetMoE.Bits n) (DecCosetMoE.Bits n) ℂ) :
    jointAcc σ MB MC = 0 := by
  rw [jointAcc, h, Matrix.mul_zero, reTr, Matrix.trace_zero]
  rfl

theorem povm_sum_bits (P : Prog G0) (A : QAlg G0) (x : Str) (n : ℕ)
    (hA : decProg G0 (A.gen x) = some P)
    (hlen : ∀ y : DecCosetMoE.Bits P.k, List.ofFn y = bstr false ∨ List.ofFn y = bstr true) :
    A.povm noO x n (· = bstr false) + A.povm noO x n (· = bstr true) = 1 := by
  ext a' a
  rw [Matrix.add_apply, QAlg.povm, QAlg.povm, Matrix.of_apply, Matrix.of_apply]
  unfold QAlg.runSplit
  simp only [hA]
  show (∑ y : DecCosetMoE.Bits P.k,
      (if List.ofFn y = bstr false then
        (P.run noO ⟨n, Matrix.single a a' 1⟩ y).trace else 0)) +
      (∑ y : DecCosetMoE.Bits P.k,
      (if List.ofFn y = bstr true then
        (P.run noO ⟨n, Matrix.single a a' 1⟩ y).trace else 0)) = _
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ y : DecCosetMoE.Bits P.k,
      ((if List.ofFn y = bstr false then (P.run noO ⟨n, Matrix.single a a' 1⟩ y).trace else 0) +
        (if List.ofFn y = bstr true then (P.run noO ⟨n, Matrix.single a a' 1⟩ y).trace else 0)) =
      (P.run noO ⟨n, Matrix.single a a' 1⟩ y).trace := by
    intro y
    rcases hlen y with h | h
    · rw [if_pos h, if_neg (by rw [h]; exact fun hc => by simp [bstr] at hc), add_zero]
    · rw [if_pos h, if_neg (by rw [h]; exact fun hc => by simp [bstr] at hc), zero_add]
  refine Eq.trans (Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hterm y)) ?_
  rw [run_trace_sum P ⟨n, Matrix.single a a' 1⟩]
  show (Matrix.single a a' (1:ℂ)).trace = _
  by_cases h : a = a'
  · subst h
    rw [Matrix.trace_single_eq_same, Matrix.one_apply, if_pos rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, Matrix.one_apply, if_neg (fun hc => h hc.symm)]

theorem ofFn_bits1 (y : DecCosetMoE.Bits 1) :
    List.ofFn y = bstr false ∨ List.ofFn y = bstr true := by
  have h : List.ofFn y = [y ⟨0, by norm_num⟩] := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  cases hy : y ⟨0, by norm_num⟩
  · left; rw [h, hy]; rfl
  · right; rw [h, hy]; rfl

theorem alwaysBit_Par : AlwaysBit Par := by
  intro x n
  by_cases h : par' x
  · refine povm_sum_bits progF Par x n ?_ (fun y => ofFn_bits1 y)
    have hgen : Par.gen x = encProg progF := by
      show parT.run false x = _
      rw [parT_run, foldl_xor, Bool.false_xor, if_pos h]
    rw [hgen, decProg_encProg]
  · refine povm_sum_bits progT Par x n ?_ (fun y => ofFn_bits1 y)
    have hgen : Par.gen x = encProg progT := by
      show parT.run false x = _
      rw [parT_run, foldl_xor, Bool.false_xor, if_neg h]
    rw [hgen, decProg_encProg]

/-! ### The spectral projector of a multiple of the identity -/

open Classical in
theorem specProj_smul_one (c : ℝ) (Q : ℝ → Prop) :
    specProj (((c : ℂ)) • (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) Q =
      if Q c then 1 else 0 := by
  have hH : (((c : ℂ)) • (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hsub : ∀ a b : DecCosetMoE.Bits 0, a = b := fun a b => by rw [bits0_eq a, bits0_eq b]
  rw [specProj, dif_pos hH]
  rw [Finset.sum_eq_single (default : DecCosetMoE.Bits 0)]
  · set i0 : DecCosetMoE.Bits 0 := default with hi0
    set v : DecCosetMoE.Bits 0 → ℂ := fun j => (hH.eigenvectorBasis i0) j with hv
    have hnorm : ‖(hH.eigenvectorBasis i0 : EuclideanSpace ℂ (DecCosetMoE.Bits 0))‖ = 1 :=
      hH.eigenvectorBasis.orthonormal.1 i0
    have hsq : Complex.normSq (v i0) = 1 := by
      rw [EuclideanSpace.norm_eq] at hnorm
      have h3 := congrArg (fun t : ℝ => t ^ 2) hnorm
      simp only [one_pow] at h3
      rw [Real.sq_sqrt (by positivity)] at h3
      rw [Finset.sum_eq_single i0] at h3
      · rw [hv, Complex.normSq_eq_norm_sq]; exact h3
      · intro b _ hb; exact absurd (hsub b i0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have heig : hH.eigenvalues i0 = c := by
      rw [Matrix.IsHermitian.eigenvalues_eq]
      rw [show (((c : ℂ)) • (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ)) *ᵥ
          (fun j => (hH.eigenvectorBasis i0) j) =
          (c : ℂ) • (fun j => (hH.eigenvectorBasis i0) j) from by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]]
      rw [dotProduct]
      rw [Finset.sum_eq_single i0]
      · simp only [Pi.star_apply, RCLike.star_def, Pi.smul_apply, smul_eq_mul]
        rw [show (starRingEnd ℂ) (v i0) * ((c : ℂ) * v i0) = (c : ℂ) * ((starRingEnd ℂ) (v i0) * v i0)
          from by ring, ← Complex.normSq_eq_conj_mul_self]
        show ((c : ℂ) * (Complex.normSq (v i0) : ℂ)).re = c
        rw [hsq]
        simp
      · intro b _ hb; exact absurd (hsub b i0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have hket : ketbra (fun j => (hH.eigenvectorBasis i0) j) =
        (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) := by
      ext a b
      rw [ketbra, Matrix.of_apply, Matrix.one_apply, if_pos (hsub a b), hsub a i0, hsub b i0]
      show v i0 * star (v i0) = 1
      rw [show star (v i0) = (starRingEnd ℂ) (v i0) from rfl, Complex.mul_conj]
      exact_mod_cast hsq
    rw [heig]
    split_ifs with hcase
    · exact hket
    · rfl
  · intro b _ hb; exact absurd (hsub b default) hb
  · intro h; exact absurd (Finset.mem_univ _) h

end D14

namespace D14

/-! ### The `T_γ` test accepts with probability one -/

theorem tgamma_op (lam : ℕ) (m0 m1 : Str) (hm0 : m0 = [false]) (hm1 : m1 = [true]) (n : ℕ)
    (hn : n = 0) :
    specProj (cpaOp S0 Par lam [] y0 m0 m1 n - (1 / 2 : ℂ) • 1) (fun x => (1:ℝ) / 2 ≤ |x|) = 1 := by
  subst hn
  rw [cpaOp_eq lam m0 m1 hm0 hm1]
  rw [show (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) - (1 / 2 : ℂ) • 1 =
      (((1 / 2 : ℝ) : ℂ)) • (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) from by
    rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) from by norm_num]
    rw [show (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) =
      (1 : ℂ) • (1 : Matrix (DecCosetMoE.Bits 0) (DecCosetMoE.Bits 0) ℂ) from (one_smul _ _).symm]
    rw [smul_smul, ← sub_smul]
    norm_num]
  rw [specProj_smul_one (1 / 2 : ℝ) (fun x => (1:ℝ) / 2 ≤ |x|), if_pos (by rw [abs_of_nonneg] <;> norm_num)]

theorem tgamma_win (lam : ℕ) : tgammaWin S0 Aadv Par Par (fun _ => 1 / 2) lam = 1 := by
  have hdecA : decProg G0 (Aadv.gen (tup [unary lam, []])) = some progA := decProg_encProg progA
  unfold tgammaWin sdeSplit
  rw [show S0.gen lam = Finsupp.single [] 1 from rfl, Finsupp.sum]
  rw [show (Finsupp.single ([] : Str)
      (1 : Matrix (DecCosetMoE.Bits (S0.skLen lam)) (DecCosetMoE.Bits (S0.skLen lam)) ℂ)).support
      = {[]} from Finsupp.support_single_ne_zero _ one_ne_zero_bits0]
  rw [Finset.sum_singleton, Finsupp.single_eq_same]
  unfold QAlg.runSplit
  rw [hdecA]
  classical
  show (∑ y : DecCosetMoE.Bits progA.k,
      (if ∀ j < 4, S0.IsMsg lam (comp (List.ofFn y) j) then
        jointAcc (⟨progA.r1, progA.r2, progA.run noO ⟨0, 1⟩ y⟩ : BiSt)
          (fun n => specProj (cpaOp S0 Par lam [] (List.ofFn y)
            (comp (List.ofFn y) 0) (comp (List.ofFn y) 1) n - (1 / 2 : ℂ) • 1)
            (fun x => (1:ℝ) / 2 ≤ |x|))
          (fun n => specProj (cpaOp S0 Par lam [] (List.ofFn y)
            (comp (List.ofFn y) 2) (comp (List.ofFn y) 3) n - (1 / 2 : ℂ) • 1)
            (fun x => (1:ℝ) / 2 ≤ |x|))
      else 0)) = 1
  rw [Finset.sum_eq_single (outB progA Fc)]
  · rw [outA]
    rw [if_pos (by
      intro j hj
      show (comp y0 j).length = 1
      interval_cases j <;> rw [comp_y0 _ (by norm_num)] <;> norm_num)]
    rw [jointAcc_progA (outB progA Fc) _ _
      (tgamma_op lam _ _ (comp_y0 0 (by norm_num)) (comp_y0 1 (by norm_num)) progA.r1 rfl)
      (tgamma_op lam _ _ (comp_y0 2 (by norm_num)) (comp_y0 3 (by norm_num)) progA.r2 rfl),
      if_pos rfl]
  · intro y _ hy
    have htr := run_trace_det progA hFc 1 y
    rw [if_neg hy] at htr
    have hzero : progA.run noO ⟨0, 1⟩ y = 0 := by
      rw [mat_eq_trace (progA.run noO ⟨0, 1⟩ y), htr, zero_smul]
    by_cases hcond : ∀ j < 4, S0.IsMsg lam (comp (List.ofFn y) j)
    · rw [if_pos hcond]
      exact jointAcc_zero _ hzero _ _
    · rw [if_neg hcond]
  · intro h; exact absurd (Finset.mem_univ _) h

end D14

open D14

/-- **Remark 1 is false as formalized**: over the gate set `G₀ = {I, X, CNOT}` no admissible
challenge sampler exists, so SDE-CORR security holds vacuously, while for the scheme whose
ciphertext is its one-bit message the test `T_γ` accepts with probability one. -/
theorem solution : ¬ ∀ (G : GateSet) (S : SDEScheme), S.IsSDE G → SDECorrSecure G S →
    ∀ A B C : QAlg G, AlwaysBit B → AlwaysBit C → ∀ γ : ℕ → ℝ, IsInvPoly γ →
      NegBound (tgammaWin S A B C γ) fun _ => 0 := by
  intro h
  have hγ : IsInvPoly (fun _ : ℕ => (1:ℝ) / 2) := ⟨1, fun lam => by norm_num⟩
  obtain ⟨μ, hμ, hb⟩ := h G0 S0 S0_isSDE S0_corrSecure Aadv Par Par alwaysBit_Par alwaysBit_Par
    (fun _ => 1 / 2) hγ
  obtain ⟨hnn, hev⟩ := hμ
  have h2' := hev 1 one_pos
  rw [Filter.eventually_atTop] at h2'
  obtain ⟨N, hN⟩ := h2'
  have h3 := hN (max N 2) (le_max_left _ _)
  have h4 := hb (max N 2)
  rw [tgamma_win] at h4
  have h5 : (2:ℝ) ≤ ((max N 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 2
  have hxpos : (0:ℝ) < ((max N 2 : ℕ) : ℝ) := by linarith
  have h6 : ((max N 2 : ℕ) : ℝ) ^ (-(1:ℝ)) = (((max N 2 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_neg hxpos.le, Real.rpow_one]
  have h7 : (((max N 2 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h5
  rw [h6] at h3
  simp only at h4
  linarith
