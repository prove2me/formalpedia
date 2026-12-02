-- Prove2me | Definitions.hex_0b.hex_7e.Def_HodgeComputerFormal_CechDeRham_OperationsAlt
-- name    : HodgeComputerFormal_CechDeRham_OperationsAlt
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:52.946721+00:00
-- url     : https://prove2.me/theorems/0b7e5dd6-8e32-59c5-adc9-cd1320311f4f
-- title:
--   # Part 2: Char-0 Alternating Čech–de Rham Subcomplex & Retraction -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_OperationsAlt` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Operations.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

/-! ## Part 2: Char-0 Alternating Čech–de Rham Subcomplex & Retraction -/

section AlternatingCech

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Helper: `opensInter V (α ∘ σ) = opensInter V α` for any permutation `σ`. -/
lemma opensInter_comp_perm {m q : ℕ} (V : Fin m → X.Opens) (α : Fin (q + 1) → Fin m)
    (σ : Equiv.Perm (Fin (q + 1))) :
    opensInter V (α ∘ σ) = opensInter V α := by
  apply Opens.ext; ext x
  change x ∈ opensInter V (α ∘ σ) ↔ x ∈ opensInter V α
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩

/-- Explicit permutation `shiftZero k : Perm (Fin (q + 2))` sending `0 ↦ k` and
`j.succ ↦ k.succAbove j`, with sign `(-1)^k`. -/
def shiftZero {q : ℕ} : Fin (q + 2) → Equiv.Perm (Fin (q + 2)) := fun k =>
  Fin.induction 1 (fun k' acc => Equiv.swap k'.castSucc k'.succ * acc) k

lemma shiftZero_zero {q : ℕ} (k : Fin (q + 2)) : shiftZero k 0 = k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap k'.castSucc k'.succ (shiftZero k'.castSucc 0) = k'.succ
    rw [ih, Equiv.swap_apply_left]

lemma shiftZero_succ {q : ℕ} (k : Fin (q + 2)) (j : Fin (q + 1)) :
    shiftZero k j.succ = k.succAbove j := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, Equiv.Perm.mul_apply]
    change Equiv.swap k'.castSucc k'.succ (shiftZero k'.castSucc j.succ) = k'.succ.succAbove j
    rw [ih]
    by_cases h1 : j.castSucc < k'.castSucc
    · have h2 : j.castSucc < k'.succ := lt_trans h1 Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      have hne1 : j.castSucc ≠ k'.castSucc := ne_of_lt h1
      have hne2 : j.castSucc ≠ k'.succ := ne_of_lt h2
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · by_cases h2 : j = k'
      · subst h2
        rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, Equiv.swap_apply_right]
      · have hgt : k' < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have hle1 : k'.castSucc ≤ j.castSucc := le_of_lt hgt
        have hle2 : k'.succ ≤ j.castSucc := by
          change k'.1 + 1 ≤ j.1; exact hgt
        rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2]
        have hne1 : j.succ ≠ k'.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : j.succ ≠ k'.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

lemma sign_shiftZero {q : ℕ} (k : Fin (q + 2)) :
    (Equiv.Perm.sign (shiftZero k) : ℤ) = (-1 : ℤ) ^ k.1 := by
  induction k using Fin.induction with
  | zero => simp [shiftZero]
  | succ k' ih =>
    simp only [shiftZero, Fin.induction_succ, map_mul, Units.val_mul]
    have hne : k'.castSucc ≠ k'.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [Equiv.Perm.sign_swap hne]
    change (-1 : ℤ) * (Equiv.Perm.sign (shiftZero k'.castSucc) : ℤ) = (-1 : ℤ) ^ (k'.1 + 1)
    rw [ih, Fin.val_castSucc, pow_succ, mul_comm]

/-- Extending a permutation `σ : Perm (Fin (q + 1))` to `Perm (Fin (q + 2))` fixing `0`. -/
def extendZero {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) : Equiv.Perm (Fin (q + 2)) where
  toFun := Fin.cases 0 (fun j => (σ j).succ)
  invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

lemma extendZero_mul {q : ℕ} (σ τ : Equiv.Perm (Fin (q + 1))) :
    extendZero (σ * τ) = extendZero σ * extendZero τ := by
  ext i; refine Fin.cases rfl (fun j => rfl) i

lemma sign_extendZero {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) :
    Equiv.Perm.sign (extendZero σ) = Equiv.Perm.sign σ := by
  -- Use induction via swaps (`Equiv.Perm.swap_induction_on`)!
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : extendZero (1 : Equiv.Perm (Fin (q + 1))) = 1 := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [extendZero_mul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hxy]
    have hsw : extendZero (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
      refine Equiv.ext fun i => ?_
      refine Fin.cases ?_ ?_ i
      · change (0 : Fin (q + 2)) = Equiv.swap x.succ y.succ 0
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      · intro j
        change (Equiv.swap x y j).succ = Equiv.swap x.succ y.succ j.succ
        by_cases hx : j = x
        · subst hx; simp
        · by_cases hy : j = y
          · subst hy; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hx hy,
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hx)
                  (Fin.succ_injective _ |>.ne hy)]
    rw [hsw, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy)]

/-- Explicit bijection `Perm (Fin (q+2)) × Fin (q+2) ≃ (Fin (q+2) × Perm (Fin (q+1))) × Fin (q+2)`
factoring `τ = shiftZero (τ k) * extendZero σ * (shiftZero k)⁻¹`! -/
def permFaceEquiv (q : ℕ) :
    Equiv.Perm (Fin (q + 2)) × Fin (q + 2) ≃
      (Fin (q + 2) × Equiv.Perm (Fin (q + 1))) × Fin (q + 2) where
  toFun := fun ⟨τ, k⟩ =>
    let l := τ k
    let ρ := (shiftZero l)⁻¹ * τ * shiftZero k
    let h0 : ρ 0 = 0 := by
      simp only [ρ, Equiv.Perm.mul_apply, shiftZero_zero]
      exact (shiftZero l).symm_apply_eq.mpr (shiftZero_zero l).symm
    let σ : Equiv.Perm (Fin (q + 1)) :=
      { toFun := fun j => (ρ j.succ).pred (by
          intro hz
          have := ρ.injective (hz.trans h0.symm)
          exact Fin.succ_ne_zero j this)
        invFun := fun j => (ρ⁻¹ j.succ).pred (by
          intro hz
          have h0' : ρ⁻¹ 0 = 0 := ρ.symm_apply_eq.mpr h0.symm
          have := ρ⁻¹.injective (hz.trans h0'.symm)
          exact Fin.succ_ne_zero j this)
        left_inv := fun j => by
          have hne : ρ j.succ ≠ 0 := fun hz => Fin.succ_ne_zero j (ρ.injective (hz.trans h0.symm))
          have h1 : ((ρ j.succ).pred hne).succ = ρ j.succ := Fin.succ_pred _ _
          ext; simp [h1]
        right_inv := fun j => by
          have h0' : ρ⁻¹ 0 = 0 := ρ.symm_apply_eq.mpr h0.symm
          have hne : ρ⁻¹ j.succ ≠ 0 := fun hz => Fin.succ_ne_zero j (ρ⁻¹.injective (hz.trans h0'.symm))
          have _ : ((ρ⁻¹ j.succ).pred hne).succ = ρ⁻¹ j.succ := Fin.succ_pred _ _
          ext; simp }
    ((l, σ), k)
  invFun := fun ⟨⟨l, σ⟩, k⟩ => (shiftZero l * extendZero σ * (shiftZero k)⁻¹, k)
  left_inv := fun ⟨τ, k⟩ => by
    refine Prod.ext ?_ rfl
    refine Equiv.ext fun i => ?_
    simp only [Equiv.Perm.mul_apply]
    let j := (shiftZero k)⁻¹ i
    have hi : i = shiftZero k j := ((shiftZero k).apply_symm_apply i).symm
    have hinvj : (shiftZero k)⁻¹ (shiftZero k j) = j := by
      simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hi, hinvj]
    refine Fin.cases ?_ ?_ j
    · simp only [extendZero, Equiv.coe_fn_mk, Fin.cases_zero, shiftZero_zero]
    · intro r
      have hsr : shiftZero (τ k) ((shiftZero (τ k))⁻¹ (τ (shiftZero k r.succ))) =
          τ (shiftZero k r.succ) := by
        change (shiftZero (τ k) * (shiftZero (τ k))⁻¹) (τ (shiftZero k r.succ)) = _
        rw [mul_inv_cancel]; rfl
      simp only [extendZero, Equiv.coe_fn_mk, Fin.cases_succ, Fin.succ_pred, hsr]
  right_inv := fun ⟨⟨l, σ⟩, k⟩ => by
    have hl : (shiftZero l * extendZero σ * (shiftZero k)⁻¹) k = l := by
      simp only [Equiv.Perm.mul_apply]
      have hk : (shiftZero k)⁻¹ k = 0 := (shiftZero k).symm_apply_eq.mpr (shiftZero_zero k).symm
      rw [hk]
      exact shiftZero_zero l
    refine Prod.ext (Prod.ext hl ?_) rfl
    refine Equiv.ext fun r => ?_
    simp only [Equiv.coe_fn_mk]
    have hρ : (shiftZero l)⁻¹ * (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k =
        extendZero σ := by
      group
    change (((shiftZero ((shiftZero l * extendZero σ * (shiftZero k)⁻¹) k))⁻¹ *
        (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k) r.succ).pred _ = σ r
    have hρ' : (shiftZero ((shiftZero l * extendZero σ * (shiftZero k)⁻¹) k))⁻¹ *
        (shiftZero l * extendZero σ * (shiftZero k)⁻¹) * shiftZero k = extendZero σ := by
      rw [hl]; exact hρ
    apply Fin.succ_injective
    rw [Fin.succ_pred, hρ']
    rfl

lemma permFaceEquiv_face (q : ℕ) (τ : Equiv.Perm (Fin (q + 2))) (k : Fin (q + 2)) :
    let p := permFaceEquiv q (τ, k)
    (τ : Fin (q + 2) → Fin (q + 2)) ∘ k.succAbove = p.1.1.succAbove ∘ p.1.2 := by
  intro p
  have hinv := (permFaceEquiv q).left_inv (τ, k)
  have hτ : τ = shiftZero p.1.1 * extendZero p.1.2 * (shiftZero k)⁻¹ :=
    (congrArg Prod.fst hinv).symm
  funext r
  rw [Function.comp_apply, Function.comp_apply, hτ]
  simp only [Equiv.Perm.mul_apply]
  have hinvk : (shiftZero k)⁻¹ (shiftZero k r.succ) = r.succ := by
    simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  rw [← shiftZero_succ k r, hinvk]
  exact shiftZero_succ p.1.1 (p.1.2 r)

lemma permFaceEquiv_sign (q : ℕ) (τ : Equiv.Perm (Fin (q + 2))) (k : Fin (q + 2)) :
    let p := permFaceEquiv q (τ, k)
    (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ k.1 =
      (-1 : ℤ) ^ p.1.1.1 * (Equiv.Perm.sign p.1.2 : ℤ) := by
  intro p
  have hinv := (permFaceEquiv q).left_inv (τ, k)
  have hτ : τ = shiftZero p.1.1 * extendZero p.1.2 * (shiftZero k)⁻¹ :=
    (congrArg Prod.fst hinv).symm
  rw [hτ, map_mul, map_mul, map_inv, sign_extendZero]
  simp only [Units.val_mul]
  have hinv_s : (((Equiv.Perm.sign (shiftZero k))⁻¹ : ℤˣ) : ℤ) = (-1 : ℤ) ^ k.1 := by
    have h1 : (Equiv.Perm.sign (shiftZero k))⁻¹ = Equiv.Perm.sign (shiftZero k) :=
      Int.units_inv_eq_self _
    rw [h1, sign_shiftZero]
  rw [sign_shiftZero, hinv_s, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      mul_one]

/-- Alternating Čech condition on a degree-`(p, q)` cochain. -/
def IsAltCech {m : ℕ} (V : Fin m → X.Opens) {p q : ℕ} (c : cechObj sX V p q) : Prop :=
  (∀ α : Fin (q + 1) → Fin m, ¬ Function.Injective α → c α = 0) ∧
  (∀ (α : Fin (q + 1) → Fin m) (σ : Equiv.Perm (Fin (q + 1))),
    c (α ∘ σ) = (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (c α))

/-- Alternating Čech cochains as a `K`-submodule of `cechObj sX V p q`. -/
def cechAltSubmodule {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    Submodule K (cechObj sX V p q) where
  carrier := {c | IsAltCech sX V c}
  zero_mem' := ⟨fun _ _ => rfl, fun α σ => by
    change (0 : deRhamSec sX (opensInter V (α ∘ σ)) p) =
      (Equiv.Perm.sign σ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p 0
    simp only [map_zero, smul_zero]⟩
  add_mem' := fun {c₁ c₂} h₁ h₂ =>
    ⟨fun α hni => by change c₁ α + c₂ α = 0; rw [h₁.1 α hni, h₂.1 α hni, add_zero],
     fun α σ => by
       change c₁ (α ∘ σ) + c₂ (α ∘ σ) =
         (Equiv.Perm.sign σ : ℤ) •
           deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (c₁ α + c₂ α)
       rw [map_add, smul_add, h₁.2 α σ, h₂.2 α σ]⟩
  smul_mem' := fun r {c} hc =>
    ⟨fun α hni => by change r • c α = 0; rw [hc.1 α hni, smul_zero],
     fun α σ => by
       change r • c (α ∘ σ) =
         (Equiv.Perm.sign σ : ℤ) •
           deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ)) p (r • c α)
       rw [map_smul, hc.2 α σ, smul_comm]⟩

omit [CharZero K] in
/-- Strict vanishing of alternating Čech cochains in degree `q ≥ m` (pigeonhole!). -/
theorem cechAltSubmodule_subsingleton_of_ge {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ)
    (hq : m ≤ q) : Subsingleton (cechAltSubmodule sX V p q) := by
  refine ⟨fun c₁ c₂ => Subtype.ext (funext fun α => ?_)⟩
  have hni : ¬ Function.Injective α := fun hinj => by
    have hcard := Fintype.card_le_of_injective α hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [c₁.2.1 α hni, c₂.2.1 α hni]

/-- Char-0 antisymmetrization projector `Alt : C^q(V, Ω^p) →ₗ[K] C^q(V, Ω^p)`. -/
def cechAltProj {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    cechObj sX V p q →ₗ[K] cechObj sX V p q where
  toFun c α :=
    (((q + 1).factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ))
  map_add' c₁ c₂ := by
    funext α
    change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₁ (α ∘ σ) + c₂ (α ∘ σ)) =
      (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₁ (α ∘ σ)) +
      (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c₂ (α ∘ σ))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    funext α
    change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (r • c (α ∘ σ)) =
      r • ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)))
    rw [smul_comm r (((q + 1).factorial : K)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_comm]

private lemma eq_zero_of_eq_neg_one_zsmul {M : Type*} [AddCommGroup M] [Module K M]
    {x : M} (h : x = (-1 : ℤ) • x) : x = 0 := by
  have h2 : (2 : K) • x = 0 := by
    rw [two_smul]
    rw [neg_one_zsmul] at h
    exact eq_neg_iff_add_eq_zero.mp h
  have h2ne : (2 : K) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

omit [CharZero K] in
private lemma cechAltProj_perm {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX V p q)
    (α : Fin (q + 1) → Fin m) (τ : Equiv.Perm (Fin (q + 1))) :
    cechAltProj sX V p q c (α ∘ τ) = (Equiv.Perm.sign τ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) := by
  change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ τ) σ).symm) p (c ((α ∘ τ) ∘ σ)) =
    (Equiv.Perm.sign τ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
      ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)))
  rw [map_smul, smul_comm (Equiv.Perm.sign τ : ℤ) (((q + 1).factorial : K)⁻¹)]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  change (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ τ) σ).symm) p (c ((α ∘ τ) ∘ σ)) =
    (Equiv.Perm.sign τ : ℤ) • deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
      ((Equiv.Perm.sign (τ * σ) : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α (τ * σ)).symm) p (c (α ∘ ⇑(τ * σ))))
  rw [map_zsmul, deRhamSecRes_comp_apply, smul_smul, map_mul, Units.val_mul, ← mul_assoc]
  have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hsq, one_mul]
  congr 1

lemma cechAltProj_isAlt {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX V p q) :
    IsAltCech sX V (cechAltProj sX V p q c) := by
  have hperm := cechAltProj_perm sX V p q c
  refine ⟨fun α hni => ?_, hperm⟩
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  let τ : Equiv.Perm (Fin (q + 1)) := Equiv.swap i j
  have hcomp : α ∘ τ = α := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp [τ, hij]
    · by_cases h2 : k = j
      · subst h2; simp [τ, hij]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1 := hperm α τ
  rw [Equiv.Perm.sign_swap hne] at h1
  have h2 : cechAltProj sX V p q c (α ∘ τ) =
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p (cechAltProj sX V p q c α) := by
    have hle := deRhamSecRes_cech_congr sX V (cechAltProj sX V p q c) hcomp
      (le_refl _) (le_of_eq (opensInter_comp_perm V α τ))
    simpa [deRhamSecRes_id] using hle
  rw [h2] at h1
  have h4 : deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ)) p
      (cechAltProj sX V p q c α) = 0 :=
    eq_zero_of_eq_neg_one_zsmul (K := K) h1
  have h5 := congrArg (deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p) h4
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h5

lemma cechAltProj_of_isAlt {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ)
    (c : cechObj sX V p q) (hc : IsAltCech sX V c) :
    cechAltProj sX V p q c = c := by
  funext α
  change (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α
  have hterm : ∀ σ : Equiv.Perm (Fin (q + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α := by
    intro σ
    rw [hc.2 α σ, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply,
        smul_smul]
    have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_zsmul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- `Alt` commutes with `cechDiff` (`Alt (δ c) = δ (Alt c)`) via `permFaceEquiv`! -/
lemma cechAltProj_comm_cechDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) :
    (cechAltProj sX V p (q + 1)).comp (cechDiff sX V p q) =
      (cechDiff sX V p q).comp (cechAltProj sX V p q) := by
  refine LinearMap.ext fun c => ?_
  funext α
  change (((q + 2).factorial : K)⁻¹) •
      ∑ τ : Equiv.Perm (Fin (q + 2)), (Equiv.Perm.sign τ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face V (α ∘ τ) k) p (c ((α ∘ τ) ∘ k.succAbove))) =
    ∑ l : Fin (q + 2), (-1 : ℤ) ^ l.1 •
      deRhamSecRes sX (opensInter_le_face V α l) p
        ((((q + 1).factorial : K)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
            deRhamSecRes sX (le_of_eq (opensInter_comp_perm V (α ∘ l.succAbove) σ).symm) p
              (c ((α ∘ l.succAbove) ∘ σ)))
  -- Push sums and scalars inside on LHS (keeping `fac⁻¹` outside the sum) and apply `permFaceEquiv q`!
  let F : Equiv.Perm (Fin (q + 2)) × Fin (q + 2) → deRhamSec sX (opensInter V α) p :=
    fun tk => ((Equiv.Perm.sign tk.1 : ℤ) * (-1 : ℤ) ^ tk.2.1) •
      deRhamSecRes sX ((le_of_eq (opensInter_comp_perm V α tk.1).symm).trans
        (opensInter_le_face V (α ∘ tk.1) tk.2)) p (c ((α ∘ tk.1) ∘ tk.2.succAbove))
  let G : Fin (q + 2) × Equiv.Perm (Fin (q + 1)) → deRhamSec sX (opensInter V α) p :=
    fun ls => ((-1 : ℤ) ^ ls.1.1 * (Equiv.Perm.sign ls.2 : ℤ)) •
      deRhamSecRes sX ((opensInter_le_face V α ls.1).trans
        (le_of_eq (opensInter_comp_perm V (α ∘ ls.1.succAbove) ls.2).symm)) p
          (c ((α ∘ ls.1.succAbove) ∘ ls.2))
  have hLHS : ∑ τ : Equiv.Perm (Fin (q + 2)), (Equiv.Perm.sign τ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α τ).symm) p
          (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face V (α ∘ τ) k) p (c ((α ∘ τ) ∘ k.succAbove))) =
      ∑ tk : Equiv.Perm (Fin (q + 2)) × Fin (q + 2), F tk := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, deRhamSecRes_comp_apply, smul_smul]
  rw [hLHS]
  have hbij : ∑ tk : Equiv.Perm (Fin (q + 2)) × Fin (q + 2), F tk =
      ∑ lsk : (Fin (q + 2) × Equiv.Perm (Fin (q + 1))) × Fin (q + 2), G lsk.1 :=
    Fintype.sum_equiv (permFaceEquiv q) F (fun lsk => G lsk.1) fun ⟨τ, k⟩ => by
      dsimp only [F, G]
      rw [permFaceEquiv_sign q τ k]
      congr 1
      have hcomp : (α ∘ τ) ∘ k.succAbove =
          (α ∘ (permFaceEquiv q (τ, k)).1.1.succAbove) ∘ (permFaceEquiv q (τ, k)).1.2 := by
        rw [Function.comp_assoc, Function.comp_assoc, permFaceEquiv_face q τ k]
      exact deRhamSecRes_cech_congr sX V c hcomp _ _
  rw [hbij, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have hfac : (((q + 2).factorial : K)⁻¹) * ((q + 2 : ℕ) : K) = (((q + 1).factorial : K)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((q + 2 : ℕ) : K)⁻¹), mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), mul_one]
  rw [hfac, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs =>
    rw [map_smul, smul_comm ((-1 : ℤ) ^ l.1) (((q + 1).factorial : K)⁻¹), map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by
    simp only [G, map_zsmul, deRhamSecRes_comp_apply, smul_smul]

omit [CharZero K] in
/-- `Alt` preserves `deRhamDiff` (`d (Alt c) = Alt (d c)`). -/
lemma cechAltProj_comm_deRhamDiff {m : ℕ} (V : Fin m → X.Opens) (p q : ℕ) (c : cechObj sX V p q)
    (α : Fin (q + 1) → Fin m) :
    deRhamDiff K (Sec sX (opensInter V α)) p (cechAltProj sX V p q c α) =
      cechAltProj sX V (p + 1) q (fun γ => deRhamDiff K (Sec sX (opensInter V γ)) p (c γ)) α := by
  change deRhamDiff K (Sec sX (opensInter V α)) p
      ((((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ))) =
    (((q + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (q + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) (p + 1)
        (deRhamDiff K (Sec sX (opensInter V (α ∘ σ))) p (c (α ∘ σ)))
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by rw [map_zsmul, deRhamMap_diff]

/-- Alternating Čech–de Rham bicomplex of a finite affine cover `U` over a char-0 field `K`. -/
def cechAltBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := cechAltSubmodule sX U.open_ p q
  dH p q :=
    { toFun := fun c => ⟨cechDeRhamDH sX U p q c.1, by
        have hEq : cechAltProj sX U.open_ (p + 1) q (cechDeRhamDH sX U p q c.1) =
            cechDeRhamDH sX U p q c.1 := by
          funext α
          change cechAltProj sX U.open_ (p + 1) q
              (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p (c.1 γ)) α = _
          rw [← cechAltProj_comm_deRhamDiff sX U.open_ p q c.1 α,
              cechAltProj_of_isAlt sX U.open_ p q c.1 c.2]
          rfl
        rw [← hEq]
        exact cechAltProj_isAlt sX U.open_ (p + 1) q _⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cechDeRhamDH sX U p q) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDeRhamDH sX U p q) r c.1) }
  dV p q :=
    { toFun := fun c => ⟨cechDiff sX U.open_ p q c.1, by
        have hEq : cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q c.1) =
            cechDiff sX U.open_ p q c.1 := by
          have hc := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) c.1
          simpa [cechAltProj_of_isAlt sX U.open_ p q c.1 c.2] using hc
        rw [← hEq]
        exact cechAltProj_isAlt sX U.open_ p (q + 1) _⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cechDiff sX U.open_ p q) _ _)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDiff sX U.open_ p q) r c.1) }
  dH_dH p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dH_dH p q) c.1)
  dV_dV p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dV_dV p q) c.1)
  comm p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).comm p q) c.1)

/-- The alternating Čech–de Rham total complex `Tot(C•_alt(U, Ω•))`. -/
def cechAltComplex (U : FinAffineCover X) : KComplex.{u, u} K :=
  (cechAltBicomplex sX U).tot

/-- Inclusion chain map `Tot(C•_alt(U, Ω•)) → Tot(C•(U, Ω•))`. -/
def cechAltIncl (U : FinAffineCover X) :
    KChainMap (cechAltComplex sX U) (cechDeRhamComplex sX U) where
  f := fun n => match n with
    | Int.ofNat m =>
      { toFun := fun c p q h => (c p q h).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => LinearMap.ext fun c => by
      funext p q h
      cases p <;> cases q <;> rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Retraction chain map `Alt : Tot(C•(U, Ω•)) → Tot(C•_alt(U, Ω•))`. -/
def cechAltRetract (U : FinAffineCover X) :
    KChainMap (cechDeRhamComplex sX U) (cechAltComplex sX U) where
  f := fun n => match n with
    | Int.ofNat m =>
      { toFun := fun c p q h => ⟨cechAltProj sX U.open_ p q (c p q h),
          cechAltProj_isAlt sX U.open_ p q (c p q h)⟩
        map_add' := fun _ _ => by
          funext p q h; exact Subtype.ext (map_add (cechAltProj sX U.open_ p q) _ _)
        map_smul' := fun r c => by
          funext p q h; exact Subtype.ext (map_smul (cechAltProj sX U.open_ p q) r (c p q h)) }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => LinearMap.ext fun (c : (cechDeRhamBicomplex sX U).totObj m) => by
      funext p q h
      have hdp : p + q = m + 1 := h.down
      apply Subtype.ext
      let g : (cechAltBicomplex sX U).totObj m := fun p' q' h' =>
        ⟨cechAltProj sX U.open_ p' q' (c p' q' h'),
          cechAltProj_isAlt sX U.open_ p' q' (c p' q' h')⟩
      change ((cechAltBicomplex sX U).totD m g p q h).1 =
        cechAltProj sX U.open_ p q ((cechDeRhamBicomplex sX U).totD m c p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          exact (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ 0 q') _).symm
      | succ p' =>
        cases q with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          funext α
          exact cechAltProj_comm_deRhamDiff sX U.open_ p' 0 (c p' 0 ⟨by omega⟩) α
        | succ q' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
          funext α
          let c1 : cechObj sX U.open_ p' (q' + 1) := c p' (q' + 1) ⟨by omega⟩
          let c2 : cechObj sX U.open_ (p' + 1) q' := c (p' + 1) q' ⟨by omega⟩
          change deRhamDiff K _ p' (cechAltProj sX U.open_ p' (q' + 1) c1 α) +
              (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) q'
                (cechAltProj sX U.open_ (p' + 1) q' c2) α =
            cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (cechDeRhamDH sX U p' (q' + 1) c1 +
                (-1 : ℤ) ^ (p' + 1) • cechDiff sX U.open_ (p' + 1) q' c2) α
          rw [map_add, map_zsmul]
          change _ = cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p' (c1 γ)) α +
            (-1 : ℤ) ^ (p' + 1) • cechAltProj sX U.open_ (p' + 1) (q' + 1)
              (cechDiff sX U.open_ (p' + 1) q' c2) α
          have h1 := cechAltProj_comm_deRhamDiff sX U.open_ p' (q' + 1) c1 α
          have h2 := congrFun (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ (p' + 1) q') c2) α
          change cechAltProj sX U.open_ (p' + 1) (q' + 1) (cechDiff sX U.open_ (p' + 1) q' c2) α =
            cechDiff sX U.open_ (p' + 1) q' (cechAltProj sX U.open_ (p' + 1) q' c2) α at h2
          rw [h1, h2]
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h; apply Subtype.ext
      change (0 : cechObj sX U.open_ p q) = cechAltProj sX U.open_ p q 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma cechAltRetract_comp_incl (U : FinAffineCover X) :
    (cechAltRetract sX U).comp (cechAltIncl sX U) = KChainMap.id (cechAltComplex sX U) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h
    exact Subtype.ext (cechAltProj_of_isAlt sX U.open_ p q (c p q h).1 (c p q h).2)

omit [CharZero K] in
lemma cechAltProj_zero_eq_id {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) (c : cechObj sX V p 0) :
    cechAltProj sX V p 0 c = c := by
  funext α
  change (((0 + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin 1),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α
  have huniq : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ =>
    Equiv.ext fun i => Subsingleton.elim _ _
  have hsum : ∑ σ : Equiv.Perm (Fin 1),
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm V α σ).symm) p (c (α ∘ σ)) = c α := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
    · simp only [map_one, Units.val_one, one_zsmul]
      have hid : α ∘ (1 : Equiv.Perm (Fin 1)) = α := rfl
      simpa [deRhamSecRes_id] using
        deRhamSecRes_cech_congr sX V c hid (le_of_eq (opensInter_comp_perm V α 1).symm) (le_refl _)
    · intro σ _ hne; exact absurd (huniq σ) hne
    · intro h; exact absurd (Finset.mem_univ 1) h
  rw [hsum]
  simp

lemma isAltCech_zero {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) (c : cechObj sX V p 0) :
    IsAltCech sX V c := by
  rw [← cechAltProj_zero_eq_id sX V p c]
  exact cechAltProj_isAlt sX V p 0 c

end AlternatingCech

end HodgeComputer.CechDeRham


