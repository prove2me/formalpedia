-- Prove2me | Definitions.hex_10.hex_0e.Def_HodgeComputerFormal_CechDeRham_PermRegular_Cartan
-- name    : HodgeComputerFormal_CechDeRham_PermRegular_Cartan
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:02:34.167975+00:00
-- url     : https://prove2.me/theorems/100e9746-fb08-5614-b7ae-3817df073dbe
-- title:
--   HodgeComputer definitions: CechDeRham PermRegular Cartan
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegular_Cartan` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegular.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section PermRegularCartan

def finsuppScale {K : Type u} [Field K] {α : Type v} {Q : Type u}
    [AddCommGroup Q] [Module K Q] (w : α → K) : (α →₀ Q) →ₗ[K] (α →₀ Q) :=
  Finsupp.lsum K fun s => w s • Finsupp.lsingle s

@[simp]
lemma finsuppScale_apply {K : Type u} [Field K] {α : Type v} {Q : Type u}
    [AddCommGroup Q] [Module K Q] (w : α → K) (f : α →₀ Q) (s : α) :
    finsuppScale w f s = w s • f s := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single a q =>
    simp only [finsuppScale, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
      Finsupp.smul_apply]
    by_cases h : a = s
    · subst h; simp
    · simp [h]

@[simp]
lemma finsuppScale_single {K : Type u} [Field K] {α : Type v} {Q : Type u}
    [AddCommGroup Q] [Module K Q] (w : α → K) (s : α) (q : Q) :
    finsuppScale w (Finsupp.single s q) = Finsupp.single s (w s • q) := by
  ext s'
  rw [finsuppScale_apply]
  by_cases h : s = s'
  · subst h; simp
  · simp [h]

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Helper for alternating sign in interior contraction: if `k₁ < k₂` in `Fin (p + 1)` and
`v k₁ = v k₂`, then `ιMulti R p (v ∘ k₁.succAbove) = (-1)^(k₂ - k₁ - 1) • ιMulti R p (v ∘ k₂.succAbove)`. -/
lemma ιMulti_succAbove_eq_of_eq {p : ℕ} (v : Fin (p + 1) → M)
    {k₁ k₂ : Fin (p + 1)} (hlt : k₁ < k₂) (heq : v k₁ = v k₂) :
    exteriorPower.ιMulti R p (v ∘ k₁.succAbove) =
      (-1 : ℤ) ^ (k₂.1 - k₁.1 - 1) • exteriorPower.ιMulti R p (v ∘ k₂.succAbove) := by
  -- Define `w r : Fin p → M` for `r ≤ k₂.1 - k₁.1 - 1` sliding `v k₁` from slot `k₁` to slot `k₂ - 1`:
  let w : (r : ℕ) → Fin p → M := fun r j =>
    if j.1 < k₁.1 then v j.castSucc
    else if j.1 < k₁.1 + r then v j.succ
    else if j.1 = k₁.1 + r then v k₁
    else if j.1 < k₂.1 then v j.castSucc
    else v j.succ
  have hw0 : w 0 = v ∘ k₂.succAbove := by
    funext j
    dsimp only [w, Function.comp_apply]
    by_cases h1 : j.1 < k₁.1
    · rw [if_pos h1]
      have hj : j.castSucc < k₂ := by change j.1 < k₂.1; have : k₁.1 < k₂.1 := hlt; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    · rw [if_neg h1]
      have h2 : ¬ j.1 < k₁.1 + 0 := by omega
      rw [if_neg h2]
      by_cases h3 : j.1 = k₁.1 + 0
      · rw [if_pos h3]
        have hj : j.castSucc < k₂ := by change j.1 < k₂.1; have : k₁.1 < k₂.1 := hlt; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hj]
        congr 1; exact Fin.ext (by change k₁.1 = j.1; omega)
      · rw [if_neg h3]
        by_cases h4 : j.1 < k₂.1
        · rw [if_pos h4]
          have hj : j.castSucc < k₂ := h4
          rw [Fin.succAbove_of_castSucc_lt _ _ hj]
        · rw [if_neg h4]
          have hj : k₂ ≤ j.castSucc := by change k₂.1 ≤ j.1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hj]
  have hwLast : w (k₂.1 - k₁.1 - 1) = v ∘ k₁.succAbove := by
    funext j
    have hlt' : k₁.1 < k₂.1 := hlt
    dsimp only [w, Function.comp_apply]
    by_cases h1 : j.1 < k₁.1
    · rw [if_pos h1]
      have hj : j.castSucc < k₁ := h1
      rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    · rw [if_neg h1]
      have hj : k₁ ≤ j.castSucc := by change k₁.1 ≤ j.1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hj]
      by_cases h2 : j.1 < k₁.1 + (k₂.1 - k₁.1 - 1)
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h3 : j.1 = k₁.1 + (k₂.1 - k₁.1 - 1)
        · rw [if_pos h3, heq]
          congr 1; exact Fin.ext (by change k₂.1 = j.1 + 1; omega)
        · rw [if_neg h3]
          have h4 : ¬ j.1 < k₂.1 := by omega
          rw [if_neg h4]
  have hstep : ∀ r : ℕ, k₁.1 + (r + 1) < k₂.1 →
      exteriorPower.ιMulti R p (w (r + 1)) = - exteriorPower.ιMulti R p (w r) := by
    intro r hr
    have hlt_p1 : k₁.1 + r < p := by have := k₂.2; omega
    have hlt_p2 : k₁.1 + (r + 1) < p := by have := k₂.2; omega
    let a : Fin p := ⟨k₁.1 + r, hlt_p1⟩
    let b : Fin p := ⟨k₁.1 + (r + 1), hlt_p2⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
    have hswap : w (r + 1) = w r ∘ Equiv.swap a b := by
      funext j
      dsimp only [Function.comp_apply]
      by_cases hja : j = a
      · subst hja
        rw [Equiv.swap_apply_left]
        dsimp only [w, a, b]
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
        congr 1
      · by_cases hjb : j = b
        · subst hjb
          rw [Equiv.swap_apply_right]
          dsimp only [w, a, b]
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl,
              if_neg (by omega), if_neg (by omega), if_pos rfl]
        · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
          have hne1 : j.1 ≠ k₁.1 + r := fun h => hja (Fin.ext h)
          have hne2 : j.1 ≠ k₁.1 + (r + 1) := fun h => hjb (Fin.ext h)
          dsimp only [w]
          by_cases h1 : j.1 < k₁.1
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : j.1 < k₁.1 + r
            · rw [if_pos (by omega), if_pos h2]
            · rw [if_neg (by omega), if_neg h2, if_neg hne2, if_neg hne1]
    rw [hswap]
    exact (exteriorPower.ιMulti R p).map_swap (w r) hab
  have hind : ∀ r : ℕ, r ≤ k₂.1 - k₁.1 - 1 →
      exteriorPower.ιMulti R p (w r) = (-1 : ℤ) ^ r • exteriorPower.ιMulti R p (w 0) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r' ih =>
      intro hr
      have hlt' : k₁.1 < k₂.1 := hlt
      rw [hstep r' (by omega), ih (by omega), pow_succ, mul_neg_one, neg_smul]
  rw [← hwLast, ← hw0]
  exact hind (k₂.1 - k₁.1 - 1) (le_refl _)

/-- Alternating map underlying interior contraction `ι_φ : ⋀^{p+1} M → ⋀^p M`. -/
def extContractAlt (φ : M →ₗ[R] R) (p : ℕ) : M [⋀^Fin (p + 1)]→ₗ[R] ⋀[R]^p M where
  toFun v :=
    ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.1 • φ (v i) • exteriorPower.ιMulti R p (v ∘ i.succAbove)
  map_update_add' := by
    intro _ v k x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, map_add, add_smul, smul_add]
      have h1 : Function.update v i (x + y) ∘ i.succAbove = v ∘ i.succAbove := by
        funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
      have h2 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
        funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
      have h3 : Function.update v i y ∘ i.succAbove = v ∘ i.succAbove := by
        funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
      rw [h1, h2, h3]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
      have hupd : ∀ z : M, Function.update v k z ∘ i.succAbove =
          Function.update (v ∘ i.succAbove) j z := by
        intro z; funext r
        by_cases hrj : r = j
        · subst hrj; simp [hj]
        · have hne : i.succAbove r ≠ k := fun h => hrj (Fin.succAbove_right_injective (h.trans hj.symm))
          simp [Function.update_of_ne hne, Function.update_of_ne hrj]
      rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
          hupd (x + y), hupd x, hupd y, AlternatingMap.map_update_add, smul_add, smul_add]
  map_update_smul' := by
    intro _ v k r x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self, map_smul, smul_eq_mul]
      have h1 : Function.update v i (r • x) ∘ i.succAbove = v ∘ i.succAbove := by
        funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
      have h2 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
        funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
      rw [h1, h2, mul_smul, smul_comm]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
      have hupd : ∀ z : M, Function.update v k z ∘ i.succAbove =
          Function.update (v ∘ i.succAbove) j z := by
        intro z; funext s
        by_cases hsj : s = j
        · subst hsj; simp [hj]
        · have hne : i.succAbove s ≠ k := fun h => hsj (Fin.succAbove_right_injective (h.trans hj.symm))
          simp [Function.update_of_ne hne, Function.update_of_ne hsj]
      rw [Function.update_of_ne hik, Function.update_of_ne hik,
          hupd (r • x), hupd x, AlternatingMap.map_update_smul, smul_comm (φ (v i)) r,
          smul_comm ((-1 : ℤ) ^ i.1) r]
  map_eq_zero_of_eq' := by
    intro v k₁ k₂ hv hne
    have hlt_case : ∀ (a b : Fin (p + 1)), a < b → v a = v b →
        ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.1 • φ (v i) • exteriorPower.ιMulti R p (v ∘ i.succAbove) = 0 := by
      intro a b hab hvb
      have hne_ab : a ≠ b := ne_of_lt hab
      have hother : ∀ i : Fin (p + 1), i ≠ a → i ≠ b →
          (-1 : ℤ) ^ i.1 • φ (v i) • exteriorPower.ιMulti R p (v ∘ i.succAbove) = 0 := by
        intro i hia hib
        obtain ⟨ja, hja⟩ := Fin.exists_succAbove_eq (Ne.symm hia)
        obtain ⟨jb, hjb⟩ := Fin.exists_succAbove_eq (Ne.symm hib)
        have hjne : ja ≠ jb := fun h => hne_ab (by rw [← hja, ← hjb, h])
        have hzero : exteriorPower.ιMulti R p (v ∘ i.succAbove) = 0 :=
          (exteriorPower.ιMulti R p).map_eq_zero_of_eq (v ∘ i.succAbove)
            (show v (i.succAbove ja) = v (i.succAbove jb) by rw [hja, hjb, hvb]) hjne
        rw [hzero, smul_zero, smul_zero]
      have hsum2 : ∑ i : Fin (p + 1),
            (-1 : ℤ) ^ i.1 • φ (v i) • exteriorPower.ιMulti R p (v ∘ i.succAbove) =
          (-1 : ℤ) ^ a.1 • φ (v a) • exteriorPower.ιMulti R p (v ∘ a.succAbove) +
          (-1 : ℤ) ^ b.1 • φ (v b) • exteriorPower.ιMulti R p (v ∘ b.succAbove) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        rw [Finset.sum_eq_single b]
        · intro i hi hib
          exact hother i (Finset.ne_of_mem_erase hi) hib
        · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b⟩) hb
      rw [hsum2, ιMulti_succAbove_eq_of_eq v hab hvb, hvb, smul_comm (φ (v b)), ← mul_zsmul,
          ← pow_add, ← add_smul]
      have hpow : (-1 : ℤ) ^ (a.1 + (b.1 - a.1 - 1)) + (-1 : ℤ) ^ b.1 = 0 := by
        have hlt' : a.1 < b.1 := hab
        let k := b.1 - 1
        have h1 : a.1 + (b.1 - a.1 - 1) = k := by omega
        have h2 : b.1 = k + 1 := by omega
        rw [h1, h2, pow_succ, mul_neg_one, add_neg_cancel]
      rw [hpow, zero_zsmul]
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_case k₁ k₂ h hv
    · exact hlt_case k₂ k₁ h hv.symm

/-- Interior contraction `ι_φ : ⋀[R]^(p+1) M →ₗ[R] ⋀[R]^p M` induced by `φ : M →ₗ[R] R`. -/
def extContract (φ : M →ₗ[R] R) (p : ℕ) : ⋀[R]^(p + 1) M →ₗ[R] ⋀[R]^p M :=
  exteriorPower.alternatingMapLinearEquiv (extContractAlt φ p)

@[simp]
lemma extContract_ιMulti (φ : M →ₗ[R] R) (p : ℕ) (v : Fin (p + 1) → M) :
    extContract φ p (exteriorPower.ιMulti R (p + 1) v) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ i.1 • φ (v i) • exteriorPower.ιMulti R p (v ∘ i.succAbove) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (extContractAlt φ p) v

/-- Left exterior multiplication `w ∧ - : ⋀[R]^p M →ₗ[R] ⋀[R]^(p+1) M`. -/
def extWedge (w : M) (p : ℕ) : ⋀[R]^p M →ₗ[R] ⋀[R]^(p + 1) M where
  toFun ω := ⟨ExteriorAlgebra.ι R w * ω.1, by
    have h1 : ExteriorAlgebra.ι R w ∈ ⋀[R]^1 M := by simp
    have hmul := SetLike.GradedMul.mul_mem h1 ω.2
    rwa [show 1 + p = p + 1 by omega] at hmul⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma extWedge_ιMulti (w : M) (p : ℕ) (v : Fin p → M) :
    extWedge w p (exteriorPower.ιMulti R p v) = exteriorPower.ιMulti R (p + 1) (Fin.cons w v) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι R w * ExteriorAlgebra.ιMulti R p v =
    ExteriorAlgebra.ιMulti R (p + 1) (Fin.cons w v)
  simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]

/-- Degree-0 Cartan identity: `ι_φ (w ∧ ω) = φ w • ω` for `ω ∈ ⋀^0 M`. -/
lemma extContract_extWedge_zero (φ : M →ₗ[R] R) (w : M) :
    (extContract φ 0).comp (extWedge w 0) = φ w • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, extWedge_ιMulti, extContract_ιMulti]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero]
  congr 2

/-- Cartan's magic anticommutation formula in degree `p + 1`:
`ι_φ (w ∧ ω) + w ∧ ι_φ ω = φ w • ω`! -/
lemma extContract_extWedge_add (φ : M →ₗ[R] R) (w : M) (p : ℕ) :
    (extContract φ (p + 1)).comp (extWedge w (p + 1)) +
      (extWedge w p).comp (extContract φ p) = φ w • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, extWedge_ιMulti, extContract_ιMulti]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero]
  have hcons0 : (Fin.cons w v : Fin (p + 2) → M) ∘ (0 : Fin (p + 2)).succAbove = v := by
    funext j; simp [Fin.succAbove_zero]
  rw [hcons0, map_sum, add_assoc]
  have hcancel :
      (∑ x : Fin (p + 1), (-1 : ℤ) ^ x.succ.1 • φ ((Fin.cons w v : Fin (p + 2) → M) x.succ) •
          exteriorPower.ιMulti R (p + 1) ((Fin.cons w v : Fin (p + 2) → M) ∘ x.succ.succAbove)) +
      (∑ x : Fin (p + 1), extWedge w p
          ((-1 : ℤ) ^ x.1 • φ (v x) • exteriorPower.ιMulti R p (v ∘ x.succAbove))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hcomp : (Fin.cons w v : Fin (p + 2) → M) ∘ x.succ.succAbove = Fin.cons w (v ∘ x.succAbove) := by
      funext r
      cases r using Fin.cases with
      | zero =>
        rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos x),
            Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero]
      | succ j =>
        rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
        rfl
    rw [hcomp, Fin.cons_succ, ← extWedge_ιMulti, map_zsmul, map_smul, Fin.val_succ,
        pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rw [hcancel, add_zero]

/-- On a basis `b.exteriorPower p s`: if `i ∈ s`, then `b i ∧ b_s = 0`. -/
lemma extWedge_basis_of_mem {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (p : ℕ) (i : I) (s : Set.powersetCard I p) (hi : i ∈ s) :
    extWedge (b i) p (b.exteriorPower p s) = 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extWedge_ιMulti]
  obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
  let v : Fin (p + 1) → M := Fin.cons (b i) (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
  exact (exteriorPower.ιMulti R (p + 1)).map_eq_zero_of_eq v
    (by simp [v, hk]) (Fin.succ_ne_zero k).symm

/-- On a basis `b.exteriorPower (p + 1) s`: if `i ∉ s`, then `ι_{b.coord i} (b_s) = 0`. -/
lemma extContract_basis_of_notMem {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (p : ℕ) (i : I) (s : Set.powersetCard I (p + 1)) (hi : i ∉ s) :
    extContract (b.coord i) p (b.exteriorPower (p + 1) s) = 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extContract_ιMulti]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : Set.powersetCard.ofFinEmbEquiv.symm s k ≠ i := fun h => hi (by
    rw [← h, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨k, rfl⟩)
  have h0 : b.coord i (b (Set.powersetCard.ofFinEmbEquiv.symm s k)) = 0 := by
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hne]
  simp only [Function.comp_apply, h0, zero_smul, smul_zero]

/-- On a basis `b.exteriorPower p s`: if `i ∉ s`, then `ι_{b.coord i} (b i ∧ b_s) = b_s`. -/
lemma extContract_extWedge_basis_of_notMem {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (p : ℕ) (i : I) (s : Set.powersetCard I p) (hi : i ∉ s) :
    extContract (b.coord i) p (extWedge (b i) p (b.exteriorPower p s)) = b.exteriorPower p s := by
  have hcoord : b.coord i (b i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  cases p with
  | zero =>
    have h := LinearMap.congr_fun (extContract_extWedge_zero (b.coord i) (b i)) (b.exteriorPower 0 s)
    simpa [hcoord] using h
  | succ k =>
    have h := LinearMap.congr_fun (extContract_extWedge_add (b.coord i) (b i) k) (b.exteriorPower (k + 1) s)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hcoord, one_smul] at h
    rw [extContract_basis_of_notMem b k i s hi, map_zero, add_zero] at h
    exact h

/-- Push an `R`-linear map `⋀^p M →ₗ[R] ⋀^q M` to `(Set.powersetCard I p →₀ Q) →ₗ[R] (Set.powersetCard I q →₀ Q)`
for ANY `R`-module `Q` via `b.exteriorPower`! -/
def mapGr {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    {p q : ℕ} (L : ⋀[R]^p M →ₗ[R] ⋀[R]^q M) :
    (Set.powersetCard I p →₀ Q) →ₗ[R] (Set.powersetCard I q →₀ Q) :=
  Finsupp.lsum R fun s =>
    { toFun := fun r =>
        ((b.exteriorPower q).repr (L (b.exteriorPower p s))).mapRange (· • r) (zero_smul R r)
      map_add' := fun r₁ r₂ => by
        ext t; simp [Finsupp.mapRange_apply, smul_add]
      map_smul' := fun a r => by
        ext t
        simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }

lemma mapGr_single {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q]
    {p q : ℕ} (L : ⋀[R]^p M →ₗ[R] ⋀[R]^q M)
    (s : Set.powersetCard I p) (r : Q) :
    mapGr b L (Finsupp.single s r) =
      ((b.exteriorPower q).repr (L (b.exteriorPower p s))).mapRange (· • r) (zero_smul R r) := by
  rw [mapGr, Finsupp.lsum_single]
  rfl

lemma mapGr_id {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q] (p : ℕ) :
    mapGr b (Q := Q) (LinearMap.id : ⋀[R]^p M →ₗ[R] ⋀[R]^p M) = LinearMap.id := by
  ext s r t
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mapGr_single, LinearMap.id_apply,
    Module.Basis.repr_self, Finsupp.mapRange_single, one_smul]

lemma mapGr_zero {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q] (p q : ℕ) :
    mapGr b (Q := Q) (0 : ⋀[R]^p M →ₗ[R] ⋀[R]^q M) = 0 := by
  ext s r t
  simp [mapGr_single]

lemma mapGr_add {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q] {p q : ℕ}
    (L₁ L₂ : ⋀[R]^p M →ₗ[R] ⋀[R]^q M) :
    mapGr b (Q := Q) (L₁ + L₂) = mapGr b L₁ + mapGr b L₂ := by
  ext s r t
  simp [mapGr_single, Finsupp.mapRange_apply, add_smul]

lemma mapGr_smul {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q] {p q : ℕ}
    (a : R) (L : ⋀[R]^p M →ₗ[R] ⋀[R]^q M) :
    mapGr b (Q := Q) (a • L) = a • mapGr b L := by
  ext s r t
  simp [mapGr_single, Finsupp.mapRange_apply, mul_smul]

lemma mapGr_comp {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    {Q : Type u} [AddCommGroup Q] [Module R Q] {p q r : ℕ}
    (L₂ : ⋀[R]^q M →ₗ[R] ⋀[R]^r M) (L₁ : ⋀[R]^p M →ₗ[R] ⋀[R]^q M) :
    mapGr b (Q := Q) (L₂.comp L₁) = (mapGr b L₂).comp (mapGr b L₁) := by
  ext s x u
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mapGr_single, Finsupp.mapRange_apply]
  have hexp : L₁ (b.exteriorPower p s) =
      ∑ t ∈ ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s))).support,
        ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s)) t) • b.exteriorPower q t :=
    (basis_sum_support_repr (b.exteriorPower q) (L₁ (b.exteriorPower p s))).symm
  have hLHS : (b.exteriorPower r).repr (L₂ (L₁ (b.exteriorPower p s))) u • x =
      ∑ t ∈ ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s))).support,
        ((b.exteriorPower r).repr (L₂ (b.exteriorPower q t)) u *
          (b.exteriorPower q).repr (L₁ (b.exteriorPower p s)) t) • x := by
    conv_lhs => rw [hexp, map_sum, map_sum, finsupp_finset_sum_apply]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [hLHS]
  let f : Set.powersetCard I q →₀ Q :=
    ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s))).mapRange (· • x) (zero_smul R x)
  have hf_sum : f = ∑ t ∈ ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s))).support,
      Finsupp.single t (((b.exteriorPower q).repr (L₁ (b.exteriorPower p s)) t) • x) := by
    ext t
    rw [finsupp_finset_sum_apply]
    by_cases ht : t ∈ ((b.exteriorPower q).repr (L₁ (b.exteriorPower p s))).support
    · rw [Finset.sum_eq_single t]
      · simp [f, Finsupp.mapRange_apply]
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd ht h
    · have h0 : (b.exteriorPower q).repr (L₁ (b.exteriorPower p s)) t = 0 :=
        Finsupp.notMem_support_iff.mp ht
      rw [Finset.sum_eq_zero fun t' ht' => by
        have hne : t' ≠ t := fun h => ht (h ▸ ht')
        simp [hne]]
      simp only [f, Finsupp.mapRange_apply, h0, zero_smul]
  change _ = (mapGr b L₂ f) u
  rw [hf_sum, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mapGr_single, Finsupp.mapRange_apply, mul_smul]

end PermRegularCartan

end HodgeComputer.CechDeRham


