-- Prove2me | solution 1 for DepthOneCSS.qrm15_props
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:58:55.580721+00:00
-- url     : https://prove2.me/submissions/e63925bc-588c-42a3-851b-23ddbe9f329b

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_402edd72

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma mem_perp {ι : Type*} [Fintype ι] (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

def cLin : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BVec (Fin 15) where
  toFun := cMu
  map_add' a b := by funext i; simp [cMu, add_dotProduct]
  map_smul' c a := by funext i; simp [cMu, smul_dotProduct]

lemma cLin_apply (μ : Fin 4 → ZMod 2) : cLin μ = cMu μ := rfl

lemma SX_eq : qrm15.SX = LinearMap.range cLin := by
  show Submodule.span (ZMod 2) (Set.range cMu) = LinearMap.range cLin
  have : Set.range cMu = (LinearMap.range cLin : Set (BVec (Fin 15))) := by
    rw [LinearMap.coe_range]; rfl
  rw [this, Submodule.span_eq]

lemma mem_SX (g : BVec (Fin 15)) : g ∈ qrm15.SX ↔ ∃ μ, cMu μ = g := by
  rw [SX_eq, LinearMap.mem_range]; rfl

lemma cMu_dot (μ : Fin 4 → ZMod 2) (z : BVec (Fin 15)) :
    cMu μ ⬝ᵥ z = μ ⬝ᵥ ∑ i, z i • rmLabel i := by
  simp only [cMu, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma perp_SX_iff (z : BVec (Fin 15)) : z ∈ perp qrm15.SX ↔ ∑ i, z i • rmLabel i = 0 := by
  rw [mem_perp, SX_eq]
  constructor
  · intro h
    funext j
    have := h (cMu (Pi.single j 1)) ⟨_, rfl⟩
    rw [cMu_dot] at this
    simpa [dotProduct, Pi.single_apply] using this
  · rintro h y ⟨μ, rfl⟩
    rw [cLin_apply, cMu_dot, h, dotProduct_zero]

lemma wt_cast (z : BVec (Fin 15)) : ((wt z : ℕ) : ZMod 2) = ∑ i, z i := by
  simp only [wt, supp]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro i _
  rcases zmod2_cases (z i) with h | h <;> simp [h]

lemma ones_dot (z : BVec (Fin 15)) : allOnes15 ⬝ᵥ z = (wt z : ZMod 2) := by
  rw [wt_cast]
  simp [allOnes15, dotProduct]

lemma SZ_iff (z : BVec (Fin 15)) :
    z ∈ qrm15.SZ ↔ (∑ i, z i • rmLabel i = 0 ∧ Even (wt z)) := by
  show z ∈ perp (qrm15.SX ⊔ Submodule.span (ZMod 2) {allOnes15}) ↔ _
  rw [← perp_SX_iff, ← ZMod.natCast_eq_zero_iff_even, ← ones_dot, mem_perp, mem_perp]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy),
      h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [add_dotProduct, h1 a ha, smul_dotProduct, h2, smul_zero, add_zero]

lemma dot_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).Nondegenerate := by
  constructor
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this

lemma dot_refl {ι : Type*} [Fintype ι] :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).IsRefl := by
  intro x y h
  have h' : x ⬝ᵥ y = 0 := h
  show y ⬝ᵥ x = 0
  rw [dotProduct_comm]; exact h'

lemma perp_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι)) :
    perp (perp Y) = Y :=
  LinearMap.BilinForm.orthogonal_orthogonal dot_nondeg dot_refl Y

lemma perp_SZ : perp qrm15.SZ = qrm15.SX ⊔ Submodule.span (ZMod 2) {allOnes15} := by
  show perp (perp (qrm15.SX ⊔ Submodule.span (ZMod 2) {allOnes15})) = _
  exact perp_perp _

lemma ones_not_SX : allOnes15 ∉ qrm15.SX := by
  rw [mem_SX]
  rintro ⟨μ, hμ⟩
  revert μ
  unfold cMu allOnes15 rmLabel
  decide

lemma supp_sum (v : BVec (Fin 15)) : ∑ i, v i • rmLabel i = ∑ i ∈ supp v, rmLabel i := by
  rw [supp, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro i _
  rcases zmod2_cases (v i) with h | h <;> simp [h]

lemma rmLabel_ne : ∀ i : Fin 15, rmLabel i ≠ 0 := by
  unfold rmLabel; decide

lemma LZ_iff (v : BVec (Fin 15)) :
    v ∈ qrm15.LZ ↔ (∑ i, v i • rmLabel i = 0 ∧ ¬ Even (wt v)) := by
  show v ∈ perp qrm15.SX ∧ v ∉ qrm15.SZ ↔ _
  rw [perp_SX_iff, SZ_iff]
  tauto

lemma LZ_wt (v : BVec (Fin 15)) (hv : v ∈ qrm15.LZ) : 3 ≤ wt v := by
  rw [LZ_iff] at hv
  obtain ⟨h1, h2⟩ := hv
  by_contra hlt
  push Not at hlt
  interval_cases hw : wt v
  · exact h2 (by decide)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
    rw [supp_sum, hi, Finset.sum_singleton] at h1
    exact rmLabel_ne i h1
  · exact h2 (by decide)

lemma line_vec : lab [1, 2, 3] ∈ qrm15.LZ ∧ wt (lab [1, 2, 3] : BVec (Fin 15)) = 3 := by
  rw [LZ_iff]
  unfold lab wt supp rmLabel
  decide

lemma dZ_eq : qrm15.dZ = 3 := by
  apply le_antisymm
  · calc qrm15.dZ ≤ (wt (lab [1, 2, 3] : BVec (Fin 15)) : ℕ∞) := iInf₂_le _ line_vec.1
      _ = 3 := by rw [line_vec.2]; rfl
  · apply le_iInf₂
    intro v hv
    exact_mod_cast LZ_wt v hv

lemma line_prop (z : BVec (Fin 15)) (hz : z ∈ qrm15.LZ) (hw : wt z = 3) : IsRMLine (supp z) := by
  rw [LZ_iff] at hz
  refine ⟨hw, ?_⟩
  rw [← supp_sum]; exact hz.1

lemma LX_eq : qrm15.LX = {v | ∃ g ∈ qrm15.SX, v = allOnes15 + g} := by
  ext v
  show v ∈ perp qrm15.SZ ∧ v ∉ qrm15.SX ↔ _
  rw [perp_SZ]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rcases zmod2_cases c with hc | hc
    · subst hc
      exact absurd (by simpa using ha) h2
    · subst hc
      exact ⟨a, ha, by rw [one_smul, add_comm]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [add_comm]
      exact Submodule.add_mem_sup hg (Submodule.mem_span_singleton_self _)
    · intro h
      apply ones_not_SX
      have := Submodule.sub_mem _ h hg
      simpa using this

lemma wt_compl : ∀ μ : Fin 4 → ZMod 2, μ ≠ 0 → wt (allOnes15 + cMu μ) = 7 := by
  unfold wt supp allOnes15 cMu rmLabel
  decide

lemma wt_ones : wt allOnes15 = 15 := by
  unfold wt supp allOnes15
  decide

lemma wt_LX_all : ∀ μ : Fin 4 → ZMod 2, 7 ≤ wt (allOnes15 + cMu μ) := by
  unfold wt supp allOnes15 cMu rmLabel
  decide

lemma dX_eq : qrm15.dX = 7 := by
  have hmem : allOnes15 + cMu (Pi.single 0 1) ∈ qrm15.LX := by
    rw [LX_eq]
    exact ⟨cMu (Pi.single 0 1), (mem_SX _).mpr ⟨_, rfl⟩, rfl⟩
  apply le_antisymm
  · calc qrm15.dX ≤ (wt (allOnes15 + cMu (Pi.single 0 1)) : ℕ∞) := iInf₂_le _ hmem
      _ = 7 := by rw [wt_compl _ (by decide)]; rfl
  · apply le_iInf₂
    intro v hv
    rw [LX_eq] at hv
    obtain ⟨g, hg, rfl⟩ := hv
    obtain ⟨μ, rfl⟩ := (mem_SX g).mp hg
    exact_mod_cast wt_LX_all μ

lemma wt_SX : ∀ μ : Fin 4 → ZMod 2, cMu μ ≠ 0 → wt (cMu μ) = 8 := by
  unfold wt supp cMu rmLabel
  decide

lemma wt_mod8 : ∀ (lam : ZMod 2) (μ : Fin 4 → ZMod 2),
    ((wt (cMu μ + lam • allOnes15) : ℕ) : ZMod 8) = 7 * lam.val := by
  unfold wt supp cMu rmLabel allOnes15
  decide

lemma wt_mod8' (lam : ZMod 2) (a : BVec (Fin 15)) (h : a - lam • allOnes15 ∈ qrm15.SX) :
    (wt a : ZMod 8) = 7 * lam.val := by
  obtain ⟨μ, hμ⟩ := (mem_SX _).mp h
  have : a = cMu μ + lam • allOnes15 := by rw [hμ]; abel
  rw [this]
  exact wt_mod8 lam μ

lemma list_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} (l : List α)
    (d : α → BVec ι → ℂ) :
    (l.map fun i => Matrix.diagonal (d i)).prod =
      Matrix.diagonal (fun x => (l.map fun i => d i x).prod) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Matrix.diagonal_mul_diagonal]

noncomputable abbrev ζ : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)

lemma transT_eq : transversalT15 = Matrix.diagonal (fun x => ζ ^ wt x) := by
  unfold transversalT15 tGateOn
  rw [list_prod_diag]
  congr 1
  funext x
  rw [← Fin.prod_univ_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  unfold wt supp
  congr 1
  apply Finset.filter_congr
  intro i _
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma ζ_pow_eight : ζ ^ 8 = 1 := by
  rw [← Complex.exp_nat_mul]
  have : ((8 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = 2 * Real.pi * I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma ζ_pow_seven : ζ ^ 7 = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I) := by
  have h8 := ζ_pow_eight
  have hne : ζ ≠ 0 := Complex.exp_ne_zero _
  have : ζ ^ 7 * ζ = 1 := by rw [← pow_succ]; exact h8
  have hinv : ζ ^ 7 = ζ⁻¹ := eq_inv_of_mul_eq_one_left this
  rw [hinv, ← Complex.exp_neg, neg_mul]

lemma ζ_pow_mod (n m : ℕ) (h : (n : ZMod 8) = (m : ZMod 8)) : ζ ^ n = ζ ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n 8, ← Nat.div_add_mod m 8, h, pow_add, pow_add, pow_mul, pow_mul,
    ζ_pow_eight, one_pow, one_pow]

lemma transT_action (lam : BVec (Fin 1)) :
    transversalT15 *ᵥ logicalState qrm15 (fun _ => allOnes15) lam =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I * ((lam 0).val : ℂ)) •
        logicalState qrm15 (fun _ => allOnes15) lam := by
  rw [transT_eq]
  funext x
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold logicalState
  have hs : ∑ j, lam j • allOnes15 = lam 0 • allOnes15 := Fin.sum_univ_one _
  split_ifs with h
  all_goals rw [hs] at h
  · rw [mul_one, mul_one]
    have hw := wt_mod8' (lam 0) x h
    rcases zmod2_cases (lam 0) with hl | hl
    · rw [hl] at hw ⊢
      have : ζ ^ wt x = ζ ^ 0 := ζ_pow_mod _ _ (by rw [hw]; simp)
      rw [this]
      simp
    · rw [hl] at hw ⊢
      have : ζ ^ wt x = ζ ^ 7 := ζ_pow_mod _ _ (by rw [hw]; simp [ZMod.val_one])
      rw [this, ζ_pow_seven]
      simp [ZMod.val_one]
  · simp

lemma cMu_ker : ∀ μ : Fin 4 → ZMod 2, cMu μ = 0 → μ = 0 := by
  unfold cMu rmLabel; decide

lemma cLin_inj : Function.Injective cLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro μ hμ
  exact cMu_ker μ hμ

lemma finrank_SX : Module.finrank (ZMod 2) qrm15.SX = 4 := by
  rw [SX_eq, LinearMap.finrank_range_of_inj cLin_inj]
  simp

lemma ones_ne_zero : allOnes15 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [allOnes15] at this

lemma finrank_sup :
    Module.finrank (ZMod 2) ↥(qrm15.SX ⊔ Submodule.span (ZMod 2) {allOnes15}) = 5 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq qrm15.SX
    (Submodule.span (ZMod 2) {allOnes15})
  have hinf : qrm15.SX ⊓ Submodule.span (ZMod 2) {allOnes15} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h2
    rcases zmod2_cases c with hc | hc
    · subst hc; simp
    · subst hc; exact absurd (by simpa using h1) ones_not_SX
  rw [hinf, finrank_bot, add_zero, finrank_SX, finrank_span_singleton ones_ne_zero] at h
  omega

lemma numLogical_eq : qrm15.numLogical = 1 := by
  unfold CSSCode.numLogical
  rw [perp_SZ, finrank_sup, finrank_SX]

end P2M_402edd72

open P2M_402edd72 in
theorem solution :
    qrm15.IsValid ∧ qrm15.numLogical = 1 ∧
    (∀ z : BVec (Fin 15), z ∈ perp qrm15.SX ↔ ∑ i, z i • rmLabel i = 0) ∧
    (∀ z : BVec (Fin 15), z ∈ qrm15.SZ ↔ (∑ i, z i • rmLabel i = 0 ∧ Even (wt z))) ∧
    qrm15.dZ = 3 ∧ (∀ z ∈ qrm15.LZ, wt z = 3 → IsRMLine (supp z)) ∧
    qrm15.LX = {v | ∃ g ∈ qrm15.SX, v = allOnes15 + g} ∧
    (∀ μ : Fin 4 → ZMod 2, μ ≠ 0 → wt (allOnes15 + cMu μ) = 7) ∧ wt allOnes15 = 15 ∧
    qrm15.dX = 7 ∧
    (∀ g ∈ qrm15.SX, g ≠ 0 → wt g = 8) ∧
    (∀ (lam : ZMod 2) (a : BVec (Fin 15)), a - lam • allOnes15 ∈ qrm15.SX →
      (wt a : ZMod 8) = 7 * lam.val) ∧
    ∀ lam : BVec (Fin 1),
      transversalT15 *ᵥ logicalState qrm15 (fun _ => allOnes15) lam =
        Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I * ((lam 0).val : ℂ)) •
          logicalState qrm15 (fun _ => allOnes15) lam := by
  refine ⟨?_, ?_, perp_SX_iff, SZ_iff, dZ_eq, line_prop, LX_eq, wt_compl, wt_ones, dX_eq, ?_,
    wt_mod8', transT_action⟩
  · show qrm15.SX ≤ perp qrm15.SZ
    rw [perp_SZ]
    exact le_sup_left
  · exact numLogical_eq
  · intro g hg hne
    obtain ⟨μ, rfl⟩ := (mem_SX g).mp hg
    exact wt_SX μ hne
