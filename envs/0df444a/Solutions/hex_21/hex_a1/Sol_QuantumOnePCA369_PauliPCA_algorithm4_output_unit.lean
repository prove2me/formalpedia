-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_output_unit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:46.401061+00:00
-- url     : https://prove2.me/submissions/2676bdb8-300e-48f9-964c-628e0cde79d3

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
namespace QuantumOnePCA369.PauliPCA.NormAux
open MITMSynthesis QuantumOnePCA369.PauliPCA Matrix
theorem tbind_val {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem tpure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
theorem funCalcC_val (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val = fun i j => ∑ l, (ch.eig d A).2 i l * ((g ((ch.eig d A).1 l) : ℝ) : ℂ) *
      star ((ch.eig d A).2 j l) := rfl
theorem funCalcC_herm (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [funCalcC_val]
  dsimp only
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring
theorem lepskii_val (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : ∃ i0 : ℕ, (lepskii ch d M βmin2 βmax2 δ X).val =
      Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, (funCalcC ch (clip (Real.sqrt (↑M * (2 ^ i0 * βmin2) /
      Real.log (4 * ↑d * ↑(lepskiiI βmin2 βmax2) / δ)))) (X (i0 * M + ↑m))).val a b :=
  ⟨_, rfl⟩
theorem avg_herm {d M : ℕ} (Y : Fin M → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ m, (Y m).IsHermitian) :
    (Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, Y m a b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun b a => ?_
  simp only [Matrix.of_apply]
  rw [star_mul', star_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun m _ => (hY m).apply b a
theorem lepskii_herm (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : (lepskii ch d M βmin2 βmax2 δ X).val.IsHermitian := by
  obtain ⟨i0, h⟩ := lepskii_val ch d M βmin2 βmax2 δ X
  rw [h]
  exact avg_herm _ fun m => funCalcC_herm ch _ _
theorem alg3Decode_herm (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ) (R : ℕ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (rnd : Fin R → SymF2 m × Bits m)
    (out : Fin R → Bits m → Bits ℓ → Bits n) (s : Bits ℓ) :
    ((alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s).IsHermitian := by
  have hX : (alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s =
      (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ)
        (fun r => if h : r < R then (alg3Rounds n ℓ m k₀ R U rnd out).val ⟨r, h⟩ s else 0)).val := by
    unfold alg3Decode
    simp only [tbind_val]
    simp only [tab, op]
  rw [hX]
  exact lepskii_herm _ _ _ _ _ _ _
theorem headBit_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    headBit (Fin.cons c t : Bits (J' + 1)) = c := by
  unfold headBit
  rw [dif_pos (Nat.succ_pos _)]
  rfl
theorem tailBits_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    tailBits J' (Fin.cons c t : Bits (J' + 1)) = t := by
  funext i
  unfold tailBits
  rw [dif_pos (by omega)]
  rfl
theorem sum_bits_succ {J' : ℕ} (f : Bits (J' + 1) → ℂ) :
    ∑ y, f y = ∑ t : Bits J', (f (Fin.cons 0 t) + f (Fin.cons 1 t)) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fin.sum_univ_two (fun c : Fin 2 => f (Fin.cons c t))
theorem matMulC_val {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ ℂ)
    (B : Matrix κ μ ℂ) : (matMulC A B).val = A * B := by
  ext i j
  simp [matMulC, tab, sumC, op, Matrix.mul_apply]
theorem iso_entry {ι κ : Type} [Fintype ι] [DecidableEq κ] {U : Matrix ι κ ℂ} (hU : IsIsometry U)
    (i j : κ) : ∑ t, star (U t i) * U t j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hU i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this
theorem mergeU_iso {J' w : ℕ} (U0 U1 : Matrix (Bits J') (Fin w) ℂ) (h0 : IsIsometry U0)
    (h1 : IsIsometry U1) : IsIsometry (mergeU (J := J' + 1) (J' := J') U0 U1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  unfold IsIsometry
  ext a b
  rw [Matrix.mul_apply, sum_bits_succ]
  simp only [Matrix.conjTranspose_apply, mergeU, headBit_cons, tailBits_cons, Matrix.one_apply]
  by_cases ha : a.val < w <;> by_cases hb : b.val < w
  · simp only [ha, hb, dif_pos, if_true, h10, h10.symm, if_false, star_zero, mul_zero, add_zero]
    rw [iso_entry h0]
    simp [Fin.ext_iff]
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact hb (hab ▸ ha)
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact ha (hab ▸ hb)
  · simp only [ha, hb, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, zero_add]
    rw [iso_entry h1]
    simp only [Fin.ext_iff]
    congr 1
    apply propext
    omega
theorem mul_cols_iso {ι : Type} [Fintype ι] {w w' : ℕ} (A : Matrix ι (Fin w) ℂ) (E : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsIsometry A) (hE : IsIsometry E) (hw : w' ≤ w) :
    IsIsometry (A * Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) := by
  unfold IsIsometry at *
  have hB : (Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) =
      E.submatrix id (Fin.castLE hw) := rfl
  rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.conjTranspose, hA,
    Matrix.one_mul, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hE, Matrix.submatrix_one _ (Fin.castLE_injective hw)]
def IsoFam {L J : ℕ} (x : Σ w : ℕ, Bits L → Matrix (Bits J) (Fin w) ℂ) : Prop :=
  ∀ s, IsIsometry (x.2 s)
theorem stages_iso (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) :
    ∀ j, IsoFam (alg4Stages ch n k M p δL rnd out j).val
  | 0 => by
    intro s
    show (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)).conjTranspose *
      (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)) = 1
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [Matrix.mul_apply]
  | j + 1 => by
    have ih := stages_iso ch n k M p δL rnd out j
    have hM : ∀ s' : Bits (n - (j + 1)), IsIsometry (mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 1))) :=
      fun s' => mergeU_iso _ _ (ih _) (ih _)
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      intro s
      simp only [tbind_val, tpure_val]
      have hE := (ch.spec _ _ (alg3Decode_herm ch n (n - (j + 1)) (j + 1)
        (2 * (alg4Stages ch n k M p δL rnd out j).val.fst) k M
        (p / 2 ^ (n - (j + 1))) δL (alg4Rounds n k M p j)
        (fun s => mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 1)))
        (rnd ⟨j, h.1⟩) (fun r x jj => out ⟨⟨j, h.1⟩, (r, x, jj)⟩) s)).1
      have := mul_cols_iso _ _ (hM s) hE (min_le_right k _)
      rw [← matMulC_val] at this
      exact this
    · rw [dif_neg h]
      intro s
      exact hM s
theorem stages_pos (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    ∀ j, 1 ≤ (alg4Stages ch n k M p δL rnd out j).val.1
  | 0 => le_refl _
  | j + 1 => by
    have ih := stages_pos ch n k M p δL rnd out hk j
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      simp only [tbind_val, tpure_val]
      exact le_min hk (by omega)
    · rw [dif_neg h]
      simp only [tpure_val]
      omega
theorem normSq2_ofReal {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ((normSq2 v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  unfold normSq2 dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl
theorem normSq2_iso {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (U : Matrix ι κ ℂ)
    (hU : IsIsometry U) (v : κ → ℂ) : normSq2 (U *ᵥ v) = normSq2 v := by
  have h : ((normSq2 (U *ᵥ v) : ℝ) : ℂ) = ((normSq2 v : ℝ) : ℂ) := by
    rw [normSq2_ofReal, normSq2_ofReal, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    unfold IsIsometry at hU
    rw [hU, Matrix.one_mulVec]
  exact_mod_cast h
theorem col_norm {w : ℕ} (E : Matrix (Fin w) (Fin w) ℂ) (hE : IsIsometry E) (hw : 0 < w) :
    normSq2 (fun b : Fin w => if hw : 0 < w then E b ⟨0, hw⟩ else 0) = 1 := by
  have h : ((normSq2 (fun b : Fin w => if hw : 0 < w then E b ⟨0, hw⟩ else 0) : ℝ) : ℂ) = 1 := by
    rw [normSq2_ofReal]
    simp only [dif_pos hw, dotProduct, Pi.star_apply]
    rw [iso_entry hE]
    simp
  exact_mod_cast h
theorem reindex_norm {n : ℕ} (hn : 0 < n) (ψ : Bits (n - 1 + 1) → ℂ) :
    normSq2 (fun x : Bits n => ψ (fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else 0)) =
      normSq2 ψ := by
  unfold normSq2
  refine Fintype.sum_bijective (fun x : Bits n => (fun i : Fin (n - 1 + 1) =>
    if hi : i.val < n then x ⟨i.val, hi⟩ else 0)) ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · intro x x' hxx
    funext i
    have := congrFun hxx ⟨i.val, by omega⟩
    simpa [i.isLt] using this
  · intro y
    refine ⟨fun i => y ⟨i.val, by omega⟩, ?_⟩
    funext i
    simp only [dif_pos (show i.val < n by omega)]
theorem mulVecC_val {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    (mulVecC A v).val = A *ᵥ v := by
  funext i
  simp [mulVecC, tab, sumC, op, Matrix.mulVec, dotProduct]
theorem final_norm (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    normSq2 (alg4Final ch n k M p δL rnd out).val.toVec = 1 := by
  unfold alg4Final
  simp only [tbind_val]
  by_cases hn : 0 < n
  · rw [dif_pos hn]
    simp only [tbind_val, tpure_val]
    have hU := mergeU_iso (J' := n - 1)
      ((alg4Stages ch n k M p δL rnd out (n - 1)).val.2 (childBits (n - (n - 1)) (fun _ => 0 : Bits (n - (n - 1 + 1))) 0))
      ((alg4Stages ch n k M p δL rnd out (n - 1)).val.2 (childBits (n - (n - 1)) (fun _ => 0 : Bits (n - (n - 1 + 1))) 1))
      (stages_iso ch n k M p δL rnd out (n - 1) _) (stages_iso ch n k M p δL rnd out (n - 1) _)
    have hE := (ch.spec _ _ (alg3Decode_herm ch n (n - (n - 1 + 1)) (n - 1 + 1)
        (2 * (alg4Stages ch n k M p δL rnd out (n - 1)).val.fst) k M
        (p / 2 ^ (n - (n - 1 + 1))) δL (alg4Rounds n k M p (n - 1))
        (fun s => mergeU (J := n - 1 + 1) (J' := n - 1)
          ((alg4Stages ch n k M p δL rnd out (n - 1)).val.snd (childBits (n - (n - 1)) s 0))
          ((alg4Stages ch n k M p δL rnd out (n - 1)).val.snd (childBits (n - (n - 1)) s 1)))
        (rnd ⟨n - 1, by omega⟩) (fun r x jj => out ⟨⟨n - 1, by omega⟩, (r, x, jj)⟩)
        (fun _ => 0))).1
    have hw : 0 < 2 * (alg4Stages ch n k M p δL rnd out (n - 1)).val.fst := by
      have := stages_pos ch n k M p δL rnd out hk (n - 1)
      omega
    have key := reindex_norm hn (mergeU (J := n - 1 + 1) (J' := n - 1)
      ((alg4Stages ch n k M p δL rnd out (n - 1)).val.2 (childBits (n - (n - 1)) (fun _ => 0 : Bits (n - (n - 1 + 1))) 0))
      ((alg4Stages ch n k M p δL rnd out (n - 1)).val.2 (childBits (n - (n - 1)) (fun _ => 0 : Bits (n - (n - 1 + 1))) 1)) *ᵥ
      (fun b => if hw : 0 < 2 * (alg4Stages ch n k M p δL rnd out (n - 1)).val.fst then
        (ch.eig _ ((alg3Decode ch n (n - (n - 1 + 1)) (n - 1 + 1)
        (2 * (alg4Stages ch n k M p δL rnd out (n - 1)).val.fst) k M
        (p / 2 ^ (n - (n - 1 + 1))) δL (alg4Rounds n k M p (n - 1))
        (fun s => mergeU (J := n - 1 + 1) (J' := n - 1)
          ((alg4Stages ch n k M p δL rnd out (n - 1)).val.snd (childBits (n - (n - 1)) s 0))
          ((alg4Stages ch n k M p δL rnd out (n - 1)).val.snd (childBits (n - (n - 1)) s 1)))
        (rnd ⟨n - 1, by omega⟩) (fun r x jj => out ⟨⟨n - 1, by omega⟩, (r, x, jj)⟩)).val
        (fun _ => 0))).2 b ⟨0, hw⟩ else 0))
    rw [normSq2_iso _ hU, col_norm _ hE hw] at key
    rw [← key]
    rfl
  · rw [dif_neg hn]
    have : n = 0 := by omega
    subst this
    simp [op, VecDesc.toVec, normSq2]
    exact funext fun i => i.elim0
theorem basis_norm {n : ℕ} (x : Bits n) : normSq2 (VecDesc.basis x).toVec = 1 := by
  unfold normSq2 VecDesc.toVec
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ x) h
theorem ite_prop {α : Type 1} {c : Prop} [Decidable c] (P Q : α) (Φ : α → Prop) (hP : Φ P) (hQ : Φ Q) :
    Φ (if c then P else Q) := by
  split <;> assumption
end QuantumOnePCA369.PauliPCA.NormAux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.NormAux in
theorem solution : ∀ (ch : SpectralChooser) (CM : ℝ) (n : ℕ) (Δ η ε δ : ℝ),
    1 ≤ n → 0 < Δ → 0 < η → 0 < ε →
    ∀ (r : (alg4 ch CM n Δ η ε δ).Rand) (y : (alg4 ch CM n Δ η ε δ).Copy → Bits n),
      normSq2 ((alg4 ch CM n Δ η ε δ).output r y).toVec = 1 := by
  intro ch CM n Δ η ε δ hn hΔ hη hε
  have hk : 1 ≤ alg4k n Δ η ε := by
    unfold alg4k
    have : 0 < (n : ℝ) * η / (Δ * ε) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr this))
  unfold alg4
  refine ite_prop _ _ (fun P : PauliProtocol n (VecDesc n) => ∀ r y, normSq2 (P.output r y).toVec = 1)
    ?_ ?_
  · intro r y
    exact basis_norm 0
  · intro r y
    exact final_norm ch n _ _ _ _ r y hk
