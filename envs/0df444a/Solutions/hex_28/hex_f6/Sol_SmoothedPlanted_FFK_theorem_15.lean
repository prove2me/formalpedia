-- Prove2me | solution 1 for SmoothedPlanted.FFK.theorem_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:58:16.624184+00:00
-- url     : https://prove2.me/submissions/847d08cc-103a-4a41-9161-15d14cb984ab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5d.hex_46.Thm_SmoothedPlanted_FFK_lemma_39
import Theorems.hex_4b.hex_4e.Thm_SmoothedPlanted_FFK_lemma_52
import Theorems.hex_87.hex_65.Thm_SmoothedPlanted_FFK_additive_lifted_rounding
import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_0c.hex_03.Def_SmoothedPlanted_FFK_Certifiable

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section
open SmoothedPlanted.FFK
open scoped Matrix.Norms.L2Operator
namespace ApproxRecovery

-- Restriction and counting arguments adapted from garyholm's Lemma 42
-- (Prove2Me a8c881a7-aab8-4746-bd79-32a7c1767d13) for nonoptimal witnesses.
lemma allows_restrict' {n q : ℕ} (Y : CSP (Fin n) q) (T : Finset (Fin n)) (s t : T)
    (a b : Fin q) : allows (restrictCSP Y T) s t a b = allows Y s.val t.val a b := by
  unfold allows
  by_cases h : s < t
  · rw [dif_pos h, dif_pos (show s.val < t.val from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ s.val < t.val from h)]
    by_cases h' : t < s
    · rw [dif_pos h', dif_pos (show t.val < s.val from h')]; rfl
    · rw [dif_neg h', dif_neg (show ¬ t.val < s.val from h')]

lemma inj_sum_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α → β)
    (he : Function.Injective e) (F : β → β → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    ∑ a, ∑ b, F (e a) (e b) ≤ ∑ x, ∑ y, F x y := by
  have h1 : ∀ a, ∑ b, F (e a) (e b) = ∑ y ∈ Finset.univ.image e, F (e a) y := by
    intro a; rw [Finset.sum_image (fun x _ y _ h => he h)]
  simp only [h1]
  rw [← Finset.sum_image (f := fun x => ∑ y ∈ Finset.univ.image e, F x y) (fun x _ y _ h => he h)]
  calc ∑ x ∈ Finset.univ.image e, ∑ y ∈ Finset.univ.image e, F x y
      ≤ ∑ x ∈ Finset.univ.image e, ∑ y, F x y :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => hF x y))
    _ ≤ ∑ x, ∑ y, F x y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => Finset.sum_nonneg (fun y _ => hF x y))

theorem outside {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (k : ℕ) (Δ : ℝ)
    (M : Gram (Fin n × Fin q)) (hM : liftedFeasible (incompatibility Y) k Δ M) :
    (∑ i ∈ Sᶜ, variableMass M i) ≤ theta (incompatibility (restrictCSP Y Sᶜ)) k Δ := by
  classical
  obtain ⟨⟨hP, h1, hdiag, hnn, hoff, hedge⟩, hvm⟩ := hM
  let e : (↥Sᶜ × Fin q) → Fin n × Fin q := fun x => (x.1.val, x.2)
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  let f : Option (↥Sᶜ × Fin q) → Option (Fin n × Fin q) := Option.map e
  let N : Gram (↥Sᶜ × Fin q) := M.submatrix f f
  have hNe : ∀ v w, N (some v) (some w) = M (some (e v)) (some (e w)) := fun v w => rfl
  set G := incompatibility Y
  set G' := incompatibility (restrictCSP Y Sᶜ)
  have hadj : ∀ v w, G'.Adj v w ↔ G.Adj (e v) (e w) := by
    intro v w
    simp only [G, G', incompatibility, SimpleGraph.fromRel_adj, allows_restrict', e, ne_eq,
      Prod.mk.injEq, Subtype.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (Prod.ext (Subtype.ext h.1) h.2), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 ⟨congrArg (fun x : (↥Sᶜ × Fin q) => x.1.val) h, congrArg Prod.snd h⟩, h2⟩
  have hfeas : liftedFeasible G' k Δ N := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hP.submatrix f
    · simpa [N, f] using h1
    · intro v; rw [hNe]; simpa [N, f] using hdiag (e v)
    · intro v w; rw [hNe]; exact hnn _ _
    · refine le_trans ?_ hoff
      have := inj_sum_le e he (fun x y => if x ≠ y then M (some x) (some y) else 0)
        (fun x y => by split_ifs <;> simp [hnn])
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
      rw [hNe]; simp only [he.ne_iff]
    · refine le_trans ?_ hedge
      have := inj_sum_le e he (fun x y => if G.Adj x y then M (some x) (some y) else 0)
        (fun x y => by split_ifs <;> simp [hnn])
      refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) this) (by norm_num)
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
      rw [hNe]; simp only [hadj]
    · intro i
      have := hvm i.val
      unfold variableMass at this ⊢
      simpa [hNe, e] using this
  have hmass : mass N = ∑ i ∈ Sᶜ, variableMass M i := by
    unfold mass variableMass
    rw [Fintype.sum_prod_type]
    simp only [hNe, e]
    exact Finset.sum_coe_sort Sᶜ (fun i => ∑ a, M (some (i, a)) (some (i, a)))
  rw [← hmass]
  apply le_csSup
  · refine ⟨∑ _ : ↥Sᶜ, (1:ℝ), ?_⟩
    rintro z ⟨N', hN', rfl⟩
    unfold mass
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => hN'.2 i
  · exact ⟨N, hfeas, rfl⟩

lemma recover {n q : ℕ} (Y : CSP (Fin n) q) (S : Finset (Fin n))
    (k : ℕ) (Δ η : ℝ) (hS : S.card = k)
    (M : Gram (Fin n × Fin q)) (hM : liftedFeasible (incompatibility Y) k Δ M)
    (hm : (k : ℝ) ≤ mass M + 1)
    (hsmall : theta (incompatibility (restrictCSP Y Sᶜ)) k Δ + 1 ≤ η * k / 2) :
    Recovery S (roundedSet M) k η := by
  classical
  have hout := outside Y S k Δ M hM
  have hvm := hM.2
  have hvnn : ∀ i, 0 ≤ variableMass M i := fun i =>
    Finset.sum_nonneg (fun a _ => hM.1.2.2.2.1 _ _)
  have hsum : (k : ℝ) ≤ (∑ i, variableMass M i) + 1 := by
    unfold mass at hm
    rw [Fintype.sum_prod_type] at hm
    exact hm
  rw [← Finset.sum_add_sum_compl S] at hsum
  set T := roundedSet M with hT
  have memT : ∀ i, i ∈ T ↔ 1/2 ≤ variableMass M i := by
    intro i; simp [hT, roundedSet]
  have hSle : ∑ i ∈ S, variableMass M i ≤ ∑ i ∈ S, (if i ∈ T then (1:ℝ) else 1/2) := by
    apply Finset.sum_le_sum; intro i _
    split_ifs with h
    · exact hvm i
    · rw [memT] at h; linarith
  have hCge : ∑ i ∈ Sᶜ, (if i ∈ T then (1/2:ℝ) else 0) ≤ ∑ i ∈ Sᶜ, variableMass M i := by
    apply Finset.sum_le_sum; intro i _
    split_ifs with h
    · exact (memT i).mp h
    · exact hvnn i
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter] at hSle
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, Finset.filter_mem_eq_inter] at hCge
  have hc1 := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ∈ T)
  rw [Finset.filter_mem_eq_inter] at hc1
  simp only [nsmul_eq_mul, mul_one, add_zero] at hSle hCge
  have hc2 := Finset.card_inter_add_card_sdiff T S
  rw [Finset.sdiff_eq_inter_compl, Finset.inter_comm T Sᶜ] at hc2
  have hc1r : ((S ∩ T).card : ℝ) + ((S.filter (fun i => i ∉ T)).card : ℝ) = k := by
    rw [← hS]; exact_mod_cast hc1
  have hc2r : ((T ∩ S).card : ℝ) + ((Sᶜ ∩ T).card : ℝ) = T.card := by exact_mod_cast hc2
  have hST : (S ∩ T).card = (T ∩ S).card := by rw [Finset.inter_comm]
  rw [hST] at hc1r hSle
  constructor <;> nlinarith


open Matrix
section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def col (f : I → J) : Matrix J I ℝ := Matrix.of fun j i => if j = f i then 1 else 0

lemma contraction (f : I → J) (hf : Function.Injective f) : ‖col f‖ ≤ 1 := by
  have he : (col f)ᴴ * col f = 1 := by
    ext i j
    simp [col,Matrix.mul_apply,Matrix.one_apply,hf.eq_iff,eq_comm]
  have hn := l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℝ)
  rw [conjTranspose_one,one_mul] at hn
  have h := l2_opNorm_conjTranspose_mul_self (col f)
  rw [he] at h
  have h1 : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by nlinarith
  nlinarith

lemma sandwich (A : Matrix I I ℝ) (B C : Matrix J I ℝ) (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1) :
    ‖B * A * Cᴴ‖ ≤ ‖A‖ := by
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb))

lemma entry (A : Matrix I I ℝ) (i j : I) : A i j ≤ ‖A‖ := by
  let f := fun (k : I) (_ : Unit) => k
  have h (k : I) : ‖(col (f k))ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact contraction _ (fun _ _ _ => Subsingleton.elim _ _)
  have he : (col (f i))ᴴ * A * ((col (f j))ᴴ)ᴴ = diagonal (fun _ : Unit => A i j) := by
    ext ⟨⟩ ⟨⟩
    simp [col,f,mul_apply]
  have hn := sandwich A _ _ (h i) (h j)
  rw [he,l2_opNorm_diagonal] at hn
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun _ : Unit => A i j) () |>.trans hn) |>.trans' (by simp))
end

lemma slack {n k : ℕ} {δ η Δ κ A B : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (hk : 1 ≤ κ) (ha : 0 < A) (hb : 0 < B) (hΔ : 0 ≤ Δ)
    (hsize : (4 / η) * (κ + (A+B+1) * Real.sqrt κ * Real.sqrt (n / δ)) ≤ (k : ℝ))
    (hbudget : Δ ≤ η ^ 2 * δ * (k : ℝ) ^ 2 / (16 * B ^ 2)) :
    1 ≤ k ∧ κ + A * Real.sqrt κ * Real.sqrt (n / δ) +
      B * Real.sqrt (((⌊Δ⌋₊:ℝ)+1) / δ) + 1 ≤ η * k / 2 := by
  have hs := (div_le_iff₀ he).mp (by rw [div_mul_eq_mul_div] at hsize; exact hsize :
    4 * (κ + (A+B+1) * Real.sqrt κ * Real.sqrt (n / δ)) / η ≤ (k:ℝ))
  have hk0 : 0 < κ := by linarith
  have hsc : 1 ≤ Real.sqrt κ * Real.sqrt (n / δ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hk)
      (Real.one_le_sqrt.mpr ((one_le_div hd).mpr (hd1.trans hn)))
  constructor
  · by_contra! hz
    have hz' : k = 0 := by omega
    rw [hz',Nat.cast_zero,zero_mul] at hs
    exact (not_lt.mpr hs) (by positivity)
  have h1 : Real.sqrt (Δ / δ) ≤ η*k / (4*B) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply (div_le_div_of_nonneg_right hbudget hd.le).trans
    exact le_of_eq (by field_simp; ring)
  have h2 : Real.sqrt (((⌊Δ⌋₊:ℝ)+1) / δ) ≤ Real.sqrt (Δ / δ) + Real.sqrt (n / δ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have h := div_le_div_of_nonneg_right (add_le_add (Nat.floor_le hΔ) hn) hd.le
    rw [add_div Δ] at h
    linarith [show 0 ≤ 2 * Real.sqrt (Δ / δ) * Real.sqrt (n / δ) by positivity]
  have h3 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hk) (Real.sqrt_nonneg (n / δ))
  have h4 := (le_div_iff₀ (by positivity : 0 < 4*B)).mp h1
  linarith [mul_le_mul_of_nonneg_left h2 hb.le,mul_le_mul_of_nonneg_left h3 hb.le]
end ApproxRecovery
open ApproxRecovery
theorem solution : ∃ C2 : ℝ, 0 < C2 ∧ ∀ q : ℕ, 1 ≤ q →
    ∃ C0 C1 : ℝ, 0 < C0 ∧ 0 < C1 ∧ ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      ∃ c : ℝ, ∃ N0 : ℕ, 0 < c ∧ 2 ≤ N0 ∧
      ∀ (n k : ℕ) (Δ δ η : ℝ) (Pi : Matrix (Fin q) (Fin q) ℝ)
        (S : Finset (Fin n)) (D : Pair (↑Sᶜ) → PMF (Relation q)),
        N0 ≤ n → 0 ≤ Δ → 0 < η → Certifiable n C0 δ Pi →
        (4 / η) * (conditionNumber Pi δ + C1 * Real.sqrt (conditionNumber Pi δ) *
          Real.sqrt (n / δ)) ≤ (k : ℝ) →
        Δ ≤ η ^ 2 * δ * (k : ℝ) ^ 2 / (16 * C2 ^ 2) →
        S.card = k → Dominates D Pi →
        1 - (n : ℝ) ^ (-c) ≤ ((outsideLaw D) (successEvent alg S k Δ η)).toReal := by
  obtain ⟨B,hB,h⟩ := lemma_52
  refine ⟨B,hB,?_⟩
  intro q hq
  obtain ⟨C,A,c,N,hC,hA,hc,hN,ht⟩ := h q hq
  obtain ⟨alg,hpoly,hlen,halg⟩ := additive_lifted_rounding q hq
  refine ⟨C,A+B+1,hC,by positivity,alg,hpoly,hlen,c,N,hc,hN,?_⟩
  intro n k Δ δ η P S D hn hΔ hη hcert hsize hbudget hS hd
  let a : Fin q := ⟨0,hq⟩
  have hδ := hcert.1
  have ha : δ ≤ P a a := sub_nonneg.mp (hcert.2.2.1.diag_nonneg (i := a))
  have hkappa : 1 ≤ conditionNumber P δ :=
    (one_le_div hδ).mpr (ha.trans (entry P a a))
  have hnn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hk,hslack⟩ := slack hnn hδ (ha.trans (hcert.2.1 a a).2)
    hη hkappa hA hB hΔ hsize hbudget
  let t := (⌊Δ⌋₊:ℝ) + 1
  have htpos : 0 < t := by unfold t; positivity
  have : IsProbabilityMeasure (outsideLaw D) := by unfold outsideLaw; infer_instance
  apply (ht n k S t δ P D hn hS htpos hcert hd).trans
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hw σ Y hY hσ
  have hcons : Consistent Y S σ t := le_trans (show ((violations Y S σ).card : ℝ) ≤ Δ from hσ)
    (Nat.lt_floor_add_one Δ).le
  have hkn : k ≤ n := by rw [← hS]; simpa using Finset.card_le_univ S
  obtain ⟨M,hM,hm,he⟩ := halg ⟨n,k,⌊Δ⌋₊,Y⟩ hk hkn
  have hopt := lemma_39 Y S σ k t htpos.le hk hS hcons
  rw [he]
  apply recover Y S k t η hS M hM (hopt.ge.trans hm)
  rw [hY]
  exact le_trans (add_le_add_left hw 1) hslack

end
