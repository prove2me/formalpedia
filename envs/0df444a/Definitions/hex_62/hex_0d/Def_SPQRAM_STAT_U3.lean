-- Prove2me | Definitions.hex_62.hex_0d.Def_SPQRAM_STAT_U3
-- name    : SPQRAM_STAT_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:34:59.73828+00:00
-- url     : https://prove2.me/theorems/620d3e26-e7a2-572b-b20e-7320340f5739
-- title:
--   Static imprecision proof library, part 3
-- statement:
--   Supporting library for the static-imprecision bound of the scalable passive QRAM (Theorem `static_query_bound`): spectral-norm estimates (Duhamel bound, branch-local Hamiltonian error) and the exact intertwining of the branch Hamiltonian with the path Hamiltonian. It contains auxiliary definitions together with the lemmas proved about them; it is used only as a dependency of the static query bound.
-- source:
--   Scalable Passive QRAM mission; static imprecision theorem (noise robustness under static Hamiltonian errors)

import Definitions.hex_9e.hex_8d.Def_SPQRAM_STAT_U2
import Theorems.hex_93.hex_5a.Thm_ScalablePassiveQRAM_Device_branch_separation
import Theorems.hex_dc.hex_b2.Thm_ScalablePassiveQRAM_Device_final_history
import Theorems.hex_f5.hex_a0.Thm_ScalablePassiveQRAM_Device_deterministic_transfer
import Mathlib

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma vnorm_eq {a : Type} [Fintype a] (f : a → ℂ) : vnorm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ a)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma vnorm_mulVec_le {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (f : a → ℂ) :
    vnorm (A *ᵥ f) ≤ spectralNorm A * vnorm f := by
  rw [vnorm_eq, vnorm_eq, spectralNorm, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

lemma spectralNorm_le_of {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f, vnorm (A *ᵥ f) ≤ c * vnorm f) : spectralNorm A ≤ c := by
  unfold spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have := h (WithLp.ofLp x)
  rw [vnorm_eq, vnorm_eq, WithLp.toLp_ofLp] at this
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ = ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ a)‖ := by
        rw [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp]
    _ ≤ c * ‖x‖ := this

lemma spectralNorm_nonneg {a : Type} [Fintype a] [DecidableEq a] (A : Op a) : 0 ≤ spectralNorm A :=
  norm_nonneg _

lemma spectralNorm_add_le {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  unfold spectralNorm; rw [map_add]; exact norm_add_le _ _

lemma spectralNorm_sum_le {a ι : Type} [Fintype a] [DecidableEq a] (s : Finset ι) (A : ι → Op a) :
    spectralNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, spectralNorm (A i) := by
  unfold spectralNorm; rw [map_sum]; exact norm_sum_le _ _

lemma spectralNorm_mul_le {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  unfold spectralNorm; rw [map_mul]; exact norm_mul_le _ _

lemma vnorm_sub_le {a : Type} [Fintype a] (f g : a → ℂ) : vnorm (f - g) ≤ vnorm f + vnorm g := by
  rw [vnorm_eq, vnorm_eq, vnorm_eq]
  exact norm_sub_le (WithLp.toLp 2 f : EuclideanSpace ℂ a) (WithLp.toLp 2 g)

lemma vnorm_add_le {a : Type} [Fintype a] (f g : a → ℂ) : vnorm (f + g) ≤ vnorm f + vnorm g := by
  rw [vnorm_eq, vnorm_eq, vnorm_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ a) (WithLp.toLp 2 g)

lemma duhamel_vec {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) (f : a → ℂ) :
    vnorm (evolve A t *ᵥ f - evolve B t *ᵥ f) ≤ |t| * spectralNorm (A - B) * vnorm f := by
  rw [← Matrix.sub_mulVec]
  calc vnorm ((evolve A t - evolve B t) *ᵥ f) ≤ spectralNorm (evolve A t - evolve B t) * vnorm f :=
        vnorm_mulVec_le _ _
    _ ≤ |t| * spectralNorm (A - B) * vnorm f := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact matrix_exp_toolkit.2.2.2.2.2 A B t hA hB

lemma le_foldl_max_of_mem (l : List ℝ) (a v : ℝ) (hv : v ∈ l) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hv
  | cons y t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with h | h
    · subst h
      have : ∀ (l : List ℝ) (b : ℝ), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; simp
        | cons z t' ih' => intro b; simp only [List.foldl_cons]; exact (le_max_left b z).trans (ih' _)
      exact (le_max_right a v).trans (this t _)
    · exact ih _ h

lemma foldl_max_nonneg (l : List ℝ) : 0 ≤ l.foldl max 0 := by
  have : ∀ (l : List ℝ) (b : ℝ), b ≤ l.foldl max b := by
    intro l; induction l with
    | nil => intro b; simp
    | cons z t' ih' => intro b; simp only [List.foldl_cons]; exact (le_max_left b z).trans (ih' _)
  exact this l 0

def Wx {n : ℕ} (E : StaticErrors n) (x : Address n) : ℝ := ∑ α ∈ (Gx E x)ᶜ, E.bound α

lemma Wx_le {n : ℕ} (E : StaticErrors n) (x : Address n) : Wx E x ≤ branchWeight E := by
  unfold branchWeight
  apply le_foldl_max_of_mem
  rw [List.mem_map]
  refine ⟨x, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  unfold Wx
  rw [Finset.sum_congr rfl (g := fun α => if α ∈ (Gx E x)ᶜ then E.bound α else 0)
    (fun α _ => by split_ifs <;> simp_all [Gx])]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma branchWeight_nonneg {n : ℕ} (E : StaticErrors n) : 0 ≤ branchWeight E := by
  unfold branchWeight; exact foldl_max_nonneg _

lemma vnorm_nonneg {a : Type} [Fintype a] (v : a → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma term_norm_le {n : ℕ} (E : StaticErrors n) (α : Fin E.count) :
    spectralNorm (E.term α) ≤ E.bound α := by
  convert E.norm_le α

lemma bound_nonneg {n : ℕ} (E : StaticErrors n) (α : Fin E.count) : 0 ≤ E.bound α :=
  le_trans (spectralNorm_nonneg _) (term_norm_le E α)

def noRec {n : ℕ} (E : StaticErrors n) (α : Fin E.count) : Prop := ∀ k : Fin n, Sum.inl k ∉ E.support α

lemma noRec_of_Gx {n : ℕ} (E : StaticErrors n) (x : Address n) (α : Fin E.count) (h : α ∈ Gx E x) :
    noRec E α := by
  intro k hk
  simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Finset.disjoint_left.mp h hk (by simp [extendedFootprint])

lemma noRec_offdiag {n : ℕ} (E : StaticErrors n) (α : Fin E.count) (h : noRec E α)
    (i j : Recorded n) (hij : i.1 ≠ j.1) : E.term α i j = 0 := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, if_neg]
  intro hall
  apply hij
  funext k
  exact hall (Sum.inl k) (h k)

lemma noRec_record {n : ℕ} (E : StaticErrors n) (α : Fin E.count) (h : noRec E α)
    (r r' : Address n) (p p' : Physical n) : E.term α (r, p) (r, p') = E.term α (r', p) (r', p') := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, hA]
  have hc : (∀ q, q ∉ E.support α → recordedBits n (r, p) q = recordedBits n (r, p') q) ↔
      (∀ q, q ∉ E.support α → recordedBits n (r', p) q = recordedBits n (r', p') q) := by
    constructor
    · intro hh q hq
      cases q with
      | inl k => rfl
      | inr q => exact hh (Sum.inr q) hq
    · intro hh q hq
      cases q with
      | inl k => rfl
      | inr q => exact hh (Sum.inr q) hq
  have hf : ∀ pp : Physical n, (fun q : {q // q ∈ E.support α} => recordedBits n (r, pp) q.1) =
      (fun q : {q // q ∈ E.support α} => recordedBits n (r', pp) q.1) := by
    intro pp; funext q
    obtain ⟨q, hq⟩ := q
    cases q with
    | inl k => exact absurd hq (h k)
    | inr q => rfl
  by_cases h1 : ∀ q, q ∉ E.support α → recordedBits n (r, p) q = recordedBits n (r, p') q
  · rw [if_pos h1, if_pos (hc.mp h1), hf p, hf p']
  · rw [if_neg h1, if_neg (fun h2 => h1 (hc.mpr h2))]

lemma diff_entry {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (i j : Recorded n) :
    (realizedHamiltonian E Ω Δ - Khat E Ω Δ) i j = ∑ α ∈ (Gx E i.1)ᶜ, E.term α i j := by
  simp only [Matrix.sub_apply, realizedHamiltonian, Khat, Kx, Matrix.add_apply, Matrix.sum_apply]
  have hsplit := Finset.sum_add_sum_compl (Gx E i.1) (fun α => E.term α i j)
  by_cases h : i.1 = j.1
  · rw [if_pos h, ← hsplit]; ring
  · rw [if_neg h]
    have h0 : ∑ α ∈ Gx E i.1, E.term α i j = 0 :=
      Finset.sum_eq_zero (fun α hα => noRec_offdiag E α (noRec_of_Gx E _ α hα) i j h)
    have hr : recordedHamiltonian n Ω Δ i j = 0 := by simp [recordedHamiltonian, h]
    rw [hr, ← hsplit, h0]; ring

lemma vnorm_sq {a : Type} [Fintype a] (f : a → ℂ) : vnorm f ^ 2 = ∑ i, ‖f i‖^2 :=
  Real.sq_sqrt (by positivity)

lemma vnorm_le_of_sq {a b : Type} [Fintype a] [Fintype b] (f : a → ℂ) (g : b → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ i, ‖f i‖^2 ≤ c^2 * ∑ i, ‖g i‖^2) : vnorm f ≤ c * vnorm g := by
  unfold vnorm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h

lemma vnorm_errsum_le {n : ℕ} (E : StaticErrors n) (s : Finset (Fin E.count)) (f : Recorded n → ℂ) :
    vnorm ((∑ α ∈ s, E.term α) *ᵥ f) ≤ (∑ α ∈ s, E.bound α) * vnorm f := by
  refine (vnorm_mulVec_le _ _).trans ?_
  gcongr
  · exact vnorm_nonneg _
  · exact (spectralNorm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => term_norm_le E α))

theorem khat_bound {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    spectralNorm (realizedHamiltonian E Ω Δ - Khat E Ω Δ) ≤ branchWeight E := by
  classical
  let A : Finset (Fin E.count) := Finset.univ.filter fun α => ¬ noRec E α
  let B : Address n → Finset (Fin E.count) := fun x => (Gx E x)ᶜ.filter fun α => noRec E α
  have hAB : ∀ x, (Gx E x)ᶜ = A ∪ B x := by
    intro x; ext α
    simp only [A, B, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases hr : noRec E α
      · exact Or.inr ⟨h, hr⟩
      · exact Or.inl hr
    · rintro (h | ⟨h, -⟩)
      · exact fun hg => h (noRec_of_Gx E x α hg)
      · exact h
  have hdisj : ∀ x, Disjoint A (B x) := by
    intro x
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [A, B, Finset.mem_filter] at ha hb
    exact ha.2 hb.2
  obtain ⟨xs, -, hxs⟩ := Finset.exists_max_image Finset.univ (fun x => ∑ α ∈ B x, E.bound α)
    ⟨fun _ => false, Finset.mem_univ _⟩
  set a := ∑ α ∈ A, E.bound α
  set w := ∑ α ∈ B xs, E.bound α
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun α _ => bound_nonneg E α)
  have hw0 : 0 ≤ w := Finset.sum_nonneg (fun α _ => bound_nonneg E α)
  have haw : a + w ≤ branchWeight E := by
    refine le_trans (le_of_eq ?_) (Wx_le E xs)
    unfold Wx; rw [hAB xs, Finset.sum_union (hdisj xs)]
  apply spectralNorm_le_of _ _ (branchWeight_nonneg E)
  intro f

  let fx : Address n → Recorded n → ℂ := fun x j => if j.1 = x then f j else 0
  let g1 : Recorded n → ℂ := (∑ α ∈ A, E.term α) *ᵥ f
  let g2 : Recorded n → ℂ := fun i => ((∑ α ∈ B i.1, E.term α) *ᵥ fx i.1) i
  have hsplit : (realizedHamiltonian E Ω Δ - Khat E Ω Δ) *ᵥ f = g1 + g2 := by
    funext i
    rw [Pi.add_apply]
    simp only [g1, g2, Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun j _ => by rw [diff_entry, hAB i.1, Finset.sum_union (hdisj i.1), add_mul])]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; rw [Matrix.sum_apply]
    · apply Finset.sum_congr rfl; intro j _
      rw [Matrix.sum_apply]
      simp only [fx]
      by_cases hj : j.1 = i.1
      · rw [if_pos hj]
      · rw [if_neg hj, mul_zero, Finset.sum_eq_zero, zero_mul]
        intro α hα
        exact noRec_offdiag E α (Finset.mem_filter.mp hα).2 i j (fun e => hj e.symm)
  have h1 : vnorm g1 ≤ a * vnorm f := vnorm_errsum_le E A f
  have h2 : vnorm g2 ≤ w * vnorm f := by
    apply vnorm_le_of_sq _ _ _ hw0
    have hx : ∀ x, ∑ p : Physical n, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (x, p)‖^2 ≤
        w^2 * ∑ p : Physical n, ‖f (x, p)‖^2 := by
      intro x
      have hb := vnorm_errsum_le E (B x) (fx x)
      have hb2 : vnorm ((∑ α ∈ B x, E.term α) *ᵥ fx x) ≤ w * vnorm (fx x) :=
        hb.trans (mul_le_mul_of_nonneg_right (hxs x (Finset.mem_univ _)) (vnorm_nonneg _))
      have hsq := pow_le_pow_left₀ (vnorm_nonneg _) hb2 2
      rw [mul_pow, vnorm_sq, vnorm_sq] at hsq
      have e1 : ∑ i, ‖fx x i‖^2 = ∑ p : Physical n, ‖f (x, p)‖^2 := by
        rw [Fintype.sum_prod_type (f := fun i => ‖fx x i‖^2), Finset.sum_eq_single x]
        · simp [fx]
        · intro b _ hb; simp [fx, hb]
        · simp
      have e2 : ∑ p : Physical n, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (x, p)‖^2 ≤
          ∑ i, ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) i‖^2 := by
        rw [Fintype.sum_prod_type (f := fun i => ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) i‖^2)]
        exact Finset.single_le_sum (f := fun y => ∑ p : Physical n,
          ‖((∑ α ∈ B x, E.term α) *ᵥ fx x) (y, p)‖^2) (fun y _ => by positivity) (Finset.mem_univ x)
      rw [e1] at hsq
      exact e2.trans hsq
    rw [Fintype.sum_prod_type (f := fun i => ‖g2 i‖^2), Fintype.sum_prod_type (f := fun i => ‖f i‖^2),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => hx x)
  rw [hsplit]
  calc vnorm (g1 + g2) ≤ vnorm g1 + vnorm g2 := vnorm_add_le _ _
    _ ≤ a * vnorm f + w * vnorm f := add_le_add h1 h2
    _ = (a + w) * vnorm f := by ring
    _ ≤ branchWeight E * vnorm f := mul_le_mul_of_nonneg_right haw (vnorm_nonneg _)

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

def offMem {n : ℕ} (f g : Basis n) : Prop := ∀ q : Qubit n, (∀ a, q ≠ memoryQ n a) → f q = g q

lemma offMem_update {n : ℕ} {inst : DecidableEq (Qubit n)} {f g : Basis n} (h : offMem f g) (q : Qubit n)
    (v : Bool) : offMem (@Function.update _ _ inst f q v) (@Function.update _ _ inst g q v) := by
  intro r hr
  by_cases hrq : r = q
  · subst hrq; simp
  · rw [Function.update_of_ne hrq, Function.update_of_ne hrq]; exact h r hr

lemma advance_rel {n : ℕ} (k : ℕ) (x : Address n) (b : Bool) (D D' : Database n) (hD : D x = D' x)
    (s s' : Fin 3 × Basis n) (h1 : s.1 = s'.1) (h2 : offMem s.2 s'.2) :
    (advance n k x b D s).1 = (advance n k x b D' s').1 ∧
      offMem (advance n k x b D s).2 (advance n k x b D' s').2 := by
  obtain ⟨a, f⟩ := s
  obtain ⟨a', g⟩ := s'
  simp only at h1 h2
  subst h1
  unfold advance
  simp only
  split
  · exact ⟨rfl, h2⟩
  · refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update | split)
  · refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update | split)
  · rw [hD]; refine ⟨rfl, ?_⟩
    dsimp only
    repeat (first | exact h2 | apply offMem_update)

lemma hist_rel {n : ℕ} (j : ℕ) (x : Address n) (b : Bool) (D D' : Database n) (hD : D x = D' x) :
    offMem (historyConfig n j x b D) (historyConfig n j x b D') := by
  have key : ∀ j, ((List.range j).foldl (fun state k => advance n k x b D state) (0, endpoint n 0 x b D)).1 =
      ((List.range j).foldl (fun state k => advance n k x b D' state) (0, endpoint n 0 x b D')).1 ∧
      offMem ((List.range j).foldl (fun state k => advance n k x b D state) (0, endpoint n 0 x b D)).2
        ((List.range j).foldl (fun state k => advance n k x b D' state) (0, endpoint n 0 x b D')).2 := by
    intro j
    induction j with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro q hq
      simp only [List.range_zero, List.foldl_nil]
      rcases q with p | (a | m)
      · rfl
      · rfl
      · exact absurd rfl (hq m)
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact advance_rel j x b D D' hD _ _ ih.1 ih.2
  exact (key j).2

lemma schedule_last (n : ℕ) (hn : 1 ≤ n) :
    ∃ l, schedule n = l ++ [Operation.exchange (.address 0) false 0] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(List.range (m+1)).flatMap load ++ query (m+1) ++
    ((List.range m).map Nat.succ).reverse.flatMap (unload (m+1)) ++
    [Operation.exchange (.switch 0 (visits (m+1) 0)) true 0], ?_⟩
  unfold schedule
  rw [List.range_succ_eq_map, List.reverse_cons, List.flatMap_append]
  simp [unload]

lemma layerDepth_last (n : ℕ) (hn : 1 ≤ n) : layerDepth n (length n) = 0 := by
  obtain ⟨l, hl⟩ := schedule_last n hn
  have hL : length n = l.length + 1 := by unfold length; rw [hl]; simp
  rw [hL]
  simp only [layerDepth, hl]
  rw [List.getElem?_append_right (le_refl _)]
  simp [Operation.targetDepth]

lemma fin_zero_fun_eq {k : ℕ} (hk : k = 0) (v w : Fin k → Bool) : v = w := by
  funext i; exact absurd i.2 (by omega)

lemma rootSet_footprint {n : ℕ} (hn : 1 ≤ n) (x : Address n) (q : Auxiliary n) (hq : q ∈ rootSet n) :
    (.inr (.inl q) : Qubit n) ∈ footprint n x := by
  unfold rootSet rootCarrier at hq
  rcases q with ⟨k, v, c⟩ | sw
  · have hk : layerDepth n k.val = 0 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; rfl
      · rw [h]; exact layerDepth_last n hn
    unfold footprint
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fin_zero_fun_eq hk _ _
  · simp at hq

def uCfg {n : ℕ} (r : Retained n) : Basis n := assemble n (fun _ => false) r.1 r.2

def Good {n : ℕ} (x : Address n) (D : Database n) (r : Retained n) : Prop :=
  (∀ q : Auxiliary n, (.inr (.inl q) : Qubit n) ∈ footprint n x → r.1 q = false) ∧ r.2 x = D x

def brC {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) : Basis n :=
  fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x then
    historyConfig n j x b (fun a => uCfg r (memoryQ n a)) q else uCfg r q

def toRec {n : ℕ} (x : Address n) (c : Basis n) : Recorded n :=
  (x, (fun p => c (.inl p), (fun q => c (.inr (.inl q)), fun a => c (.inr (.inr a)))))

lemma fp_aux {n : ℕ} {x : Address n} {q : Qubit n} (h : q ∈ footprint n x) :
    ∃ a : Auxiliary n, q = .inr (.inl a) := by
  rcases q with p | (a | m)
  · unfold footprint at h; simp at h
  · exact ⟨a, rfl⟩
  · unfold footprint at h; simp at h

lemma uCfg_mem {n : ℕ} (r : Retained n) (a : Address n) : uCfg r (memoryQ n a) = r.2 a := rfl

lemma brC_off {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) (q : Qubit n)
    (hp : ∀ p, q ≠ Sum.inl p) (hf : q ∉ footprint n x) : brC x b j r q = uCfg r q := by
  unfold brC
  rw [if_neg]
  rintro (⟨p, hp'⟩ | h)
  · exact hp p hp'
  · exact hf h

lemma brC_mem {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) (a : Address n) :
    brC x b j r (memoryQ n a) = r.2 a := by
  rw [brC_off]
  · rfl
  · intro p h; cases h
  · intro h; obtain ⟨c, hc⟩ := fp_aux h; cases hc

lemma brC_on_eq {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (j : ℕ) (r r' : Retained n)
    (hr : r.2 x = D x) (hr' : r'.2 x = D x) (q : Qubit n)
    (hq : (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x) : brC x b j r q = brC x b j r' q := by
  unfold brC
  rw [if_pos hq, if_pos hq]
  apply hist_rel j x b _ _ (by simp only [uCfg_mem]; rw [hr, hr'])
  intro a ha
  rcases hq with ⟨p, rfl⟩ | h
  · cases ha
  · obtain ⟨c, rfl⟩ := fp_aux h; cases ha

lemma brC_inj {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (j : ℕ) (r r' : Retained n)
    (hr : Good x D r) (hr' : Good x D r') (h : brC x b j r = brC x b j r') : r = r' := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨r1', r2'⟩ := r'
  have e2 : r2 = r2' := by
    funext a
    have := congrFun h (memoryQ n a)
    rwa [brC_mem, brC_mem] at this
  have e1 : r1 = r1' := by
    funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · exact (hr.1 a ha).trans (hr'.1 a ha).symm
    · have := congrFun h (.inr (.inl a))
      rwa [brC_off _ _ _ _ _ (by intro p h; cases h) ha,
        brC_off _ _ _ _ _ (by intro p h; cases h) ha] at this
  rw [e1, e2]

lemma rb_toRec_inl {n : ℕ} (x : Address n) (c : Basis n) (k : Fin n) :
    recordedBits n (toRec x c) (.inl k) = x k := rfl

lemma rb_toRec_inr {n : ℕ} (x : Address n) (c : Basis n) (q : Qubit n) :
    recordedBits n (toRec x c) (.inr q) = c q := by
  rcases q with p | (a | m) <;> rfl

lemma toRec_uCfg {n : ℕ} (r : Retained n) :
    toRec (fun _ => false) (uCfg r) = ((fun _ => false), ((fun _ => false), r)) := rfl

lemma Gx_ext {n : ℕ} (E : StaticErrors n) (x : Address n) (α : Fin E.count) (hα : α ∈ Gx E x)
    (q : ExtendedQubit n) (hq : q ∈ extendedFootprint n x) : q ∉ E.support α := by
  simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and] at hα
  exact fun h => Finset.disjoint_left.mp hα h hq

lemma ext_port {n : ℕ} (x : Address n) (p : Ports n) : (.inr (.inl p) : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint]

lemma ext_rec {n : ℕ} (x : Address n) (k : Fin n) : (.inl k : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint]

lemma ext_memx {n : ℕ} (x : Address n) : (.inr (memoryQ n x) : ExtendedQubit n) ∈ extendedFootprint n x := by
  simp [extendedFootprint, memoryQ]

lemma ext_fp {n : ℕ} (x : Address n) (q : Qubit n) (hq : q ∈ footprint n x) :
    (.inr q : ExtendedQubit n) ∈ extendedFootprint n x := by
  obtain ⟨a, rfl⟩ := fp_aux hq
  simp only [extendedFootprint, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hq

lemma err_entry {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : ℕ)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r r' : Retained n) (hr : Good x D r) (hr' : Good x D r') :
    E.term α (toRec x (brC x b j r')) (toRec x (brC x b j r)) =
      E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA, hA]
  have hiff : ∀ q, (recordedBits n (toRec x (brC x b j r')) q = recordedBits n (toRec x (brC x b j r)) q) ↔
      (recordedBits n (toRec (fun _ => false) (uCfg r')) q = recordedBits n (toRec (fun _ => false) (uCfg r)) q) := by
    intro q
    rcases q with k | q
    · simp only [rb_toRec_inl]
    · simp only [rb_toRec_inr]
      by_cases hq : (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x
      · rw [brC_on_eq x D b j r' r hr'.2 hr.2 q hq]
        simp only [true_iff]
        rcases hq with ⟨p, rfl⟩ | h
        · rfl
        · obtain ⟨a, rfl⟩ := fp_aux h
          show r'.1 a = r.1 a
          rw [hr.1 a h, hr'.1 a h]
      · have hp : ∀ p, q ≠ Sum.inl p := fun p h => hq (Or.inl ⟨p, h⟩)
        have hf : q ∉ footprint n x := fun h => hq (Or.inr h)
        rw [brC_off _ _ _ _ _ hp hf, brC_off _ _ _ _ _ hp hf]
  have hfun : ∀ r0 : Retained n, (fun q : {q // q ∈ E.support α} => recordedBits n (toRec x (brC x b j r0)) q.1) =
      (fun q : {q // q ∈ E.support α} => recordedBits n (toRec (fun _ => false) (uCfg r0)) q.1) := by
    intro r0
    funext ⟨q, hq⟩
    rcases q with k | q
    · exact absurd hq (Gx_ext E x α hα _ (ext_rec x k))
    · simp only [rb_toRec_inr]
      apply brC_off
      · intro p h; subst h; exact Gx_ext E x α hα _ (ext_port x p) hq
      · intro h; exact Gx_ext E x α hα _ (ext_fp x q h) hq
  rw [hfun r, hfun r']
  by_cases hc : ∀ q, q ∉ E.support α → recordedBits n (toRec x (brC x b j r')) q =
      recordedBits n (toRec x (brC x b j r)) q
  · rw [if_pos hc, if_pos (fun q hq => (hiff q).mp (hc q hq))]
  · rw [if_neg hc, if_neg (fun h => hc (fun q hq => (hiff q).mpr (h q hq)))]

lemma err_support {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : ℕ)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r : Retained n) (hr : Good x D r) (i : Recorded n)
    (hi : E.term α i (toRec x (brC x b j r)) ≠ 0) :
    ∃ r', Good x D r' ∧ i = toRec x (brC x b j r') := by
  obtain ⟨A, hA⟩ := E.supported α
  rw [hA] at hi
  have hc : ∀ q, q ∉ E.support α → recordedBits n i q = recordedBits n (toRec x (brC x b j r)) q := by
    by_contra h; exact hi (if_neg h)
  have hext : ∀ q ∈ extendedFootprint n x, recordedBits n i q = recordedBits n (toRec x (brC x b j r)) q :=
    fun q hq => hc q (Gx_ext E x α hα q hq)
  let r' : Retained n := (fun a => if (.inr (.inl a) : Qubit n) ∈ footprint n x then false else i.2.2.1 a, i.2.2.2)
  have hmx : i.2.2.2 x = D x := by
    have := hext _ (ext_memx x)
    rw [rb_toRec_inr, brC_mem] at this
    rw [← hr.2]; exact this
  have hgood : Good x D r' := by
    refine ⟨fun a ha => ?_, hmx⟩
    simp only [r']; rw [if_pos ha]
  refine ⟨r', hgood, ?_⟩
  obtain ⟨i1, ip, ia, im⟩ := i
  have e1 : x = i1 := by
    funext k
    exact (hext _ (ext_rec x k)).symm
  subst e1
  have key : ∀ q, (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x →
      recordedBits n (x, ip, ia, im) (.inr q) = brC x b j r' q := by
    intro q hq
    rw [← brC_on_eq x D b j r r' hr.2 hmx q hq]
    have h := hext (.inr q) (by
      rcases hq with ⟨p, rfl⟩ | h
      · exact ext_port x p
      · exact ext_fp x q h)
    rw [h, rb_toRec_inr]
  simp only [toRec, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p; exact key (.inl p) (Or.inl ⟨p, rfl⟩)
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · exact key _ (Or.inr ha)
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      show ia a = r'.1 a
      simp only [r']; rw [if_neg ha]
  · funext a; exact (brC_mem x b j r' a).symm

def asm {n : ℕ} (i : Physical n) : Basis n := assemble n i.1 i.2.1 i.2.2

lemma asm_toRec {n : ℕ} (x : Address n) (c : Basis n) : asm (toRec x c).2 = c := by
  funext q; rcases q with p | (a | m) <;> rfl

lemma toRec_asm {n : ℕ} (i : Recorded n) : toRec i.1 (asm i.2) = i := rfl

lemma ket_apply' {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

lemma mulVec_ket' {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (c : α) :
    M *ᵥ ket c = fun y => M y c := by
  funext y; simp [Matrix.mulVec, dotProduct, ket_apply']

def push {n : ℕ} (x : Address n) (f : Basis n → ℂ) : Recorded n → ℂ :=
  fun i => if i.1 = x then f (asm i.2) else 0

lemma push_add {n : ℕ} (x : Address n) (f g : Basis n → ℂ) : push x (f + g) = push x f + push x g := by
  funext i; simp only [push, Pi.add_apply]; split_ifs <;> simp

lemma push_smul {n : ℕ} (x : Address n) (c : ℂ) (f : Basis n → ℂ) : push x (c • f) = c • push x f := by
  funext i; simp only [push, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma push_zero {n : ℕ} (x : Address n) : push x (0 : Basis n → ℂ) = 0 := by
  funext i; simp [push]

lemma push_sum {n : ℕ} {ι : Type} (s : Finset ι) (x : Address n) (f : ι → Basis n → ℂ) :
    push x (∑ k ∈ s, f k) = ∑ k ∈ s, push x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [push_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, push_add, ih]

lemma push_ite {n : ℕ} (x : Address n) (P : Prop) [Decidable P] (f : Basis n → ℂ) :
    push x (if P then f else 0) = if P then push x f else 0 := by
  split_ifs <;> simp [push_zero]

lemma push_ket {n : ℕ} {inst : DecidableEq (Basis n)} (x : Address n) (w : Basis n) :
    push x (@ket _ inst w) = ket (toRec x w) := by
  funext i
  simp only [push, ket_apply']
  by_cases h1 : i.1 = x
  · rw [if_pos h1]
    by_cases h2 : asm i.2 = w
    · rw [if_pos h2, if_pos]; rw [← h1, ← h2]; rfl
    · rw [if_neg h2, if_neg]; intro h; apply h2; rw [h, asm_toRec]
  · rw [if_neg h1, if_neg]; intro h; apply h1; rw [h]; rfl

lemma recH_col {n : ℕ} (Ω Δ : ℝ) (x : Address n) (c : Basis n) :
    recordedHamiltonian n Ω Δ *ᵥ ket (toRec x c) = push x (physicalHamiltonian n Ω Δ *ᵥ ket c) := by
  rw [mulVec_ket', mulVec_ket']
  funext i
  have e : (toRec x c).1 = x := rfl
  simp only [recordedHamiltonian, push, fullMatrix, e]
  by_cases h : i.1 = x
  · rw [if_pos h, if_pos h]
    show physicalHamiltonian n Ω Δ (asm i.2) (asm (toRec x c).2) = _
    rw [asm_toRec]
  · rw [if_neg h, if_neg h]

lemma onQubit_offdiag {n : ℕ} (q : Qubit n) (A : Op Bool) (u v : Basis n) (h : u ≠ v)
    (hA : ∀ s t, s ≠ t → A s t = 0) : onQubit q A u v = 0 := by
  unfold onQubit
  split_ifs with h1
  · apply hA
    intro hs; apply h; funext r
    by_cases hr : r = q
    · subst hr; exact hs
    · exact h1 r hr
  · rfl

lemma pin_offdiag {n : ℕ} (Δ : ℝ) (u v : Basis n) (h : u ≠ v) : pinning n Δ u v = 0 := by
  unfold pinning
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro q _
  rw [number, onQubit_offdiag q _ u v h, mul_zero]
  intro s t hst
  simp only [outer, ket_apply']
  split_ifs <;> simp_all

lemma uCfg_inj {n : ℕ} {r r' : Retained n} (h : uCfg r = uCfg r') : r = r' := by
  obtain ⟨a, d⟩ := r; obtain ⟨a', d'⟩ := r'
  have e1 : a = a' := by funext q; exact congrFun h (.inr (.inl q))
  have e2 : d = d' := by funext q; exact congrFun h (.inr (.inr q))
  rw [e1, e2]

lemma uCfg_good_vac {n : ℕ} (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ footprint n x, uCfg r q = false := by
  intro q hq
  obtain ⟨a, rfl⟩ := fp_aux hq
  exact hr.1 a hq

lemma compress_Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (r' r : Retained n) :
    compress (Kx E Ω Δ x) r' r = physicalHamiltonian n Ω Δ (uCfg r') (uCfg r) +
      ∑ α ∈ Gx E x, E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) := by
  simp only [compress, Kx, Matrix.add_apply, Matrix.sum_apply, recordedHamiltonian, fullMatrix]
  rfl

lemma good_of_compress {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (h : compress (Kx E Ω Δ x) r' r ≠ 0) : Good x D r' := by
  rw [compress_Kx] at h
  by_cases hph : physicalHamiltonian n Ω Δ (uCfg r') (uCfg r) = 0
  · rw [hph, zero_add] at h
    obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨A, hA⟩ := E.supported α
    rw [hA] at hne
    have hc : ∀ q, q ∉ E.support α → recordedBits n (toRec (fun _ => false) (uCfg r')) q =
        recordedBits n (toRec (fun _ => false) (uCfg r)) q := by
      by_contra hh; exact hne (if_neg hh)
    refine ⟨fun a ha => ?_, ?_⟩
    · have := hc (.inr (.inr (.inl a))) (Gx_ext E x α hα _ (ext_fp x _ ha))
      rw [rb_toRec_inr, rb_toRec_inr] at this
      exact this.trans (hr.1 a ha)
    · have := hc (.inr (memoryQ n x)) (Gx_ext E x α hα _ (ext_memx x))
      rw [rb_toRec_inr, rb_toRec_inr] at this
      exact this.trans hr.2
  · by_cases hrr : uCfg r' = uCfg r
    · rw [uCfg_inj hrr]; exact hr
    · have hH : hamiltonian n Ω (uCfg r') (uCfg r) ≠ 0 := by
        intro h0; apply hph
        rw [physicalHamiltonian, Matrix.add_apply, h0, pin_offdiag Δ _ _ hrr, add_zero]
      obtain ⟨-, h2, -⟩ := branch_separation n hn Ω Δ x false (uCfg r) (uCfg_good_vac x D r hr)
        (fun q => rfl) 0 (Nat.zero_le _)
      obtain ⟨hv, -, hm⟩ := h2 (uCfg r') hH
      refine ⟨fun a ha => hv _ ha, ?_⟩
      have := hm x
      rw [uCfg_mem, uCfg_mem] at this
      exact this.trans hr.2

def rvi {n : ℕ} (r : Retained n) : ℂ := if ∀ q ∈ rootSet n, r.1 q = false then 1 else 0

lemma Kidx_apply {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (r' r : Retained n) :
    Kidx E Ω Δ x r' r = rvi r' * compress (Kx E Ω Δ x) r' r * rvi r := by
  simp only [Kidx, rootVac, Matrix.diagonal_mul, Matrix.mul_diagonal, rvi]

lemma rvi_good {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    rvi r = 1 := by
  unfold rvi
  rw [if_pos]
  intro q hq
  exact hr.1 q (rootSet_footprint hn x q hq)

lemma Kidx_good {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (hr' : Good x D r') :
    Kidx E Ω Δ x r' r = compress (Kx E Ω Δ x) r' r := by
  rw [Kidx_apply, rvi_good hn x D r hr, rvi_good hn x D r' hr', one_mul, mul_one]

lemma Kidx_bad {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr : Good x D r) (hr' : ¬ Good x D r') : Kidx E Ω Δ x r' r = 0 := by
  rw [Kidx_apply]
  by_cases h : compress (Kx E Ω Δ x) r' r = 0
  · rw [h]; ring
  · exact absurd (good_of_compress hn E Ω Δ x D r' r hr h) hr'

lemma Kidx_bad' {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (r' r : Retained n) (hr' : Good x D r') (hr : ¬ Good x D r) : Kidx E Ω Δ x r' r = 0 := by
  have hH := herm_Kidx E Ω Δ x
  have : Kidx E Ω Δ x r' r = star (Kidx E Ω Δ x r r') := by
    conv_lhs => rw [← hH]
    rfl
  rw [this, Kidx_bad hn E Ω Δ x D r r' hr' hr, star_zero]

def brG {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (v : Basis n) : Basis n :=
  fun q => if (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x then
    historyConfig n j x b (fun a => v (memoryQ n a)) q else v q

lemma brC_eq_brG {n : ℕ} (x : Address n) (b : Bool) (j : ℕ) (r : Retained n) :
    brC x b j r = brG x b j (uCfg r) := rfl

def Vb {n : ℕ} (x : Address n) (D : Database n) (b : Bool) : Matrix (Recorded n) (Path n × Retained n) ℂ :=
  fun i k => if Good x D k.2 ∧ i = toRec x (brC x b k.1.val k.2) then 1 else 0

lemma Vcol_good {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (k : Path n × Retained n)
    (hk : Good x D k.2) : (fun i => Vb x D b i k) = ket (toRec x (brC x b k.1.val k.2)) := by
  funext i; simp only [Vb, ket_apply', hk, true_and]

lemma Vcol_bad {n : ℕ} (x : Address n) (D : Database n) (b : Bool) (k : Path n × Retained n)
    (hk : ¬ Good x D k.2) : (fun i => Vb x D b i k) = 0 := by
  funext i; simp only [Vb, hk, false_and, if_false, Pi.zero_apply]

def cD (n : ℕ) (Δ : ℝ) : ℂ := ((((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ)

def Bop {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Path n × Retained n) :=
  fun i k => (if i.2 = k.2 then pathHamiltonian (length n) Ω i.1 k.1 else 0) +
    (if i.1 = k.1 then Kidx E Ω Δ x i.2 k.2 else 0) + (if i = k then cD n Δ else 0)

lemma rhs_split {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) {M : Type} [AddCommGroup M] [Module ℂ M]
    (V : Path n × Retained n → M) (k : Path n × Retained n) :
    ∑ m, Bop E Ω Δ x m k • V m = (∑ j', pathHamiltonian (length n) Ω j' k.1 • V (j', k.2)) +
      (∑ r', Kidx E Ω Δ x r' k.2 • V (k.1, r')) + cD n Δ • V k := by
  simp only [Bop, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  congr 1
  · rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
      if m.2 = k.2 then pathHamiltonian (length n) Ω m.1 k.1 • V m else 0)]
    apply Finset.sum_congr rfl; intro j' _
    rw [Finset.sum_ite_eq']; simp
  · rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
      if m.1 = k.1 then Kidx E Ω Δ x m.2 k.2 • V m else 0)]
    rw [Finset.sum_eq_single k.1]
    · simp
    · intro j' _ hj'; apply Finset.sum_eq_zero; intro r' _; simp [hj']
    · simp
  · rw [Finset.sum_ite_eq']; simp

lemma pathH_apply' (L : ℕ) (Ω : ℝ) (j' j : Fin (L+1)) :
    pathHamiltonian L Ω j' j =
      (if j'.val = j.val + 1 then ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L - j.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) +
      (if j.val = j'.val + 1 then ((Ω / 2 * Real.sqrt (((j'.val+1 : ℕ) : ℝ) * ((L - j'.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) := by
  unfold pathHamiltonian
  rw [Matrix.sum_apply]
  have ho : ∀ (a c j' j : Fin (L+1)), outer (ket a) (ket c) j' j = if j' = a ∧ j = c then 1 else 0 := by
    intro a c j' j; unfold outer; simp only [ket_apply']; split_ifs <;> simp_all
  simp only [Matrix.smul_apply, Matrix.add_apply, ho, smul_eq_mul, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  congr 1
  · by_cases h : j'.val = j.val + 1
    · have hlt : j.val < L := by have := j'.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext h, Fin.ext rfl⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨_, hj⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega
  · by_cases h : j.val = j'.val + 1
    · have hlt : j'.val < L := by have := j.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j'.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext rfl, Fin.ext h⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨hj, _⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega

lemma path_terms {n : ℕ} (Ω : ℝ) {M : Type} [AddCommGroup M] [Module ℂ M] (W : ℕ → M) (j : Path n) :
    ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • W j'.val =
      (if j.val < length n then (coupling n Ω j.val : ℂ) • W (j.val+1) else 0) +
      (if 0 < j.val then (coupling n Ω (j.val-1) : ℂ) • W (j.val-1) else 0) := by
  simp only [pathH_apply', add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · by_cases hjl : j.val < length n
    · rw [if_pos hjl, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · rw [if_pos rfl]; rfl
      · intro j' _ hj'; rw [if_neg]; intro h; exact hj' (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hjl]
      apply Finset.sum_eq_zero; intro j' _
      rw [if_neg]; intro h; have := j'.2; omega
  · by_cases hj0 : 0 < j.val
    · rw [if_pos hj0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
        simp only [coupling]
      · intro j' _ hj'; rw [if_neg]; intro h; apply hj'; exact Fin.ext (by simp; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hj0]
      apply Finset.sum_eq_zero; intro j' _
      rw [if_neg]; omega

lemma reindex_retained {n : ℕ} {M : Type} [AddCommMonoid M] (f : Basis n → M)
    (hf : ∀ v, f v ≠ 0 → ∀ p, v (.inl p) = false) : ∑ v, f v = ∑ r : Retained n, f (uCfg r) := by
  rw [← Finset.sum_image (fun a _ b _ h => uCfg_inj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  by_contra h
  apply hv
  rw [Finset.mem_image]
  refine ⟨(fun q => v (.inr (.inl q)), fun a => v (.inr (.inr a))), Finset.mem_univ _, ?_⟩
  funext q; rcases q with p | (a | m)
  · exact (hf v h p).symm
  · rfl
  · rfl

lemma match_H {n : ℕ} (hn : 1 ≤ n) (Ω Δ : ℝ) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (r : Retained n) (hr : Good x D r) :
    ∑ v, hamiltonian n Ω v (uCfg r) • ket (toRec x (brG x b j.val v)) =
      ∑ r', hamiltonian n Ω (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := by
  obtain ⟨-, h2, -⟩ := branch_separation n hn Ω Δ x b (uCfg r) (uCfg_good_vac x D r hr)
    (fun q => rfl) j.val (by omega)
  rw [reindex_retained]
  · apply Finset.sum_congr rfl; intro r' _
    by_cases h0 : hamiltonian n Ω (uCfg r') (uCfg r) = 0
    · rw [h0, zero_smul, zero_smul]
    · obtain ⟨hv, -, hm⟩ := h2 _ h0
      have hg : Good x D r' := by
        refine ⟨fun a ha => hv _ ha, ?_⟩
        have := hm x; rw [uCfg_mem, uCfg_mem] at this; exact this.trans hr.2
      rw [Vcol_good x D b (j, r') hg]
      rfl
  · intro v hv p
    have h0 : hamiltonian n Ω v (uCfg r) ≠ 0 := fun h => hv (by rw [h, zero_smul])
    exact (h2 v h0).2.1 p

lemma match_P {n : ℕ} (Δ : ℝ) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (r : Retained n) (hr : Good x D r) :
    pinning n Δ (uCfg r) (uCfg r) • ket (toRec x (brC x b j.val r)) =
      ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := by
  rw [Finset.sum_eq_single r]
  · rw [Vcol_good x D b (j, r) hr]
  · intro r' _ hr'
    rw [pin_offdiag Δ _ _ (fun h => hr' (uCfg_inj h)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toRec_inj {n : ℕ} (x : Address n) {c c' : Basis n} (h : toRec x c = toRec x c') : c = c' := by
  rw [← asm_toRec x c, ← asm_toRec x c', h]

lemma match_E {n : ℕ} (E : StaticErrors n) (x : Address n) (D : Database n) (b : Bool) (j : Path n)
    (α : Fin E.count) (hα : α ∈ Gx E x) (r : Retained n) (hr : Good x D r) :
    (fun i => E.term α i (toRec x (brC x b j.val r))) =
      ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
        (fun i => Vb x D b i (j, r')) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hex : ∃ r0, Good x D r0 ∧ i = toRec x (brC x b j.val r0)
  · obtain ⟨r0, hg0, rfl⟩ := hex
    rw [Finset.sum_eq_single r0]
    · simp only [Vb, hg0, true_and, if_true, mul_one]
      exact err_entry E x D b j.val α hα r r0 hr hg0
    · intro r' _ hr'
      simp only [Vb]
      rw [if_neg, mul_zero]
      rintro ⟨hg', he⟩
      exact hr' (brC_inj x D b j.val r' r0 hg' hg0 (toRec_inj x he).symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hex (err_support E x D b j.val α hα r hr i hne)
    · intro r' _
      simp only [Vb]
      rw [if_neg, mul_zero]
      rintro ⟨hg', he⟩
      exact hex ⟨r', hg', he⟩

lemma sum_mulVec' {a ι : Type} [Fintype a] (s : Finset ι) (A : ι → Op a) (v : a → ℂ) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

theorem col_eq {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (b : Bool) (k : Path n × Retained n) :
    Kx E Ω Δ x *ᵥ (fun i => Vb x D b i k) = ∑ m, Bop E Ω Δ x m k • (fun i => Vb x D b i m) := by
  rw [rhs_split]
  obtain ⟨j, r⟩ := k
  dsimp only
  by_cases hr : Good x D r
  · have hpath : ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • (fun i => Vb x D b i (j', r)) =
        ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • ket (toRec x (brC x b j'.val r)) := by
      apply Finset.sum_congr rfl; intro j' _; rw [Vcol_good x D b (j', r) hr]
    rw [hpath, path_terms Ω (fun m => ket (toRec x (brC x b m r))) j]
    have hK : ∑ r', Kidx E Ω Δ x r' r • (fun i => Vb x D b i (j, r')) =
        ∑ r', hamiltonian n Ω (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) +
        ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) +
        ∑ α ∈ Gx E x, ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
          (fun i => Vb x D b i (j, r')) := by
      rw [Finset.sum_comm (s := Gx E x), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r' _
      by_cases hr' : Good x D r'
      · rw [Kidx_good hn E Ω Δ x D r' r hr hr', compress_Kx, physicalHamiltonian, Matrix.add_apply,
          add_smul, add_smul, Finset.sum_smul]
      · rw [Vcol_bad x D b (j, r') hr']; simp
    rw [hK, Vcol_good x D b (j, r) hr]
    dsimp only
    have hb := branch_separation n hn Ω Δ x b (uCfg r) (uCfg_good_vac x D r hr) (fun q => rfl) j.val (by omega)
    have hb1 : hamiltonian n Ω *ᵥ ket (brG x b j.val (uCfg r)) =
        (if j.val < length n then (coupling n Ω j.val : ℂ) • ket (brG x b (j.val+1) (uCfg r)) else 0) +
        (if 0 < j.val then (coupling n Ω (j.val-1) : ℂ) • ket (brG x b (j.val-1) (uCfg r)) else 0) +
        ∑ v, hamiltonian n Ω v (uCfg r) • ket (brG x b j.val v) := hb.1
    have hb3 : pinning n Δ *ᵥ ket (brG x b j.val (uCfg r)) =
        cD n Δ • ket (brG x b j.val (uCfg r)) +
          pinning n Δ (uCfg r) (uCfg r) • ket (brG x b j.val (uCfg r)) := hb.2.2
    have hE : ∑ α ∈ Gx E x, E.term α *ᵥ ket (toRec x (brC x b j.val r)) =
        ∑ α ∈ Gx E x, ∑ r', E.term α (toRec (fun _ => false) (uCfg r')) (toRec (fun _ => false) (uCfg r)) •
          (fun i => Vb x D b i (j, r')) := by
      apply Finset.sum_congr rfl; intro α hα
      rw [mulVec_ket']
      exact match_E E x D b j α hα r hr
    rw [Kx, Matrix.add_mulVec, sum_mulVec', hE, recH_col, physicalHamiltonian, Matrix.add_mulVec, push_add,
      brC_eq_brG, hb1, hb3]
    simp only [push_add, push_ite, push_smul, push_ket, push_sum]
    have hP : pinning n Δ (uCfg r) (uCfg r) • ket (toRec x (brG x b j.val (uCfg r))) =
        ∑ r', pinning n Δ (uCfg r') (uCfg r) • (fun i => Vb x D b i (j, r')) := match_P Δ x D b j r hr
    rw [match_H hn Ω Δ x D b j r hr, hP]
    simp only [brC_eq_brG]
    abel
  · rw [Vcol_bad x D b (j, r) hr, Matrix.mulVec_zero]
    have h1 : ∑ j' : Path n, pathHamiltonian (length n) Ω j' j • (fun i => Vb x D b i (j', r)) = 0 := by
      apply Finset.sum_eq_zero; intro j' _; rw [Vcol_bad x D b (j', r) hr, smul_zero]
    have h2 : ∑ r', Kidx E Ω Δ x r' r • (fun i => Vb x D b i (j, r')) = 0 := by
      apply Finset.sum_eq_zero; intro r' _
      by_cases hr' : Good x D r'
      · rw [Kidx_bad' hn E Ω Δ x D r' r hr' hr, zero_smul]
      · rw [Vcol_bad x D b (j, r') hr', smul_zero]
    rw [h1, h2, smul_zero]; simp

theorem intertwine {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (b : Bool) : Kx E Ω Δ x * Vb x D b = Vb x D b * Bop E Ω Δ x := by
  ext i k
  have := congrFun (col_eq hn E Ω Δ x D b k) i
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [show (∑ j, Kx E Ω Δ x i j * Vb x D b j k) = (Kx E Ω Δ x *ᵥ fun i => Vb x D b i k) i from rfl, this]
  apply Finset.sum_congr rfl; intro m _; ring

def kA {P R : Type} [DecidableEq R] (H : Op P) : Op (P × R) := fun i k => if i.2 = k.2 then H i.1 k.1 else 0
def kB {P R : Type} [DecidableEq P] (K : Op R) : Op (P × R) := fun i k => if i.1 = k.1 then K i.2 k.2 else 0

lemma Bop_split {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) :
    Bop E Ω Δ x = kA (pathHamiltonian (length n) Ω) + kB (Kidx E Ω Δ x) +
      Matrix.diagonal (fun _ => cD n Δ) := by
  ext i k; simp only [Bop, kA, kB, Matrix.add_apply, Matrix.diagonal_apply]

lemma kA_kB_comm {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (H : Op P) (K : Op R) :
    (kA H : Op (P × R)) * kB K = kB K * kA H := by
  ext i k
  simp only [Matrix.mul_apply, kA, kB]
  rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.2 = m.2 then H i.1 m.1 else 0) *
    (if m.1 = k.1 then K m.2 k.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.1 = m.1 then K i.2 m.2 else 0) *
    (if m.2 = k.2 then H m.1 k.1 else 0))]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single k.1, Finset.sum_eq_single i.1]
  · simp only [if_true]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]; ring
  · intro p _ hp; simp [Ne.symm hp]
  · simp
  · intro p _ hp; simp [hp]
  · simp

lemma diag_comm {a : Type} [Fintype a] [DecidableEq a] (M : Op a) (c : ℂ) :
    M * Matrix.diagonal (fun _ => c) = Matrix.diagonal (fun _ => c) * M := by
  ext i k; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

lemma evolve_kB_vec {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (K : Op R) (t : ℝ)
    (p0 : P) (φ : R → ℂ) :
    evolve (kB K : Op (P × R)) t *ᵥ (fun m => if m.1 = p0 then φ m.2 else 0) =
      fun m => if m.1 = p0 then (evolve K t *ᵥ φ) m.2 else 0 := by
  let Wv : Matrix (P × R) R ℂ := fun m r => if m.1 = p0 ∧ m.2 = r then 1 else 0
  have hW : (kB K : Op (P × R)) * Wv = Wv * K := by
    ext i r
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [kB, Wv]
    rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.1 = m.1 then K i.2 m.2 else 0) *
      (if m.1 = p0 ∧ m.2 = r then 1 else 0))]
    simp only [ite_and, ite_mul, mul_ite, mul_one, mul_zero, zero_mul]
    rw [Finset.sum_eq_single i.1]
    · by_cases h : i.1 = p0
      · subst h; simp [Finset.sum_ite_eq']
      · simp [h]
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  have hev := matrix_exp_toolkit.1 _ _ Wv t hW
  have hv : ∀ ψ : R → ℂ, Wv *ᵥ ψ = fun m => if m.1 = p0 then ψ m.2 else 0 := by
    intro ψ; funext m
    simp only [Matrix.mulVec, dotProduct, Wv, ite_and, ite_mul, one_mul, zero_mul]
    split_ifs with h
    · rw [Finset.sum_ite_eq]; simp
    · simp
  rw [← hv φ, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec, hv]

lemma evolve_kA_vec {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] (H : Op P) (t : ℝ)
    (p0 : P) (ψ : R → ℂ) :
    evolve (kA H : Op (P × R)) t *ᵥ (fun m => if m.1 = p0 then ψ m.2 else 0) =
      fun m => (evolve H t *ᵥ ket p0) m.1 * ψ m.2 := by
  let Uv : Matrix (P × R) P ℂ := fun m p => if m.1 = p then ψ m.2 else 0
  have hU : (kA H : Op (P × R)) * Uv = Uv * H := by
    ext i p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [kA, Uv]
    rw [Fintype.sum_prod_type (f := fun m : P × R => (if i.2 = m.2 then H i.1 m.1 else 0) *
      (if m.1 = p then ψ m.2 else 0))]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_eq_single p]
    · simp only [if_true]; rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; ring
    · intro q _ hq; simp [hq]
    · simp
  have hev := matrix_exp_toolkit.1 _ _ Uv t hU
  have hv : ∀ f : P → ℂ, Uv *ᵥ f = fun m => f m.1 * ψ m.2 := by
    intro f; funext m
    simp only [Matrix.mulVec, dotProduct, Uv, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; ring
  have h0 : (fun m : P × R => if m.1 = p0 then ψ m.2 else 0) = Uv *ᵥ ket p0 := by
    rw [hv]; funext m; simp only [ket_apply']; split_ifs <;> simp
  rw [h0, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec, hv]

lemma evolve_Bop_vec {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (t : ℝ) (φ : Retained n → ℂ) :
    evolve (Bop E Ω Δ x) t *ᵥ (fun m => if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0) =
      Complex.exp (-(t:ℂ) * Complex.I * cD n Δ) • fun m =>
        (evolve (pathHamiltonian (length n) Ω) t *ᵥ ket (⟨0, by omega⟩ : Path n)) m.1 *
          (evolve (Kidx E Ω Δ x) t *ᵥ φ) m.2 := by
  rw [Bop_split]
  have hc1 := kA_kB_comm (pathHamiltonian (length n) Ω) (Kidx E Ω Δ x)
  rw [matrix_exp_toolkit.2.2.1 _ _ t (diag_comm _ _), matrix_exp_toolkit.2.2.1 _ _ t hc1,
    matrix_exp_toolkit.2.2.2.2.1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e : (Matrix.diagonal fun _ : Path n × Retained n => Complex.exp (-(t:ℂ) * Complex.I * cD n Δ)) *ᵥ
      (fun m : Path n × Retained n => (if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0)) =
      fun m => if m.1 = (⟨0, by omega⟩ : Path n) then (Complex.exp (-(t:ℂ) * Complex.I * cD n Δ) • φ) m.2 else 0 := by
    funext m; rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
  rw [e, evolve_kB_vec, evolve_kA_vec, Matrix.mulVec_smul]
  funext m; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma carrier_eq_iff {n : ℕ} (k k0 : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (s s0 : Fin 3) :
    (⟨k, (v, s)⟩ : Carrier n) = ⟨k0, (fun _ => false, s0)⟩ ↔ k = k0 ∧ v = (fun _ => false) ∧ s = s0 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma endpoint_port {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (p : Ports n) :
    endpoint n j x b D (.inl p) = portEncoding n (x, b) p := by
  obtain ⟨k, c⟩ := p; rfl

lemma endpoint_carrier {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (k : Fin (length n + 1))
    (v : Fin (layerDepth n k) → Bool) (s : Fin 3) :
    endpoint n j x b D (.inr (.inl (.inl ⟨k, (v, s)⟩))) =
      decide (k.val = j % (length n + 1) ∧ v = (fun _ => false) ∧ s = 0) := by
  have e0 : endpoint n j x b D (.inr (.inl (.inl ⟨k, (v, s)⟩))) =
      ((⟨k, (v, s)⟩ : Carrier n) == ⟨⟨j % (length n + 1), Nat.mod_lt _ (by omega)⟩, (fun _ => false, 0)⟩) := rfl
  rw [e0]
  by_cases h : k.val = j % (length n + 1) ∧ v = (fun _ => false) ∧ s = 0
  · rw [decide_eq_true h, beq_iff_eq, carrier_eq_iff]
    exact ⟨Fin.ext h.1, h.2.1, h.2.2⟩
  · rw [decide_eq_false h, beq_eq_false_iff_ne, Ne, carrier_eq_iff]
    rintro ⟨h1, h2, h3⟩; exact h ⟨by rw [h1], h2, h3⟩

lemma endpoint_switch {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) (sw : Switch n) :
    endpoint n j x b D (.inr (.inl (.inr sw))) = false := rfl

lemma mem_rootCarrier {n j : ℕ} (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (s : Fin 3) :
    (.inl ⟨k, (v, s)⟩ : Auxiliary n) ∈ rootCarrier n j ↔ k.val = j ∧ v = (fun _ => false) := by
  simp [rootCarrier]

lemma not_mem_rootCarrier_sw {n j : ℕ} (sw : Switch n) : (.inr sw : Auxiliary n) ∉ rootCarrier n j := by
  simp [rootCarrier]

lemma hist_zero {n : ℕ} (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n 0 x b D = endpoint n 0 x b D := by
  simp [historyConfig]

def fill {n : ℕ} (S : Finset (Auxiliary n)) (c : AuxBasis n) (r : Retained n) : Retained n :=
  (fun a => if a ∈ S then c a else r.1 a, r.2)

lemma brC_zero {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (r : Retained n)
    (hr : Good x D r) :
    toRec x (brC x b 0 r) = (x, (portEncoding n (x, b), fill (rootCarrier n 0) (startCarrier n) r)) := by
  simp only [toRec, fill, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p
    simp only [brC]
    rw [if_pos (Or.inl ⟨p, rfl⟩), hist_zero, endpoint_port]
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · simp only [brC]
      rw [if_pos (Or.inr ha), hist_zero]
      rcases a with ⟨k, v, s⟩ | sw
      · rw [endpoint_carrier]
        by_cases h0 : k.val = 0 ∧ v = (fun _ => false)
        · rw [if_pos ((mem_rootCarrier k v s).mpr h0)]
          simp only [startCarrier, Nat.zero_mod]
          rfl
        · rw [if_neg (fun h => h0 ((mem_rootCarrier k v s).mp h)), hr.1 _ ha]
          apply decide_eq_false
          rintro ⟨h1, h2, -⟩; exact h0 ⟨by simpa using h1, h2⟩
      · rw [endpoint_switch, if_neg (not_mem_rootCarrier_sw sw), hr.1 _ ha]
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      rw [if_neg (fun h => ha (rootSet_footprint hn x a (Finset.mem_union_left _ h)))]
      rfl
  · funext a; exact brC_mem x b 0 r a

lemma brC_last {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (r : Retained n)
    (hr : Good x D r) :
    toRec x (brC x b (length n) r) =
      (x, (portEncoding n (x, xor b (D x)), fill (rootSet n) (endCarrier n) r)) := by
  have hfin : historyConfig n (length n) x b (fun a => uCfg r (memoryQ n a)) =
      endpoint n (length n) x (xor b (D x)) (fun a => uCfg r (memoryQ n a)) := by
    rw [final_history n hn x b]; simp only [uCfg_mem]; rw [hr.2]
  have hL : 1 ≤ length n := by
    obtain ⟨l, hl⟩ := schedule_last n hn; unfold length; rw [hl]; simp
  simp only [toRec, fill, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · funext p
    simp only [brC]
    rw [if_pos (Or.inl ⟨p, rfl⟩), hfin, endpoint_port]
  · funext a
    by_cases ha : (.inr (.inl a) : Qubit n) ∈ footprint n x
    · simp only [brC]
      rw [if_pos (Or.inr ha), hfin]
      rcases a with ⟨k, v, s⟩ | sw
      · rw [endpoint_carrier, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
        by_cases h0 : (k.val = 0 ∧ v = (fun _ => false)) ∨ (k.val = length n ∧ v = (fun _ => false))
        · rw [if_pos (by
            rcases h0 with h | h
            · exact Finset.mem_union_left _ ((mem_rootCarrier k v s).mpr h)
            · exact Finset.mem_union_right _ ((mem_rootCarrier k v s).mpr h))]
          simp only [endCarrier]
        · rw [if_neg (by
            intro h; rcases Finset.mem_union.mp h with h | h
            · exact h0 (Or.inl ((mem_rootCarrier k v s).mp h))
            · exact h0 (Or.inr ((mem_rootCarrier k v s).mp h))), hr.1 _ ha]
          simp only [decide_eq_false_iff_not]
          rintro ⟨h1, h2, -⟩; exact h0 (Or.inr ⟨h1, h2⟩)
      · rw [endpoint_switch, if_neg (by
          intro h; rcases Finset.mem_union.mp h with h | h <;> exact not_mem_rootCarrier_sw sw h), hr.1 _ ha]
    · rw [brC_off _ _ _ _ _ (by intro p h; cases h) ha]
      rw [if_neg (fun h => ha (rootSet_footprint hn x a h))]
      rfl
  · funext a; exact brC_mem x b (length n) r a

lemma WS_entry {n : ℕ} (S : Finset (Auxiliary n)) (c : AuxBasis n) (i : Recorded n) (l : Logical n)
    (r : Retained n) (hr : ∀ q ∈ S, r.1 q = false) :
    (recordEncoding n * auxLift (setOp S c)) i (l, r) =
      if i = (l.1, (portEncoding n l, fill S c r)) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, fill S c r)]
  · have hs : auxLift (setOp S c) (l, fill S c r) (l, r) = 1 := by
      have hcond : (∀ s ∈ S, (fill S c r).1 s = c s) ∧
          r.1 = (fun s => if s ∈ S then false else (fill S c r).1 s) := by
        refine ⟨fun s hs => by simp [fill, hs], ?_⟩
        funext a; by_cases ha : a ∈ S
        · simp [fill, ha, hr a ha]
        · simp [fill, ha]
      unfold auxLift setOp
      rw [if_pos ⟨rfl, rfl⟩, if_pos hcond]
    rw [hs, mul_one]
    by_cases h : i = (l.1, (portEncoding n l, fill S c r))
    · subst h; simp [recordEncoding]
    · rw [if_neg h]; simp only [recordEncoding]; rw [if_neg]
      rintro ⟨h1, h2, h3⟩; exact h (Prod.ext h1 (Prod.ext h2 h3))
  · intro m _ hm
    simp only [auxLift, setOp]
    by_cases h1 : m.1 = l ∧ m.2.2 = r.2
    · rw [if_pos h1]
      by_cases h2 : (∀ s ∈ S, m.2.1 s = c s) ∧ r.1 = (fun s => if s ∈ S then false else m.2.1 s)
      · exfalso; apply hm
        obtain ⟨m1, m2, m3⟩ := m
        simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        simp only [fill, Prod.mk.injEq, true_and, and_true]
        funext a; by_cases ha : a ∈ S
        · simp [ha, h2.1 a ha]
        · simp [ha, h2.2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma good_root0 {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ rootCarrier n 0, r.1 q = false :=
  fun q hq => hr.1 q (rootSet_footprint hn x q (Finset.mem_union_left _ hq))

lemma good_rootSet {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (r : Retained n) (hr : Good x D r) :
    ∀ q ∈ rootSet n, r.1 q = false :=
  fun q hq => hr.1 q (rootSet_footprint hn x q hq)

def P0Idx {n : ℕ} : Path n := ⟨0, by omega⟩
def PLIdx {n : ℕ} : Path n := ⟨length n, by omega⟩

lemma WP0_vec {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (φ : Retained n → ℂ)
    (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    (recordEncoding n * P0 n) *ᵥ (fun l : Logical n × Retained n => if l.1 = (x, b) then φ l.2 else 0) =
      Vb x D b *ᵥ (fun m => if m.1 = P0Idx then φ m.2 else 0) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type (f := fun l : Logical n × Retained n =>
    (recordEncoding n * P0 n) i l * (if l.1 = (x, b) then φ l.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
    Vb x D b i m * (if m.1 = P0Idx then φ m.2 else 0))]
  rw [Finset.sum_eq_single (x, b), Finset.sum_eq_single P0Idx]
  · apply Finset.sum_congr rfl; intro r _
    simp only [if_true]
    by_cases hr : Good x D r
    · rw [P0, WS_entry _ _ _ _ _ (good_root0 hn x D r hr)]
      simp only [Vb, hr, true_and]
      rw [show (P0Idx : Path n).val = 0 from rfl, brC_zero hn x D b r hr]
    · have : φ r = 0 := by by_contra h; exact hr (hφ r h)
      rw [this, mul_zero, mul_zero]
  · intro j _ hj; apply Finset.sum_eq_zero; intro r _; rw [if_neg hj, mul_zero]
  · simp
  · intro l _ hl; apply Finset.sum_eq_zero; intro r _; rw [if_neg hl, mul_zero]
  · simp

lemma Gop_vec {n : ℕ} (hn : 1 ≤ n) (x : Address n) (D : Database n) (b : Bool) (ψ : Retained n → ℂ)
    (hψ : ∀ r, ψ r ≠ 0 → Good x D r) :
    Gop n *ᵥ (fun l : Logical n × Retained n => if l.1 = (x, xor b (D x)) then ψ l.2 else 0) =
      Vb x D b *ᵥ (fun m => if m.1 = PLIdx then ψ m.2 else 0) := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type (f := fun l : Logical n × Retained n =>
    Gop n i l * (if l.1 = (x, xor b (D x)) then ψ l.2 else 0))]
  rw [Fintype.sum_prod_type (f := fun m : Path n × Retained n =>
    Vb x D b i m * (if m.1 = PLIdx then ψ m.2 else 0))]
  rw [Finset.sum_eq_single (x, xor b (D x)), Finset.sum_eq_single PLIdx]
  · apply Finset.sum_congr rfl; intro r _
    simp only [if_true]
    by_cases hr : Good x D r
    · rw [Gop, FL, WS_entry _ _ _ _ _ (good_rootSet hn x D r hr)]
      simp only [Vb, hr, true_and]
      rw [show (PLIdx : Path n).val = length n from rfl, brC_last hn x D b r hr]
    · have : ψ r = 0 := by by_contra h; exact hr (hψ r h)
      rw [this, mul_zero, mul_zero]
  · intro j _ hj; apply Finset.sum_eq_zero; intro r _; rw [if_neg hj, mul_zero]
  · simp
  · intro l _ hl; apply Finset.sum_eq_zero; intro r _; rw [if_neg hl, mul_zero]
  · simp

def goodProj {n : ℕ} (x : Address n) (D : Database n) : Op (Retained n) :=
  Matrix.diagonal fun r => if Good x D r then 1 else 0

lemma Kidx_goodProj {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n) :
    Kidx E Ω Δ x * goodProj x D = goodProj x D * Kidx E Ω Δ x := by
  ext r' r
  simp only [goodProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hr : Good x D r <;> by_cases hr' : Good x D r'
  · simp [hr, hr']
  · simp [hr, hr', Kidx_bad hn E Ω Δ x D r' r hr hr']
  · simp [hr, hr', Kidx_bad' hn E Ω Δ x D r' r hr' hr]
  · simp [hr, hr']

lemma good_inv {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) (D : Database n)
    (t : ℝ) (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    ∀ r, (evolve (Kidx E Ω Δ x) t *ᵥ φ) r ≠ 0 → Good x D r := by
  have hc := matrix_exp_toolkit.2.2.2.1 _ _ t (Kidx_goodProj hn E Ω Δ x D)
  have hφ' : goodProj x D *ᵥ φ = φ := by
    funext r; simp only [goodProj, Matrix.mulVec_diagonal]
    by_cases hr : Good x D r
    · simp [hr]
    · have : φ r = 0 := by by_contra h; exact hr (hφ r h)
      simp [hr, this]
  intro r hr
  rw [← hφ', Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec] at hr
  simp only [goodProj, Matrix.mulVec_diagonal] at hr
  by_contra h; exact hr (by simp [h])

lemma phase_eq {n : ℕ} (Ω Δ : ℝ) :
    Complex.exp (-((Real.pi / Ω : ℝ) : ℂ) * Complex.I * cD n Δ) * Complex.exp (Complex.I * (phase (length n) : ℂ)) =
      gphase (n := n) Ω Δ := by
  rw [← Complex.exp_add, gphase, cD]
  congr 1
  push_cast
  ring

theorem exact0 {n : ℕ} (hn : 1 ≤ n) (E : StaticErrors n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (x : Address n)
    (D : Database n) (b : Bool) (φ : Retained n → ℂ) (hφ : ∀ r, φ r ≠ 0 → Good x D r) :
    (evolve (Kx E Ω Δ x) (Real.pi / Ω) * recordEncoding n * P0 n) *ᵥ
        (fun l : Logical n × Retained n => if l.1 = (x, b) then φ l.2 else 0) =
      gphase (n := n) Ω Δ • (Gop n *ᵥ (fun l : Logical n × Retained n =>
        if l.1 = (x, xor b (D x)) then (evolve (Kidx E Ω Δ x) (Real.pi / Ω) *ᵥ φ) l.2 else 0)) := by
  have hev := matrix_exp_toolkit.1 _ _ (Vb x D b) (Real.pi / Ω) (intertwine hn E Ω Δ x D b)
  have hPST : evolve (pathHamiltonian (length n) Ω) (Real.pi / Ω) *ᵥ ket (P0Idx : Path n) =
      Complex.exp (Complex.I * (phase (length n) : ℂ)) • ket (PLIdx : Path n) := by
    convert deterministic_transfer (length n) Ω hΩ using 3
    all_goals rfl
  rw [Gop_vec hn x D b _ (good_inv hn E Ω Δ x D _ φ hφ), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    WP0_vec hn x D b φ hφ, Matrix.mulVec_mulVec, hev, ← Matrix.mulVec_mulVec]
  have hB := evolve_Bop_vec E Ω Δ x (Real.pi / Ω) φ
  rw [show (fun m : Path n × Retained n => if m.1 = P0Idx then φ m.2 else 0) =
    (fun m => if m.1 = (⟨0, by omega⟩ : Path n) then φ m.2 else 0) from rfl, hB]
  rw [show (ket (⟨0, by omega⟩ : Path n)) = ket (P0Idx : Path n) from rfl, hPST, ← Matrix.mulVec_smul]
  congr 1
  funext m
  simp only [Pi.smul_apply, smul_eq_mul, ket_apply']
  rw [← phase_eq Ω Δ]
  split_ifs <;> ring

end ScalablePassiveQRAM.Device.STAT


