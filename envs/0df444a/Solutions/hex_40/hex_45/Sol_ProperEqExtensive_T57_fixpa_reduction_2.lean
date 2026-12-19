-- Prove2me | solution 2 for ProperEqExtensive.T57.fixpa_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:21:51.033212+00:00
-- url     : https://prove2.me/submissions/62d172fa-d4b3-4ad4-98f2-ff98c3d2c435

import Mathlib
import Theorems.hex_86.hex_e7.Thm_ProperEqExtensive_L56_effective_circuit
import Theorems.hex_a8.hex_53.Thm_ProperEqExtensive_L54_circuit
import Theorems.hex_17.hex_26.Thm_ProperEqExtensive_FXM_poly
import Theorems.hex_b1.hex_ed.Thm_ProperEqExtensive_FX_extract
import Theorems.hex_b8.hex_4f.Thm_CEPolytopeHard_Red_polyTime_length
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_34.hex_3c.Thm_ProperEqExtensive_Sec2_profDist_triangle

namespace ProperEqExtensive.FXB

open ProperEqExtensive FX Filter Topology


theorem cor_bits_shape (n : ℕ) : (n = 0 ∧ Nat.bits n = []) ∨
    (∃ k, n = 2 * k + 1 ∧ Nat.bits n = true :: Nat.bits k) ∨
    (∃ k, k ≠ 0 ∧ n = 2 * k ∧ Nat.bits n = false :: Nat.bits k) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · by_cases hk : k = 0
    · subst hk; left; simp
    · right; right; exact ⟨k, hk, rfl, Nat.bit0_bits k hk⟩
  · right; left; exact ⟨k, rfl, Nat.bit1_bits k⟩

theorem cor_bits_inj : ∀ n m : ℕ, Nat.bits n = Nat.bits m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rcases cor_bits_shape n with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;>
    rcases cor_bits_shape m with ⟨g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
    rw [h2, g2] at h <;> simp at h
    · omega
    · have := ih k (by omega) j h; omega
    · have := ih k (by omega) j h; omega

theorem cor_pairs_pf : ∀ (l l' : List Bool) (r r' : List Bool),
    l.flatMap (fun b => [true, b]) ++ [false] ++ r = l'.flatMap (fun b => [true, b]) ++ [false] ++ r' →
    l = l' ∧ r = r' := by
  intro l
  induction l with
  | nil => intro l' r r' h; cases l' <;> simp_all
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hab, h⟩ := h
      have := ih l' r r' (by simpa [List.append_assoc] using h)
      exact ⟨by rw [hab, this.1], this.2⟩

theorem cor_encNat_pf (n m : ℕ) (r r' : List Bool) (h : encNat n ++ r = encNat m ++ r') :
    n = m ∧ r = r' := by
  unfold encNat at h
  have := cor_pairs_pf _ _ r r' h
  exact ⟨cor_bits_inj _ _ this.1, this.2⟩

theorem cor_encInt_pf (n m : ℤ) (r r' : List Bool) (h : encInt n ++ r = encInt m ++ r') :
    n = m ∧ r = r' := by
  unfold encInt at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, h⟩ := h
  have := cor_encNat_pf _ _ r r' h
  refine ⟨?_, this.2⟩
  have h1 := this.1
  rcases Int.natAbs_eq_natAbs_iff.mp h1 with h2 | h2
  · exact h2
  · by_cases hn : n < 0 <;> by_cases hm : m < 0 <;> simp [hn, hm] at hs <;> omega

theorem cor_encRat_pf (p q : ℚ) (r r' : List Bool) (h : encRat p ++ r = encRat q ++ r') :
    p = q ∧ r = r' := by
  unfold encRat at h
  simp only [List.append_assoc] at h
  have h1 := cor_encInt_pf _ _ _ _ h
  have h2 := cor_encNat_pf _ _ _ _ h1.2
  exact ⟨Rat.ext h1.1 h2.1, h2.2⟩


def CorPF {α : Type} (e : α → List Bool) : Prop := ∀ a b r r', e a ++ r = e b ++ r' → a = b ∧ r = r'

theorem cor_encList_pf {α : Type} (e : α → List Bool) (he : CorPF e) : CorPF (encList e) := by
  intro l
  induction l with
  | nil =>
    intro l' r r' h
    cases l' with
    | nil => simpa [encList] using h
    | cons b l' => simp [encList] at h
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp [encList] at h
    | cons b l' =>
      simp only [encList, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      have h1 := he a b _ _ h
      have h2 := ih l' r r' (by simpa [encList, List.append_assoc] using h1.2)
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

theorem cor_encNat_PF : CorPF encNat := fun a b r r' h => cor_encNat_pf a b r r' h
theorem cor_encRat_PF : CorPF encRat := fun a b r r' h => cor_encRat_pf a b r r' h

theorem cor_encRatVec_pf {n : ℕ} : CorPF (fun x : Fin n → ℚ => encRatVec x) := by
  intro a b r r' h
  have := cor_encList_pf encRat cor_encRat_PF _ _ r r' h
  exact ⟨List.ofFn_injective this.1, this.2⟩

theorem cor_encGate_pf : CorPF encGate := by
  intro a b r r' h
  cases a <;> cases b <;> simp only [encGate, List.append_assoc] at h <;>
    obtain ⟨h0, h⟩ := cor_encNat_pf _ _ _ _ h <;> (try (exact absurd h0 (by decide)))
  · obtain ⟨e1, e2⟩ := cor_encNat_pf _ _ _ _ h; exact ⟨by rw [e1], e2⟩
  · obtain ⟨e1, e2⟩ := cor_encRat_pf _ _ _ _ h; exact ⟨by rw [e1], e2⟩
  all_goals
    obtain ⟨e1, h⟩ := cor_encNat_pf _ _ _ _ h
    obtain ⟨e2, e3⟩ := cor_encNat_pf _ _ _ _ h
    exact ⟨by rw [e1, e2], e3⟩

theorem cor_encCircuit_pf : CorPF encCircuit := by
  intro a b r r' h
  obtain ⟨n, g, o⟩ := a
  obtain ⟨n', g', o'⟩ := b
  simp only [encCircuit, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := cor_encNat_pf _ _ _ _ h
  obtain ⟨e2, h2⟩ := cor_encList_pf encGate cor_encGate_pf _ _ _ _ h1
  obtain ⟨e3, h3⟩ := cor_encList_pf encNat cor_encNat_PF _ _ _ _ h2
  subst e1 e2 e3
  exact ⟨rfl, h3⟩


theorem inst_inj (N N' : ℕ) (C C' : Circuit) (d d' : ℚ)
    (h : encNat N ++ encCircuit C ++ encRat d = encNat N' ++ encCircuit C' ++ encRat d') :
    N = N' ∧ C = C' ∧ d = d' := by
  simp only [List.append_assoc] at h
  obtain ⟨e1, h1⟩ := cor_encNat_pf _ _ _ _ h
  obtain ⟨e2, h2⟩ := cor_encCircuit_pf _ _ _ _ h1
  have h3 := cor_encRat_pf d d' [] [] (by simpa using h2)
  exact ⟨e1, e2, h3.1⟩


def stepF (inp : ℕ → ℝ) : List ℝ → Gate → List ℝ := fun vals g => vals ++ [g.eval inp vals]

lemma foldl_length (inp : ℕ → ℝ) (ex : List Gate) :
    ∀ init : List ℝ, (ex.foldl (stepF inp) init).length = init.length + ex.length := by
  induction ex with
  | nil => intro init; simp
  | cons g ex ih => intro init; rw [List.foldl_cons, ih]; simp [stepF]; omega

lemma values_eq (C : Circuit) (inp : ℕ → ℝ) : C.values inp = C.gates.foldl (stepF inp) [] := rfl

lemma values_length (C : Circuit) (inp : ℕ → ℝ) : (C.values inp).length = C.gates.length := by
  rw [values_eq, foldl_length]; simp

lemma sqGadget_succ (L m : ℕ) : sqGadget L (m + 1) = sqGadget L m ++ [Gate.mul (L + m) (L + m)] := by
  simp [sqGadget, List.range_succ]

lemma gadget_vals (inp : ℕ → ℝ) (V : List ℝ) (m : ℕ) :
    (sqGadget V.length m).foldl (stepF inp) V =
      V ++ List.ofFn (fun j : Fin (m + 1) => (1 / 2 : ℝ) ^ (2 ^ (j : ℕ))) := by
  induction m with
  | zero => simp [sqGadget, stepF, Gate.eval]
  | succ m ih =>
    rw [sqGadget_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, stepF, Gate.eval]
    have hget : (V ++ List.ofFn (fun j : Fin (m + 1) => (1 / 2 : ℝ) ^ (2 ^ (j : ℕ)))).getD
        (V.length + m) 0 = (1 / 2 : ℝ) ^ (2 ^ m) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show V.length + m - V.length = m by omega, List.getElem?_ofFn, dif_pos (by omega)]
      rfl
    rw [hget, List.append_assoc]
    congr 1
    rw [List.ofFn_succ' (n := m + 1)]
    simp only [List.concat_eq_append, Fin.coe_castSucc, Fin.val_last]
    congr 1
    simp only [List.cons.injEq, and_true]
    rw [pow_succ, pow_mul]; ring

lemma fx_values (F : Circuit) (m : ℕ) (inp : ℕ → ℝ) :
    (fxC F m).values inp =
      F.values inp ++ List.ofFn (fun j : Fin (m + 1) => (1 / 2 : ℝ) ^ (2 ^ (j : ℕ))) := by
  rw [values_eq]
  show (F.gates ++ sqGadget F.gates.length m).foldl (stepF inp) [] = _
  rw [List.foldl_append, ← values_eq]
  have := gadget_vals inp (F.values inp) m
  rw [values_length] at this
  exact this

lemma fx_out0 (F : Circuit) (m : ℕ) (inp : ℕ → ℝ) :
    (fxC F m).outVal inp 0 = (1 / 2 : ℝ) ^ (2 ^ m) := by
  unfold Circuit.outVal
  rw [fx_values]
  show (F.values inp ++ _).getD (F.gates.length + m) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [values_length]; omega),
    values_length, show F.gates.length + m - F.gates.length = m by omega, List.getElem?_ofFn,
    dif_pos (by omega)]
  rfl

lemma fx_outS (F : Circuit) (m : ℕ) (inp : ℕ → ℝ) (hwf : ∀ o ∈ F.outs, o < F.gates.length)
    (o : ℕ) (ho : o < F.outs.length) :
    (fxC F m).outVal inp (o + 1) = F.outVal inp o := by
  unfold Circuit.outVal
  rw [fx_values]
  show (F.values inp ++ _).getD (((F.gates.length + m) :: F.outs).getD (o + 1) 0) 0 = _
  have hmem : F.outs.getD o 0 ∈ F.outs := by
    rw [List.getD_eq_getElem _ _ ho]; exact List.getElem_mem ho
  have hlt := hwf _ hmem
  simp only [List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [values_length]; exact hlt),
    ← List.getD_eq_getElem?_getD]

lemma fx_wf (F : Circuit) (m : ℕ) (hwf : F.WellFormed) : (fxC F m).WellFormed := by
  obtain ⟨hg, ho⟩ := hwf
  refine ⟨fun i hi => ?_, fun o hmem => ?_⟩
  · dsimp only [fxC] at hi ⊢
    by_cases hL : i < F.gates.length
    · rw [List.getElem_append_left hL]; exact hg i hL
    · obtain ⟨j, rfl⟩ : ∃ j, i = F.gates.length + j := ⟨i - F.gates.length, by omega⟩
      have hj' : j ≤ m := by simp [sqGadget] at hi; omega
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      cases j with
      | zero => simp [sqGadget, Gate.args]
      | succ j =>
        simp only [sqGadget, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        simp [Gate.args]
  · show o < (F.gates ++ sqGadget F.gates.length m).length
    simp only [fxC] at hmem
    simp [sqGadget]
    rcases List.mem_cons.1 hmem with rfl | h
    · omega
    · have := ho o h; omega

lemma den_le (δ : ℚ) (r : List Bool) : (δ.den : ℚ) ≤ 2 ^ (r ++ encRat δ).length := by
  have h1 : (encNat δ.den).length ≤ (r ++ encRat δ).length := by
    simp [encRat, encInt, encNat]; omega
  have h2 : δ.den < 2 ^ (encNat δ.den).length := by
    have hs : δ.den < 2 ^ (Nat.bits δ.den).length := by
      rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self _
    have : (Nat.bits δ.den).length ≤ (encNat δ.den).length := by simp [encNat]; omega
    exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) this)
  have h3 : δ.den ≤ 2 ^ (r ++ encRat δ).length :=
    h2.le.trans (Nat.pow_le_pow_right (by norm_num) h1)
  exact_mod_cast h3

lemma delta_le (δ : ℚ) (hδ : 0 < δ) (r : List Bool) :
    1 / 2 ^ ((r ++ encRat δ).length + 1) ≤ δ / 2 := by
  have hd := den_le δ r
  have hnum : (1 : ℚ) ≤ δ.num := by exact_mod_cast Rat.num_pos.2 hδ
  have hden : (0 : ℚ) < δ.den := by exact_mod_cast δ.den_pos
  have h0 : 1 / (δ.den : ℚ) ≤ δ := by
    rw [div_le_iff₀ hden, Rat.mul_den_eq_num]; exact hnum
  have h1 : 1 / (2 : ℚ) ^ (r ++ encRat δ).length ≤ δ :=
    le_trans (one_div_le_one_div_of_le hden hd) h0
  rw [pow_succ]
  have : (1 : ℚ) / (2 ^ (r ++ encRat δ).length * 2) = 1 / 2 ^ (r ++ encRat δ).length / 2 := by
    field_simp
  rw [this]; linarith


theorem off_succ (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) :
    Γ.off i + (Γ.T i).m = ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i), (Γ.T j).m := by
  rw [ProperEqExtensive.EFG.off, ← Finset.sum_erase_add _ _ (by simp : i ∈ Finset.univ.filter (fun j : Fin Γ.n => j ≤ i))]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp [lt_iff_le_and_ne, and_comm]
theorem off_add_le (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) : Γ.off i + (Γ.T i).m ≤ Γ.dim := by
  rw [off_succ, ProperEqExtensive.EFG.dim]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
theorem off_mono (Γ : ProperEqExtensive.EFG) (i j : Fin Γ.n) (h : i < j) : Γ.off i + (Γ.T i).m ≤ Γ.off j := by
  rw [off_succ, ProperEqExtensive.EFG.off]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_le_of_lt hk h
theorem idx_inj (Γ : ProperEqExtensive.EFG) (i j : Fin Γ.n) (σ : Fin (Γ.T i).m) (τ : Fin (Γ.T j).m)
    (h : Γ.off i + (σ : ℕ) = Γ.off j + (τ : ℕ)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := off_mono Γ i j hij; have := σ.2; omega
  · exact hij
  · have := off_mono Γ j i hij; have := τ.2; omega

theorem unflat_dist (Γ : EFG) (n : ℕ) (hn : Γ.dim ≤ n) (a b : ℕ → ℝ) :
    Γ.profDist (Γ.unflat a) (Γ.unflat b) ≤
      Real.sqrt (∑ k ∈ Finset.range n, (a (1 + k) - b (1 + k)) ^ 2) := by
  unfold EFG.profDist
  apply Real.sqrt_le_sqrt
  let G : ℕ → ℝ := fun k => (a (1 + k) - b (1 + k)) ^ 2
  let e : (Σ i : Fin Γ.n, Fin (Γ.T i).m) → ℕ := fun s => Γ.off s.1 + (s.2 : ℕ)
  have he : Function.Injective e := by
    rintro ⟨i, σ⟩ ⟨j, τ⟩ h
    have h' : Γ.off i + (σ : ℕ) = Γ.off j + (τ : ℕ) := h
    have hij := idx_inj Γ i j σ τ h'
    subst hij
    have : σ = τ := Fin.ext (by omega)
    subst this
    rfl
  have hterm : ∀ (i : Fin Γ.n) (σ : Fin (Γ.T i).m),
      (Γ.unflat a i σ - Γ.unflat b i σ) ^ 2 = G (e ⟨i, σ⟩) := by
    intro i σ
    simp only [EFG.unflat, G, e, Nat.add_assoc]
  simp_rw [hterm]
  rw [← Fintype.sum_sigma (fun s : Σ i : Fin Γ.n, Fin (Γ.T i).m => G (e s))]
  rw [← Finset.sum_image (f := G) (fun x _ y _ hxy => he hxy)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨⟨i, σ⟩, -, rfl⟩ := Finset.mem_image.1 hk
    have := off_add_le Γ i; have := σ.2
    simp only [Finset.mem_range, e]; omega
  · intro k _ _; exact sq_nonneg _

theorem coord_le (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    (a (1 + k) - b (1 + k)) ^ 2 ≤ ∑ j ∈ Finset.range n, (a (1 + j) - b (1 + j)) ^ 2 :=
  Finset.single_le_sum (f := fun j => (a (1 + j) - b (1 + j)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 hk)

/-- The augmented circuit: shape, cube, and transfer of fixed points to `F` at `ε̂`. -/
theorem machine_facts (F : Circuit) (n m : ℕ) (hsh : F.HasShape (1 + n) n)
    (hcube : F.MapsCube (1 + n) n) :
    (fxC F m).HasShape F.nIn F.nIn ∧ (fxC F m).MapsCube F.nIn F.nIn ∧
      ∀ z : Fin F.nIn → ℝ, z ∈ cube F.nIn → (fxC F m).toFun F.nIn z = z →
        (∀ k, 1 ≤ k → k < 1 + n → Circuit.extend z k ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ o, o < n → F.outVal (Function.update (Circuit.extend z) 0 ((1 / 2 : ℝ) ^ (2 ^ m))) o =
          Circuit.extend z (1 + o) := by
  obtain ⟨hwf, hN, hout⟩ := hsh
  refine ⟨⟨fx_wf F m hwf, rfl, ?_⟩, ?_, ?_⟩
  · show ((F.gates.length + m) :: F.outs).length = F.nIn
    simp [hout, hN]; omega
  · intro x hx o
    show (fxC F m).outVal (Circuit.extend x) o ∈ Set.Icc (0 : ℝ) 1
    obtain ⟨o, ho⟩ := o
    cases o with
    | zero =>
      rw [fx_out0]
      exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    | succ o =>
      have ho' : o < F.outs.length := by rw [hout]; omega
      rw [fx_outS F m _ hwf.2 o ho']
      have hx' : ∀ k, (fun k : Fin (1 + n) => x ⟨k, by omega⟩) k ∈ Set.Icc (0 : ℝ) 1 :=
        fun k => hx _
      have := hcube (fun k : Fin (1 + n) => x ⟨k, by omega⟩) hx' ⟨o, by omega⟩
      have he : (Circuit.extend (fun k : Fin (1 + n) => x ⟨k, by omega⟩)) =
          Circuit.extend x := by
        funext j; simp only [Circuit.extend]; split_ifs with h1 h2 h2 <;> first | rfl | omega
      simpa [Circuit.toFun, he] using this
  · intro z hz hzfix
    have hz0 : z ⟨0, by omega⟩ = (1 / 2 : ℝ) ^ (2 ^ m) := by
      have := congrFun hzfix ⟨0, by omega⟩
      rw [← this]; exact fx_out0 F m _
    refine ⟨fun j hj1 hj2 => ?_, fun o ho => ?_⟩
    · simp only [Circuit.extend, show j < F.nIn by omega, dif_pos]
      exact hz _
    · have hupd : Function.update (Circuit.extend z) 0 ((1 / 2 : ℝ) ^ (2 ^ m)) = Circuit.extend z := by
        funext j
        by_cases hj : j = 0
        · subst hj; simp only [Function.update_self, Circuit.extend, show 0 < F.nIn by omega, dif_pos]
          exact hz0.symm
        · rw [Function.update_of_ne hj]
      rw [hupd]
      have ho' : o < F.outs.length := by rw [hout]; exact ho
      have h := congrFun hzfix ⟨o + 1, by omega⟩
      simp only [Circuit.toFun] at h
      rw [fx_outS F m _ hwf.2 o ho'] at h
      simp only [Circuit.extend, show 1 + o < F.nIn by omega, dif_pos]
      exact h.trans (congrArg z (Fin.ext (Nat.add_comm o 1)))

/-- `|⟨F⟩⟨δ⟩| ≤ (a+2)(len+1)^(a+1)`. -/
theorem code_bound (a L len : ℕ) (hL : L ≤ len ^ a + a + len) :
    L ≤ (a + 2) * (len + 1) ^ (a + 1) := by
  have q1 : 1 ≤ (len + 1) ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
  have q2 : len + 1 ≤ (len + 1) ^ (a + 1) := by
    calc len + 1 = (len + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have q3 : len ^ a ≤ (len + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have q4 : a ≤ a * (len + 1) ^ (a + 1) := Nat.le_mul_of_pos_right _ q1
  nlinarith

theorem main : SearchReduces (nearPEProblem fun _ => True) fixpaProblem := by
  obtain ⟨c, hc⟩ := L56.effective_circuit
  obtain ⟨A, hA, hspecA⟩ := L54.circuit
  obtain ⟨a, ha⟩ := CEPolytopeHard.Red.polyTime_length A hA
  obtain ⟨k, hk⟩ := CookPvsNP.polynomial_absorb ((a + 2) ^ c) ((a + 1) * c) c
  obtain ⟨P, hP, hPspec⟩ := FXM.poly A hA k
  obtain ⟨P', hP', hext⟩ := FX.extract
  refine ⟨P, P', hP, hP', fun cc y hy => ?_⟩
  by_cases hcc : ∃ (Γ : EFG) (δ : ℚ), (fun _ => True) Γ ∧ 0 < δ ∧ cc = Γ.enc ++ encRat δ
  · obtain ⟨Γ, δ, -, hδ, rfl⟩ := hcc
    obtain ⟨F, t, hAF, hsh, hcube, hfix, -⟩ := hspecA Γ
    have hsh' : F.HasShape (1 + (Γ.dim + t)) (Γ.dim + t) := by
      rw [← Nat.add_assoc]; exact hsh
    have hcube' : F.MapsCube (1 + (Γ.dim + t)) (Γ.dim + t) := by
      rw [← Nat.add_assoc]; exact hcube
    have hN : F.nIn = 1 + Γ.dim + t := hsh.2.1
    set len := (Γ.enc ++ encRat δ).length with hlen
    set m := len ^ k + k with hm
    obtain ⟨hshC, hcubeC, hfixC⟩ := machine_facts F (Γ.dim + t) m hsh' hcube'
    have hPc := hPspec Γ δ F hAF
    have hδ'0 : (0 : ℚ) < 1 / 2 ^ (len + 1) := by positivity
    have hδ'le : (1 : ℚ) / 2 ^ (len + 1) ≤ δ / 2 := delta_le δ hδ Γ.enc
    rcases hy with hy | ⟨C', N', δ'', hshape', hcubeC', hδ''0, hc', x, rfl, hxc, xs, hxs, hxsfix, hdist⟩
    · exact absurd ⟨_, _, _, hshC, hcubeC, hδ'0, hPc⟩ hy
    · obtain ⟨rfl, rfl, rfl⟩ := inst_inj _ _ _ _ _ _ (hPc.symm.trans hc')
      obtain ⟨hvc, hvfix⟩ := hfixC xs hxs hxsfix
      -- the threshold
      have hthr : (1 / 2 : ℝ) ^ (2 ^ m) ≤
          (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        have hLA : (encCircuit F).length ≤ (Γ.enc).length ^ a + a := by
          rw [← hAF]; exact ha _
        have hGe : (Γ.enc).length ≤ len := by simp [hlen]
        have hRe : (encRat δ).length ≤ len := by simp [hlen]
        have hL : (encCircuit F ++ encRat δ).length ≤ len ^ a + a + len := by
          rw [List.length_append]
          have : (Γ.enc).length ^ a ≤ len ^ a := Nat.pow_le_pow_left hGe a
          omega
        have hb := code_bound a _ len hL
        have h2 : (encCircuit F ++ encRat δ).length ^ c ≤ (a + 2) ^ c * (len + 1) ^ ((a + 1) * c) := by
          calc _ ≤ ((a + 2) * (len + 1) ^ (a + 1)) ^ c := Nat.pow_le_pow_left hb c
            _ = _ := by rw [mul_pow, ← pow_mul]
        have := hk len
        omega
      obtain ⟨w, hwclose, hwlim⟩ := hc F (Γ.dim + t) δ hsh' hδ _ (by positivity) hthr
        (Circuit.extend xs) hvc hvfix
      obtain ⟨xq, hxq, hlip⟩ := hext Γ δ F.nIn x (by omega)
      refine Or.inr ⟨Γ, δ, trivial, hδ, rfl, xq, hxq, Γ.unflat w, ?_, ?_⟩
      · -- properness of the limit point
        apply ((theorem_4_2).2 Γ _).1
        have hseq : ∀ s : ℕ, ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 / ((s : ℝ) + 2) ∧ ∃ v' : ℕ → ℝ,
            (∀ k, 1 ≤ k → k < 1 + (Γ.dim + t) → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ o, o < Γ.dim + t → F.outVal (Function.update v' 0 ε') o = v' (1 + o)) ∧
            ∑ k ∈ Finset.range (Γ.dim + t), (w (1 + k) - v' (1 + k)) ^ 2 < (1 / ((s : ℝ) + 2)) ^ 2 :=
          fun s => hwlim _ (by positivity)
        choose εs hεs0 hεs1 vs hvs1 hvs2 hvs3 using hseq
        have hb2 : ∀ s : ℕ, 1 / ((s : ℝ) + 2) ≤ 1 / ((s : ℝ) + 1) := fun s =>
          one_div_le_one_div_of_le (by positivity) (by linarith)
        refine ⟨fun s => Γ.unflat (vs s), εs, hεs0, ?_, ?_, fun s => ?_⟩
        · apply squeeze_zero (fun s => (hεs0 s).le) (fun s => ((hεs1 s).trans_le (hb2 s)).le)
          exact tendsto_one_div_add_atTop_nhds_zero_nat
        · rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro σ
          have hk : Γ.off i + (σ : ℕ) < Γ.dim + t := by
            have := off_add_le Γ i; have := σ.2; omega
          rw [tendsto_iff_norm_sub_tendsto_zero]
          apply squeeze_zero (fun s => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
          intro s
          have h1 := coord_le (Γ.dim + t) w (vs s) _ hk
          have h2 : (w (1 + (Γ.off i + σ)) - vs s (1 + (Γ.off i + σ))) ^ 2 < (1 / ((s : ℝ) + 2)) ^ 2 :=
            lt_of_le_of_lt h1 (hvs3 s)
          have h3 := abs_lt_of_sq_lt_sq h2 (by positivity)
          rw [abs_sub_comm] at h3
          show ‖vs s (1 + Γ.off i + σ) - w (1 + Γ.off i + σ)‖ ≤ 1 / ((s : ℝ) + 1)
          rw [Real.norm_eq_abs, Nat.add_assoc]
          exact (h3.trans_le (hb2 s)).le
        · have hle1 : εs s ≤ 1 := by
            have := hεs1 s
            have : 1 / ((s : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
            linarith
          have hfl := hfix (εs s) (hεs0 s) hle1 (vs s)
            (fun k hk1 hk2 => hvs1 s k hk1 (by omega)) (hvs2 s)
          intro i
          exact ⟨(hfl i).1, fun σ => lt_of_lt_of_le
            (pow_pos (div_pos (hεs0 s) two_pos) _) ((hfl i).2.1 σ), (hfl i).2.2⟩
      · -- distance
        have h1 := hlip xs
        have htri := (Sec2.profDist_triangle Γ (Γ.ofRat xq) (Γ.unflat (Circuit.extend xs))
          (Γ.unflat w)).2.2
        have h2 := unflat_dist Γ (Γ.dim + t) (by omega) (Circuit.extend xs) w
        have h3 : Real.sqrt (∑ k ∈ Finset.range (Γ.dim + t),
            (Circuit.extend xs (1 + k) - w (1 + k)) ^ 2) ≤ (δ : ℝ) / 2 := by
          calc _ ≤ Real.sqrt (((δ : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hwclose
            _ = _ := Real.sqrt_sq (by positivity)
        have hδ' : ((1 / 2 ^ (len + 1) : ℚ) : ℝ) ≤ (δ : ℝ) / 2 := by exact_mod_cast hδ'le
        linarith
  · exact Or.inl hcc

end ProperEqExtensive.FXB

open ProperEqExtensive in
theorem solution : SearchReduces (nearPEProblem fun _ => True) fixpaProblem :=
  ProperEqExtensive.FXB.main
