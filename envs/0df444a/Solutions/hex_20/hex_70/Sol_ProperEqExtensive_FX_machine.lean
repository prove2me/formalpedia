-- Prove2me | solution 1 for ProperEqExtensive.FX.machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:05:53.948039+00:00
-- url     : https://prove2.me/submissions/5668a776-ac9e-4a7c-a560-8ab52a6feae4

import Mathlib
import Definitions.hex_bd.hex_e6.Def_ProperEqExtensive_FXGadget
import Theorems.hex_a8.hex_53.Thm_ProperEqExtensive_L54_circuit
import Theorems.hex_17.hex_26.Thm_ProperEqExtensive_FXM_poly

namespace ProperEqExtensive.FXMS

open ProperEqExtensive FX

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

theorem main (k : ℕ) : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ (Γ : EFG) (δ : ℚ), 0 < δ → ∃ (C : Circuit) (N : ℕ) (δ' : ℚ),
      P (Γ.enc ++ encRat δ) = encNat N ++ encCircuit C ++ encRat δ' ∧
      C.HasShape N N ∧ C.MapsCube N N ∧ 0 < δ' ∧ δ' ≤ δ / 2 ∧ Γ.dim + 1 ≤ N ∧
      ∀ z : Fin N → ℝ, z ∈ cube N → C.toFun N z = z →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) ∧
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat (Circuit.extend z)) := by
  obtain ⟨A, hA, hspec⟩ := L54.circuit
  obtain ⟨P, hP, hPspec⟩ := FXM.poly A hA k
  refine ⟨P, hP, fun Γ δ hδ => ?_⟩
  obtain ⟨F, t, hAF, hsh, hcube, hfix, -⟩ := hspec Γ
  obtain ⟨hwf, hnIn, hout⟩ := hsh
  set m := (Γ.enc ++ encRat δ).length ^ k + k with hm
  have hN : F.nIn = 1 + Γ.dim + t := hnIn
  refine ⟨fxC F m, F.nIn, 1 / 2 ^ ((Γ.enc ++ encRat δ).length + 1), hPspec Γ δ F hAF,
    ⟨fx_wf F m hwf, rfl, ?_⟩, ?_, by positivity, delta_le δ hδ Γ.enc, by omega, ?_⟩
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
      have hx' : ∀ k, (fun k : Fin (1 + Γ.dim + t) => x ⟨k, by omega⟩) k ∈ Set.Icc (0 : ℝ) 1 :=
        fun k => hx _
      have := hcube (fun k : Fin (1 + Γ.dim + t) => x ⟨k, by omega⟩) hx' ⟨o, by omega⟩
      have he : (Circuit.extend (fun k : Fin (1 + Γ.dim + t) => x ⟨k, by omega⟩)) =
          Circuit.extend x := by
        funext j; simp only [Circuit.extend]; split_ifs with h1 h2 h2 <;> first | rfl | omega
      simpa [Circuit.toFun, he] using this
  · intro z hz hzfix
    have hz0 : z ⟨0, by omega⟩ = (1 / 2 : ℝ) ^ (2 ^ m) := by
      have := congrFun hzfix ⟨0, by omega⟩
      rw [← this]; exact fx_out0 F m _
    refine ⟨(1 / 2 : ℝ) ^ (2 ^ m), by positivity, le_refl _, ?_⟩
    apply hfix _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (Circuit.extend z)
    · intro j hj1 hj2
      simp only [Circuit.extend, show j < F.nIn by omega, dif_pos]
      exact hz _
    · intro o ho
      have hupd : Function.update (Circuit.extend z) 0 ((1 / 2 : ℝ) ^ (2 ^ m)) = Circuit.extend z := by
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

end ProperEqExtensive.FXMS

open ProperEqExtensive in
theorem solution (k : ℕ) : ∃ P : List Bool → List Bool, CookPvsNP.PolyTimeComputable P ∧
    ∀ (Γ : EFG) (δ : ℚ), 0 < δ → ∃ (C : Circuit) (N : ℕ) (δ' : ℚ),
      P (Γ.enc ++ encRat δ) = encNat N ++ encCircuit C ++ encRat δ' ∧
      C.HasShape N N ∧ C.MapsCube N N ∧ 0 < δ' ∧ δ' ≤ δ / 2 ∧ Γ.dim + 1 ≤ N ∧
      ∀ z : Fin N → ℝ, z ∈ cube N → C.toFun N z = z →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) ∧
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat (Circuit.extend z)) :=
  ProperEqExtensive.FXMS.main k
