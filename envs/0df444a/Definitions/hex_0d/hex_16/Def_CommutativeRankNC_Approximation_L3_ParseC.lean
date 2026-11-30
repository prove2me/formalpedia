-- Prove2me | Definitions.hex_0d.hex_16.Def_CommutativeRankNC_Approximation_L3_ParseC
-- name    : CommutativeRankNC_Approximation_L3_ParseC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:11:05.618061+00:00
-- url     : https://prove2.me/theorems/0d161875-af21-57ee-b480-95e2d93f2434
-- title:
--   Input parsing circuits (part 3): depth and size
-- statement:
--   Depth bounds ($\le 20\,(\lfloor\log_2(N+2)\rfloor+1)^2$) and polynomial size bounds of the parsing arrays.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_d1.hex_bc.Def_CommutativeRankNC_Approximation_L3_ParseA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
theorem forall₂_split2 {R : ℕ → ℕ → Prop} {ds idx : List ℕ} {A B : ℕ}
    (h : List.Forall₂ R idx (ds ++ [A, B])) :
    ∃ p ℓ i, idx = p ++ [ℓ, i] ∧ List.Forall₂ R p ds ∧ R ℓ A ∧ R i B := by
  induction ds generalizing idx with
  | nil =>
    simp only [List.nil_append] at h
    rcases h with _ | ⟨h1, h2⟩
    rcases h2 with _ | ⟨h3, h4⟩
    cases h4
    exact ⟨[], _, _, rfl, List.Forall₂.nil, h1, h3⟩
  | cons d ds ih =>
    simp only [List.cons_append] at h
    rcases h with _ | ⟨h1, h2⟩
    obtain ⟨p, ℓ, i, rfl, hp, hl, hi⟩ := ih h2
    exact ⟨_ :: p, ℓ, i, rfl, List.Forall₂.cons h1 hp, hl, hi⟩
theorem tree_dep_all (P : Prog) (N a : ℕ) (pre : List E) (K : E) (isOr : Bool) (leaf : Body)
    (hd : P.decls[a]? = some (treeD pre K isOr leaf a)) (D : ℕ)
    (hD : ∀ p, List.Forall₂ (· < ·) p (pre.map (E.eval N [])) → ∀ r, r < 2 ^ hgt N →
      bodyDep P N a (lin ((treeD pre K isOr leaf a).dimsN N) (p ++ [0, r])) (p ++ [0, r]) leaf ≤ D) :
    ∀ idx, List.Forall₂ (· < ·) idx ((treeD pre K isOr leaf a).dimsN N) →
      dep P N a idx ≤ D + hgt N := by
  intro idx hidx
  rw [treeD_dimsN] at hidx
  obtain ⟨p, ℓ, i, rfl, hp, hl, hi⟩ := forall₂_split2 hidx
  have := tree_dep P a pre K isOr leaf N hd p hp D (hD p hp) ℓ i hl hi
  omega
def PWd (H j : ℕ) : ℕ := 2 * H + 3 + j * (H + 1)
def ACd (H j : ℕ) : ℕ := 4 * H + 5 + j * (H + 1)
def SAd (H : ℕ) : ℕ := H * H + 5 * H + 5
def OUTd (H : ℕ) : ℕ := SAd H + 3 * H + 6
theorem SAd_ge (H : ℕ) : 4 * H + 5 ≤ SAd H := by unfold SAd; nlinarith
section deps
variable {P : Prog} {base : ℕ} {wE : E} (hP : Placed P base wE) (N : ℕ)
include hP
theorem dep_TRUE : ∀ idx, List.Forall₂ (· < ·) idx (dTRUE.dimsN N) → dep P N base idx ≤ 0 := by
  intro idx hidx
  have hd := h0 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]; exact bodyDep_const_le
theorem dep_NX : ∀ idx, List.Forall₂ (· < ·) idx (dNX.dimsN N) → dep P N (base + 1) idx ≤ 1 := by
  intro idx hidx
  have hd := h1 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  exact bodyDep_not_le refDep_inp_le
theorem refDep_TRUE (a cur : ℕ) (σ : List ℕ) : refDep P N a cur σ (TRUEr base) ≤ 0 :=
  refDep_arr_le (h0 hP) 0 (dep_TRUE hP N)
theorem dep_PS : ∀ idx, List.Forall₂ (· < ·) idx ((dPS base).dimsN N) →
    dep P N (base + 2) idx ≤ 1 + hgt N :=
  tree_dep_all P N _ _ _ _ _ (h2 hP) 1 (fun _ _ _ _ =>
    bodyDep_and_le refDep_inp_le (refDep_TRUE hP N _ _ _))
theorem dep_PO : ∀ idx, List.Forall₂ (· < ·) idx ((dPO base).dimsN N) →
    dep P N (base + 3) idx ≤ 1 + hgt N :=
  tree_dep_all P N _ _ _ _ _ (h3 hP) 1 (fun _ _ _ _ =>
    bodyDep_and_le refDep_inp_le (refDep_TRUE hP N _ _ _))
theorem dep_ONE : ∀ idx, List.Forall₂ (· < ·) idx ((dONE base).dimsN N) →
    dep P N (base + 4) idx ≤ hgt N + 2 := by
  intro idx hidx
  have hd := h4 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  exact le_trans (bodyDep_and_le (D := 1 + hgt N)
    (le_trans (refDep_arr_le (h1 hP) 1 (dep_NX hP N)) (by omega))
    (refDep_arr_le (h2 hP) _ (dep_PS hP N))) (by omega)
theorem dep_nOne : ∀ idx, List.Forall₂ (· < ·) idx ((dnOne base).dimsN N) →
    dep P N (base + 5) idx ≤ hgt N + 2 := by
  intro idx hidx
  have hd := h5 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  exact le_trans (bodyDep_and_le (D := 1 + hgt N)
    (le_trans (refDep_arr_le (h1 hP) 1 (dep_NX hP N)) (by omega))
    (refDep_arr_le (h2 hP) _ (dep_PS hP N))) (by omega)
theorem dep_mOne : ∀ idx, List.Forall₂ (· < ·) idx ((dmOne base).dimsN N) →
    dep P N (base + 6) idx ≤ 2 * hgt N + 3 := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h6 hP) (hgt N + 3) (fun _ _ _ _ =>
    bodyDep_and_le (refDep_arr_le (h5 hP) _ (dep_nOne hP N))
      (refDep_arr_le (h4 hP) _ (dep_ONE hP N))) idx hidx
  omega
theorem dep_S0 : ∀ idx, List.Forall₂ (· < ·) idx ((dS0 base).dimsN N) →
    dep P N (base + 7) idx ≤ 3 * hgt N + 4 := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h7 hP) (2 * hgt N + 4) (fun _ _ _ _ =>
    bodyDep_ite_le (fun _ => bodyDep_const_le) (fun _ =>
      le_trans (bodyDep_and_le (D := 2 * hgt N + 3)
        (le_trans (refDep_arr_le (h5 hP) _ (dep_nOne hP N)) (by omega))
        (refDep_arr_le (h6 hP) _ (dep_mOne hP N))) (by omega))) idx hidx
  omega
theorem dep_FE : ∀ idx, List.Forall₂ (· < ·) idx ((dFE base).dimsN N) →
    dep P N (base + 8) idx ≤ hgt N + 2 := by
  intro idx hidx
  have hd := h8 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  simp only [dFE]
  exact bodyDep_ite_le (fun _ => bodyDep_const_le) (fun _ =>
    bodyDep_ite_le (fun _ => le_trans (bodyDep_and_le (D := 1 + hgt N)
      (refDep_arr_le (h3 hP) _ (dep_PO hP N))
      (le_trans (refDep_arr_le (h1 hP) 1 (dep_NX hP N)) (by omega))) (by omega))
      (fun _ => bodyDep_const_le))
theorem dep_FB : ∀ idx, List.Forall₂ (· < ·) idx ((dFB base).dimsN N) →
    dep P N (base + 12) idx ≤ hgt N + 2 := by
  intro idx hidx
  have hd := h12 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  simp only [dFB]
  exact le_trans (bodyDep_and_le (D := 1 + hgt N) (refDep_arr_le (h3 hP) _ (dep_PO hP N))
    (le_trans refDep_inp_le (Nat.zero_le _))) (by omega)
theorem dep_POW (j : ℕ) : ∀ p q ℓ i, List.Forall₂ (· < ·) [j, p, q, ℓ, i] ((dPOW base).dimsN N) →
    dep P N (base + 9) [j, p, q, ℓ, i] ≤ PWd (hgt N) j := by
  have hd := h9 hP
  induction j with
  | zero =>
    intro p q ℓ i hidx
    have hf : List.Forall₂ (· < ·) ([0, p, q] ++ [ℓ, i]) ((dPOW base).dimsN N) := hidx
    rw [dimsN_POW] at hf
    simp only [List.cons_append, List.nil_append, List.forall₂_cons] at hf
    have := tree_dep P (base + 9) _ _ _ _ N hd [0, p, q]
      (by simp [N1, E.eval, hE_eval]; omega) (hgt N + 3) (fun r _ =>
        bodyDep_ite_le (fun _ => bodyDep_and_le (D := hgt N + 2)
          (refDep_arr_le (h8 hP) _ (dep_FE hP N)) (refDep_arr_le (h8 hP) _ (dep_FE hP N)))
          (fun h => by simp [E.eval] at h)) ℓ i (by omega) (by omega)
    unfold PWd; simp only [List.cons_append, List.nil_append] at this; omega
  | succ j ih =>
    intro p q ℓ i hidx
    have hf : List.Forall₂ (· < ·) ([j + 1, p, q] ++ [ℓ, i]) ((dPOW base).dimsN N) := hidx
    rw [dimsN_POW] at hf
    simp only [List.cons_append, List.nil_append, List.forall₂_cons] at hf
    have hself : ∀ (cur : ℕ) (σ : List ℕ) (es : List E),
        (∃ p' q' ℓ' i', es.map (E.eval N σ) = [j, p', q', ℓ', i']) →
        refDep P N (base + 9) cur σ (.arr (base + 9) es) ≤ PWd (hgt N) j := by
      intro cur σ es ⟨p', q', ℓ', i', he⟩
      apply refDep_arr_le2 hd
      rw [he]; exact ih p' q' ℓ' i'
    have := tree_dep P (base + 9) _ _ _ _ N hd [j + 1, p, q]
      (by simp [N1, E.eval, hE_eval]; omega) (PWd (hgt N) j + 1) (fun r _ =>
        bodyDep_ite_le (fun h => by simp [E.eval] at h) (fun _ =>
          bodyDep_and_le
            (hself _ _ _ ⟨p, r, hgt N, 0, by simp [E.eval, rootE, hE_eval]⟩)
            (hself _ _ _ ⟨r, q, hgt N, 0, by simp [E.eval, rootE, hE_eval]⟩)))
      ℓ i (by omega) (by omega)
    simp only [List.cons_append, List.nil_append] at this
    unfold PWd at this ⊢
    have : (j + 1) * (hgt N + 1) = j * (hgt N + 1) + (hgt N + 1) := by ring
    omega
theorem dep_POW_all : ∀ idx, List.Forall₂ (· < ·) idx ((dPOW base).dimsN N) →
    dep P N (base + 9) idx ≤ hgt N * hgt N + 3 * hgt N + 3 := by
  intro idx hidx
  have h' := hidx
  rw [dimsN_POW] at h'
  have hlen := h'.length_eq
  obtain ⟨j, p, q, ℓ, i, rfl⟩ : ∃ j p q ℓ i, idx = [j, p, q, ℓ, i] := by
    match idx, hlen with
    | [j, p, q, ℓ, i], _ => exact ⟨j, p, q, ℓ, i, rfl⟩
  simp only [List.forall₂_cons] at h'
  refine le_trans (dep_POW hP N j p q ℓ i hidx) ?_
  unfold PWd
  have : j * (hgt N + 1) ≤ hgt N * (hgt N + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem dep_ACC (j : ℕ) : ∀ e q ℓ i, List.Forall₂ (· < ·) [j, e, q, ℓ, i] ((dACC base).dimsN N) →
    dep P N (base + 10) [j, e, q, ℓ, i] ≤ ACd (hgt N) j := by
  have hd := h10 hP
  induction j with
  | zero =>
    intro e q ℓ i hidx
    have hf : List.Forall₂ (· < ·) ([0, e, q] ++ [ℓ, i]) ((dACC base).dimsN N) := hidx
    rw [dimsN_ACC] at hf
    simp only [List.cons_append, List.nil_append, List.forall₂_cons] at hf
    have := tree_dep P (base + 10) _ _ _ _ N hd [0, e, q]
      (by simp [N1, E.eval, hE_eval]; omega) (3 * hgt N + 5) (fun r _ =>
        bodyDep_ite_le (fun _ => bodyDep_ite_le (fun _ =>
          le_trans (bodyDep_and_le (D := 3 * hgt N + 4)
            (refDep_arr_le (h7 hP) _ (dep_S0 hP N))
            (le_trans (refDep_TRUE hP N _ _ _) (Nat.zero_le _))) le_rfl)
          (fun _ => bodyDep_const_le))
          (fun h => by simp [E.eval] at h)) ℓ i (by omega) (by omega)
    unfold ACd; simp only [List.cons_append, List.nil_append] at this; omega
  | succ j ih =>
    intro e q ℓ i hidx
    have hf : List.Forall₂ (· < ·) ([j + 1, e, q] ++ [ℓ, i]) ((dACC base).dimsN N) := hidx
    rw [dimsN_ACC] at hf
    simp only [List.cons_append, List.nil_append, List.forall₂_cons] at hf
    have hself : ∀ (cur : ℕ) (σ : List ℕ) (es : List E),
        (∃ e' q' ℓ' i', es.map (E.eval N σ) = [j, e', q', ℓ', i']) →
        refDep P N (base + 10) cur σ (.arr (base + 10) es) ≤ ACd (hgt N) j := by
      intro cur σ es ⟨e', q', ℓ', i', he⟩
      apply refDep_arr_le2 hd
      rw [he]; exact ih e' q' ℓ' i'
    have hpow : ∀ (cur : ℕ) (σ : List ℕ) (es : List E),
        (∃ p' q' ℓ' i', es.map (E.eval N σ) = [j, p', q', ℓ', i']) →
        refDep P N (base + 10) cur σ (.arr (base + 9) es) ≤ ACd (hgt N) j := by
      intro cur σ es ⟨p', q', ℓ', i', he⟩
      apply refDep_arr_le2 (h9 hP)
      rw [he]; intro hh
      refine le_trans (dep_POW hP N j p' q' ℓ' i' hh) ?_
      unfold PWd ACd; omega
    have := tree_dep P (base + 10) _ _ _ _ N hd [j + 1, e, q]
      (by simp [N1, E.eval, hE_eval]; omega) (ACd (hgt N) j + 1) (fun r _ =>
        bodyDep_ite_le (fun h => by simp [E.eval] at h) (fun _ =>
          bodyDep_ite_le
            (fun _ => bodyDep_ite_le (fun _ => bodyDep_const_le) (fun _ =>
              bodyDep_ite_le (fun _ => bodyDep_const_le) (fun _ =>
                bodyDep_and_le
                  (hself _ _ _ ⟨e, q, hgt N, 0, by simp [E.eval, rootE, hE_eval]⟩)
                  (le_trans (refDep_TRUE hP N _ _ _) (Nat.zero_le _)))))
            (fun _ => bodyDep_and_le
              (hself _ _ _ ⟨e, r, hgt N, 0, by simp [E.eval, rootE, hE_eval]⟩)
              (hpow _ _ _ ⟨r, q, hgt N, 0, by simp [E.eval, rootE, hE_eval]⟩))))
      ℓ i (by omega) (by omega)
    simp only [List.cons_append, List.nil_append] at this
    unfold ACd at this ⊢
    have : (j + 1) * (hgt N + 1) = j * (hgt N + 1) + (hgt N + 1) := by ring
    omega
theorem dep_ACC_all : ∀ idx, List.Forall₂ (· < ·) idx ((dACC base).dimsN N) →
    dep P N (base + 10) idx ≤ SAd (hgt N) := by
  intro idx hidx
  have h' := hidx
  rw [dimsN_ACC] at h'
  have hlen := h'.length_eq
  obtain ⟨j, p, q, ℓ, i, rfl⟩ : ∃ j p q ℓ i, idx = [j, p, q, ℓ, i] := by
    match idx, hlen with
    | [j, p, q, ℓ, i], _ => exact ⟨j, p, q, ℓ, i, rfl⟩
  simp only [List.forall₂_cons] at h'
  refine le_trans (dep_ACC hP N j p q ℓ i hidx) ?_
  unfold ACd SAd
  have : j * (hgt N + 1) ≤ hgt N * (hgt N + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem dep_SG : ∀ idx, List.Forall₂ (· < ·) idx ((dSG base).dimsN N) →
    dep P N (base + 11) idx ≤ SAd (hgt N) + 1 + hgt N :=
  tree_dep_all P N _ _ _ _ _ (h11 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (refDep_arr_le (h10 hP) _ (dep_ACC_all hP N))
      (le_trans refDep_inp_le (Nat.zero_le _)))
theorem dep_MAG : ∀ idx, List.Forall₂ (· < ·) idx ((dMAG base).dimsN N) →
    dep P N (base + 13) idx ≤ SAd (hgt N) + 1 + hgt N :=
  tree_dep_all P N _ _ _ _ _ (h13 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (refDep_arr_le (h10 hP) _ (dep_ACC_all hP N))
      (le_trans (refDep_arr_le (h12 hP) _ (dep_FB hP N)) (by have := SAd_ge (hgt N); omega)))
theorem dep_D1 : ∀ idx, List.Forall₂ (· < ·) idx ((dD1 base).dimsN N) →
    dep P N (base + 14) idx ≤ SAd (hgt N) + 1 + hgt N :=
  tree_dep_all P N _ _ _ _ _ (h14 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (refDep_arr_le (h10 hP) _ (dep_ACC_all hP N))
      (le_trans (refDep_arr_le (h8 hP) _ (dep_FE hP N)) (by have := SAd_ge (hgt N); omega)))
theorem dep_DEN : ∀ idx, List.Forall₂ (· < ·) idx ((dDEN base).dimsN N) →
    dep P N (base + 15) idx ≤ SAd (hgt N) + 2 + 2 * hgt N := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h15 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (refDep_arr_le (h14 hP) _ (dep_D1 hP N))
      (le_trans (refDep_arr_le (h12 hP) _ (dep_FB hP N)) (by have := SAd_ge (hgt N); omega)))
    idx hidx
  omega
theorem dep_RI : ∀ idx, List.Forall₂ (· < ·) idx ((dRI base).dimsN N) →
    dep P N (base + 16) idx ≤ 3 * hgt N + 4 := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h16 hP) _ (fun _ _ _ _ =>
    bodyDep_ite_le (fun _ => bodyDep_and_le (refDep_arr_le (h6 hP) _ (dep_mOne hP N))
      (le_trans (refDep_TRUE hP N _ _ _) (Nat.zero_le _))) (fun _ => bodyDep_const_le)) idx hidx
  omega
theorem dep_RUV : ∀ idx, List.Forall₂ (· < ·) idx ((dRUV base).dimsN N) →
    dep P N (base + 17) idx ≤ 2 * hgt N + 3 := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h17 hP) _ (fun _ _ _ _ =>
    bodyDep_ite_le (fun _ => bodyDep_ite_le (fun _ => bodyDep_and_le
      (refDep_arr_le (h5 hP) _ (dep_nOne hP N))
      (le_trans (refDep_TRUE hP N _ _ _) (Nat.zero_le _))) (fun _ => bodyDep_const_le))
      (fun _ => bodyDep_const_le)) idx hidx
  omega
theorem dep_REAL : ∀ idx, List.Forall₂ (· < ·) idx ((dREAL base).dimsN N) →
    dep P N (base + 18) idx ≤ 3 * hgt N + 5 := by
  intro idx hidx
  have hd := h18 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  exact bodyDep_and_le (refDep_arr_le (h16 hP) _ (dep_RI hP N))
    (le_trans (refDep_arr_le (h17 hP) _ (dep_RUV hP N)) (by omega))
theorem dep_NR : ∀ idx, List.Forall₂ (· < ·) idx ((dNR base).dimsN N) →
    dep P N (base + 19) idx ≤ 3 * hgt N + 6 := by
  intro idx hidx
  have hd := h19 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  exact bodyDep_not_le (refDep_arr_le (h18 hP) _ (dep_REAL hP N))
theorem dep_SS : ∀ idx, List.Forall₂ (· < ·) idx ((dSS base).dimsN N) →
    dep P N (base + 20) idx ≤ SAd (hgt N) + 2 + 2 * hgt N := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h20 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (le_trans (refDep_arr_le (h5 hP) _ (dep_nOne hP N))
        (by have := SAd_ge (hgt N); omega : hgt N + 2 ≤ SAd (hgt N) + 1 + hgt N))
      (refDep_arr_le (h11 hP) _ (dep_SG hP N))) idx hidx
  omega
theorem dep_MS : ∀ idx, List.Forall₂ (· < ·) idx ((dMS base).dimsN N) →
    dep P N (base + 21) idx ≤ SAd (hgt N) + 2 + 2 * hgt N := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h21 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (le_trans (refDep_arr_le (h5 hP) _ (dep_nOne hP N))
        (by have := SAd_ge (hgt N); omega : hgt N + 2 ≤ SAd (hgt N) + 1 + hgt N))
      (refDep_arr_le (h13 hP) _ (dep_MAG hP N))) idx hidx
  omega
theorem dep_DS : ∀ idx, List.Forall₂ (· < ·) idx ((dDS base).dimsN N) →
    dep P N (base + 22) idx ≤ SAd (hgt N) + 3 + 3 * hgt N := by
  intro idx hidx
  have := tree_dep_all P N _ _ _ _ _ (h22 hP) _ (fun _ _ _ _ =>
    bodyDep_and_le (le_trans (refDep_arr_le (h5 hP) _ (dep_nOne hP N))
        (by have := SAd_ge (hgt N); omega : hgt N + 2 ≤ SAd (hgt N) + 2 + 2 * hgt N))
      (refDep_arr_le (h15 hP) _ (dep_DEN hP N))) idx hidx
  omega
theorem dep_sgn : ∀ idx, List.Forall₂ (· < ·) idx ((dsgn base).dimsN N) →
    dep P N (sgnA base) idx ≤ OUTd (hgt N) := by
  intro idx hidx
  unfold sgnA
  have hd := h23 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  have hs := SAd_ge (hgt N)
  unfold OUTd
  exact le_trans (bodyDep_and_le (D := SAd (hgt N) + 2 + 2 * hgt N)
    (le_trans (refDep_arr_le (h18 hP) _ (dep_REAL hP N)) (by omega))
    (refDep_arr_le (h20 hP) _ (dep_SS hP N))) (by omega)
theorem dep_mag : ∀ idx, List.Forall₂ (· < ·) idx ((dmag base wE).dimsN N) →
    dep P N (magA base) idx ≤ OUTd (hgt N) := by
  intro idx hidx
  unfold magA
  have hd := h24 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  have hs := SAd_ge (hgt N)
  unfold OUTd
  exact le_trans (bodyDep_and_le (D := SAd (hgt N) + 2 + 2 * hgt N)
    (le_trans (refDep_arr_le (h18 hP) _ (dep_REAL hP N)) (by omega))
    (refDep_arr_le (h21 hP) _ (dep_MS hP N))) (by omega)
theorem dep_den : ∀ idx, List.Forall₂ (· < ·) idx ((dden base wE).dimsN N) →
    dep P N (denA base) idx ≤ OUTd (hgt N) := by
  intro idx hidx
  unfold denA
  have hd := h25 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  have hs := SAd_ge (hgt N)
  unfold OUTd
  exact bodyDep_ite_le
    (fun _ => le_trans (bodyDep_or_le (D := SAd (hgt N) + 3 + 3 * hgt N)
      (refDep_arr_le (h22 hP) _ (dep_DS hP N))
      (le_trans (refDep_arr_le (h19 hP) _ (dep_NR hP N)) (by omega))) (by omega))
    (fun _ => le_trans (bodyDep_and_le (D := SAd (hgt N) + 3 + 3 * hgt N)
      (le_trans (refDep_arr_le (h18 hP) _ (dep_REAL hP N)) (by omega))
      (refDep_arr_le (h22 hP) _ (dep_DS hP N))) (by omega))
theorem dep_nOneO : ∀ idx, List.Forall₂ (· < ·) idx ((dnOne base).dimsN N) →
    dep P N (nOneA base) idx ≤ OUTd (hgt N) := by
  intro idx hidx
  have := dep_nOne hP N idx hidx
  have hs := SAd_ge (hgt N)
  unfold nOneA OUTd; omega
theorem dep_mOneO : ∀ idx, List.Forall₂ (· < ·) idx ((dmOneO base).dimsN N) →
    dep P N (mOneA base) idx ≤ OUTd (hgt N) := by
  intro idx hidx
  unfold mOneA
  have hd := h26 hP
  refine le_trans (dep_unfold_le P N _ idx (lt_len_of hd)
    (by rw [indices_mem_iff, declAt_of hd]; exact hidx)) ?_
  rw [declAt_of hd]
  have hs := SAd_ge (hgt N)
  unfold OUTd
  exact le_trans (bodyDep_and_le (refDep_arr_le (h6 hP) _ (dep_mOne hP N))
    (le_trans (refDep_TRUE hP N _ _ _) (Nat.zero_le _))) (by omega)
end deps
theorem OUTd_le (N : ℕ) : OUTd (hgt N) ≤ 20 * logBound N ^ 2 := by
  have h1 := hgt_le_logBound N
  have h2 : 1 ≤ logBound N := by unfold logBound; omega
  unfold OUTd SAd
  have : hgt N * hgt N ≤ logBound N * logBound N := Nat.mul_le_mul h1 h1
  nlinarith
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
def dg : E → ℕ
  | .N => 1
  | .v _ => 1
  | .c _ => 1
  | .add a b => dg a + dg b
  | .sub a b => max (dg a) (dg b)
  | .mul a b => dg a + dg b
  | .div a b => max (dg a) (dg b)
  | .mod a b => max (dg a) (dg b)
  | .pow2 a => max 1 (dg a)
  | .lt a b x y => max (max (dg a) (dg b)) (max (dg x) (dg y))
  | .iter _ _ _ => 1
def Ok (N : ℕ) (σ : List ℕ) (D : ℕ) : E → Prop
  | .N => True
  | .v _ => True
  | .c k => k ≤ D
  | .add a b => Ok N σ D a ∧ Ok N σ D b
  | .sub a b => Ok N σ D a ∧ Ok N σ D b
  | .mul a b => Ok N σ D a ∧ Ok N σ D b
  | .div a b => Ok N σ D a ∧ Ok N σ D b
  | .mod a b => Ok N σ D a ∧ Ok N σ D b
  | .pow2 a => 2 ^ a.eval N σ ≤ D ∧ Ok N σ D a
  | .lt a b x y => Ok N σ D a ∧ Ok N σ D b ∧ Ok N σ D x ∧ Ok N σ D y
  | .iter n f x => (E.iter n f x).eval N σ ≤ D ∧ (E.iter n f x).maxv N σ ≤ D
theorem dg_pos : ∀ e : E, 1 ≤ dg e
  | .N => le_rfl
  | .v _ => le_rfl
  | .c _ => le_rfl
  | .add a _ => by have := dg_pos a; simp only [dg]; omega
  | .sub a _ => by have := dg_pos a; simp only [dg]; omega
  | .mul a _ => by have := dg_pos a; simp only [dg]; omega
  | .div a _ => by have := dg_pos a; simp only [dg]; omega
  | .mod a _ => by have := dg_pos a; simp only [dg]; omega
  | .pow2 _ => by simp only [dg]; omega
  | .lt a _ _ _ => by have := dg_pos a; simp only [dg]; omega
  | .iter _ _ _ => le_rfl
theorem add_le_mul_of_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b := by nlinarith
theorem maxv_le_dg (N D : ℕ) (σ : List ℕ) (hD : 2 ≤ D) (hN : N ≤ D)
    (hσ : ∀ i, σ.getD i 0 ≤ D) :
    ∀ e : E, Ok N σ D e → e.eval N σ ≤ D ^ dg e ∧ e.maxv N σ ≤ D ^ dg e := by
  have hpm : ∀ {k l}, k ≤ l → D ^ k ≤ D ^ l := fun h => Nat.pow_le_pow_right (by omega) h
  have h2 : ∀ k, 1 ≤ k → 2 ≤ D ^ k := fun k hk =>
    le_trans hD (le_trans (by simp) (hpm hk))
  intro e
  induction e with
  | N => intro _; simp [E.eval, E.maxv, dg, hN]
  | v i =>
    intro _; have := hσ i
    simp only [List.getD_eq_getElem?_getD] at this
    simp [E.eval, E.maxv, dg, this]
  | c k => intro h; simp only [Ok] at h; simp [E.eval, E.maxv, dg, h]
  | add a b iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    have pa := dg_pos a; have pb := dg_pos b
    have hab : D ^ dg a + D ^ dg b ≤ D ^ (dg a + dg b) := by
      rw [pow_add]; exact add_le_mul_of_two (h2 _ pa) (h2 _ pb)
    have ea : D ^ dg a ≤ D ^ (dg a + dg b) := hpm (by omega)
    have eb : D ^ dg b ≤ D ^ (dg a + dg b) := hpm (by omega)
    simp only [E.eval, E.maxv, dg]
    exact ⟨by omega, max_le (by omega) (max_le (by omega) (by omega))⟩
  | sub a b iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    have ea : D ^ dg a ≤ D ^ max (dg a) (dg b) := hpm (le_max_left _ _)
    have eb : D ^ dg b ≤ D ^ max (dg a) (dg b) := hpm (le_max_right _ _)
    simp only [E.eval, E.maxv, dg]
    exact ⟨by omega, max_le (by omega) (by omega)⟩
  | mul a b iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    have pa := dg_pos a; have pb := dg_pos b
    have hab : a.eval N σ * b.eval N σ ≤ D ^ (dg a + dg b) := by
      rw [pow_add]; exact Nat.mul_le_mul a1 b1
    have ea : D ^ dg a ≤ D ^ (dg a + dg b) := hpm (by omega)
    have eb : D ^ dg b ≤ D ^ (dg a + dg b) := hpm (by omega)
    simp only [E.eval, E.maxv, dg]
    exact ⟨hab, max_le hab (max_le (by omega) (by omega))⟩
  | div a b iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    have ea : D ^ dg a ≤ D ^ max (dg a) (dg b) := hpm (le_max_left _ _)
    have eb : D ^ dg b ≤ D ^ max (dg a) (dg b) := hpm (le_max_right _ _)
    have := Nat.div_le_self (a.eval N σ) (b.eval N σ)
    simp only [E.eval, E.maxv, dg]
    exact ⟨by omega, max_le (by omega) (by omega)⟩
  | mod a b iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    have ea : D ^ dg a ≤ D ^ max (dg a) (dg b) := hpm (le_max_left _ _)
    have eb : D ^ dg b ≤ D ^ max (dg a) (dg b) := hpm (le_max_right _ _)
    have := Nat.mod_le (a.eval N σ) (b.eval N σ)
    simp only [E.eval, E.maxv, dg]
    exact ⟨by omega, max_le (by omega) (by omega)⟩
  | pow2 a iha =>
    intro h; obtain ⟨hp, ha⟩ := h
    obtain ⟨a1, a2⟩ := iha ha
    have e1 : D ≤ D ^ max 1 (dg a) := by
      have := hpm (le_max_left 1 (dg a)); simpa using this
    have ea : D ^ dg a ≤ D ^ max 1 (dg a) := hpm (le_max_right _ _)
    simp only [E.eval, E.maxv, dg]
    exact ⟨by omega, max_le (by omega) (by omega)⟩
  | lt a b x y iha ihb ihx ihy =>
    intro h; obtain ⟨ha, hb, hx, hy⟩ := h
    obtain ⟨a1, a2⟩ := iha ha; obtain ⟨b1, b2⟩ := ihb hb
    obtain ⟨x1, x2⟩ := ihx hx; obtain ⟨y1, y2⟩ := ihy hy
    have ea : D ^ dg a ≤ D ^ max (max (dg a) (dg b)) (max (dg x) (dg y)) := hpm (by omega)
    have eb : D ^ dg b ≤ D ^ max (max (dg a) (dg b)) (max (dg x) (dg y)) := hpm (by omega)
    have ex : D ^ dg x ≤ D ^ max (max (dg a) (dg b)) (max (dg x) (dg y)) := hpm (by omega)
    have ey : D ^ dg y ≤ D ^ max (max (dg a) (dg b)) (max (dg x) (dg y)) := hpm (by omega)
    simp only [E.eval, E.maxv, dg]
    refine ⟨?_, max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))⟩
    split_ifs <;> omega
  | iter n f x _ _ _ =>
    intro h; obtain ⟨h1, h2⟩ := h
    simp only [dg, pow_one]; exact ⟨h1, h2⟩
theorem foldl_max_le' {l : List ℕ} {g : ℕ → ℕ} {K : ℕ} (h : ∀ j ∈ l, g j ≤ K) (m0 : ℕ)
    (hm : m0 ≤ K) : l.foldl (fun mx j => max mx (g j)) m0 ≤ K := by
  induction l generalizing m0 with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (fun j hj => h j (by simp [hj])) _ (max_le hm (h a (by simp)))
theorem hstep_pow (N t : ℕ) : 2 ^ ((hstep N)^[t] (0, 0)).1 ≤ 2 * (N + 2) := by
  obtain ⟨_, _, h3⟩ := hstep_inv N t
  generalize ((hstep N)^[t] (0, 0)).1 = a at h3 ⊢
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp; omega
  · rcases h3 with h3 | h3
    · omega
    · have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      omega
theorem hE_maxv (N : ℕ) (σ : List ℕ) : hE.maxv N σ ≤ 3 * (N + 2) := by
  have e : (fun p : ℕ × ℕ => ((E.lt (.pow2 (.v 0)) (.add .N (.c 2)) (.add (.v 0) (.c 1))
      (.v 0)).eval N (p.1 :: p.2 :: σ), p.2 + 1)) = hstep N := by
    funext p; simp [E.eval, hstep]
  unfold hE
  simp only [E.maxv]
  rw [e]
  refine max_le (max_le (by simp [E.eval]) (by simp)) (foldl_max_le' ?_ 0 (Nat.zero_le _))
  intro j _
  have hp := hstep_pow N j
  have hlt : ((hstep N)^[j] (0, 0)).1 < 2 ^ ((hstep N)^[j] (0, 0)).1 := Nat.lt_two_pow_self
  simp only [E.eval, List.getD_cons_zero]
  refine max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (max_le (by omega)
    (by omega)))) (max_le (max_le (by omega) (max_le (by omega) (by omega))) (by omega))
theorem Ok_hE (N : ℕ) (σ : List ℕ) (D : ℕ) (hD : 3 * (N + 2) ≤ D) : Ok N σ D hE := by
  have h1 := hE_maxv N σ
  have h2 := hgt_spec N
  have h3 := (Nat.lt_two_pow_self : hgt N < 2 ^ hgt N)
  refine ⟨?_, ?_⟩
  · show hE.eval N σ ≤ D
    rw [hE_eval]; omega
  · show hE.maxv N σ ≤ D
    omega
end PA
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace PA
theorem dg_hE : dg hE = 1 := rfl
theorem dims_sub (base : ℕ) (wE : E) : ∀ d ∈ parseDecls base wE, ∀ e ∈ d.dims,
    e ∈ [E.N, N1, N2, .add hE (.c 1), .pow2 hE, .c 1, wE] := by
  intro d hd
  simp only [parseDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [dTRUE, dNX, dPS, dPO, dONE, dnOne, dmOne, dS0, dFE, dPOW, dACC, dSG, dFB, dMAG, dD1, dDEN,
    dRI, dRUV, dREAL, dNR, dSS, dMS, dDS, dsgn, dmag, dden, dmOneO, treeD]
theorem dims_length (base : ℕ) (wE : E) : ∀ d ∈ parseDecls base wE, d.dims.length ≤ 6 := by
  intro d hd
  simp only [parseDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [dTRUE, dNX, dPS, dPO, dONE, dnOne, dmOne, dS0, dFE, dPOW, dACC, dSG, dFB, dMAG, dD1, dDEN,
    dRI, dRUV, dREAL, dNR, dSS, dMS, dDS, dsgn, dmag, dden, dmOneO, treeD]
section bnd
variable (base : ℕ) (wE : E) (N Wm : ℕ) (hWe : wE.eval N [] ≤ Wm) (hWm : wE.maxv N [] ≤ Wm)
include hWe hWm
theorem dims_val_le : ∀ d ∈ parseDecls base wE, ∀ v ∈ d.dimsN N, v ≤ 3 * (N + 2) + Wm := by
  intro d hd v hv
  simp only [Decl.dimsN, List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ := hv
  have := dims_sub base wE d hd e he
  have h2 := hgt_spec N
  have h3 := (Nat.lt_two_pow_self : hgt N < 2 ^ hgt N)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [E.eval, N1, N2, hE_eval] <;> omega
theorem dims_maxv_le : ∀ d ∈ parseDecls base wE, ∀ e ∈ d.dims,
    e.maxv N [] ≤ (3 * (N + 2) + Wm) ^ 6 := by
  intro d hd e he
  have hD : 2 ≤ 3 * (N + 2) + Wm := by omega
  have hpm : ∀ {k l}, k ≤ l → (3 * (N + 2) + Wm) ^ k ≤ (3 * (N + 2) + Wm) ^ l :=
    fun h => Nat.pow_le_pow_right (by omega) h
  have hok := Ok_hE N [] (3 * (N + 2) + Wm) (by omega)
  have h2 := hgt_spec N
  have := dims_sub base wE d hd e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [E.maxv]; nlinarith [hpm (show 1 ≤ 6 by norm_num), pow_one (3 * (N + 2) + Wm)]
  all_goals first
    | (refine le_trans (maxv_le_dg N _ [] hD (by omega) (by simp) _ ?_).2 (hpm ?_)
       · simp [Ok, N1, N2, hok, hE_eval]; try omega
       · simp [dg, N1, N2, dg_hE])
    | (have : Wm ≤ (3 * (N + 2) + Wm) ^ 1 := by simp
       exact le_trans hWm (le_trans this (hpm (by norm_num))))
theorem drop_prod_le : ∀ d ∈ parseDecls base wE, ∀ k,
    ((d.dimsN N).drop k).prod ≤ (3 * (N + 2) + Wm) ^ 6 := by
  intro d hd k
  have h1 := List.prod_le_pow_card ((d.dimsN N).drop k) (3 * (N + 2) + Wm)
    (fun x hx => dims_val_le base wE N Wm hWe hWm d hd x (List.mem_of_mem_drop hx))
  have h2 : ((d.dimsN N).drop k).length ≤ 6 := by
    simp only [List.length_drop, Decl.dimsN, List.length_map]
    have := dims_length base wE d hd; omega
  exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
theorem size_sum_le : ((parseDecls base wE).map (Decl.sizeN · N)).sum ≤
    27 * (3 * (N + 2) + Wm) ^ 6 := by
  have : ∀ x ∈ (parseDecls base wE).map (Decl.sizeN · N), x ≤ (3 * (N + 2) + Wm) ^ 6 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    have := drop_prod_le base wE N Wm hWe hWm d hd 0
    simpa [Decl.sizeN] using this
  have h := List.sum_le_card_nsmul _ _ this
  simpa [parseDecls_length] using h
end bnd
theorem getD_le_of_forall₂ {idx ds : List ℕ} {D : ℕ} (h : List.Forall₂ (· < ·) idx ds)
    (hd : ∀ v ∈ ds, v ≤ D) : ∀ i, idx.getD i 0 ≤ D := by
  induction h with
  | nil => intro i; simp
  | @cons a b l1 l2 hab _ ih =>
    intro i
    rcases i with _ | i
    · have := hd b (by simp); simp; omega
    · simpa using ih (fun v hv => hd v (by simp [hv])) i
def Good (N : ℕ) (σ : List ℕ) (D : ℕ) (e : E) : Prop := Ok N σ D e ∧ dg e ≤ 6
theorem good_v (N : ℕ) (σ : List ℕ) (D i : ℕ) : Good N σ D (.v i) := ⟨trivial, by simp [dg]⟩
theorem good_pv (N : ℕ) (σ : List ℕ) (D L : ℕ) : ∀ e ∈ pv L, Good N σ D e := by
  intro e he
  simp only [pv, List.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  exact good_v N σ D i
theorem good_chRef (N : ℕ) (σ : List ℕ) (D : ℕ) (hD : 2 ≤ D) (self L k : ℕ) (hk : k ≤ 1) :
    ∀ e ∈ (chRef self L k).exprs, Good N σ D e := by
  intro e he
  simp only [chRef, Ref.exprs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | rfl | rfl
  · exact good_pv N σ D L e he
  · exact ⟨⟨trivial, show 1 ≤ D by omega⟩, by simp [dg]⟩
  · exact ⟨⟨⟨show 2 ≤ D by omega, trivial⟩, show k ≤ D by omega⟩, by simp [dg]⟩
theorem good_treeD (pre : List E) (K : E) (isOr : Bool) (leaf : Body) (self : ℕ) (N : ℕ)
    (σ : List ℕ) (D : ℕ) (hD : 2 ≤ D) (hK : Good N σ D K) (hl : ∀ e ∈ leaf.exprs, Good N σ D e) :
    ∀ e ∈ (treeD pre K isOr leaf self).body.exprs, Good N σ D e := by
  rw [treeD_body]
  intro e he
  have hop : ∀ e ∈ (opB isOr (chRef self pre.length 0) (chRef self pre.length 1)).exprs,
      Good N σ D e := by
    intro e he
    have : e ∈ (chRef self pre.length 0).exprs ++ (chRef self pre.length 1).exprs := by
      cases isOr <;> simpa [opB, Body.exprs] using he
    rcases List.mem_append.1 this with h | h
    · exact good_chRef N σ D hD _ _ _ (by norm_num) e h
    · exact good_chRef N σ D hD _ _ _ le_rfl e h
  simp only [Body.exprs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | (rfl | rfl | he) | he
  · exact good_v N σ D _
  · exact ⟨show 1 ≤ D by omega, by simp [dg]⟩
  · exact good_v N σ D _
  · exact hK
  · simpa [Body.exprs] using hl e (by simpa [Body.exprs] using he)
  · exact hop e he
theorem good_hE (N : ℕ) (σ : List ℕ) (D : ℕ) (hD : 3 * (N + 2) ≤ D) : Good N σ D hE :=
  ⟨Ok_hE N σ D hD, by simp [dg_hE]⟩
theorem good_flat (body : Body) (N : ℕ) (σ : List ℕ) (D : ℕ) (hD : 3 * (N + 2) ≤ D)
    (h : ∀ e ∈ body.exprs, e = hE ∨ (Ok N σ D e ∧ dg e ≤ 6)) : ∀ e ∈ body.exprs, Good N σ D e := by
  intro e he
  rcases h e he with rfl | h
  · exact good_hE N σ D hD
  · exact h
theorem bg_TRUE (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dTRUE).body.exprs, Good N σ D e := by
  intro e he
  simp [dTRUE, Body.exprs] at he
theorem bg_NX (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dNX).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dNX, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_ONE (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dONE base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dONE, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_nOne (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dnOne base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dnOne, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_FE (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dFE base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dFE, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_FB (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dFB base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dFB, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_REAL (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dREAL base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dREAL, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_NR (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dNR base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dNR, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_sgn (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dsgn base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dsgn, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_mag (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dmag base wE).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dmag, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_den (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dden base wE).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dden, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_mOneO (base : ℕ) (wE : E) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dmOneO base).body.exprs, Good N σ D e := by
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [dmOneO, Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_PS (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dPS base).body.exprs, Good N σ D e := by
  unfold dPS
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_PO (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dPO base).body.exprs, Good N σ D e := by
  unfold dPO
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_mOne (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dmOne base).body.exprs, Good N σ D e := by
  unfold dmOne
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_S0 (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dS0 base).body.exprs, Good N σ D e := by
  unfold dS0
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_POW (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dPOW base).body.exprs, Good N σ D e := by
  unfold dPOW
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_SG (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dSG base).body.exprs, Good N σ D e := by
  unfold dSG
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_MAG (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dMAG base).body.exprs, Good N σ D e := by
  unfold dMAG
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_D1 (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dD1 base).body.exprs, Good N σ D e := by
  unfold dD1
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_DEN (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dDEN base).body.exprs, Good N σ D e := by
  unfold dDEN
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_RI (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dRI base).body.exprs, Good N σ D e := by
  unfold dRI
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_RUV (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dRUV base).body.exprs, Good N σ D e := by
  unfold dRUV
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_SS (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dSS base).body.exprs, Good N σ D e := by
  unfold dSS
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_MS (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dMS base).body.exprs, Good N σ D e := by
  unfold dMS
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_DS (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ e ∈ (dDS base).body.exprs, Good N σ D e := by
  unfold dDS
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2]
theorem bg_ACC (base : ℕ) (N D : ℕ) (σ : List ℕ) (hD : 3 * (N + 2) ≤ D)
    (h0 : 2 ^ (σ.getD 0 0 - 1) ≤ D) :
    ∀ e ∈ (dACC base).body.exprs, Good N σ D e := by
  unfold dACC
  have hok : ∀ σ, Ok N σ D hE := fun σ => Ok_hE N σ D hD
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  simp only [List.getD_eq_getElem?_getD] at h0
  apply good_treeD _ _ _ _ _ N σ D hD2 (by simp [Good, Ok, dg, N1, hD1])
  simp only [Body.exprs, Ref.exprs, rootE, eIdx, TRUEr, N1, N2, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons]
  simp [Good, Ok, dg, dg_hE, hok, hD1, hD2, E.eval, h0]
theorem body_good (base : ℕ) (wE : E) (N D : ℕ) (hD : 3 * (N + 2) ≤ D) :
    ∀ d ∈ parseDecls base wE, ∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs,
      Good N idx D e := by
  intro d hd idx hidx
  simp only [parseDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bg_TRUE base wE N D idx hD
  · exact bg_NX base wE N D idx hD
  · exact bg_PS base N D idx hD
  · exact bg_PO base N D idx hD
  · exact bg_ONE base wE N D idx hD
  · exact bg_nOne base wE N D idx hD
  · exact bg_mOne base N D idx hD
  · exact bg_S0 base N D idx hD
  · exact bg_FE base wE N D idx hD
  · exact bg_POW base N D idx hD
  · apply bg_ACC base N D idx hD
    rw [indices_mem_iff, dimsN_ACC] at hidx
    obtain ⟨j, rest, rfl, hj⟩ : ∃ j rest, idx = j :: rest ∧ j < hgt N + 1 := by
      rcases hidx with _ | ⟨hj, _⟩; exact ⟨_, _, rfl, hj⟩
    have h2 := hgt_spec N
    simp only [List.getD_cons_zero]
    have : 2 ^ (j - 1) ≤ 2 ^ hgt N := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact bg_SG base N D idx hD
  · exact bg_FB base wE N D idx hD
  · exact bg_MAG base N D idx hD
  · exact bg_D1 base N D idx hD
  · exact bg_DEN base N D idx hD
  · exact bg_RI base N D idx hD
  · exact bg_RUV base N D idx hD
  · exact bg_REAL base wE N D idx hD
  · exact bg_NR base wE N D idx hD
  · exact bg_SS base N D idx hD
  · exact bg_MS base N D idx hD
  · exact bg_DS base N D idx hD
  · exact bg_sgn base wE N D idx hD
  · exact bg_mag base wE N D idx hD
  · exact bg_den base wE N D idx hD
  · exact bg_mOneO base wE N D idx hD
theorem parse_bounded (base : ℕ) (wE : E) (N Wm : ℕ) (hWe : wE.eval N [] ≤ Wm)
    (hWm : wE.maxv N [] ≤ Wm) :
    (∀ d ∈ parseDecls base wE, ∀ e ∈ d.dims, e.maxv N [] ≤ (3 * (N + 2) + Wm) ^ 6) ∧
    (∀ d ∈ parseDecls base wE, ∀ k, ((d.dimsN N).drop k).prod ≤ (3 * (N + 2) + Wm) ^ 6) ∧
    (∀ d ∈ parseDecls base wE, ∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs,
      e.maxv N idx ≤ (3 * (N + 2) + Wm) ^ 6) ∧
    ((parseDecls base wE).map (Decl.sizeN · N)).sum ≤ 27 * (3 * (N + 2) + Wm) ^ 6 := by
  refine ⟨dims_maxv_le base wE N Wm hWe hWm, drop_prod_le base wE N Wm hWe hWm, ?_,
    size_sum_le base wE N Wm hWe hWm⟩
  intro d hd idx hidx e he
  obtain ⟨hok, hdg⟩ := body_good base wE N (3 * (N + 2) + Wm) (by omega) d hd idx hidx e he
  rw [indices_mem_iff] at hidx
  have hσ := getD_le_of_forall₂ hidx (dims_val_le base wE N Wm hWe hWm d hd)
  exact le_trans (maxv_le_dg N _ idx (by omega) (by omega) hσ e hok).2
    (Nat.pow_le_pow_right (by omega) hdg)
end PA
end UC
end CommutativeRankNC.Approximation
end


