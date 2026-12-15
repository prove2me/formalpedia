-- Prove2me | solution 1 for SimpleOmega94.local_conc_step10
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T01:07:13.914049+00:00
-- url     : https://prove2.me/submissions/67d387cc-a302-4f7d-9a39-cbfe29f530fc

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_d1.hex_b9.Thm_SimpleOmega94_local_conc_step6
import Theorems.hex_8e.hex_ce.Thm_SimpleOmega94_local_conc_step8
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

open BigOperators
open scoped Classical

noncomputable section

namespace SimpleOmega94.LocalConcStep10

private lemma cauchyPairEntry_self {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a : Fin k × ℕ) :
    cauchyPairEntry z a a = 0 := by
  simp [cauchyPairEntry]

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a b : Fin k × ℕ) :
    cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h : a.1 = b.1
  · simp [h]
  · have h' : b.1 ≠ a.1 := Ne.symm h
    rw [if_neg h', if_neg h]
    by_cases hz : z a.1 = z b.1
    · simp [hz]
    · have hz' : z b.1 ≠ z a.1 := Ne.symm hz
      rw [if_neg hz', if_neg hz]
      have hsub : (z b.1 - z a.1)⁻¹ = - (z a.1 - z b.1)⁻¹ := by
        rw [← inv_neg, neg_sub]
      have hpow : (z b.1 - z a.1)⁻¹ ^ (b.2 + a.2 + 1) =
          (-1 : K) ^ (a.2 + b.2 + 1) * (z a.1 - z b.1)⁻¹ ^ (a.2 + b.2 + 1) := by
        rw [hsub, show (- (z a.1 - z b.1)⁻¹) = (-1 : K) * (z a.1 - z b.1)⁻¹ by ring,
          mul_pow, add_comm b.2 a.2]
      have hch : Nat.choose (b.2 + a.2) b.2 = Nat.choose (a.2 + b.2) a.2 := by
        rw [add_comm b.2 a.2, Nat.choose_symm_add]
      rw [hpow, hch]
      have hsign : (-1 : K) ^ b.2 * (-1 : K) ^ (a.2 + b.2 + 1) = - (-1 : K) ^ a.2 := by
        rw [← pow_add, show b.2 + (a.2 + b.2 + 1) = (a.2 + 1) + 2 * b.2 by omega,
          pow_add, pow_mul, show ((-1 : K) ^ 2) = 1 by ring, one_pow, mul_one, pow_succ]
        ring
      calc (-1 : K) ^ b.2 * (Nat.choose (a.2 + b.2) a.2 : K) *
              ((-1 : K) ^ (a.2 + b.2 + 1) * (z a.1 - z b.1)⁻¹ ^ (a.2 + b.2 + 1))
          = ((-1 : K) ^ b.2 * (-1 : K) ^ (a.2 + b.2 + 1)) *
              (Nat.choose (a.2 + b.2) a.2 : K) * (z a.1 - z b.1)⁻¹ ^ (a.2 + b.2 + 1) := by ring
        _ = - ((-1 : K) ^ a.2 * (Nat.choose (a.2 + b.2) a.2 : K) * (z a.1 - z b.1)⁻¹ ^ (a.2 + b.2 + 1)) := by
              rw [hsign]; ring

/-! ## Section 1: Part (10a) — Unoccupied-cell gauge normalization for `local_conc_step6.1` -/

private lemma strictPart_zero_eq_empty (x : StrictPart 0) : x.1 = ∅ := by
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hle := Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hm
  have h0 := x.2
  omega

private lemma strictPart_hOfQ0_eq (hOfQ : ℕ → ℕ) (hh0 : hOfQ 0 = 0)
    (x y : StrictPart (hOfQ 0)) : x = y := by
  apply Subtype.ext
  have hx : (⟨x.1, x.2.trans hh0⟩ : StrictPart 0).1 = ∅ := strictPart_zero_eq_empty _
  have hy : (⟨y.1, y.2.trans hh0⟩ : StrictPart 0).1 = ∅ := strictPart_zero_eq_empty _
  exact hx.trans hy.symm

/-- Abstract helper for `step6_empty_net_eval`: takes only the extracted local properties and
empty-network evaluation identity (no `Classical.choose` unfolding). -/
private lemma step6_empty_net_eval_aux (D g numCols : ℕ) (_hD : 1 ≤ D) (_hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (hh0 : hOfQ 0 = 0)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (locQ : Fin numCols → (Fin numCols → Bool) → (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
      (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) → Fin (1 + 100 * D + g) → ℕ)
    (locNbrCol : Fin numCols → (Fin numCols → Bool) → Fin g → Option (Fin numCols))
    (locForm : ∀ (K : Type) [Field K] (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
      (vPres vAnc : Fin (100 * D) → Bool) (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
      (∀ s : Fin (1 + 100 * D + g),
        StrictPart (hOfQ (locQ myCol nbrPres vPres vAnc Q_loc s))) → K)
    (hloc_none : ∀ myCol nbrPres vPres vAnc Q_loc (r : Fin g),
      locNbrCol myCol nbrPres r = none →
      locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ = 0)
    (hloc_some : ∀ myCol nbrPres vPres vAnc Q_loc (r : Fin g) c',
      locNbrCol myCol nbrPres r = some c' →
      locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + 100 * D + r.1, by omega⟩ =
        ∑ i : Fin (100 * D), ∑ j : Fin (100 * D), if vPres i = true then Q_loc i c' j else 0)
    (hloc_vert : ∀ myCol nbrPres vPres vAnc Q_loc (i : Fin (100 * D)),
      locQ myCol nbrPres vPres vAnc Q_loc ⟨1 + i.1, by omega⟩ =
        if vPres i = true ∧ vAnc i = false then ∑ c' : Fin numCols, ∑ j : Fin (100 * D), Q_loc i c' j else 0)
    (K : Type) [Field K] (numHost : ℕ)
    (col : Fin numHost → Fin numCols)
    (nbrPres nbrPresGoal : Fin numHost → Fin numCols → Bool)
    (hnbr : nbrPres = nbrPresGoal)
    (vPres vAnc : Fin numHost → Fin (100 * D) → Bool)
    (Q_loc : Fin numHost → Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
    (hvPres : ∀ h, vPres h = fun _ => false)
    (hvAnc : ∀ h, vAnc h = fun _ => false)
    (hQloc : ∀ h, Q_loc h = fun _ _ _ => 0)
    (h0_eq : ∀ h, locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) ⟨0, by omega⟩ = 0)
    (RemIdx SeamIdx : Type) [Unique (RemIdx → Bool)]
    (qSeam : SeamIdx → ℕ) (hqSeam0 : ∀ e, qSeam e = 0)
    (qV : Fin 0 → ℕ)
    (instF1 : Fintype (RemIdx → Bool))
    (instF2 : Fintype (∀ e : SeamIdx, Fin 1 → StrictPart (hOfQ (qSeam e))))
    (instF3 : Fintype (∀ v : Fin 0, Fin 1 → StrictPart (hOfQ (qV v))))
    (cellTuple :
      (∀ e : SeamIdx, Fin 1 → StrictPart (hOfQ (qSeam e))) →
      (∀ v : Fin 0, Fin 1 → StrictPart (hOfQ (qV v))) →
      ∀ (h : Fin numHost) (_sp : Fin 1) (s : Fin (1 + 100 * D + g)),
        StrictPart (hOfQ (locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s)))
    (vertFac : (RemIdx → Bool) → (∀ v : Fin 0, Fin 1 → StrictPart (hOfQ (qV v))) → Fin 0 → K)
    (heval : (1 : K) =
      @Finset.sum _ _ _ (@Finset.univ _ instF1) fun assignRem =>
        @Finset.sum _ _ _ (@Finset.univ _ instF2) fun I_seam =>
          @Finset.sum _ _ _ (@Finset.univ _ instF3) fun I_vert =>
            (∏ v : Fin 0, vertFac assignRem I_vert v) *
            (∏ h : Fin numHost, ∏ sp : Fin 1,
              locForm K (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) (cellTuple I_seam I_vert h sp))) :
    ∃ hZero : ∀ (h : Fin numHost) (s : Fin (1 + 100 * D + g)),
        locQ (col h) (nbrPresGoal h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0,
      (∏ h : Fin numHost,
        locForm K (col h) (nbrPresGoal h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ (col h) (nbrPresGoal h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
            rw [hZero h s]; exact (encOfQ 0 Fin.elim0).2⟩)) = 1 := by
  subst hnbr
  have hZero : ∀ (h : Fin numHost) (s : Fin (1 + 100 * D + g)),
      locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 := by
    intro h s
    by_cases hs0 : s.1 = 0
    · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0]
      have h0 := h0_eq h
      rwa [hvPres h, hvAnc h, hQloc h] at h0
    · by_cases hs1 : s.1 < 1 + 100 * D
      · let i : Fin (100 * D) := ⟨s.1 - 1, by omega⟩
        rw [show s = ⟨1 + i.1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
        rw [hloc_vert (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) i]; simp
      · let r : Fin g := ⟨s.1 - (1 + 100 * D), by omega⟩
        rw [show s = ⟨1 + 100 * D + r.1, by omega⟩ from Fin.ext (by dsimp [r]; omega)]
        cases hrc : locNbrCol (col h) (nbrPres h) r with
        | none => exact hloc_none (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) r hrc
        | some c' => rw [hloc_some (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) r c' hrc]; simp
  refine ⟨hZero, ?_⟩
  symm
  refine heval.trans ?_
  have huniq_seam : Unique (∀ e : SeamIdx, Fin 1 → StrictPart (hOfQ (qSeam e))) :=
    { default := fun e _ => ⟨∅, by rw [hqSeam0 e, hh0]; simp⟩
      uniq := fun f => funext fun e => funext fun sp =>
        Subtype.ext (strictPart_zero_eq_empty ⟨(f e sp).1, (f e sp).2.trans (by rw [hqSeam0 e, hh0])⟩) }
  have huniq_vert : Unique (∀ v : Fin 0, Fin 1 → StrictPart (hOfQ (qV v))) :=
    ⟨⟨fun v => Fin.elim0 v⟩, fun f => funext fun v => Fin.elim0 v⟩
  let _ := instF1
  let _ := instF2
  let _ := instF3
  rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
  refine Finset.prod_congr rfl fun h _ => ?_
  have harg_eq : ∀ (vp va : Fin (100 * D) → Bool)
      (ql : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
      (_ : vp = fun _ => false) (_ : va = fun _ => false) (_ : ql = fun _ _ _ => 0)
      (t1 : ∀ s : Fin (1 + 100 * D + g), StrictPart (hOfQ (locQ (col h) (nbrPres h) vp va ql s)))
      (t2 : ∀ s : Fin (1 + 100 * D + g), StrictPart (hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s))),
      (∀ s, (t1 s).1 = (t2 s).1) →
      locForm K (col h) (nbrPres h) vp va ql t1 =
      locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) t2 := by
    rintro _ _ _ rfl rfl rfl t1 t2 ht; congr 1; funext s; exact Subtype.ext (ht s)
  refine harg_eq (vPres h) (vAnc h) (Q_loc h) (hvPres h) (hvAnc h) (hQloc h) _ _ fun s => ?_
  have h0s : (⟨(cellTuple default default h 0 s).1, (cellTuple default default h 0 s).2.trans (by
      rw [hvPres h, hvAnc h, hQloc h, hZero h s, hh0])⟩ : StrictPart 0).1 = ∅ :=
    strictPart_zero_eq_empty _
  have h0e : (⟨(encOfQ 0 Fin.elim0).1, (encOfQ 0 Fin.elim0).2.trans hh0⟩ : StrictPart 0).1 = ∅ :=
    strictPart_zero_eq_empty _
  exact h0s.trans h0e.symm

private lemma choose4_dep_apply {α : Sort*} {β : Sort*} {γ : α → Sort*} {δ : Sort*}
    {P : ∀ (a : α) (_b : β) (_c : γ a) (_d : δ), Prop}
    (R : ∀ (a : α), γ a → Prop)
    (h : ∃ (a : α) (b : β) (c : γ a) (d : δ), P a b c d)
    (f : ∀ a b c d, P a b c d → R a c) :
    R (Classical.choose h) (Classical.choose (Classical.choose_spec (Classical.choose_spec h))) :=
  f _ _ _ _ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))

/-- Apply `local_conc_step6.1` to the empty (`numVerts = 0`) network on any properly 2-hop colored
graph of max degree `≤ g` to obtain `locQ = 0` and `∏ h, locForm ... = 1`. -/
private lemma step6_empty_net_eval (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (hh0 : hOfQ 0 = 0)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (K : Type) [Field K] (numHost : ℕ)
    (adj : Fin numHost → Fin numHost → Bool)
    (hadj_symm : ∀ u v, adj u v = adj v u)
    (hadj_irrefl : ∀ u, adj u u = false)
    (hdeg_le : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (col : Fin numHost → Fin numCols)
    (hcol_2hop : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) :
    let s_cell : ℕ := 1 + 100 * D + g
    let h6 := local_conc_step6.1 D g numCols hD hg hOfQ encOfQ
    let locQ := Classical.choose h6
    let locForm := Classical.choose (Classical.choose_spec (Classical.choose_spec h6))
    let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
    ∃ hZero : ∀ (h : Fin numHost) (s : Fin s_cell),
        locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0,
      (∏ h : Fin numHost,
        locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                (fun _ _ _ => 0) s)
            rw [hZero h s]
            exact (encOfQ 0 Fin.elim0).2⟩)) = 1 := by
  intro s_cell h6 locQ locForm nbrOf nbrPres
  dsimp only [locQ, locForm]
  have h6' : ∃ _ _ _ _, _ := h6
  refine choose4_dep_apply
    (fun locQ locForm =>
      ∃ hZero : ∀ (h : Fin numHost) (s : Fin s_cell),
          locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0,
        (∏ h : Fin numHost,
          locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
            (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
              change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
                hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                  (fun _ _ _ => 0) s)
              rw [hZero h s]
              exact (encOfQ 0 Fin.elim0).2⟩)) = 1)
    h6' fun locQ locNbrCol locForm locVertBulk hspec => ?_
  obtain ⟨vExtBit, vRemEdge, cellTuple, hlocQ_eq, _hcell_eq, _, _, _, _, heval⟩ :=
    hspec.2 K 1 numHost 0 (le_refl 1) adj hadj_symm hadj_irrefl hdeg_le col hcol_2hop
      0 0 Fin.elim0 (fun v => Fin.elim0 v)
      (fun e => Fin.elim0 e) (fun e => Fin.elim0 e) (fun b => Fin.elim0 b)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun u => Fin.elim0 u)
      (fun v => Fin.elim0 v) (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)
      (fun v => Fin.elim0 v) (fun u => Fin.elim0 u) (fun u => Fin.elim0 u)
      (fun u => Fin.elim0 u) (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)
      (fun v => Fin.elim0 v) (fun v => Fin.elim0 v)
  have hev0 := heval (fun v => Fin.elim0 v) Fin.elim0
  let 𝒩0 : TensorNet K 0 :=
    { numVerts := 0, numIntEdges := 0, deg := Fin.elim0, wire := fun v => Fin.elim0 v,
      int_deg_le_two := fun e => Fin.elim0 e, ext_deg_le_one := fun b => Fin.elim0 b,
      table := fun v => Fin.elim0 v }
  have h1_eq : 𝒩0.eval Fin.elim0 = 1 := by simp [𝒩0, TensorNet.eval]
  refine @step6_empty_net_eval_aux D g numCols hD hg hOfQ hh0 encOfQ
    locQ locNbrCol locForm
    (fun myCol np vp va ql r h => (hspec.1 myCol np vp va ql).2.2.2.1 r h)
    (fun myCol np vp va ql r c' h => (hspec.1 myCol np vp va ql).2.2.2.2.1 r c' h)
    (fun myCol np vp va ql i => (hspec.1 myCol np vp va ql).2.2.2.2.2 i)
    K _ numHost col _ nbrPres
    rfl
    _ _ _
    (fun h => funext fun i => by dsimp only; rw [dif_neg (by rintro ⟨v, _⟩; exact Fin.elim0 v)]; rfl)
    (fun h => funext fun i => by dsimp only; rw [dif_neg (by rintro ⟨v, _⟩; exact Fin.elim0 v)])
    (fun h => funext fun i => funext fun c => funext fun j => by
      dsimp only; rw [dif_neg (by rintro ⟨v, _⟩; exact Fin.elim0 v)])
    (fun h => (hlocQ_eq h).2.1 (fun v => Fin.elim0 v))
    _ _
    ⟨⟨fun x => Fin.elim0 x.1.1.1⟩, fun f => funext fun x => Fin.elim0 x.1.1.1⟩
    _ (fun e => by simp) _ _ _ _ cellTuple _
    (h1_eq.symm.trans hev0)

/-- Star graph with center `myCol` and leaves `S := {c' ≠ myCol | nbrPres c' = true}` proves
`locQ myCol nbrPres false false 0 s = 0` and gives the star-product identity. -/
private lemma step6_star_eval (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (hh0 : hOfQ 0 = 0)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q))
    (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
    (hmy : nbrPres myCol = true)
    (hcard_le : (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g) :
    let s_cell : ℕ := 1 + 100 * D + g
    let h6 := local_conc_step6.1 D g numCols hD hg hOfQ encOfQ
    let locQ := Classical.choose h6
    let locForm := Classical.choose (Classical.choose_spec (Classical.choose_spec h6))
    let S := Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true
    ∃ (hZ_center : ∀ s : Fin s_cell,
        locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0)
      (hZ_leaf : ∀ c' ∈ S, ∀ s : Fin s_cell,
        locQ c' (fun x => decide (x = c' ∨ x = myCol))
          (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0),
      ∀ (K : Type) [Field K],
        locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
            rw [hZ_center s]; exact (encOfQ 0 Fin.elim0).2⟩) *
        (∏ c' ∈ S.attach,
          locForm K c'.1 (fun x => decide (x = c'.1 ∨ x = myCol))
            (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
            (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
              change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
                hOfQ (locQ c'.1 (fun x => decide (x = c'.1 ∨ x = myCol))
                  (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
              rw [hZ_leaf c'.1 c'.2 s]; exact (encOfQ 0 Fin.elim0).2⟩)) = 1 := by
  intro s_cell h6 locQ locForm S
  let k := S.card
  let eS : Fin k ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let numHost := k + 1
  let adj : Fin numHost → Fin numHost → Bool := fun u v =>
    decide ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0))
  have hadj_symm : ∀ u v, adj u v = adj v u := fun u v => by
    dsimp only [adj]; by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0 <;> simp [hu, hv]
  have hadj_irrefl : ∀ u, adj u u = false := fun u => by
    dsimp only [adj]; by_cases hu : u.1 = 0 <;> simp [hu]
  have hdeg_le : ∀ u, (Finset.univ.filter fun v : Fin numHost => adj u v = true).card ≤ g := by
    intro u
    by_cases hu : u.1 = 0
    · have hsub : (Finset.univ.filter fun v : Fin numHost => adj u v = true) ⊆ Finset.univ.erase u := by
        intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq, hu] at hv
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩
      have hcard : (Finset.univ.filter fun v : Fin numHost => adj u v = true).card ≤ k := by
        calc (Finset.univ.filter fun v : Fin numHost => adj u v = true).card
            ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
          _ = k := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; rfl
      exact le_trans hcard hcard_le
    · have hsub : (Finset.univ.filter fun v : Fin numHost => adj u v = true) ⊆ {⟨0, by omega⟩} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq] at hv
        rw [Finset.mem_singleton]
        rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hu h1).elim
        · exact Fin.ext h2
      exact (Finset.card_le_card hsub).trans (by simpa using hg)
  let col : Fin numHost → Fin numCols := fun u =>
    if hu : u.1 = 0 then myCol else (eS ⟨u.1 - 1, by omega⟩).1
  have hcol_inj : Function.Injective col := by
    intro u v huv
    dsimp only [col] at huv
    by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos hu, dif_neg hv] at huv
      have hmem := (eS ⟨v.1 - 1, by omega⟩).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact (hmem.1 huv.symm).elim
    · rw [dif_neg hu, dif_pos hv] at huv
      have hmem := (eS ⟨u.1 - 1, by omega⟩).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact (hmem.1 huv).elim
    · rw [dif_neg hu, dif_neg hv] at huv
      have heq := eS.injective (Subtype.ext huv)
      have hv_eq := congrArg Fin.val heq
      dsimp only at hv_eq
      exact Fin.ext (by omega)
  have hcol_2hop : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v :=
    fun u v hne _ h => hne (hcol_inj h)
  let nbrPresG (h : Fin numHost) (c : Fin numCols) : Bool :=
    (@dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
      (Classical.propDecidable _)
      (fun hex => some (Classical.choose hex)) (fun _ => none)).isSome
  have hnbr_0 : nbrPresG ⟨0, by omega⟩ = nbrPres := by
    funext c
    have hiff : (∃ h' : Fin numHost, (h' = ⟨0, by omega⟩ ∨ adj ⟨0, by omega⟩ h' = true) ∧ col h' = c) ↔
        nbrPres c = true := by
      constructor
      · rintro ⟨h', _, rfl⟩
        by_cases hh : h'.1 = 0
        · simp only [col, dif_pos hh, hmy]
        · simp only [col, dif_neg hh]
          have hmem := (eS ⟨h'.1 - 1, by omega⟩).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.2
      · intro hc
        by_cases hcm : c = myCol
        · exact ⟨⟨0, by omega⟩, Or.inl rfl, by simp [col, hcm]⟩
        · have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm, hc⟩
          let i := eS.symm ⟨c, hcS⟩
          refine ⟨⟨i.1 + 1, by omega⟩, Or.inr (by simp [adj]), ?_⟩
          simp only [col, show i.1 + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
          have := congrArg Subtype.val (eS.apply_symm_apply ⟨c, hcS⟩)
          exact this
    dsimp only [nbrPresG]
    by_cases hex : ∃ h' : Fin numHost, (h' = ⟨0, by omega⟩ ∨ adj ⟨0, by omega⟩ h' = true) ∧ col h' = c
    · rw [dif_pos hex, Option.isSome_some, (hiff.mp hex).symm]
    · rw [dif_neg hex, Option.isSome_none]
      cases hnc : nbrPres c with
      | false => rfl
      | true => exact (hex (hiff.mpr hnc)).elim
  have hnbr_leaf : ∀ i : Fin k,
      nbrPresG ⟨i.1 + 1, by omega⟩ = fun x => decide (x = (eS i).1 ∨ x = myCol) := by
    intro i; funext c
    have hiff : (∃ h' : Fin numHost,
          (h' = ⟨i.1 + 1, by omega⟩ ∨ adj ⟨i.1 + 1, by omega⟩ h' = true) ∧ col h' = c) ↔
        (c = (eS i).1 ∨ c = myCol) := by
      constructor
      · rintro ⟨h', hrel, rfl⟩
        rcases hrel with rfl | hadj'
        · left; simp [col]
        · right
          simp only [adj, decide_eq_true_eq] at hadj'
          have hh0' : h'.1 = 0 := by
            rcases hadj' with ⟨h1, _⟩ | ⟨_, h2⟩
            · omega
            · exact h2
          simp only [col, dif_pos hh0']
      · rintro (rfl | rfl)
        · exact ⟨⟨i.1 + 1, by omega⟩, Or.inl rfl, by simp [col]⟩
        · exact ⟨⟨0, by omega⟩, Or.inr (by simp [adj]), by simp [col]⟩
    dsimp only [nbrPresG]
    by_cases hex : ∃ h' : Fin numHost,
        (h' = ⟨i.1 + 1, by omega⟩ ∨ adj ⟨i.1 + 1, by omega⟩ h' = true) ∧ col h' = c
    · rw [dif_pos hex, Option.isSome_some, decide_eq_true (hiff.mp hex)]
    · rw [dif_neg hex, Option.isSome_none, decide_eq_false (fun h => hex (hiff.mpr h))]
  -- Extract `hZero` using `K = ℚ` first so `hZ_center` and `hZ_leaf` are independent of `K`!
  obtain ⟨hZeroQ, _⟩ := step6_empty_net_eval D g numCols hD hg hOfQ hh0 encOfQ ℚ
    numHost adj hadj_symm hadj_irrefl hdeg_le col hcol_2hop
  have hZ_center : ∀ s : Fin s_cell,
      locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 := fun s => by
    have h0 := hZeroQ ⟨0, by omega⟩ s
    have hc0 : col ⟨0, by omega⟩ = myCol := by simp [col]
    change locQ (col ⟨0, by omega⟩) (nbrPresG ⟨0, by omega⟩) _ _ _ s = 0 at h0
    rwa [hc0, hnbr_0] at h0
  have hZ_leaf : ∀ c' ∈ S, ∀ s : Fin s_cell,
      locQ c' (fun x => decide (x = c' ∨ x = myCol))
        (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 := by
    intro c' hc' s
    let i := eS.symm ⟨c', hc'⟩
    have hi_eq : (eS i).1 = c' := congrArg Subtype.val (eS.apply_symm_apply ⟨c', hc'⟩)
    have h1 := hZeroQ ⟨i.1 + 1, by omega⟩ s
    have hc1 : col ⟨i.1 + 1, by omega⟩ = c' := by simp [col, hi_eq]
    change locQ (col ⟨i.1 + 1, by omega⟩) (nbrPresG ⟨i.1 + 1, by omega⟩) _ _ _ s = 0 at h1
    rw [hc1, hnbr_leaf i, hi_eq] at h1
    exact h1
  refine ⟨hZ_center, hZ_leaf, fun K _ => ?_⟩
  obtain ⟨hZeroK, hprodK⟩ := step6_empty_net_eval D g numCols hD hg hOfQ hh0 encOfQ K
    numHost adj hadj_symm hadj_irrefl hdeg_le col hcol_2hop
  rw [← hprodK]
  -- Split `∏ h : Fin (k + 1)` into `h = 0` and `h = i + 1` (`Fin.prod_univ_succ`)
  have hsplit : (∏ h : Fin (k + 1),
      locForm K (col h) (nbrPresG h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
        (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
          change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
            hOfQ (locQ (col h) (nbrPresG h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
          have hz := hZeroK h s
          dsimp only at hz
          rw [show locQ (col h) (nbrPresG h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 from hz]
          exact (encOfQ 0 Fin.elim0).2⟩)) =
      locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
        (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
          change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
            hOfQ (locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
          rw [hZ_center s]; exact (encOfQ 0 Fin.elim0).2⟩) *
      ∏ i : Fin k,
        locForm K (eS i).1 (fun x => decide (x = (eS i).1 ∨ x = myCol))
          (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ (eS i).1 (fun x => decide (x = (eS i).1 ∨ x = myCol))
                (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
            rw [hZ_leaf (eS i).1 (eS i).2 s]; exact (encOfQ 0 Fin.elim0).2⟩) := by
    rw [Fin.prod_univ_succ]
    have hcongr : ∀ (c₁ c₂ : Fin numCols) (np₁ np₂ : Fin numCols → Bool)
        (hc : c₁ = c₂) (hnp : np₁ = np₂)
        (t₁ : ∀ s : Fin s_cell, StrictPart (hOfQ (locQ c₁ np₁ (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)))
        (t₂ : ∀ s : Fin s_cell, StrictPart (hOfQ (locQ c₂ np₂ (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s))),
        (∀ s, (t₁ s).1 = (t₂ s).1) →
        locForm K c₁ np₁ (fun _ => false) (fun _ => false) (fun _ _ _ => 0) t₁ =
        locForm K c₂ np₂ (fun _ => false) (fun _ => false) (fun _ _ _ => 0) t₂ := by
      rintro c₁ _ np₁ _ rfl rfl t₁ t₂ ht; congr 1; funext s; exact Subtype.ext (ht s)
    congr 1
    · refine hcongr _ _ _ _ (by simp [col]) hnbr_0 _ _ (fun _ => rfl)
    · refine Finset.prod_congr rfl fun i _ => ?_
      refine hcongr _ _ _ _ (by simp [col]) (hnbr_leaf i) _ _ (fun _ => rfl)
  rw [hsplit]
  congr 1
  symm
  refine Finset.prod_bij (fun (i : Fin k) _ => (eS i : { x // x ∈ S }))
    (fun _ _ => Finset.mem_attach _ _)
    (fun i j _ _ h => eS.injective h)
    (fun c' _ => ⟨eS.symm c', Finset.mem_univ _, eS.apply_symm_apply c'⟩)
    (fun _ _ => rfl)

/-- **Part (10a):** Unoccupied-cell gauge normalization for `local_conc_step6.1`'s `locForm`. -/
private lemma part10a (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
    (hOfQ : ℕ → ℕ) (hh0 : hOfQ 0 = 0)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q)) :
    let s_cell : ℕ := 1 + 100 * D + g
    let h6 := local_conc_step6.1 D g numCols hD hg hOfQ encOfQ
    let locQ := Classical.choose h6
    let locForm := Classical.choose (Classical.choose_spec (Classical.choose_spec h6))
    ∃ gOcc : ∀ (K : Type) [Field K],
        Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K,
      (∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool),
        nbrPres myCol = true →
        (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
        ∀ s : Fin s_cell,
          locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0) ∧
      ∀ (K : Type) [Field K] (R numHost : ℕ), 1 ≤ R →
        ∀ (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          ∀ (col : Fin numHost → Fin numCols),
            (∀ u v, u ≠ v →
              (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
            ∀ (occ : Fin numHost → Bool),
              let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                  (Classical.propDecidable _)
                  (fun hex => some (Classical.choose hex)) (fun _ => none)
              let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
              let nbrOcc (h : Fin numHost) (c : Fin numCols) : Bool :=
                match nbrOf h c with | none => false | some h' => occ h'
              ∀ (hZero : ∀ (h : Fin numHost) (s : Fin s_cell),
                  locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                    (fun _ _ _ => 0) s = 0),
                (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
                  (locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                    (fun _ _ _ => 0)
                    (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
                      change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
                        hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                          (fun _ _ _ => 0) s)
                      rw [hZero h s]
                      exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
                ∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = true),
                  (gOcc K (col h) (nbrPres h) (nbrOcc h)) ^ R := by
  intro s_cell h6 locQ locForm
  have hZero_all : ∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool),
      nbrPres myCol = true →
      (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
      ∀ s : Fin s_cell,
        locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 :=
    fun myCol nbrPres hmy hcard =>
      (step6_star_eval D g numCols hD hg hOfQ hh0 encOfQ myCol nbrPres hmy hcard).choose
  have hZero_edge : ∀ (c₁ c₂ : Fin numCols) (s : Fin s_cell),
      locQ c₁ (fun x => decide (x = c₁ ∨ x = c₂))
        (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0 := by
    intro c₁ c₂ s
    refine hZero_all c₁ (fun x => decide (x = c₁ ∨ x = c₂)) (by simp) ?_ s
    have hsub : (Finset.univ.filter fun c' : Fin numCols =>
        c' ≠ c₁ ∧ decide (c' = c₁ ∨ c' = c₂) = true) ⊆ {c₂} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
      rw [Finset.mem_singleton]
      rcases hx.2 with rfl | rfl
      · exact (hx.1 rfl).elim
      · rfl
    exact (Finset.card_le_card hsub).trans (by simpa using hg)
  let edgeF (K : Type) [Field K] (c₁ c₂ : Fin numCols) : K :=
    locForm K c₁ (fun x => decide (x = c₁ ∨ x = c₂))
      (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
      (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
        change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
          hOfQ (locQ c₁ (fun x => decide (x = c₁ ∨ x = c₂))
            (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
        rw [hZero_edge c₁ c₂ s]; exact (encOfQ 0 Fin.elim0).2⟩)
  have hedgeF_mul : ∀ (K : Type) [Field K] (c₁ c₂ : Fin numCols), c₁ ≠ c₂ →
      edgeF K c₁ c₂ * edgeF K c₂ c₁ = 1 := by
    intro K _ c₁ c₂ hne
    have hcard : (Finset.univ.filter fun c' : Fin numCols =>
        c' ≠ c₁ ∧ decide (c' = c₁ ∨ c' = c₂) = true).card ≤ g := by
      have hset : (Finset.univ.filter fun c' : Fin numCols =>
          c' ≠ c₁ ∧ decide (c' = c₁ ∨ c' = c₂) = true) = {c₂} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · exact (h1 rfl).elim
          · rfl
        · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
      rw [hset]; simpa using hg
    have hstar := (step6_star_eval D g numCols hD hg hOfQ hh0 encOfQ c₁
      (fun x => decide (x = c₁ ∨ x = c₂)) (by simp) hcard).choose_spec.choose_spec K
    have hS : (Finset.univ.filter fun c' : Fin numCols =>
        c' ≠ c₁ ∧ decide (c' = c₁ ∨ c' = c₂) = true) = {c₂} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; exact (h1 rfl).elim; rfl
      · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
    have hprod_eq : (∏ c' ∈ (Finset.univ.filter fun c' : Fin numCols =>
          c' ≠ c₁ ∧ decide (c' = c₁ ∨ c' = c₂) = true).attach,
        locForm K c'.1 (fun x => decide (x = c'.1 ∨ x = c₁))
          (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ c'.1 (fun x => decide (x = c'.1 ∨ x = c₁))
                (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
            rw [hZero_edge c'.1 c₁ s]; exact (encOfQ 0 Fin.elim0).2⟩)) = edgeF K c₂ c₁ := by
      rw [Finset.prod_eq_single ⟨c₂, by rw [hS]; exact Finset.mem_singleton_self c₂⟩]
      · intro b _ hbne
        exfalso; apply hbne; apply Subtype.ext
        exact Finset.mem_singleton.mp (hS ▸ b.2)
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    rw [← hstar]
    congr 1
    exact hprod_eq.symm
  have hf0_eq_prod : ∀ (K : Type) [Field K] (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
      (hmy : nbrPres myCol = true)
      (hcard : (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g)
      (hZ : ∀ s : Fin s_cell,
        locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0),
      locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
        (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
          change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
            hOfQ (locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
          rw [hZ s]; exact (encOfQ 0 Fin.elim0).2⟩) =
      ∏ c' ∈ Finset.univ.filter (fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true),
        edgeF K myCol c' := by
    intro K _ myCol nbrPres hmy hcard hZ
    let S := Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true
    have hstar := (step6_star_eval D g numCols hD hg hOfQ hh0 encOfQ myCol nbrPres hmy hcard).choose_spec.choose_spec K
    have hstar' :
        locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
              hOfQ (locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
            rw [hZ s]; exact (encOfQ 0 Fin.elim0).2⟩) *
        (∏ c' ∈ S, edgeF K c' myCol) = 1 := by
      have hatt : (∏ c' ∈ S.attach, edgeF K c'.1 myCol) = ∏ c' ∈ S, edgeF K c' myCol :=
        Finset.prod_attach S (fun c' => edgeF K c' myCol)
      rw [← hatt]
      exact hstar
    have hinv : (∏ c' ∈ S, edgeF K c' myCol) * (∏ c' ∈ S, edgeF K myCol c') = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun c' hc' => ?_
      have hne : c' ≠ myCol := (Finset.mem_filter.mp hc').2.1
      exact hedgeF_mul K c' myCol hne
    calc locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) _
        = locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) _ *
            ((∏ c' ∈ S, edgeF K c' myCol) * (∏ c' ∈ S, edgeF K myCol c')) := by rw [hinv, mul_one]
      _ = (locForm K myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) _ *
            (∏ c' ∈ S, edgeF K c' myCol)) * (∏ c' ∈ S, edgeF K myCol c') := by ring
      _ = ∏ c' ∈ S, edgeF K myCol c' := by rw [hstar', one_mul]
  let gOcc (K : Type) [Field K] (myCol : Fin numCols)
      (nbrPres : Fin numCols → Bool) (nbrOcc : Fin numCols → Bool) : K :=
    ∏ c' ∈ Finset.univ.filter (fun c' : Fin numCols =>
        c' ≠ myCol ∧ nbrPres c' = true ∧ nbrOcc c' = false),
      edgeF K c' myCol
  refine ⟨gOcc, hZero_all, ?_⟩
  intro K _ R numHost _hR adj hadj_symm hadj_irrefl hdeg_le col hcol_2hop occ
    nbrOf nbrPres nbrOcc hZero
  rw [Finset.prod_pow, Finset.prod_pow]
  congr 1
  -- Prove the `R = 1` identity: `∏_{occ h = false} f0(h) = ∏_{occ h = true} gOcc(h)`!
  have hcol_adj_ne : ∀ u v : Fin numHost, adj u v = true → col u ≠ col v := fun u v huv =>
    hcol_2hop u v (fun h => by subst h; rw [hadj_irrefl] at huv; cases huv) (Or.inl huv)
  have hnbr_unique : ∀ (h h₁ h₂ : Fin numHost),
      (h₁ = h ∨ adj h h₁ = true) → (h₂ = h ∨ adj h h₂ = true) → col h₁ = col h₂ → h₁ = h₂ := by
    intro h h₁ h₂ r1 r2 hc
    by_contra hne
    apply hcol_2hop h₁ h₂ hne _ hc
    rcases r1 with r1 | h1 <;> rcases r2 with r2 | h2
    · exact (hne (r1.trans r2.symm)).elim
    · rw [r1]; exact Or.inl h2
    · rw [r2]; exact Or.inl (hadj_symm h h₁ ▸ h1)
    · exact Or.inr ⟨h, hadj_symm h h₁ ▸ h1, h2⟩
  have hnbrOf_eq : ∀ (h h' : Fin numHost), (h' = h ∨ adj h h' = true) → nbrOf h (col h') = some h' := by
    intro h h' hrel
    have hex : ∃ u : Fin numHost, (u = h ∨ adj h u = true) ∧ col u = col h' := ⟨h', hrel, rfl⟩
    dsimp only [nbrOf]
    rw [dif_pos hex]
    congr 1
    exact hnbr_unique h (Classical.choose hex) h' (Classical.choose_spec hex).1 hrel
      (Classical.choose_spec hex).2
  have hnbrPres_self : ∀ h : Fin numHost, nbrPres h (col h) = true := fun h => by
    dsimp only [nbrPres]; rw [hnbrOf_eq h h (Or.inl rfl)]; rfl
  have hS_eq_image : ∀ h : Fin numHost,
      (Finset.univ.filter fun c' : Fin numCols => c' ≠ col h ∧ nbrPres h c' = true) =
      (Finset.univ.filter fun h' : Fin numHost => adj h h' = true).image col := by
    intro h; ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hne, hnp⟩
      dsimp only [nbrPres, nbrOf] at hnp
      split_ifs at hnp with hex
      · obtain ⟨h', hrel, rfl⟩ := hex
        rcases hrel with rfl | hadj'
        · exact (hne rfl).elim
        · exact ⟨h', hadj', rfl⟩
      · cases hnp
    · rintro ⟨h', hadj', rfl⟩
      refine ⟨(hcol_adj_ne h h' hadj').symm, ?_⟩
      dsimp only [nbrPres]; rw [hnbrOf_eq h h' (Or.inr hadj')]; rfl
  have hcard_S : ∀ h : Fin numHost,
      (Finset.univ.filter fun c' : Fin numCols => c' ≠ col h ∧ nbrPres h c' = true).card ≤ g := by
    intro h; rw [hS_eq_image h]
    exact (Finset.card_image_le).trans (hdeg_le h)
  -- Rewrite LHS as product over edges `(h, h')` with `occ h = false, adj h h' = true`
  have hLHS_rew : (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
      locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
        (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
          change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
            hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s)
          rw [hZero h s]; exact (encOfQ 0 Fin.elim0).2⟩)) =
      (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
        ∏ h' ∈ Finset.univ.filter (fun h' : Fin numHost => adj h h' = true ∧ occ h' = false),
          edgeF K (col h) (col h')) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
        ∏ h' ∈ Finset.univ.filter (fun h' : Fin numHost => adj h h' = true ∧ occ h' = true),
          edgeF K (col h) (col h')) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [hf0_eq_prod K (col h) (nbrPres h) (hnbrPres_self h) (hcard_S h) (hZero h), hS_eq_image h]
    rw [Finset.prod_image (fun h₁ hh₁ h₂ hh₂ hc =>
      hnbr_unique h h₁ h₂ (Or.inr (Finset.mem_filter.mp hh₁).2) (Or.inr (Finset.mem_filter.mp hh₂).2) hc)]
    rw [← Finset.prod_union]
    · congr 1; ext h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases occ h' <;> simp
    · rw [Finset.disjoint_left]; intro h' h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.2] at h2; cases h2.2
  rw [hLHS_rew]
  -- First factor = 1 (pair up `(h, h')` with `(h', h)`!)
  have hFF_one : (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
      ∏ h' ∈ Finset.univ.filter (fun h' : Fin numHost => adj h h' = true ∧ occ h' = false),
        edgeF K (col h) (col h')) = 1 := by
    let P_ff : Finset (Fin numHost × Fin numHost) :=
      Finset.univ.filter fun p => occ p.1 = false ∧ occ p.2 = false ∧ adj p.1 p.2 = true
    have hto_prod : (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
        ∏ h' ∈ Finset.univ.filter (fun h' : Fin numHost => adj h h' = true ∧ occ h' = false),
          edgeF K (col h) (col h')) =
        ∏ p ∈ P_ff, edgeF K (col p.1) (col p.2) := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => (x.1, x.2))
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hx.2.2, hx.2.1⟩)
        (fun x y _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
        (fun p hp => by
          simp only [P_ff, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [hp.1, hp.2.1, hp.2.2], rfl⟩)
        (fun _ _ => rfl)
    rw [hto_prod]
    let P_lt := P_ff.filter fun p => p.1.1 < p.2.1
    let P_gt := P_ff.filter fun p => p.2.1 < p.1.1
    have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hunion : P_ff = P_lt ∪ P_gt := by
      ext p; simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hadj := (Finset.mem_filter.mp hp).2.2.2
        have hne : p.1.1 ≠ p.2.1 := fun h => by
          have : p.1 = p.2 := Fin.ext h; rw [this, hadj_irrefl] at hadj; cases hadj
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hswap_gt : (∏ p ∈ P_gt, edgeF K (col p.1) (col p.2)) =
        ∏ p ∈ P_lt, edgeF K (col p.2) (col p.1) := by
      refine Finset.prod_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          simp only [P_gt, P_lt, P_ff, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hadj_symm p.1 p.2 ▸ hp.1.2.2⟩, hp.2⟩)
        (fun p q _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => by
          simp only [P_gt, P_lt, P_ff, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, hadj_symm p.1 p.2 ▸ hp.1.2.2⟩, hp.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hunion, Finset.prod_union hdisj, hswap_gt, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2
    exact hedgeF_mul K (col p.1) (col p.2) (hcol_adj_ne p.1 p.2 hadj)
  rw [hFF_one, one_mul]
  -- Second factor = `∏_{occ h' = true} gOcc(h')` (swap `(h, h')`!)
  let P_ft : Finset (Fin numHost × Fin numHost) :=
    Finset.univ.filter fun p => occ p.1 = false ∧ occ p.2 = true ∧ adj p.1 p.2 = true
  have hFT_lhs : (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
      ∏ h' ∈ Finset.univ.filter (fun h' : Fin numHost => adj h h' = true ∧ occ h' = true),
        edgeF K (col h) (col h')) =
      ∏ p ∈ P_ft, edgeF K (col p.1) (col p.2) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2))
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hx.2.2, hx.2.1⟩)
      (fun x y _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => by
        simp only [P_ft, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp.1, hp.2.1, hp.2.2], rfl⟩)
      (fun _ _ => rfl)
  have hFT_rhs : (∏ h' ∈ Finset.univ.filter (fun h : Fin numHost => occ h = true),
      gOcc K (col h') (nbrPres h') (nbrOcc h')) =
      ∏ p ∈ P_ft, edgeF K (col p.1) (col p.2) := by
    have hgOcc_eq : ∀ h' : Fin numHost,
        gOcc K (col h') (nbrPres h') (nbrOcc h') =
        ∏ h ∈ Finset.univ.filter (fun h : Fin numHost => adj h' h = true ∧ occ h = false),
          edgeF K (col h) (col h') := by
      intro h'
      dsimp only [gOcc]
      have hset : (Finset.univ.filter fun c' : Fin numCols =>
          c' ≠ col h' ∧ nbrPres h' c' = true ∧ nbrOcc h' c' = false) =
          (Finset.univ.filter fun h : Fin numHost => adj h' h = true ∧ occ h = false).image col := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hne, hnp, hno⟩
          dsimp only [nbrPres, nbrOcc, nbrOf] at hnp hno
          split_ifs at hnp hno with hex
          · have hch := Classical.choose_spec hex
            rcases hch.1 with hsame | hadj'
            · exfalso; exact hne (hch.2.symm.trans (congrArg col hsame))
            · exact ⟨Classical.choose hex, ⟨hadj', hno⟩, hch.2⟩
          · cases hnp
        · rintro ⟨h, ⟨hadj', hocc⟩, rfl⟩
          refine ⟨(hcol_adj_ne h' h hadj').symm, ?_, ?_⟩
          · dsimp only [nbrPres]; rw [hnbrOf_eq h' h (Or.inr hadj')]; rfl
          · dsimp only [nbrOcc]; rw [hnbrOf_eq h' h (Or.inr hadj')]; exact hocc
      rw [hset, Finset.prod_image (fun h₁ hh₁ h₂ hh₂ hc =>
        hnbr_unique h' h₁ h₂ (Or.inr (Finset.mem_filter.mp hh₁).2.1) (Or.inr (Finset.mem_filter.mp hh₂).2.1) hc)]
    rw [Finset.prod_congr rfl fun h' _ => hgOcc_eq h', Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.2, x.1))
      (fun x hx => by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2, hx.1, hadj_symm x.1 x.2 ▸ hx.2.1⟩)
      (fun x y _ _ h => Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h)))
      (fun p hp => by
        simp only [P_ft, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp.1, hp.2.1, hadj_symm p.1 p.2 ▸ hp.2.2], rfl⟩)
      (fun _ _ => rfl)
  rw [hFT_lhs, hFT_rhs]

/-! ## Section 2: Part (10b) — Extended Pfaffian planting span & global `H_seams` forcing -/

private lemma nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, Finset.sum_cons]
    have h2 : 2 * f a * ∑ i ∈ t, f i ≤ t.card * (f a) ^ 2 + ∑ i ∈ t, (f i) ^ 2 := by
      have hc : t.card * (f a) ^ 2 = ∑ _i ∈ t, (f a) ^ 2 := by simp
      rw [Finset.mul_sum, hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : (0 : ℤ) ≤ ((f a : ℤ) - (f i : ℤ)) ^ 2 := sq_nonneg _
      have hZ : (2 * f a * f i : ℤ) ≤ (f a : ℤ) ^ 2 + (f i : ℤ) ^ 2 := by linarith
      exact_mod_cast hZ
    nlinarith

private lemma finset_card_sq_le_energy (S : Finset ℕ) :
    S.card ^ 2 ≤ ∑ m ∈ S, (2 * m + 1) := by
  let e := S.orderIsoOfFin rfl
  have he_ge : ∀ i : Fin S.card, i.1 ≤ (e i).1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < S.card := by omega
      have hlt : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 := e.strictMono (by show k < k + 1; omega)
      have hle := ih hk'
      dsimp only at hle ⊢
      omega
  have hsum_eq : (∑ m ∈ S, (2 * m + 1)) = ∑ i : Fin S.card, (2 * (e i).1 + 1) := by
    symm
    refine Finset.sum_bij (fun i _ => (e i).1)
      (fun i _ => (e i).2)
      (fun i j _ _ h => e.injective (Subtype.ext h))
      (fun m hm => ⟨e.symm ⟨m, hm⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨m, hm⟩)⟩)
      (fun _ _ => rfl)
  have hsum_odd : ∀ n : ℕ, ∑ i : Fin n, (2 * i.1 + 1) = n ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  rw [hsum_eq, ← hsum_odd S.card]
  exact Finset.sum_le_sum fun i _ => by have := he_ge i; omega

private lemma confluent_cauchy_col_inj {K : Type} [Field K]
    (s M_gen : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M_gen)
    (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (hz : Function.Injective z) (hξ : Function.Injective ξ) (hdisj : ∀ i κ, z i ≠ ξ κ)
    (c : Fin s × Fin M_gen → K)
    (hc : ∀ κ : Fin (s * M_gen),
      ∑ im : Fin s × Fin M_gen, (ξ κ - z im.1)⁻¹ ^ (im.2.1 + 1) * c im = 0) :
    c = 0 := by
  let lin : Fin s → Polynomial K := fun i => Polynomial.X - Polynomial.C (z i)
  let D : Polynomial K := ∏ i : Fin s, (lin i) ^ M_gen
  let term : Fin s → Fin M_gen → Polynomial K := fun i m =>
    Polynomial.C (c (i, m)) *
      ((lin i) ^ (M_gen - 1 - m.1) * ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen)
  let P : Polynomial K := ∑ i : Fin s, ∑ m : Fin M_gen, term i m
  have hlin_deg : ∀ i : Fin s, (lin i).natDegree = 1 := fun i => Polynomial.natDegree_X_sub_C (z i)
  have hlin_monic : ∀ i : Fin s, (lin i).Monic := fun i => Polynomial.monic_X_sub_C (z i)
  have hP_eval : ∀ κ : Fin (s * M_gen), P.eval (ξ κ) = 0 := by
    intro κ
    have hD_eval : D.eval (ξ κ) = ∏ i : Fin s, (ξ κ - z i) ^ M_gen := by
      simp [D, lin, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hterm_eval : ∀ i : Fin s, ∀ m : Fin M_gen,
        (term i m).eval (ξ κ) =
          D.eval (ξ κ) * ((ξ κ - z i)⁻¹ ^ (m.1 + 1) * c (i, m)) := by
      intro i m
      have hne : ξ κ - z i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdisj i κ))
      have hD_split : D.eval (ξ κ) =
          (ξ κ - z i) ^ M_gen * ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen := by
        rw [hD_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hpow :
          (ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1) =
            (ξ κ - z i) ^ (M_gen - 1 - m.1) := by
        have hm1 : m.1 + 1 ≤ M_gen := m.2
        have hsplit : M_gen = (M_gen - 1 - m.1) + (m.1 + 1) := by omega
        calc (ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1)
            = (ξ κ - z i) ^ ((M_gen - 1 - m.1) + (m.1 + 1)) * (ξ κ - z i)⁻¹ ^ (m.1 + 1) := by
              congr 1; exact congrArg ((ξ κ - z i) ^ ·) hsplit
          _ = (ξ κ - z i) ^ (M_gen - 1 - m.1) * ((ξ κ - z i) * (ξ κ - z i)⁻¹) ^ (m.1 + 1) := by
              rw [pow_add, mul_assoc, mul_pow]
          _ = (ξ κ - z i) ^ (M_gen - 1 - m.1) := by
              rw [mul_inv_cancel₀ hne, one_pow, mul_one]
      simp only [term, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [hD_split]
      calc c (i, m) * ((ξ κ - z i) ^ (M_gen - 1 - m.1) *
            ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen)
          = ((ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1)) *
              (∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen) * c (i, m) := by rw [hpow]; ring
        _ = ((ξ κ - z i) ^ M_gen * ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen) *
              ((ξ κ - z i)⁻¹ ^ (m.1 + 1) * c (i, m)) := by ring
    simp only [P, Polynomial.eval_finsetSum, hterm_eval, ← Finset.mul_sum]
    have hsum0 := hc κ
    rw [Fintype.sum_prod_type] at hsum0
    rw [hsum0, mul_zero]
  have hP_deg : P.natDegree < s * M_gen := by
    have hle : P.natDegree ≤ s * M_gen - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
      have h1 : (term i m).natDegree ≤
          (Polynomial.C (c (i, m))).natDegree +
            ((lin i) ^ (M_gen - 1 - m.1) * ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : ((lin i) ^ (M_gen - 1 - m.1) *
            ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree ≤
          ((lin i) ^ (M_gen - 1 - m.1)).natDegree +
            (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree :=
        Polynomial.natDegree_mul_le
      have h3 : ((lin i) ^ (M_gen - 1 - m.1)).natDegree ≤ M_gen - 1 - m.1 :=
        (Polynomial.natDegree_pow_le (p := lin i) (n := M_gen - 1 - m.1)).trans (by simp [hlin_deg i])
      have h4 : (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree ≤ (s - 1) * M_gen := by
        calc (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree
            ≤ ∑ j ∈ Finset.univ.erase i, ((lin j) ^ M_gen).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, M_gen := Finset.sum_le_sum fun j _ =>
              (Polynomial.natDegree_pow_le (p := lin j) (n := M_gen)).trans (by simp [hlin_deg j])
          _ = (s - 1) * M_gen := by simp [Finset.card_erase_of_mem]
      simp only [Polynomial.natDegree_C, zero_add] at h1
      have hmul : (s - 1) * M_gen + M_gen = s * M_gen := by
        have := Nat.sub_add_cancel hs; calc (s - 1) * M_gen + M_gen = (s - 1 + 1) * M_gen := by ring
          _ = s * M_gen := by rw [this]
      omega
    have hpos : 1 ≤ s * M_gen := Nat.mul_pos hs hM
    omega
  have hP_zero : P = 0 := by
    by_contra hPne
    have hsub : Finset.univ.image ξ ⊆ P.roots.toFinset := by
      intro x hx; obtain ⟨κ, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]; exact hP_eval κ
    have h1 : s * M_gen = (Finset.univ.image ξ).card := by rw [Finset.card_image_of_injective _ hξ, Finset.card_fin]
    have h2 : (Finset.univ.image ξ).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have h3 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have h4 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hvanish : ∀ (i₀ : Fin s) (r : ℕ), r < M_gen → c (i₀, ⟨M_gen - 1 - r, by omega⟩) = 0 := by
    intro i₀ r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      let Q : Polynomial K :=
        (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen,
          Polynomial.C (c (i, m)) *
            ((lin i) ^ (M_gen - 1 - m.1) *
              ((lin i₀) ^ (M_gen - r) *
                ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen))) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1),
          Polynomial.C (c (i₀, m)) *
            ((lin i₀) ^ (M_gen - 1 - m.1 - r) *
              ∏ j ∈ Finset.univ.erase i₀, (lin j) ^ M_gen))
      have hPQ : P = (lin i₀) ^ r * Q := by
        have hP_split : P = (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen, term i m) +
            ∑ m : Fin M_gen, term i₀ m := by
          dsimp only [P]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_comm]
        rw [hP_split]; dsimp only [Q]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          have hi₀_mem : i₀ ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ _⟩
          have hprod : ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen =
              (lin i₀) ^ M_gen * ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen :=
            (Finset.mul_prod_erase (Finset.univ.erase i) _ hi₀_mem).symm
          have hpow : (lin i₀) ^ M_gen = (lin i₀) ^ r * (lin i₀) ^ (M_gen - r) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
          dsimp only [term]; rw [hprod, hpow]; ring
        · have hfilt : ∑ m : Fin M_gen, term i₀ m =
              ∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1), term i₀ m := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm_not
            let r' := M_gen - 1 - m.1
            have hm_eq : m = ⟨M_gen - 1 - r', by omega⟩ := Fin.ext (by dsimp [r']; omega)
            have hc0 : c (i₀, m) = 0 := by rw [hm_eq]; exact ih r' hm_not (by omega)
            simp [term, hc0]
          rw [hfilt]; refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hpow : (lin i₀) ^ (M_gen - 1 - m.1) = (lin i₀) ^ r * (lin i₀) ^ (M_gen - 1 - m.1 - r) := by
            rw [← pow_add, Nat.add_sub_of_le hm]
          dsimp only [term]; rw [hpow]; ring
      have hQ_zero : Q = 0 := by
        rw [hP_zero] at hPQ
        exact (mul_eq_zero.mp hPQ.symm).resolve_left (pow_ne_zero r (hlin_monic i₀).ne_zero)
      have hQ_eval : Q.eval (z i₀) = 0 := by rw [hQ_zero, Polynomial.eval_zero]
      have hlin0 : (lin i₀).eval (z i₀) = 0 := by simp [lin]
      have hpart1 : (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen,
          Polynomial.C (c (i, m)) * ((lin i) ^ (M_gen - 1 - m.1) *
            ((lin i₀) ^ (M_gen - r) * ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen))).eval (z i₀) = 0 := by
        rw [Polynomial.eval_finsetSum]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.eval_finsetSum]; refine Finset.sum_eq_zero fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, hlin0, zero_pow (by omega : M_gen - r ≠ 0),
          zero_mul, mul_zero]
      let m₀ : Fin M_gen := ⟨M_gen - 1 - r, by omega⟩
      have hpart2 : (∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1),
          Polynomial.C (c (i₀, m)) * ((lin i₀) ^ (M_gen - 1 - m.1 - r) *
            ∏ j ∈ Finset.univ.erase i₀, (lin j) ^ M_gen)).eval (z i₀) =
          c (i₀, m₀) * ∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen := by
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m₀]
        · have hexp0 : M_gen - 1 - m₀.1 - r = 0 := by dsimp [m₀]; omega
          simp [hexp0, lin, Polynomial.eval_prod]
        · intro m hm hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hgt : 0 < M_gen - 1 - m.1 - r := by
            have : m.1 ≠ M_gen - 1 - r := fun h => hne (Fin.ext h); omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, hlin0,
            zero_pow (Nat.ne_of_gt hgt), zero_mul, mul_zero]
        · intro hnot; exact (hnot (by simp [m₀]; omega)).elim
      have hprod_eq : c (i₀, m₀) * ∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen = 0 := by
        dsimp only [Q] at hQ_eval; rw [Polynomial.eval_add, hpart1, zero_add, hpart2] at hQ_eval; exact hQ_eval
      have hprod_ne : (∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          pow_ne_zero M_gen (sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hj) (hz heq.symm))
      exact (mul_eq_zero.mp hprod_eq).resolve_right hprod_ne
  funext ⟨i, m⟩
  have h := hvanish i (M_gen - 1 - m.1) (by omega)
  have hm_eq : (⟨M_gen - 1 - (M_gen - 1 - m.1), by omega⟩ : Fin M_gen) = m := Fin.ext (by dsimp; omega)
  rwa [hm_eq] at h

private lemma confluent_cauchy_left_inv {K : Type} [Field K]
    (s M_gen : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M_gen)
    (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (hz : Function.Injective z) (hξ : Function.Injective ξ) (hdisj : ∀ i κ, z i ≠ ξ κ) :
    ∃ B : (Fin s × Fin M_gen) → Fin (s * M_gen) → K,
      ∀ a b : Fin s × Fin M_gen,
        ∑ κ : Fin (s * M_gen), B a κ * cauchyKernel (ξ κ) (z b.1) 0 b.2.1 =
          if a = b then 1 else 0 := by
  let A : Matrix (Fin (s * M_gen)) (Fin s × Fin M_gen) K :=
    fun κ b => cauchyKernel (ξ κ) (z b.1) 0 b.2.1
  have hA_eq : ∀ κ b, A κ b = (ξ κ - z b.1)⁻¹ ^ (b.2.1 + 1) := fun κ b => by
    simp [A, cauchyKernel, Ne.symm (hdisj b.1 κ)]
  let e : Fin s × Fin M_gen ≃ Fin (s * M_gen) := finProdFinEquiv
  let A' : Matrix (Fin (s * M_gen)) (Fin (s * M_gen)) K := Matrix.submatrix A id e.symm
  have hmulVec_inj : Function.Injective (Matrix.mulVecLin A') := by
    rw [← LinearMap.ker_eq_bot (f := Matrix.mulVecLin A'), Submodule.eq_bot_iff]
    intro v hv
    have hv' : ∀ κ, ∑ im : Fin s × Fin M_gen, (ξ κ - z im.1)⁻¹ ^ (im.2.1 + 1) * v (e im) = 0 := by
      intro κ
      have hκ := congrFun hv κ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A', Matrix.submatrix_apply,
        id_eq, Pi.zero_apply] at hκ
      rw [← hκ]; refine Fintype.sum_equiv e _ _ fun im => by simp [hA_eq, e.symm_apply_apply]
    have hc0 := confluent_cauchy_col_inj s M_gen hs hM z ξ hz hξ hdisj (fun im => v (e im)) hv'
    funext idx; simpa [e.apply_symm_apply] using congrFun hc0 (e.symm idx)
  have hbij : Function.Bijective (Matrix.mulVecLin A') :=
    ⟨hmulVec_inj, (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin A')).mp hmulVec_inj⟩
  let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin A') hbij
  let B' : Matrix (Fin (s * M_gen)) (Fin (s * M_gen)) K := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hBA' : ∀ i j : Fin (s * M_gen), (B' * A') i j = (1 : Matrix _ _ K) i j := by
    intro i j
    have hv := congrFun (eqv.symm_apply_apply (Pi.single j (1 : K))) i
    have hmul : (B' * A').mulVec (Pi.single j (1 : K)) i = (B' * A') i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul2 : (B' * A').mulVec (Pi.single j (1 : K)) i = (eqv.symm (eqv (Pi.single j (1 : K)))) i := by
      rw [← Matrix.mulVec_mulVec]
      have hB : B'.mulVec = eqv.symm := funext fun w => by
        have := congrArg (fun f : (Fin (s * M_gen) → K) →ₗ[K] _ => f w)
          (Matrix.toLin'_toMatrix' eqv.symm.toLinearMap)
        simp only [Matrix.toLin'_apply] at this
        exact this
      rw [show A'.mulVec = eqv from rfl, hB]
    rw [← hmul, hmul2, hv]; simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨fun a κ => B' (e a) κ, fun a b => ?_⟩
  have h1 := hBA' (e a) (e b)
  simp only [Matrix.mul_apply, Matrix.one_apply, A', Matrix.submatrix_apply, id_eq, e.symm_apply_apply] at h1
  convert h1 using 1
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, show e a ≠ e b from fun h => hab (e.injective h)]

private def killTerms {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K) :
    List α → List (K × List α)
  | [] => [(1, [])]
  | a :: rest =>
    (killTerms M' rest).flatMap fun p =>
      (p.1, a :: p.2) ::
        (List.finRange p.2.length).map fun j =>
          (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)), p.2.eraseIdx j.1)

private lemma killTerms_len_parity {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K) :
    ∀ (l : List α) (p : K × List α), p ∈ killTerms M' l →
      p.2.length ≤ l.length ∧ p.2.length % 2 = l.length % 2 := by
  intro l; induction l with
  | nil => intro p hp; simp only [killTerms, List.mem_singleton] at hp; subst hp; simp
  | cons a rest ih =>
    intro p hp
    simp only [killTerms, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨q, hq, hpq⟩ := hp; obtain ⟨hq_len, hq_par⟩ := ih q hq
    rcases hpq with rfl | ⟨j, rfl⟩
    · simp only [List.length_cons]; omega
    · have hj : j.1 < q.2.length := j.2
      simp only [List.length_eraseIdx, if_pos hj, List.length_cons]; omega

private def evalKill {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K) (l v : List α) : K :=
  ((killTerms M' l).map fun p => p.1 * pfaffianList M' (p.2.map Sum.inl ++ v.map Sum.inr)).sum

private lemma pfaffianList_cons_append {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0)
    (a : α) (S v : List α) :
    pfaffianList M' ((a :: S).map Sum.inl ++ v.map Sum.inr) -
      ∑ j : Fin S.length,
        (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (S.get j)) *
          pfaffianList M' ((S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) =
      ∑ k : Fin v.length,
        (-1 : K) ^ (S.length + k.1) * (if a = v.get k then 1 else 0) *
          pfaffianList M' (S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
  cases htail : S.map Sum.inl ++ v.map Sum.inr with
  | nil =>
    have hS : S = [] := by cases S with | nil => rfl | cons _ _ => simp at htail
    have hv : v = [] := by cases v with | nil => rfl | cons _ _ => simp [hS] at htail
    subst hS; subst hv; simp [pfaffianList]
  | cons b rest =>
    have hcons : (a :: S).map Sum.inl ++ v.map Sum.inr = Sum.inl a :: b :: rest := by simp [← htail]
    rw [hcons, pfaffianList]
    have hlen : (b :: rest).length = S.length + v.length := by
      rw [← htail, List.length_append, List.length_map, List.length_map]
    let e : Fin (S.length + v.length) ≃ Fin (b :: rest).length := finCongr hlen.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hcongr : ∀ (l₁ l₂ : List (α ⊕ α)) (_ : l₁ = l₂) (i₁ i₂ : ℕ)
        (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length), i₁ = i₂ → l₁[i₁] = l₂[i₂] := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    have hleft :
        (∑ j : Fin S.length, (-1 : K) ^ (e (Fin.castAdd v.length j)).1 *
            M' (Sum.inl a) ((b :: rest).get (e (Fin.castAdd v.length j))) *
            pfaffianList M' ((b :: rest).eraseIdx (e (Fin.castAdd v.length j)).1)) =
        ∑ j : Fin S.length, (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (S.get j)) *
            pfaffianList M' ((S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : (e (Fin.castAdd v.length j)).1 = j.1 := rfl
      have hget : (b :: rest).get (e (Fin.castAdd v.length j)) = Sum.inl (S.get j) := by
        rw [List.get_eq_getElem, hcongr (b :: rest) (S.map Sum.inl ++ v.map Sum.inr) htail.symm
          (e (Fin.castAdd v.length j)).1 j.1 (e (Fin.castAdd v.length j)).2
          (by rw [List.length_append, List.length_map]; omega) hidx,
          List.getElem_append_left (by simp [j.2]), List.getElem_map, List.get_eq_getElem]
      have herase : (b :: rest).eraseIdx j.1 = (S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr := by
        rw [← htail, List.eraseIdx_append_of_lt_length (by simp [j.2]), List.eraseIdx_map]
      rw [hget, hidx, herase]
    have hright :
        (∑ k : Fin v.length, (-1 : K) ^ (e (Fin.natAdd S.length k)).1 *
            M' (Sum.inl a) ((b :: rest).get (e (Fin.natAdd S.length k))) *
            pfaffianList M' ((b :: rest).eraseIdx (e (Fin.natAdd S.length k)).1)) =
        ∑ k : Fin v.length, (-1 : K) ^ (S.length + k.1) * (if a = v.get k then 1 else 0) *
            pfaffianList M' (S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : (e (Fin.natAdd S.length k)).1 = S.length + k.1 := rfl
      have hget : (b :: rest).get (e (Fin.natAdd S.length k)) = Sum.inr (v.get k) := by
        rw [List.get_eq_getElem, hcongr (b :: rest) (S.map Sum.inl ++ v.map Sum.inr) htail.symm
          (e (Fin.natAdd S.length k)).1 (S.length + k.1) (e (Fin.natAdd S.length k)).2
          (by rw [List.length_append, List.length_map, List.length_map]; omega) hidx,
          List.getElem_append_right (by simp)]
        simp [List.get_eq_getElem]
      have herase : (b :: rest).eraseIdx (S.length + k.1) =
          S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr := by
        rw [← htail, List.eraseIdx_append_of_length_le (by simp)]; simp [List.eraseIdx_map]
      rw [hget, hidx, herase, hdiag]
    rw [hleft, hright, add_sub_cancel_left]

private lemma evalKill_cons {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0)
    (a : α) (rest v : List α) :
    evalKill M' (a :: rest) v =
      ∑ k : Fin v.length, (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
        evalKill M' rest (v.eraseIdx k.1) := by
  unfold evalKill
  have hsum_flatMap : ∀ {β : Type} (L : List β) (f : β → List K),
      (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
    intro β L f; induction L with | nil => simp | cons x xs ih => simp [ih]
  simp only [killTerms, List.map_flatMap]; rw [hsum_flatMap]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  have hcongr :
      (killTerms M' rest).map (fun p =>
        p.1 * pfaffianList M' (Sum.inl a :: p.2.map Sum.inl ++ v.map Sum.inr) +
          ((List.finRange p.2.length).map fun j =>
            (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j))) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)).sum) =
      (killTerms M' rest).map (fun p =>
        ∑ k : Fin v.length, (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
            (p.1 * pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr))) := by
    refine List.map_congr_left fun p hp => ?_
    have hpar := (killTerms_len_parity M' rest p hp).2
    have hsign : ∀ k : ℕ, (-1 : K) ^ (p.2.length + k) = (-1 : K) ^ (rest.length + k) := fun k => by
      have h1 : (-1 : K) ^ p.2.length = (-1 : K) ^ rest.length := by
        rw [← Nat.div_add_mod p.2.length 2, ← Nat.div_add_mod rest.length 2, hpar]; simp [pow_add, pow_mul]
      rw [pow_add, pow_add, h1]
    have hlist_sum : ((List.finRange p.2.length).map fun j =>
          (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j))) *
            pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)).sum =
        - p.1 * ∑ j : Fin p.2.length, (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
            pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) := by
      rw [← Fin.sum_univ_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hstep := pfaffianList_cons_append M' hdiag a p.2 v
    simp only [List.map_cons] at hstep
    rw [hlist_sum]
    calc p.1 * pfaffianList M' (Sum.inl a :: p.2.map Sum.inl ++ v.map Sum.inr) +
            -p.1 * ∑ j : Fin p.2.length, (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)
        = p.1 * (pfaffianList M' (Sum.inl a :: p.2.map Sum.inl ++ v.map Sum.inr) -
            ∑ j : Fin p.2.length, (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)) := by ring
      _ = p.1 * ∑ k : Fin v.length, (-1 : K) ^ (p.2.length + k.1) * (if a = v.get k then 1 else 0) *
            pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by rw [hstep]
      _ = ∑ k : Fin v.length, (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
            (p.1 * pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hsign]; ring
  rw [hcongr]
  have hswap : ∀ (L : List (K × List α)) (F : (K × List α) → Fin v.length → K),
      (L.map fun p => ∑ k : Fin v.length, F p k).sum =
        ∑ k : Fin v.length, (L.map fun p => F p k).sum := by
    intro L F; induction L with | nil => simp | cons x xs ih => simp [ih, Finset.sum_add_distrib]
  have hpull : ∀ (L : List (K × List α)) (c : K) (g : K × List α → K),
      (L.map fun p => c * g p).sum = c * (L.map g).sum := by
    intro L c g; induction L with | nil => simp | cons x xs ih => simp [ih, mul_add]
  rw [hswap]; exact Finset.sum_congr rfl fun k _ => hpull (killTerms M' rest) _ _

private lemma evalKill_eq_zero_of_not_subset {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0) :
    ∀ (l v : List α), (∃ a ∈ l, a ∉ v) → evalKill M' l v = 0 := by
  intro l; induction l with
  | nil => intro _ ⟨_, ha, _⟩; simp at ha
  | cons a rest ih =>
    intro v ⟨x, hx, hxv⟩
    rw [evalKill_cons M' hdiag]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hak : a = v.get k
    · have hx_rest : x ∈ rest := by
        simp only [List.mem_cons] at hx; rcases hx with rfl | h
        · exact (hxv (hak ▸ List.get_mem v k)).elim
        · exact h
      rw [ih (v.eraseIdx k.1) ⟨x, hx_rest, fun h => hxv (List.mem_of_mem_eraseIdx h)⟩, mul_zero]
    · rw [if_neg hak, mul_zero, zero_mul]

private lemma evalKill_diag {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0) :
    ∀ (v : List α), v.Nodup → evalKill M' v v = (-1 : K) ^ (v.length * (v.length - 1) / 2) := by
  intro v; induction v with
  | nil => intro _; simp [evalKill, killTerms, pfaffianList]
  | cons a rest ih =>
    intro hnd; rw [List.nodup_cons] at hnd; rw [evalKill_cons M' hdiag]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ rest.length⟩]
    · simp only [List.get_eq_getElem, List.getElem_cons_zero, ↓reduceIte, mul_one,
        List.eraseIdx_zero, List.tail_cons, add_zero]
      rw [ih hnd.2, ← pow_add]; congr 1
      cases hlen : rest.length with
      | zero => simp [List.length_cons, hlen]
      | succ n =>
        have h2 : 2 ∣ (n + 1) * n := by
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        have h3 : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
        have h2e : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' h2
        have h3e : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) := Nat.mul_div_cancel' h3
        simp only [List.length_cons, hlen, Nat.add_sub_cancel]
        change n + 1 + (n + 1) * n / 2 = (n + 2) * (n + 1) / 2
        nlinarith
    · intro k _ hk0
      cases hk : k.1 with
      | zero => exact (hk0 (Fin.ext hk)).elim
      | succ j =>
        have hne : a ≠ (a :: rest).get k := fun heq => hnd.1 (heq ▸ by simp [List.get_eq_getElem, hk])
        rw [if_neg hne, mul_zero, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma upper_tri_solve {α K : Type} [Field K] [Fintype α]
    (E : Finset α → Finset α → K)
    (hsub : ∀ S V : Finset α, ¬ (S ⊆ V) → E S V = 0)
    (hdiag : ∀ V : Finset α, E V V ≠ 0) (N_max : ℕ) (f : Finset α → K) :
    ∃ γ : Finset α → K,
      (∀ S : Finset α, γ S ≠ 0 → S.card ≤ N_max ∧ S.card % 2 = 0) ∧
      ∀ V : Finset α, V.card ≤ N_max → V.card % 2 = 0 →
        f V = ∑ S : Finset α, γ S * E S V := by
  have hrec : ∀ k : ℕ, ∃ γ : Finset α → K,
      (∀ S : Finset α, γ S ≠ 0 → S.card < k ∧ S.card ≤ N_max ∧ S.card % 2 = 0) ∧
      (∀ V : Finset α, V.card < k → V.card ≤ N_max → V.card % 2 = 0 →
        f V = ∑ S : Finset α, γ S * E S V) := by
    intro k; induction k with
    | zero => exact ⟨fun _ => 0, fun _ h => (h rfl).elim, fun _ hlt => by omega⟩
    | succ k ih =>
      obtain ⟨γ₀, hγ₀_supp, hγ₀_eq⟩ := ih
      let γ : Finset α → K := fun S =>
        if S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0 then
          (f S - ∑ T : Finset α, γ₀ T * E T S) * (E S S)⁻¹
        else γ₀ S
      refine ⟨γ, fun S hS => ?_, fun V hVlt hVN hVpar => ?_⟩
      · by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
        · omega
        · simp only [γ, if_neg hcond] at hS; obtain ⟨h1, h2, h3⟩ := hγ₀_supp S hS; omega
      · rcases lt_or_eq_of_le (show V.card ≤ k by omega) with hlt | heq
        · rw [hγ₀_eq V hlt hVN hVpar]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
          · rw [hsub S V (fun hSV => by have := Finset.card_le_card hSV; omega), mul_zero, mul_zero]
          · simp [γ, if_neg hcond]
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ V)]
          have hother : ∑ S ∈ Finset.univ.erase V, γ S * E S V = ∑ S : Finset α, γ₀ S * E S V := by
            have hγ₀V : γ₀ V = 0 := by by_contra hne; have := (hγ₀_supp V hne).1; omega
            rw [← Finset.add_sum_erase Finset.univ (fun S => γ₀ S * E S V) (Finset.mem_univ V),
              hγ₀V, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun S hS => ?_
            by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
            · rw [hsub S V (fun hSV => (Finset.ne_of_mem_erase hS) (Finset.eq_of_subset_of_card_le hSV (by omega))),
                mul_zero, mul_zero]
            · simp [γ, if_neg hcond]
          rw [hother]
          simp only [γ, if_pos (⟨heq, hVN, hVpar⟩ : V.card = k ∧ V.card ≤ N_max ∧ V.card % 2 = 0)]
          rw [mul_assoc, inv_mul_cancel₀ (hdiag V), mul_one, sub_add_cancel]
  obtain ⟨γ, hsupp, heq⟩ := hrec (N_max + 1)
  exact ⟨γ, fun S hS => ⟨(hsupp S hS).2.1, (hsupp S hS).2.2⟩, fun V hVN hVpar => heq V (by omega) hVN hVpar⟩

private lemma pfaffianList_map_pullback {α β K : Type} [Field K]
    (g : α → β) (M : β → β → K) :
    ∀ (l : List α), pfaffianList (fun x y => M (g x) (g y)) l = pfaffianList M (l.map g) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [pfaffianList]
    | cons a l1 =>
      cases l1 with
      | nil => simp [pfaffianList]
      | cons b rest =>
        simp only [List.map_cons, pfaffianList]
        let e0 : Fin (b :: rest).length ≃ Fin (g b :: rest.map g).length := finCongr (by simp)
        conv_rhs => rw [← Equiv.sum_comp e0]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlen_lt : ((b :: rest).eraseIdx j.1).length < n := by
          have hj := j.2; simp only [List.length_cons] at hn hj
          simp only [List.length_eraseIdx, List.length_cons, if_pos hj]; omega
        have hget : (g b :: rest.map g).get (e0 j) = g ((b :: rest).get j) := by
          change ((b :: rest).map g).get (finCongr (List.length_map g).symm j) = g ((b :: rest).get j)
          simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, List.getElem_map]
        have her : (g b :: rest.map g).eraseIdx (e0 j).1 = ((b :: rest).eraseIdx j.1).map g :=
          List.eraseIdx_map g (b :: rest) j.1
        rw [hget, her, ih _ hlen_lt _ rfl]; rfl

private lemma pfaffian_lifted_expand {K : Type} [Field K]
    (s M_gen : ℕ) (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (B : (Fin s × Fin M_gen) → Fin (s * M_gen) → K)
    (hBA : ∀ a b : Fin s × Fin M_gen,
      ∑ κ : Fin (s * M_gen), B a κ * cauchyKernel (ξ κ) (z b.1) 0 b.2.1 = if a = b then 1 else 0)
    (M' : ((Fin s × Fin M_gen) ⊕ (Fin s × Fin M_gen)) →
          ((Fin s × Fin M_gen) ⊕ (Fin s × Fin M_gen)) → K)
    (hM'_ll : ∀ a b, M' (Sum.inl a) (Sum.inl b) =
      ∑ κ₁ : Fin (s * M_gen), ∑ κ₂ : Fin (s * M_gen),
        B a κ₁ * B b κ₂ * cauchyPairEntry (Fin.append z ξ) (Fin.natAdd s κ₁, 0) (Fin.natAdd s κ₂, 0))
    (hM'_lr : ∀ a b, M' (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0)
    (hM'_rl : ∀ b a, M' (Sum.inr b) (Sum.inl a) = if a = b then -1 else 0)
    (hM'_rr : ∀ a b, M' (Sum.inr a) (Sum.inr b) =
      cauchyPairEntry (Fin.append z ξ) (Fin.castAdd (s * M_gen) a.1, a.2.1)
        (Fin.castAdd (s * M_gen) b.1, b.2.1))
    (S : List (Fin s × Fin M_gen)) :
    ∃ β : Finset (Fin (s * M_gen)) → K,
      (∀ T, β T ≠ 0 → T.card = S.length) ∧
      ∀ v : List (Fin s × Fin M_gen),
        pfaffianList M' (S.map Sum.inl ++ v.map Sum.inr) =
          ∑ T : Finset (Fin (s * M_gen)), β T *
            pfaffianList (cauchyPairEntry (Fin.append z ξ))
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                v.map fun b => (Fin.castAdd (s * M_gen) b.1, b.2.1)) := by
  let ν := s * M_gen
  let zAll : Fin (s + ν) → K := Fin.append z ξ
  let P0 := cauchyPairEntry zAll
  have hP0_self : ∀ x, P0 x x = 0 := cauchyPairEntry_self zAll
  have hP0_skew : ∀ x y, P0 y x = - P0 x y := cauchyPairEntry_skew zAll
  let fPermSign : (Fin S.length → Fin ν) → K := fun f =>
    if h : Function.Injective f then
      let T : Finset (Fin ν) := Finset.univ.image f
      have hcard : (T.sort (· ≤ ·)).length = S.length := by
        rw [Finset.length_sort, Finset.card_image_of_injective _ h, Finset.card_fin]
      let g : Fin S.length → Fin ν := fun i => (T.sort (· ≤ ·)).get (finCongr hcard.symm i)
      have hg_bij : Function.Bijective (fun i : Fin S.length =>
          (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : T)) :=
        ⟨fun i j hij => h (congrArg Subtype.val hij), fun ⟨y, hy⟩ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
      have hg_inj : Function.Injective g := fun i j hij =>
        (finCongr hcard.symm).injective ((List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _)) hij)
      have hg_mem : ∀ i, g i ∈ T := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      have hg_bij2 : Function.Bijective (fun i : Fin S.length => (⟨g i, hg_mem i⟩ : T)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i j hij => hg_inj (congrArg Subtype.val hij), by
            rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ h, Finset.card_fin]⟩
      let σ : Equiv.Perm (Fin S.length) :=
        (Equiv.ofBijective _ hg_bij).trans (Equiv.ofBijective _ hg_bij2).symm
      (Equiv.Perm.sign σ : K)
    else 0
  let β : Finset (Fin ν) → K := fun T =>
    ∑ f : Fin S.length → Fin ν,
      if Finset.univ.image f = T ∧ Function.Injective f then
        (∏ i : Fin S.length, B (S.get i) (f i)) * fPermSign f
      else 0
  refine ⟨β, ?_, ?_⟩
  · intro T hT; by_contra hne; apply hT
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg]; rintro ⟨rfl, hinj⟩
    exact hne (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin])
  · intro v
    let β0 := Fin (s + ν) × Fin (M_gen + 1)
    let emb : β0 → Fin (s + ν) × ℕ := fun x => (x.1, x.2.1)
    let M0 : β0 → β0 → K := fun x y => P0 (emb x) (emb y)
    let Llen := S.length + v.length
    let c : Fin Llen → β0 → K := fun idx x =>
      Fin.addCases (m := S.length) (n := v.length)
        (fun i => if h : ∃ κ : Fin ν, x = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) then B (S.get i) h.choose else 0)
        (fun j => if x = (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩) then 1 else 0)
        idx
    have hsum_c : ∀ i j : Fin Llen,
        ∑ a : β0, ∑ b : β0, c i a * c j b * M0 a b =
          M' ((S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) i))
             ((S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) j)) := by
      have hleft_sum : ∀ (i : Fin S.length) (F : β0 → K),
          ∑ a : β0, c (Fin.castAdd v.length i) a * F a =
            ∑ κ : Fin ν, B (S.get i) κ * F (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := by
        intro i F
        let g0 : Fin ν → β0 := fun κ => (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩)
        have hg0_inj : Function.Injective g0 := fun κ₁ κ₂ h => by
          have := congrArg (fun p : β0 => p.1.1) h; simp only [g0, Fin.val_natAdd] at this; exact Fin.ext (by omega)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g0))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hg0_inj h)]
          refine Finset.sum_congr rfl fun κ _ => ?_
          have hex : ∃ κ' : Fin ν, g0 κ = (Fin.natAdd s κ', ⟨0, Nat.zero_lt_succ M_gen⟩) := ⟨κ, rfl⟩
          simp only [c, Fin.addCases_left, dif_pos hex, hg0_inj hex.choose_spec.symm, g0]
        · intro a _ ha
          have hno : ¬ ∃ κ : Fin ν, a = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := by
            rintro ⟨κ, rfl⟩; exact ha (Finset.mem_image_of_mem g0 (Finset.mem_univ κ))
          simp only [c, Fin.addCases_left, dif_neg hno, zero_mul]
      have hright_sum : ∀ (j : Fin v.length) (F : β0 → K),
          ∑ a : β0, c (Fin.natAdd S.length j) a * F a =
            F (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩) := fun j F => by
        rw [Finset.sum_eq_single (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩)]
        · simp [c]
        · intro a _ hne; simp only [c, Fin.addCases_right, if_neg hne, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hget_l : ∀ i : Fin S.length,
          (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp) (Fin.castAdd v.length i)) = Sum.inl (S.get i) := fun i => by
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        rw [List.getElem_append_left (by simp [i.2])]; simp
      have hget_r : ∀ j : Fin v.length,
          (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp) (Fin.natAdd S.length j)) = Sum.inr (v.get j) := fun j => by
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [List.getElem_append_right (by simp)]; simp
      have hP0_lr : ∀ (κ : Fin ν) (b : Fin s × Fin M_gen),
          P0 (Fin.natAdd s κ, 0) (Fin.castAdd ν b.1, b.2.1) = cauchyKernel (ξ κ) (z b.1) 0 b.2.1 := fun κ b => by
        have hne : Fin.natAdd s κ ≠ Fin.castAdd ν b.1 := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [P0, cauchyPairEntry, hne, zAll, Fin.append_right, Fin.append_left]
      intro i j
      refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ i
      · intro i₁; refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ j
        · intro j₁; rw [hget_l, hget_l, hM'_ll]
          conv_lhs => arg 2; ext a; simp only [mul_assoc]; rw [← Finset.mul_sum]
          rw [hleft_sum i₁]; refine Finset.sum_congr rfl fun κ₁ _ => ?_
          rw [hleft_sum j₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun κ₂ _ => by simp only [M0, emb]; ring
        · intro j₂; rw [hget_l, hget_r, hM'_lr]
          conv_lhs => arg 2; ext a; simp only [mul_assoc]; rw [← Finset.mul_sum]
          rw [hleft_sum i₁]; simp only [hright_sum j₂, M0, emb, hP0_lr]; exact hBA (S.get i₁) (v.get j₂)
      · intro i₂; refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ j
        · intro j₁; rw [hget_r, hget_l, hM'_rl]
          conv_lhs => arg 2; ext a; simp only [mul_assoc]; rw [← Finset.mul_sum]
          rw [hright_sum i₂, hleft_sum j₁]; simp only [M0, emb]
          have hflip : ∀ κ : Fin ν, P0 (Fin.castAdd ν (v.get i₂).1, (v.get i₂).2.1) (Fin.natAdd s κ, 0) =
              - cauchyKernel (ξ κ) (z (v.get i₂).1) 0 (v.get i₂).2.1 := fun κ => by rw [hP0_skew, hP0_lr]
          simp only [hflip, mul_neg, Finset.sum_neg_distrib]; rw [hBA (S.get j₁) (v.get i₂)]; split_ifs <;> ring
        · intro j₂; rw [hget_r, hget_r, hM'_rr]
          conv_lhs => arg 2; ext a; simp only [mul_assoc]; rw [← Finset.mul_sum]
          rw [hright_sum i₂, hright_sum j₂]
    have hpf_eq : pfaffianList M' (S.map Sum.inl ++ v.map Sum.inr) =
        pfaffianList (fun i j : Fin Llen => ∑ a : β0, ∑ b : β0, c i a * c j b * M0 a b) (List.finRange Llen) := by
      have hmap : S.map Sum.inl ++ v.map Sum.inr = (List.finRange Llen).map
          (fun i => (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) i)) := by
        apply List.ext_getElem; · simp [Llen]
        · intro n _ _; simp [List.get_eq_getElem]
      conv_lhs => rw [hmap]
      rw [← pfaffianList_map_pullback]; congr 1; funext i j; exact (hsum_c i j).symm
    rw [hpf_eq, local_conc_step1.2.2.2.1 M0 Llen c]
    let rTarget : Fin v.length → β0 := fun j =>
      (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩)
    let liftF : (Fin S.length → Fin ν) → (Fin Llen → β0) := fun fL =>
      Fin.addCases (m := S.length) (n := v.length)
        (fun i => (Fin.natAdd s (fL i), ⟨0, Nat.zero_lt_succ M_gen⟩)) rTarget
    have hlift_inj : Function.Injective liftF := fun f₁ f₂ heq => funext fun i => by
      have hi := congrFun heq (Fin.castAdd v.length i); simp only [liftF, Fin.addCases_left] at hi
      have hv := congrArg (fun p : β0 => p.1.1) hi; simp only [Fin.val_natAdd] at hv; exact Fin.ext (by omega)
    have hprod_collapse :
        ∑ f : Fin Llen → β0, (∏ i : Fin Llen, c i (f i)) * pfaffianList M0 (List.ofFn f) =
        ∑ fL : Fin S.length → Fin ν,
          (∏ i : Fin S.length, B (S.get i) (fL i)) * pfaffianList M0 (List.ofFn (liftF fL)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftF))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun fL _ => ?_; congr 1; rw [Fin.prod_univ_add]
        have hL : ∀ i : Fin S.length, c (Fin.castAdd v.length i) (liftF fL (Fin.castAdd v.length i)) = B (S.get i) (fL i) := fun i => by
          have hex : ∃ κ : Fin ν, ((Fin.natAdd s (fL i), ⟨0, Nat.zero_lt_succ M_gen⟩) : β0) =
              (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := ⟨fL i, rfl⟩
          have hch : hex.choose = fL i := by
            have := congrArg (fun p : β0 => p.1.1) hex.choose_spec; simp only [Fin.val_natAdd] at this; exact Fin.ext (by omega)
          simp only [c, liftF, Fin.addCases_left, dif_pos hex, hch]
        have hR : ∀ j : Fin v.length, c (Fin.natAdd S.length j) (liftF fL (Fin.natAdd S.length j)) = 1 :=
          fun j => by simp [c, liftF, rTarget]
        simp [hL, hR]
      · intro f _ hf
        suffices h0 : ∏ i : Fin Llen, c i (f i) = 0 by rw [h0, zero_mul]
        by_contra hne
        have hne' : ∀ i : Fin Llen, c i (f i) ≠ 0 := fun i hci => hne (Finset.prod_eq_zero (Finset.mem_univ i) hci)
        have hL : ∀ i : Fin S.length, ∃ κ : Fin ν, f (Fin.castAdd v.length i) = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := fun i => by
          have hi := hne' (Fin.castAdd v.length i); simp only [c, Fin.addCases_left] at hi
          by_contra hno; rw [dif_neg hno] at hi; exact hi rfl
        have hR : ∀ j : Fin v.length, f (Fin.natAdd S.length j) = rTarget j := fun j => by
          have hj := hne' (Fin.natAdd S.length j); simp only [c, Fin.addCases_right] at hj
          by_contra hno; rw [if_neg hno] at hj; exact hj rfl
        apply hf; refine Finset.mem_image.mpr ⟨fun i => (hL i).choose, Finset.mem_univ _, funext fun idx => ?_⟩
        refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ idx
        · intro i; simp only [liftF, Fin.addCases_left]; exact (hL i).choose_spec.symm
        · intro j; simp only [liftF, Fin.addCases_right]; exact (hR j).symm
    rw [hprod_collapse]
    have hterm_sort : ∀ fL : Fin S.length → Fin ν,
        pfaffianList M0 (List.ofFn (liftF fL)) =
          if Function.Injective fL then
            fPermSign fL * pfaffianList P0
              ((((Finset.univ.image fL).sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                v.map fun b => (Fin.castAdd ν b.1, b.2.1))
          else 0 := by
      intro fL
      rw [pfaffianList_map_pullback emb P0, List.map_ofFn]
      by_cases hinj : Function.Injective fL
      · rw [if_pos hinj]
        let T : Finset (Fin ν) := Finset.univ.image fL
        have hcard : (T.sort (· ≤ ·)).length = S.length := by
          rw [Finset.length_sort, Finset.card_image_of_injective _ hinj, Finset.card_fin]
        let g : Fin S.length → Fin ν := fun i => (T.sort (· ≤ ·)).get (finCongr hcard.symm i)
        have hg_inj : Function.Injective g := fun i j hij =>
          (finCongr hcard.symm).injective ((List.nodup_iff_injective_get.mp (Finset.sort_nodup _ _)) hij)
        have hg_mem : ∀ i, g i ∈ T := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
        have hbij1 : Function.Bijective (fun i : Fin S.length => (⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩ : T)) :=
          ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun ⟨y, hy⟩ => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
        have hbij2 : Function.Bijective (fun i : Fin S.length => (⟨g i, hg_mem i⟩ : T)) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => hg_inj (congrArg Subtype.val hij), by
              rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        let σ : Equiv.Perm (Fin S.length) := (Equiv.ofBijective _ hbij1).trans (Equiv.ofBijective _ hbij2).symm
        have hfL_eq : ∀ i, fL i = g (σ i) := by
          intro i
          have h1 : (⟨g (σ i), hg_mem (σ i)⟩ : T) =
              ⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩ :=
            (Equiv.ofBijective _ hbij2).apply_symm_apply _
          exact (congrArg Subtype.val h1).symm
        let σFull : Equiv.Perm (Fin Llen) :=
          finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin v.length))).trans finSumFinEquiv)
        let baseVec : Fin Llen → Fin (s + ν) × ℕ :=
          Fin.addCases (m := S.length) (n := v.length)
            (fun i => (Fin.natAdd s (g i), 0)) (fun j => (Fin.castAdd ν (v.get j).1, (v.get j).2.1))
        have hcomp : emb ∘ liftF fL = baseVec ∘ σFull := funext fun idx => by
          refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ idx
          · intro i
            have hσ : σFull (Fin.castAdd v.length i) = Fin.castAdd v.length (σ i) := by
              dsimp only [σFull, Llen]; rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]; simp
            simp only [Function.comp_apply, hσ, liftF, emb, baseVec, Fin.addCases_left, hfL_eq i]
          · intro j
            have hσ : σFull (Fin.natAdd S.length j) = Fin.natAdd S.length j := by
              dsimp only [σFull, Llen]; rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]; simp
            simp only [Function.comp_apply, hσ, liftF, emb, rTarget, baseVec, Fin.addCases_right]
        have hsign_full : Equiv.Perm.sign σFull = Equiv.Perm.sign σ := by
          have h1 : σFull = Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ 1) := by ext idx; rfl
          rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
        have hbase_list : List.ofFn baseVec =
            ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++ v.map fun b => (Fin.castAdd ν b.1, b.2.1) := by
          apply List.ext_getElem; · simp [Llen, hcard]
          · intro n hn1 _; simp only [List.getElem_ofFn]; have hnL : n < Llen := by simpa [Llen] using hn1
            by_cases hlt : n < S.length
            · rw [show (⟨n, hnL⟩ : Fin Llen) = Fin.castAdd v.length ⟨n, hlt⟩ from Fin.ext rfl]
              simp only [baseVec, Fin.addCases_left]; rw [List.getElem_append_left (by simp [hcard, hlt])]
              simp [g, List.get_eq_getElem]
            · have hlt2 : n - S.length < v.length := by simp [Llen] at hnL; omega
              rw [show (⟨n, hnL⟩ : Fin Llen) = Fin.natAdd S.length ⟨n - S.length, hlt2⟩ from Fin.ext (by simp; omega)]
              simp only [baseVec, Fin.addCases_right]; rw [List.getElem_append_right (by simp [hcard]; omega)]
              simp [hcard, List.get_eq_getElem]
        rw [hcomp, local_conc_step1.2.2.2.2.2.2 P0 hP0_skew baseVec σFull, hsign_full, hbase_list]
        simp only [fPermSign, dif_pos hinj]; rfl
      · rw [if_neg hinj]
        have hdup : ∃ i j : Fin S.length, i ≠ j ∧ fL i = fL j := by
          by_contra hall; push Not at hall
          exact hinj fun i j hij => by_contra fun hne => hall i j hne hij
        obtain ⟨i, j, hij, heq⟩ := hdup
        refine local_conc_step1.2.2.2.2.2.1 P0 hP0_self hP0_skew (emb ∘ liftF fL)
          (i := Fin.castAdd v.length i) (j := Fin.castAdd v.length j)
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) (by simp [liftF, emb, heq])
    simp_rw [hterm_sort]
    symm
    dsimp only [β]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun fL _ => ?_
    rw [Finset.sum_eq_single (Finset.univ.image fL)]
    · by_cases hinj : Function.Injective fL
      · rw [if_pos ⟨rfl, hinj⟩, if_pos hinj, mul_assoc]
      · rw [if_neg (fun h => hinj h.2), if_neg hinj, zero_mul, mul_zero]
    · intro T _ hne; rw [if_neg (fun h => hne h.1.symm), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- **Part (10b-1):** Extended Pfaffian planting span vanishing on all off-energy `I` with
`∀ i, ∀ m ∈ I i, m < M_gen` and `∑ |I i| ≤ N_max`. -/
private lemma part10b_planting_span_ext
    (K : Type) [Field K] (s M_gen N_max : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M_gen) :
    let ν := s * M_gen
    ∀ (z : Fin s → K) (ξ : Fin ν → K),
      Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
      ∀ (h : Fin s → ℕ), (∀ i, h i % 2 = 0 ∧ h i < 2 * M_gen) →
        (∑ i : Fin s, Nat.sqrt (h i)) ≤ N_max →
        ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
          ∃ α : Finset (Fin ν) → K,
            (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_max ∧ T.card % 2 = 0) ∧
            ∀ (I : Fin s → Finset ℕ),
              (∀ i : Fin s, ∀ m ∈ I i, m < M_gen) →
              (∑ i : Fin s, (I i).card) ≤ N_max →
              (∑ T : Finset (Fin ν), α T *
                pfaffianList (cauchyPairEntry (Fin.append z ξ))
                  (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                    (List.finRange s).flatMap fun i =>
                      ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
              if hEq : ∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i then
                L (fun i => ⟨I i, hEq i⟩)
              else 0 := by
  intro ν z ξ hz hξ hdisj h hh hNmax L
  obtain ⟨B, hBA⟩ := confluent_cauchy_left_inv s M_gen hs hM z ξ hz hξ hdisj
  let α0 := Fin s × Fin M_gen
  let zAll : Fin (s + ν) → K := Fin.append z ξ
  let M' : (α0 ⊕ α0) → (α0 ⊕ α0) → K := fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b =>
      ∑ κ₁ : Fin ν, ∑ κ₂ : Fin ν,
        B a κ₁ * B b κ₂ * cauchyPairEntry zAll (Fin.natAdd s κ₁, 0) (Fin.natAdd s κ₂, 0)
    | Sum.inl a, Sum.inr b => if a = b then 1 else 0
    | Sum.inr b, Sum.inl a => if a = b then -1 else 0
    | Sum.inr a, Sum.inr b =>
      cauchyPairEntry zAll (Fin.castAdd ν a.1, a.2.1) (Fin.castAdd ν b.1, b.2.1)
  have hdiag : ∀ a b : α0, M' (Sum.inl a) (Sum.inr b) =
      @ite K (a = b) (Classical.propDecidable _) 1 0 := fun a b => by by_cases h : a = b <;> simp [M', h]
  let sortA : Finset α0 → List α0 := fun S =>
    (List.finRange s).flatMap fun i =>
      (((S.filter fun p => p.1 = i).image fun p => p.2.1).sort (· ≤ ·)).attach.map fun m =>
        (i, ⟨m.1, by
          have hm := (Finset.mem_sort (· ≤ ·)).mp m.2
          obtain ⟨p, _, hp_val⟩ := Finset.mem_image.mp hm; exact hp_val ▸ p.2.2⟩)
  have hsortA_mem : ∀ (S : Finset α0) (p : α0), p ∈ sortA S ↔ p ∈ S := by
    intro S ⟨i, m⟩
    simp only [sortA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨i', m', hm', hpair⟩
      have hi_eq : i' = i := congrArg Prod.fst hpair
      have hm_val : m' = m.1 := congrArg (fun p : α0 => p.2.1) hpair
      subst hi_eq
      obtain ⟨p, hp, hp_val⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hm')
      simp only [Finset.mem_filter] at hp
      have hp_eq : p = (i', m) := Prod.ext hp.2 (Fin.ext (hp_val.trans hm_val))
      exact hp_eq ▸ hp.1
    · intro hp
      exact ⟨i, m.1, (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨(i, m), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩), rfl⟩
  have hsortA_nodup : ∀ S : Finset α0, (sortA S).Nodup := fun S => by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => List.Nodup.map (fun ⟨_, _⟩ ⟨_, _⟩ hab => Subtype.ext (congrArg (fun p : α0 => p.2.1) hab))
        (List.nodup_attach.mpr (Finset.sort_nodup _ _)), ?_⟩
    refine (List.nodup_finRange s).imp_of_mem ?_
    intro i j _ _ hij p hp1 hp2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1; obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
    exact hij (congrArg Prod.fst h2).symm
  -- Embed arbitrary `I : Fin s → Finset ℕ` (bounded by `M_gen`) into `Finset α0`
  let toSetGen (I : Fin s → Finset ℕ) (hI : ∀ i, ∀ m ∈ I i, m < M_gen) : Finset α0 :=
    Finset.univ.biUnion fun i : Fin s => (I i).attach.image fun m => (i, ⟨m.1, hI i m.1 m.2⟩)
  have htoSetGen_filt : ∀ (I : Fin s → Finset ℕ) (hI : ∀ i, ∀ m ∈ I i, m < M_gen) (i : Fin s),
      ((toSetGen I hI).filter fun p => p.1 = i).image (fun p => p.2.1) = I i := by
    intro I hI i; ext m
    simp only [Finset.mem_image, Finset.mem_filter, toSetGen, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨⟨i', m'⟩, ⟨⟨j, a, ha, hpair⟩, hi'⟩, rfl⟩
      have h1 : j = i' := congrArg Prod.fst hpair
      have h2 : a = m'.1 := congrArg (fun p : α0 => p.2.1) hpair
      subst h1; subst hi'; exact h2 ▸ ha
    · intro hm; exact ⟨(i, ⟨m, hI i m hm⟩), ⟨⟨i, m, hm, rfl⟩, rfl⟩, rfl⟩
  have htoSetGen_card : ∀ (I : Fin s → Finset ℕ) (hI : ∀ i, ∀ m ∈ I i, m < M_gen),
      (toSetGen I hI).card = ∑ i : Fin s, (I i).card := by
    intro I hI
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ hab => Subtype.ext (congrArg (fun p : α0 => p.2.1) hab)),
        Finset.card_attach]
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hij (congrArg Prod.fst h2).symm
  have htoSetGen_list : ∀ (I : Fin s → Finset ℕ) (hI : ∀ i, ∀ m ∈ I i, m < M_gen),
      (sortA (toSetGen I hI)).map (fun b => (Fin.castAdd ν b.1, b.2.1)) =
        (List.finRange s).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m) := by
    intro I hI
    simp only [sortA, List.map_flatMap, List.map_map, Function.comp_def]
    refine List.flatMap_congr fun i _ => by rw [htoSetGen_filt I hI i]; exact List.attach_map_val
  -- Define target `f : Finset α0 → K` directly on `V : Finset α0`!
  let sliceV (V : Finset α0) (i : Fin s) : Finset ℕ := (V.filter fun p => p.1 = i).image fun p => p.2.1
  let f : Finset α0 → K := fun V =>
    if hEq : ∀ i : Fin s, (∑ m ∈ sliceV V i, (2 * m + 1)) = h i then
      L (fun i => ⟨sliceV V i, hEq i⟩)
    else 0
  let E : Finset α0 → Finset α0 → K := fun S V => evalKill M' (sortA S) (sortA V)
  have hE_sub : ∀ S V : Finset α0, ¬ (S ⊆ V) → E S V = 0 := fun S V hnot => by
    obtain ⟨p, hpS, hpV⟩ := Finset.not_subset.mp hnot
    exact evalKill_eq_zero_of_not_subset M' hdiag (sortA S) (sortA V)
      ⟨p, (hsortA_mem S p).mpr hpS, fun h => hpV ((hsortA_mem V p).mp h)⟩
  have hE_diag : ∀ V : Finset α0, E V V ≠ 0 := fun V => by
    rw [show E V V = evalKill M' (sortA V) (sortA V) from rfl, evalKill_diag M' hdiag _ (hsortA_nodup V)]
    exact pow_ne_zero _ (by norm_num)
  obtain ⟨γ, hγ_supp, hγ_eq⟩ := upper_tri_solve E hE_sub hE_diag N_max f
  have hexp : ∀ S_list : List α0,
      ∃ β : Finset (Fin ν) → K,
        (∀ T, β T ≠ 0 → T.card = S_list.length) ∧
        ∀ v : List α0,
          pfaffianList M' (S_list.map Sum.inl ++ v.map Sum.inr) =
            ∑ T : Finset (Fin ν), β T *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  v.map fun b => (Fin.castAdd ν b.1, b.2.1)) :=
    fun S_list => pfaffian_lifted_expand s M_gen z ξ B hBA M'
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) S_list
  let βOf : List α0 → Finset (Fin ν) → K := fun S_list => (hexp S_list).choose
  have hβOf_card : ∀ S_list T, βOf S_list T ≠ 0 → T.card = S_list.length := fun S_list => (hexp S_list).choose_spec.1
  have hβOf_eq : ∀ (S_list v : List α0), pfaffianList M' (S_list.map Sum.inl ++ v.map Sum.inr) =
      ∑ T : Finset (Fin ν), βOf S_list T *
        pfaffianList (cauchyPairEntry zAll)
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
            v.map fun b => (Fin.castAdd ν b.1, b.2.1)) := fun S_list => (hexp S_list).choose_spec.2
  let α : Finset (Fin ν) → K := fun T =>
    ∑ S : Finset α0, γ S * ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum
  have hα_supp : ∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_max ∧ T.card % 2 = 0 := by
    intro T hT
    have hexS : ∃ S : Finset α0, γ S * ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum ≠ 0 := by
      by_contra hall; push Not at hall; exact hT (Finset.sum_eq_zero fun S _ => hall S)
    obtain ⟨S, hS_ne⟩ := hexS
    have hexp_mem : ∃ p ∈ killTerms M' (sortA S), p.1 * βOf p.2 T ≠ 0 := by
      by_contra hall; push Not at hall
      exact (right_ne_zero_of_mul hS_ne) (List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hall p hp)
    obtain ⟨p, hp_mem, hp_ne⟩ := hexp_mem
    have hTcard := hβOf_card p.2 T (right_ne_zero_of_mul hp_ne)
    obtain ⟨hp_le, hp_par⟩ := killTerms_len_parity M' (sortA S) p hp_mem
    have hsort_len : (sortA S).length = S.card := by
      rw [← List.toFinset_card_of_nodup (hsortA_nodup S)]
      congr 1; ext x; simp [List.mem_toFinset, hsortA_mem]
    obtain ⟨hS_le, hS_par⟩ := hγ_supp S (left_ne_zero_of_mul hS_ne)
    omega
  refine ⟨α, hα_supp, ?_⟩
  intro I hI_lt hI_card
  let V := toSetGen I hI_lt
  have hV_card : V.card ≤ N_max := by rw [htoSetGen_card]; exact hI_card
  have hslice_eq : ∀ i, sliceV V i = I i := fun i => htoSetGen_filt I hI_lt i
  have hf_V : f V = if hEq : ∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i then L (fun i => ⟨I i, hEq i⟩) else 0 := by
    dsimp only [f]
    have hiff : (∀ i : Fin s, (∑ m ∈ sliceV V i, (2 * m + 1)) = h i) ↔
        (∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i) := by simp_rw [hslice_eq]
    by_cases hEq : ∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i
    · rw [dif_pos (hiff.mpr hEq), dif_pos hEq]
      congr 1; funext i; exact Subtype.ext (hslice_eq i)
    · rw [dif_neg (fun h' => hEq (hiff.mp h')), dif_neg hEq]
  rcases Nat.mod_two_eq_zero_or_one V.card with hpar | hpar
  · rw [← hf_V, hγ_eq V hV_card hpar]
    -- Expand `∑ S, γ S * evalKill M' (sortA S) (sortA V)` into `∑ T, α T * pfaffianList ...`
    have hkill_exp : ∀ S : Finset α0,
        evalKill M' (sortA S) (sortA V) =
          ∑ T : Finset (Fin ν), ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum *
            pfaffianList (cauchyPairEntry zAll)
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                (sortA V).map fun b => (Fin.castAdd ν b.1, b.2.1)) := by
      intro S; unfold evalKill
      have hswap : ∀ (L : List (K × List α0)),
          (L.map fun p => p.1 * pfaffianList M' (p.2.map Sum.inl ++ (sortA V).map Sum.inr)).sum =
            ∑ T : Finset (Fin ν), (L.map fun p => p.1 * βOf p.2 T).sum *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  (sortA V).map fun b => (Fin.castAdd ν b.1, b.2.1)) := by
        intro L; induction L with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons, ih, hβOf_eq p.2 (sortA V), Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => by ring
      exact hswap (killTerms M' (sortA S))
    symm
    calc ∑ S : Finset α0, γ S * E S V
        = ∑ S : Finset α0, γ S * ∑ T : Finset (Fin ν),
            ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  (sortA V).map fun b => (Fin.castAdd ν b.1, b.2.1)) :=
          Finset.sum_congr rfl fun S _ => by rw [show E S V = evalKill M' (sortA S) (sortA V) from rfl, hkill_exp S]
      _ = ∑ S : Finset α0, ∑ T : Finset (Fin ν),
            (γ S * ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum) *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  (sortA V).map fun b => (Fin.castAdd ν b.1, b.2.1)) :=
          Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin ν), α T *
            pfaffianList (cauchyPairEntry zAll)
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                (List.finRange s).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_mul, htoSetGen_list I hI_lt]
  · -- Odd `V.card`: BOTH sides vanish!
    have hnot_eq : ¬ (∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i) := by
      intro hEq
      have hmod : ∀ i : Fin s, (I i).card % 2 = 0 := fun i => by
        have h1 : ∑ m ∈ I i, (2 * m + 1) = 2 * (∑ m ∈ I i, m) + (I i).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
        have h2 := hEq i; have h3 := (hh i).1; omega
      have hsum_mod : (∑ i : Fin s, (I i).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod]; simp [hmod]
      rw [htoSetGen_card] at hpar; omega
    rw [dif_neg hnot_eq]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hα0 : α T = 0
    · rw [hα0, zero_mul]
    · have hTev := (hα_supp T hα0).2
      have hlen_I : ((List.finRange s).flatMap fun i =>
          ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)).length = ∑ i : Fin s, (I i).card := by
        rw [List.length_flatMap, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => by rw [List.length_map, Finset.length_sort]
      have hodd_len : (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
          (List.finRange s).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)).length % 2 = 1 := by
        rw [List.length_append, List.length_map, Finset.length_sort, hlen_I, ← htoSetGen_card I hI_lt]
        dsimp only [V] at hpar; omega
      rw [local_conc_step1.2.1 _ _ hodd_len, mul_zero]

/-- **Part (10b-2):** Exact global `H_seams` seam-energy forcing on arbitrary degree-`≤ g` graphs. -/
private lemma part10b_global_seam_forcing :
    ∀ (K : Type) [Field K] (numHost g s_vert M_gen N_max R : ℕ),
      1 ≤ g → 1 ≤ s_vert → 1 ≤ M_gen → 1 ≤ R →
    let s_cell : ℕ := s_vert + g
    let ν : ℕ := s_cell * M_gen
    ∀ (adj : Fin numHost → Fin numHost → Bool),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
      let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
      ∀ (seamAt : Fin numHost → Fin g → Option SeamIdx),
        (∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂) →
        (∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h) →
        (∀ e : SeamIdx, (∃ r : Fin g, seamAt e.1.1 r = some e) ∧ (∃ r : Fin g, seamAt e.1.2 r = some e)) →
        ∀ (h_vert : Fin numHost → Fin s_vert → ℕ) (h_seam : SeamIdx → ℕ),
          (∀ h i, h_vert h i % 2 = 0 ∧ h_vert h i < 2 * M_gen) →
          (∀ e, h_seam e % 2 = 0) →
          let h_cell (h : Fin numHost) (s : Fin s_cell) : ℕ :=
            if hs : s.1 < s_vert then h_vert h ⟨s.1, hs⟩
            else match seamAt h ⟨s.1 - s_vert, by omega⟩ with
              | none => 0
              | some e => h_seam e
          ∀ (hSeamSum : ∀ h : Fin numHost,
              (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
            (hNmax : ∀ h : Fin numHost,
              (∑ i : Fin s_vert, Nat.sqrt (h_vert h i)) +
              Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) ≤ N_max)
            (z : Fin s_cell → K) (ξ : Fin ν → K),
            Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
            ∀ (L : ∀ h : Fin numHost, (∀ s : Fin s_cell, StrictPart (h_cell h s)) → K)
              (α : Fin numHost → Finset (Fin ν) → K),
              (∀ (h : Fin numHost) (I : Fin s_cell → Finset ℕ),
                (∀ s, ∀ m ∈ I s, m < M_gen) →
                (∑ s : Fin s_cell, (I s).card) ≤ N_max →
                (∑ T : Finset (Fin ν), α h T *
                  pfaffianList (cauchyPairEntry (Fin.append z ξ))
                    (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                      (List.finRange s_cell).flatMap fun s =>
                        ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))) =
                if hEq : ∀ s : Fin s_cell, (∑ m ∈ I s, (2 * m + 1)) = h_cell h s then
                  L h (fun s => ⟨I s, hEq s⟩)
                else 0) →
              ∀ (I_vert : ∀ h : Fin numHost, Fin R → ∀ i : Fin s_vert, StrictPart (h_vert h i)),
                (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (h_seam e),
                  ∏ h : Fin numHost, ∏ sp : Fin R,
                    L h (fun s =>
                      if hs : s.1 < s_vert then
                        ⟨(I_vert h sp ⟨s.1, hs⟩).1, by simp [h_cell, hs, (I_vert h sp _).2]⟩
                      else
                        (match hm : seamAt h ⟨s.1 - s_vert, by omega⟩ with
                        | none => ⟨∅, by simp [h_cell, hs, hm]⟩
                        | some e => ⟨(I_seam e sp).1, by simp [h_cell, hs, hm, (I_seam e sp).2]⟩))) =
                ∑ a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e),
                  ∏ h : Fin numHost, ∏ sp : Fin R,
                    ∑ T : Finset (Fin ν), α h T *
                      pfaffianList (cauchyPairEntry (Fin.append z ξ))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun s =>
                            ((if hs : s.1 < s_vert then (I_vert h sp ⟨s.1, hs⟩).1
                              else (match seamAt h ⟨s.1 - s_vert, by omega⟩ with
                                | none => (∅ : Finset ℕ)
                                | some e => (a e).1 sp)).sort (· ≤ ·)).map
                              fun m => (Fin.castAdd ν s, m)) := by
  intro K _ numHost g s_vert M_gen N_max R _hg _hsv _hM _hR s_cell ν adj _hadj_symm _hadj_irrefl _hdeg SeamIdx seamAt hseam_inj hseam_inc hseam_surj
    h_vert h_seam hh_vert _hh_seam h_cell hSeamSum hNmax z ξ _hz _hξ _hdisj L α hα_eval I_vert
  -- Double-counting helper: summing any edge weight over `(h, r)` gives `2 * ∑ e, w e`
  have hdouble : ∀ w : SeamIdx → ℕ,
      (∑ h : Fin numHost, ∑ r : Fin g, match seamAt h r with | none => 0 | some e => w e) =
        2 * ∑ e : SeamIdx, w e := by
    intro w
    have hper_h : ∀ h : Fin numHost,
        (∑ r : Fin g, match seamAt h r with | none => 0 | some e => w e) =
          ∑ e : SeamIdx, if ∃ r : Fin g, seamAt h r = some e then w e else 0 := by
      intro h
      let S_h := Finset.univ.filter fun e : SeamIdx => ∃ r : Fin g, seamAt h r = some e
      rw [← Finset.sum_filter]
      have hfilt_r : (∑ r : Fin g, match seamAt h r with | none => 0 | some e => w e) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin g => (seamAt h r).isSome),
            match seamAt h r with | none => 0 | some e => w e := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hr
        cases hsr : seamAt h r with | none => rfl | some _ => rw [hsr] at hr; cases hr
      rw [hfilt_r]
      refine Finset.sum_bij (fun r hr => (seamAt h r).get (by simpa using hr))
        (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨r, (Option.some_get hr).symm⟩)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          have hr₁' : (seamAt h r₁).isSome = true := by simpa using hr₁
          have hr₂' : (seamAt h r₂).isSome = true := by simpa using hr₂
          have h1 : seamAt h r₁ = some ((seamAt h r₁).get hr₁') := (Option.some_get hr₁').symm
          have h2 : seamAt h r₂ = some ((seamAt h r₂).get hr₂') := (Option.some_get hr₂').symm
          have heq' : (seamAt h r₁).get hr₁' = (seamAt h r₂).get hr₂' := heq
          rw [heq'] at h1
          exact hseam_inj h r₁ r₂ (h1.trans h2.symm) (by rw [h1]; exact Option.some_ne_none _))
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          obtain ⟨r, hr⟩ := he
          refine ⟨r, by simp [hr], ?_⟩
          simp [hr])
        (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have h1 : seamAt h r = some ((seamAt h r).get hr) := (Option.some_get hr).symm
          conv_lhs => rw [h1])
    simp_rw [hper_h]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfilt_e : (Finset.univ.filter fun h : Fin numHost => ∃ r : Fin g, seamAt h r = some e) =
        {e.1.1, e.1.2} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r, hr⟩; rcases hseam_inc h r e hr with h1 | h2; exact Or.inl h1.symm; exact Or.inr h2.symm
      · rintro (rfl | rfl); exact (hseam_surj e).1; exact (hseam_surj e).2
    rw [← Finset.sum_filter, hfilt_e, Finset.sum_pair (fun h => by have := e.2.1; rw [h] at this; omega)]
    ring
  let H_seams (h : Fin numHost) : ℕ :=
    ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e
  let E_tot (a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) (h : Fin numHost) (sp : Fin R) : ℕ :=
    ∑ r : Fin g, match seamAt h r with | none => 0 | some e => ∑ m ∈ (a e).1 sp, (2 * m + 1)
  let I_arg (a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) (h : Fin numHost) (sp : Fin R)
      (s : Fin s_cell) : Finset ℕ :=
    if hs : s.1 < s_vert then (I_vert h sp ⟨s.1, hs⟩).1
    else match seamAt h ⟨s.1 - s_vert, by omega⟩ with | none => ∅ | some e => (a e).1 sp
  let Ltilde (a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) (h : Fin numHost) (sp : Fin R) : K :=
    ∑ T : Finset (Fin ν), α h T *
      pfaffianList (cauchyPairEntry (Fin.append z ξ))
        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
          (List.finRange s_cell).flatMap fun s =>
            ((I_arg a h sp s).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))
  -- Key local evaluation whenever `E_tot a h sp ≤ H_seams h`!
  have hlocal_eval : ∀ (a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) (h : Fin numHost) (sp : Fin R),
      E_tot a h sp ≤ H_seams h →
      Ltilde a h sp =
        if hEq : ∀ s : Fin s_cell, (∑ m ∈ I_arg a h sp s, (2 * m + 1)) = h_cell h s then
          L h (fun s => ⟨I_arg a h sp s, hEq s⟩)
        else 0 := by
    intro a h sp hEle
    refine hα_eval h (I_arg a h sp) ?_ ?_
    · intro s m hm
      dsimp only [I_arg] at hm
      by_cases hs : s.1 < s_vert
      · rw [dif_pos hs] at hm
        have hle := Finset.single_le_sum (f := fun x => 2 * x + 1) (fun _ _ => Nat.zero_le _) hm
        have h2 := (I_vert h sp ⟨s.1, hs⟩).2; have h3 := (hh_vert h ⟨s.1, hs⟩).2; omega
      · rw [dif_neg hs] at hm
        let r : Fin g := ⟨s.1 - s_vert, by omega⟩
        cases hsr : seamAt h r with
        | none => rw [hsr] at hm; simp at hm
        | some e =>
          rw [hsr] at hm
          have hle1 : 2 * m + 1 ≤ ∑ x ∈ (a e).1 sp, (2 * x + 1) :=
            Finset.single_le_sum (f := fun x => 2 * x + 1) (fun _ _ => Nat.zero_le _) hm
          have hle2 : (∑ x ∈ (a e).1 sp, (2 * x + 1)) ≤ E_tot a h sp := by
            have h := Finset.single_le_sum
              (f := fun r' : Fin g => match seamAt h r' with | none => 0 | some e' => ∑ x ∈ (a e').1 sp, (2 * x + 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            rw [hsr] at h; exact h
          have hlt : H_seams h < 2 * M_gen := hSeamSum h
          have h2m : 2 * m + 1 < 2 * M_gen := lt_of_le_of_lt (le_trans hle1 (le_trans hle2 hEle)) hlt
          omega
    · rw [show ∑ s : Fin s_cell, (I_arg a h sp s).card =
          (∑ i : Fin s_vert, (I_vert h sp i).1.card) +
          (∑ r : Fin g, (match seamAt h r with | none => (∅ : Finset ℕ) | some e => (a e).1 sp).card) by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [I_arg, i.2]
        · refine Finset.sum_congr rfl fun r _ => by
            have hnot : ¬ (s_vert + r.1 < s_vert) := by omega
            have hsub : (⟨(Fin.natAdd s_vert r).1 - s_vert, by omega⟩ : Fin g) = r := Fin.ext (by simp)
            simp [I_arg, hnot]]
      have h1 : (∑ i : Fin s_vert, (I_vert h sp i).1.card) ≤ ∑ i : Fin s_vert, Nat.sqrt (h_vert h i) :=
        Finset.sum_le_sum fun i _ => Nat.le_sqrt.mpr (by
          have := finset_card_sq_le_energy (I_vert h sp i).1
          rw [(I_vert h sp i).2, sq] at this; exact this)
      have h2 : (∑ r : Fin g, (match seamAt h r with | none => (∅ : Finset ℕ) | some e => (a e).1 sp).card) ≤
          Nat.sqrt (g * H_seams h) := by
        refine Nat.le_sqrt.mpr ?_
        have hcs := nat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin g))
          (fun r => (match seamAt h r with | none => (∅ : Finset ℕ) | some e => (a e).1 sp).card)
        rw [Finset.card_univ, Fintype.card_fin, sq] at hcs
        refine le_trans hcs (Nat.mul_le_mul_left g (le_trans ?_ hEle))
        refine Finset.sum_le_sum fun r _ => ?_
        cases seamAt h r with
        | none => simp
        | some e => exact finset_card_sq_le_energy ((a e).1 sp)
      exact le_trans (Nat.add_le_add h1 h2) (hNmax h)
  -- Double-counting total sum equality
  have hsum_eq : ∀ a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e),
      (∑ h : Fin numHost, ∑ sp : Fin R, E_tot a h sp) =
        ∑ h : Fin numHost, ∑ _sp : Fin R, H_seams h := by
    intro a
    calc ∑ h : Fin numHost, ∑ sp : Fin R, E_tot a h sp
        = ∑ sp : Fin R, ∑ h : Fin numHost, E_tot a h sp := Finset.sum_comm
      _ = ∑ sp : Fin R, 2 * ∑ e : SeamIdx, ∑ m ∈ (a e).1 sp, (2 * m + 1) :=
          Finset.sum_congr rfl fun sp _ => hdouble (fun e => ∑ m ∈ (a e).1 sp, (2 * m + 1))
      _ = 2 * ∑ e : SeamIdx, ∑ sp : Fin R, ∑ m ∈ (a e).1 sp, (2 * m + 1) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 2 * ∑ e : SeamIdx, R * h_seam e := Finset.sum_congr rfl (fun e _ => (a e).2) ▸ rfl
      _ = R * (2 * ∑ e : SeamIdx, h_seam e) := by rw [← Finset.mul_sum]; ring
      _ = R * ∑ h : Fin numHost, H_seams h := by rw [← hdouble h_seam]
      _ = ∑ h : Fin numHost, ∑ _sp : Fin R, H_seams h := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by simp [Finset.sum_const, smul_eq_mul]
  -- Embed `I_seam` into `a : ∀ e, StrictPartPow R (R * h_seam e)`
  let liftSeam : (∀ e : SeamIdx, Fin R → StrictPart (h_seam e)) →
      (∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) := fun I_seam e =>
    ⟨fun sp => (I_seam e sp).1, by simp [(I_seam e _).2]⟩
  have hlift_inj : Function.Injective liftSeam := fun I₁ I₂ h => funext fun e => funext fun sp =>
    Subtype.ext (congrFun (congrArg Subtype.val (congrFun h e)) sp)
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftSeam))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
    refine Finset.sum_congr rfl fun I_seam _ => ?_
    refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun sp _ => ?_
    have hEq_s : ∀ s : Fin s_cell, (∑ m ∈ I_arg (liftSeam I_seam) h sp s, (2 * m + 1)) = h_cell h s := fun s => by
      dsimp only [I_arg, h_cell, liftSeam]
      by_cases hs : s.1 < s_vert
      · rw [dif_pos hs, dif_pos hs]; exact (I_vert h sp ⟨s.1, hs⟩).2
      · rw [dif_neg hs, dif_neg hs]
        cases hsr : seamAt h ⟨s.1 - s_vert, by omega⟩ with
        | none => simp
        | some e => exact (I_seam e sp).2
    have hE_eq : E_tot (liftSeam I_seam) h sp = H_seams h := by
      refine Finset.sum_congr rfl fun r _ => ?_
      cases seamAt h r with | none => rfl | some e => exact (I_seam e sp).2
    change Ltilde (liftSeam I_seam) h sp = _
    rw [hlocal_eval (liftSeam I_seam) h sp (le_of_eq hE_eq), dif_pos hEq_s]
    congr 1; funext s; apply Subtype.ext
    dsimp only [I_arg, liftSeam]
    by_cases hs : s.1 < s_vert
    · rw [dif_pos hs, dif_pos hs]
    · rw [dif_neg hs, dif_neg hs]
      split
      · rename_i h1
        split
        · rfl
        · rename_i e h2; exact absurd (h1.symm.trans h2) (by simp)
      · rename_i e1 h1
        split
        · rename_i h2; exact absurd (h1.symm.trans h2) (by simp)
        · rename_i e2 h2; have he := Option.some.inj (h1.symm.trans h2); subst he; rfl
  · intro a _ hnot
    by_contra hprod_ne
    have hall_ne : ∀ h sp, Ltilde a h sp ≠ 0 := fun h sp h0 =>
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ h) (Finset.prod_eq_zero (Finset.mem_univ sp) h0))
    have hall_ge : ∀ h sp, H_seams h ≤ E_tot a h sp := by
      intro h sp; by_contra hlt; push Not at hlt
      have hev := hlocal_eval a h sp (le_of_lt hlt)
      by_cases hEq : ∀ s : Fin s_cell, (∑ m ∈ I_arg a h sp s, (2 * m + 1)) = h_cell h s
      · have hE_eq : E_tot a h sp = H_seams h := Finset.sum_congr rfl fun r _ => by
          have hs := hEq ⟨s_vert + r.1, by omega⟩
          have hnot' : ¬ (s_vert + r.1 < s_vert) := by omega
          have hr_eq : (⟨s_vert + r.1 - s_vert, by omega⟩ : Fin g) = r := Fin.ext (by simp)
          simp only [I_arg, h_cell, dif_neg hnot', hr_eq] at hs
          cases hsr : seamAt h r with | none => rfl | some e => simpa [hsr] using hs
        omega
      · rw [dif_neg hEq] at hev; exact hall_ne h sp hev
    have hall_eq : ∀ h sp, E_tot a h sp = H_seams h := by
      have h1 : (∑ h : Fin numHost, ∑ sp : Fin R, H_seams h) =
          ∑ h : Fin numHost, ∑ sp : Fin R, E_tot a h sp := (hsum_eq a).symm
      rw [Finset.sum_eq_sum_iff_of_le (fun h _ => Finset.sum_le_sum fun sp _ => hall_ge h sp)] at h1
      intro h sp
      have h2 := h1 h (Finset.mem_univ h)
      rw [Finset.sum_eq_sum_iff_of_le (fun sp' _ => hall_ge h sp')] at h2
      exact (h2 sp (Finset.mem_univ sp)).symm
    have hseam_exact : ∀ (e : SeamIdx) (sp : Fin R), (∑ m ∈ (a e).1 sp, (2 * m + 1)) = h_seam e := by
      intro e sp
      obtain ⟨r, hr⟩ := (hseam_surj e).1
      have hev := hlocal_eval a e.1.1 sp (le_of_eq (hall_eq e.1.1 sp))
      by_cases hEq : ∀ s : Fin s_cell, (∑ m ∈ I_arg a e.1.1 sp s, (2 * m + 1)) = h_cell e.1.1 s
      · have hs := hEq ⟨s_vert + r.1, by omega⟩
        have hnot' : ¬ (s_vert + r.1 < s_vert) := by omega
        have hr_eq : (⟨s_vert + r.1 - s_vert, by omega⟩ : Fin g) = r := Fin.ext (by simp)
        simp only [I_arg, h_cell, dif_neg hnot', hr_eq, hr] at hs; exact hs
      · rw [dif_neg hEq] at hev; exact (hall_ne e.1.1 sp hev).elim
    apply hnot
    exact Finset.mem_image.mpr ⟨fun e sp => ⟨(a e).1 sp, hseam_exact e sp⟩, Finset.mem_univ _,
      funext fun e => Subtype.ext rfl⟩

/-! ## Section 3: Part (10c) — Hybrid `(A_even, A_odd, B)` chunked cell planting -/

private lemma finset_sort_fin_eq_filter {n : ℕ} (T : Finset (Fin n)) :
    T.sort (· ≤ ·) = (List.finRange n).filter (fun x => decide (x ∈ T)) := by
  have hperm : (T.sort (· ≤ ·)).Perm ((List.finRange n).filter (fun x => decide (x ∈ T))) :=
    (List.perm_ext_iff_of_nodup (T.sort_nodup (· ≤ ·)) ((List.nodup_finRange n).filter _)).mpr fun x => by
      simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (T.pairwise_sort (· ≤ ·))
    (((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)).filter _)

private lemma finRange_add_eq (s ν : ℕ) :
    List.finRange (s + ν) =
      (List.finRange s).map (Fin.castAdd ν) ++ (List.finRange ν).map (Fin.natAdd s) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_finRange]
  by_cases hi : i < s
  · rw [List.getElem_append_left (by simp [hi])]; simp
  · rw [List.getElem_append_right (by simp; omega)]; apply Fin.ext; simp; omega

private lemma cauchyVerts_append_eq {s ν : ℕ} {mL : Fin s → ℕ} {mR : Fin ν → ℕ}
    (IL : ∀ i : Fin s, StrictPart (mL i)) (IR : ∀ κ : Fin ν, StrictPart (mR κ)) :
    cauchyVerts (m := Fin.append mL mR)
      (Fin.addCases (motive := fun x => StrictPart (Fin.append mL mR x))
        (fun i => ⟨(IL i).1, by simp [(IL i).2]⟩)
        (fun κ => ⟨(IR κ).1, by simp [(IR κ).2]⟩)) =
    ((List.finRange s).flatMap fun i => ((IL i).1.sort (· ≤ ·)).map fun g => (Fin.castAdd ν i, g)) ++
    ((List.finRange ν).flatMap fun κ => ((IR κ).1.sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) := by
  unfold cauchyVerts
  rw [finRange_add_eq, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i _ => by simp only [Fin.addCases_left]
  · refine List.flatMap_congr fun κ _ => by simp only [Fin.addCases_right]

private lemma flatMap_finRange_singleton_T {s ν : ℕ} (T : Finset (Fin ν)) :
    ((List.finRange ν).flatMap fun κ =>
      ((if κ ∈ T then ({0} : Finset ℕ) else ∅).sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) =
    (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0) := by
  rw [finset_sort_fin_eq_filter]
  have hgen : ∀ l : List (Fin ν),
      (l.flatMap fun κ => ((if κ ∈ T then ({0} : Finset ℕ) else ∅).sort (· ≤ ·)).map fun g => (Fin.natAdd s κ, g)) =
      (l.filter (fun x => decide (x ∈ T))).map fun κ => (Fin.natAdd s κ, 0) := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.filter_cons, ih]; by_cases ha : a ∈ T <;> simp [ha]
  exact hgen (List.finRange ν)

private lemma part10c_hybrid_1species {K : Type} [Field K] {s_cell ν N_gen : ℕ}
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (z_b : Fin s_cell → K) (ξ_b : Fin ν → K)
    (hpf_nz : ∀ T : Finset (Fin ν), T.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)
    (α : Finset (Fin ν) → K)
    (hα_supp : ∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) :
    let α' : Finset (Fin ν) → K := fun T =>
      if T.card % 2 = 0 then
        α T / pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0))
      else 0
    (∀ T : Finset (Fin ν), α' T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) ∧
    ∀ I : Fin s_cell → Finset ℕ,
      (∑ T : Finset (Fin ν), α T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
            (List.finRange s_cell).flatMap fun i =>
              ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
      ∑ T : Finset (Fin ν), α' T *
        (pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1)) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1))
                (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨I i, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩))) *
         pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
          (cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)))) := by
  intro α'
  refine ⟨fun T hne => ?_, fun I => ?_⟩
  · by_cases hpar : T.card % 2 = 0
    · dsimp only [α'] at hne; rw [if_pos hpar] at hne
      exact hα_supp T (fun h0 => hne (by simp [h0]))
    · dsimp only [α'] at hne; rw [if_neg hpar] at hne; exact (hne rfl).elim
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hpar : T.card % 2 = 0
    · dsimp only [α']; rw [if_pos hpar]
      have heven :
          cauchyVerts
            (m := Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1)) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1))
                (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨I i, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)) =
          ((List.finRange s_cell).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) ++
          ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) := by
        have h1 := cauchyVerts_append_eq (fun i => (⟨I i, rfl⟩ : StrictPart (∑ x ∈ I i, (2 * x + 1))))
          (fun κ => (⟨if κ ∈ T then {0} else ∅, by split_ifs <;> simp⟩ : StrictPart (if κ ∈ T then 1 else 0)))
        simpa [flatMap_finRange_singleton_T] using h1
      have hodd :
          cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)) =
          (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0) := by
        have h1 := cauchyVerts_append_eq (fun _ : Fin s_cell => (⟨∅, by simp⟩ : StrictPart 0))
          (fun κ => (⟨if κ ∈ T then {0} else ∅, by split_ifs <;> simp⟩ : StrictPart (if κ ∈ T then 1 else 0)))
        have hnil : (List.finRange s_cell).flatMap (fun _ => ([] : List (Fin (s_cell + ν) × ℕ))) = [] := by simp
        simpa [flatMap_finRange_singleton_T, hnil] using h1
      rw [heven, hodd]
      have hpf_odd : pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
          ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) =
          pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) := by
        have hmap : ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) =
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)).map (fun p => (Fin.natAdd s_cell p.1, p.2)) := by
          simp [List.map_map]
        rw [hmap, ← pfaffianList_map_pullback]
        congr 1; funext x y; unfold cauchyPairEntry; simp [Fin.natAdd_inj, Fin.append_right]
      have hpf_swap :
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
              (List.finRange s_cell).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) =
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((List.finRange s_cell).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) ++
              (T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) := by
        rw [local_conc_step1.2.2.2.2.1 (cauchyPairEntry (Fin.append z_P ξ_P)) (cauchyPairEntry_skew _)]
        have hev_len : Even (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)).length *
            ((List.finRange s_cell).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)).length) := by
          rw [List.length_map, Finset.length_sort]; exact Even.mul_right (Nat.even_iff.mpr hpar) _
        rw [hev_len.neg_one_pow, one_mul]
      rw [hpf_odd, hpf_swap]
      have hnz := hpf_nz T hpar
      field_simp [hnz]
    · have hα0 : α T = 0 := by by_contra hne; exact hpar (hα_supp T hne).2
      dsimp only [α']; rw [if_neg hpar, hα0, zero_mul, zero_mul]

private def natToBits (w n : ℕ) : Fin w → Bool := fun i => Nat.testBit n i.1
private def bitsToNat (w : ℕ) (b : Fin w → Bool) : ℕ := ∑ i : Fin w, if b i then 2 ^ i.1 else 0

private lemma bitsToNat_natToBits (w : ℕ) : ∀ n < 2 ^ w, bitsToNat w (natToBits w n) = n := by
  induction w with
  | zero => intro n hn; simp [bitsToNat]; omega
  | succ w ih =>
    intro n hn; unfold bitsToNat natToBits; rw [Fin.sum_univ_succ]
    have h0 : (if Nat.testBit n (0 : Fin (w + 1)).1 then 2 ^ (0 : Fin (w + 1)).1 else 0) = n % 2 := by
      simp [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have hrest : (∑ i : Fin w, if Nat.testBit n (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
        2 * bitsToNat w (natToBits w (n / 2)) := by
      unfold bitsToNat natToBits; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
    rw [h0, hrest, ih (n / 2) (by rw [pow_succ'] at hn; omega)]; omega

private lemma natToBits_bitsToNat (w : ℕ) : ∀ b : Fin w → Bool, natToBits w (bitsToNat w b) = b := by
  induction w with
  | zero => intro b; funext i; exact Fin.elim0 i
  | succ w ih =>
    intro b
    have hsplit : bitsToNat (w + 1) b = (if b 0 then 1 else 0) + 2 * bitsToNat w (fun i => b i.succ) := by
      unfold bitsToNat; rw [Fin.sum_univ_succ, Finset.mul_sum]
      have h0 : (if b 0 then 2 ^ (0 : Fin (w + 1)).1 else 0) = if b 0 then 1 else 0 := by
        simp only [Fin.val_zero, pow_zero]
      rw [h0]; congr 1
      refine Finset.sum_congr rfl fun i _ => by simp only [Fin.val_succ, pow_succ']; split_ifs <;> ring
    funext i; cases i using Fin.cases with
    | zero => unfold natToBits; simp only [Fin.val_zero, Nat.testBit_zero, hsplit]; cases b 0 <;> simp [Nat.mul_mod_right]
    | succ j =>
      unfold natToBits; simp only [Fin.val_succ, Nat.testBit_succ, hsplit]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat w (fun i => b i.succ)) / 2 =
          bitsToNat w (fun i => b i.succ) := by cases b 0 <;> (simp; try omega)
      rw [hdiv]; exact congrFun (ih (fun i => b i.succ)) j

private def p10c_selW (R_blk ν b M_B_max : ℕ) : ℕ :=
  R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))

private lemma p10c_idx_tau_lt (R_blk ν b M_B_max : ℕ) (r : Fin R_blk) (κ : Fin ν)
    (t : Fin (Nat.log 2 (b + 1) + 1)) :
    r.1 * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) +
      κ.1 * (Nat.log 2 (b + 1) + 1) + t.1 < p10c_selW R_blk ν b M_B_max := by
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have h1 : κ.1 * w_τ + t.1 < ν * w_τ := calc κ.1 * w_τ + t.1 < κ.1 * w_τ + w_τ := Nat.add_lt_add_left t.2 _
    _ = (κ.1 + 1) * w_τ := by ring
    _ ≤ ν * w_τ := Nat.mul_le_mul_right _ κ.2
  have h2 : r.1 * stride + (κ.1 * w_τ + t.1) < R_blk * stride := calc
    r.1 * stride + (κ.1 * w_τ + t.1) < r.1 * stride + stride := by omega
    _ = (r.1 + 1) * stride := by ring
    _ ≤ R_blk * stride := Nat.mul_le_mul_right _ r.2
  rw [Nat.add_assoc]; exact h2

private lemma p10c_idx_B_lt (R_blk ν b M_B_max : ℕ) (r : Fin R_blk) (κ : Fin ν)
    (t : Fin (Nat.log 2 (M_B_max + 1) + 1)) :
    r.1 * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) +
      ν * (Nat.log 2 (b + 1) + 1) + κ.1 * (Nat.log 2 (M_B_max + 1) + 1) + t.1 <
      p10c_selW R_blk ν b M_B_max := by
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have h1 : κ.1 * w_B + t.1 < ν * w_B := calc κ.1 * w_B + t.1 < κ.1 * w_B + w_B := Nat.add_lt_add_left t.2 _
    _ = (κ.1 + 1) * w_B := by ring
    _ ≤ ν * w_B := Nat.mul_le_mul_right _ κ.2
  have h2 : r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) < R_blk * stride := calc
    r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) < r.1 * stride + stride := by omega
    _ = (r.1 + 1) * stride := by ring
    _ ≤ R_blk * stride := Nat.mul_le_mul_right _ r.2
  rw [show r.1 * stride + ν * w_τ + κ.1 * w_B + t.1 = r.1 * stride + (ν * w_τ + (κ.1 * w_B + t.1)) by ring]
  exact h2

private def p10c_encodeSel (R_blk ν b M_B_max : ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    Fin (p10c_selW R_blk ν b M_B_max) → Bool := fun p =>
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have hst : 0 < stride := by
    by_contra h0; have hs0 : stride = 0 := by omega
    have hlt : p.1 < R_blk * stride := p.2; rw [hs0, mul_zero] at hlt; omega
  let r : Fin R_blk := ⟨p.1 / stride, (Nat.div_lt_iff_lt_mul hst).mpr p.2⟩
  let off := p.1 % stride
  if hoff : off < ν * w_τ then
    have hwτ : 0 < w_τ := Nat.succ_pos _
    natToBits w_τ (vec_τ r ⟨off / w_τ, (Nat.div_lt_iff_lt_mul hwτ).mpr hoff⟩).1 ⟨off % w_τ, Nat.mod_lt _ hwτ⟩
  else
    have hwB : 0 < w_B := Nat.succ_pos _
    have hoff2 : off - ν * w_τ < ν * w_B := by have := Nat.mod_lt p.1 hst; omega
    natToBits w_B (h_B r ⟨(off - ν * w_τ) / w_B, (Nat.div_lt_iff_lt_mul hwB).mpr hoff2⟩).1
      ⟨(off - ν * w_τ) % w_B, Nat.mod_lt _ hwB⟩

private def p10c_decodeSel (R_blk ν b M_B_max : ℕ)
    (sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool) :
    Option ((Fin R_blk → Fin ν → Fin (b + 1)) × (Fin R_blk → Fin ν → Fin (M_B_max + 1))) :=
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  let decτ (r : Fin R_blk) (κ : Fin ν) : ℕ :=
    bitsToNat w_τ fun t => sel ⟨r.1 * stride + κ.1 * w_τ + t.1, p10c_idx_tau_lt R_blk ν b M_B_max r κ t⟩
  let decB (r : Fin R_blk) (κ : Fin ν) : ℕ :=
    bitsToNat w_B fun t => sel ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, p10c_idx_B_lt R_blk ν b M_B_max r κ t⟩
  if hok : (∀ r κ, decτ r κ < b + 1) ∧ (∀ r κ, decB r κ < M_B_max + 1) then
    some (fun r κ => ⟨decτ r κ, hok.1 r κ⟩, fun r κ => ⟨decB r κ, hok.2 r κ⟩)
  else none

private lemma p10c_decodeSel_encodeSel (R_blk ν b M_B_max : ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    p10c_decodeSel R_blk ν b M_B_max (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) = some (vec_τ, h_B) := by
  unfold p10c_decodeSel
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  have hτ_eq : ∀ r κ, bitsToNat w_τ (fun t : Fin w_τ =>
      p10c_encodeSel R_blk ν b M_B_max vec_τ h_B
        ⟨r.1 * stride + κ.1 * w_τ + t.1, p10c_idx_tau_lt R_blk ν b M_B_max r κ t⟩) = (vec_τ r κ).1 := by
    intro r κ
    have hfun : (fun t : Fin w_τ => p10c_encodeSel R_blk ν b M_B_max vec_τ h_B
        ⟨r.1 * stride + κ.1 * w_τ + t.1, p10c_idx_tau_lt R_blk ν b M_B_max r κ t⟩) = natToBits w_τ (vec_τ r κ).1 := by
      funext t; unfold p10c_encodeSel; dsimp only
      have hwτ : 0 < w_τ := Nat.succ_pos _
      have hoff_lt : κ.1 * w_τ + t.1 < ν * w_τ := calc κ.1 * w_τ + t.1 < κ.1 * w_τ + w_τ := Nat.add_lt_add_left t.2 _
        _ = (κ.1 + 1) * w_τ := by ring
        _ ≤ ν * w_τ := Nat.mul_le_mul_right _ κ.2
      have hst : 0 < stride := by omega
      have hdiv : (r.1 * stride + κ.1 * w_τ + t.1) / stride = r.1 := by
        rw [Nat.add_assoc, Nat.mul_comm r.1 stride, Nat.mul_add_div hst, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (r.1 * stride + κ.1 * w_τ + t.1) % stride = κ.1 * w_τ + t.1 := by
        rw [Nat.add_assoc, Nat.mul_comm r.1 stride, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hcond : (r.1 * stride + κ.1 * w_τ + t.1) % stride < ν * w_τ := by rw [hmod]; exact hoff_lt
      rw [dif_pos hcond]
      have hr : (⟨(r.1 * stride + κ.1 * w_τ + t.1) / stride,
          (Nat.div_lt_iff_lt_mul hst).mpr (p10c_idx_tau_lt R_blk ν b M_B_max r κ t)⟩ : Fin R_blk) = r := Fin.ext hdiv
      have hκ : (⟨(r.1 * stride + κ.1 * w_τ + t.1) % stride / w_τ,
          (Nat.div_lt_iff_lt_mul hwτ).mpr hcond⟩ : Fin ν) = κ :=
        Fin.ext (by dsimp; rw [hmod, Nat.mul_comm κ.1 w_τ, Nat.mul_add_div hwτ, Nat.div_eq_of_lt t.2, add_zero])
      have ht : (⟨(r.1 * stride + κ.1 * w_τ + t.1) % stride % w_τ, Nat.mod_lt _ hwτ⟩ : Fin w_τ) = t :=
        Fin.ext (by dsimp; rw [hmod, Nat.mul_comm κ.1 w_τ, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2])
      rw [hr, hκ, ht]
    rw [hfun, bitsToNat_natToBits]; exact lt_trans (vec_τ r κ).2 (Nat.lt_pow_succ_log_self (by omega) (b + 1))
  have hB_eq : ∀ r κ, bitsToNat w_B (fun t : Fin w_B =>
      p10c_encodeSel R_blk ν b M_B_max vec_τ h_B
        ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, p10c_idx_B_lt R_blk ν b M_B_max r κ t⟩) = (h_B r κ).1 := by
    intro r κ
    have hfun : (fun t : Fin w_B => p10c_encodeSel R_blk ν b M_B_max vec_τ h_B
        ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, p10c_idx_B_lt R_blk ν b M_B_max r κ t⟩) = natToBits w_B (h_B r κ).1 := by
      funext t; unfold p10c_encodeSel; dsimp only
      have hwB : 0 < w_B := Nat.succ_pos _
      have hoff_lt : κ.1 * w_B + t.1 < ν * w_B := calc κ.1 * w_B + t.1 < κ.1 * w_B + w_B := Nat.add_lt_add_left t.2 _
        _ = (κ.1 + 1) * w_B := by ring
        _ ≤ ν * w_B := Nat.mul_le_mul_right _ κ.2
      have hoff_st : ν * w_τ + (κ.1 * w_B + t.1) < stride := by omega
      have hst : 0 < stride := by omega
      have hrew : r.1 * stride + ν * w_τ + κ.1 * w_B + t.1 = stride * r.1 + (ν * w_τ + (κ.1 * w_B + t.1)) := by ring
      have hdiv : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) / stride = r.1 := by
        rw [hrew, Nat.mul_add_div hst, Nat.div_eq_of_lt hoff_st, add_zero]
      have hmod : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride = ν * w_τ + (κ.1 * w_B + t.1) := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_st]
      have hcond : ¬ (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride < ν * w_τ := by rw [hmod]; omega
      rw [dif_neg hcond]
      have hsub : (r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ = κ.1 * w_B + t.1 := by rw [hmod]; omega
      have hr : (⟨(r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) / stride,
          (Nat.div_lt_iff_lt_mul hst).mpr (p10c_idx_B_lt R_blk ν b M_B_max r κ t)⟩ : Fin R_blk) = r := Fin.ext hdiv
      have hκ : (⟨((r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ) / w_B,
          (Nat.div_lt_iff_lt_mul hwB).mpr (by rw [hsub]; exact hoff_lt)⟩ : Fin ν) = κ :=
        Fin.ext (by dsimp; rw [hsub, Nat.mul_comm κ.1 w_B, Nat.mul_add_div hwB, Nat.div_eq_of_lt t.2, add_zero])
      have ht : (⟨((r.1 * stride + ν * w_τ + κ.1 * w_B + t.1) % stride - ν * w_τ) % w_B, Nat.mod_lt _ hwB⟩ : Fin w_B) = t :=
        Fin.ext (by dsimp; rw [hsub, Nat.mul_comm κ.1 w_B, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2])
      rw [hr, hκ, ht]
    rw [hfun, bitsToNat_natToBits]; exact lt_trans (h_B r κ).2 (Nat.lt_pow_succ_log_self (by omega) (M_B_max + 1))
  dsimp only
  rw [dif_pos ⟨fun r κ => by rw [hτ_eq]; exact (vec_τ r κ).2, fun r κ => by rw [hB_eq]; exact (h_B r κ).2⟩]
  congr 1; exact Prod.ext (funext fun r => funext fun κ => Fin.ext (hτ_eq r κ))
    (funext fun r => funext fun κ => Fin.ext (hB_eq r κ))

private lemma p10c_encodeSel_eq_of_decodeSel (R_blk ν b M_B_max : ℕ)
    (sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (hdec : p10c_decodeSel R_blk ν b M_B_max sel = some (vec_τ, h_B)) :
    sel = p10c_encodeSel R_blk ν b M_B_max vec_τ h_B := by
  unfold p10c_decodeSel at hdec; dsimp only at hdec
  let w_τ := Nat.log 2 (b + 1) + 1; let w_B := Nat.log 2 (M_B_max + 1) + 1
  let stride := ν * w_τ + ν * w_B
  split_ifs at hdec with hok; injection hdec with hpair
  have hτ_eq : ∀ r κ, (vec_τ r κ).1 = bitsToNat w_τ fun t =>
      sel ⟨r.1 * stride + κ.1 * w_τ + t.1, p10c_idx_tau_lt R_blk ν b M_B_max r κ t⟩ := fun r κ =>
    congrArg (fun x => (x.1 r κ).1) hpair.symm
  have hB_eq : ∀ r κ, (h_B r κ).1 = bitsToNat w_B fun t =>
      sel ⟨r.1 * stride + ν * w_τ + κ.1 * w_B + t.1, p10c_idx_B_lt R_blk ν b M_B_max r κ t⟩ := fun r κ =>
    congrArg (fun x => (x.2 r κ).1) hpair.symm
  funext p; unfold p10c_encodeSel; dsimp only
  have hst : 0 < stride := by
    by_contra h0; have hs0 : stride = 0 := by omega
    have hlt : p.1 < R_blk * stride := p.2; rw [hs0, mul_zero] at hlt; omega
  by_cases hoff : p.1 % stride < ν * w_τ
  · rw [dif_pos hoff, hτ_eq, natToBits_bitsToNat]
    congr 1; apply Fin.ext; dsimp only
    have h1 := Nat.div_add_mod p.1 stride; have h2 := Nat.div_add_mod (p.1 % stride) w_τ
    dsimp only [stride, w_τ, w_B] at h1 h2 ⊢
    rw [Nat.mul_comm (p.1 / _) _, Nat.mul_comm (p.1 % _ / _) _]; omega
  · rw [dif_neg hoff, hB_eq, natToBits_bitsToNat]
    congr 1; apply Fin.ext; dsimp only
    have h1 := Nat.div_add_mod p.1 stride; have h2 := Nat.div_add_mod (p.1 % stride - ν * w_τ) w_B
    have h3 : ν * w_τ ≤ p.1 % stride := not_lt.mp hoff
    dsimp only [stride, w_τ, w_B] at h1 h2 h3 ⊢
    rw [Nat.mul_comm (p.1 / _) _, Nat.mul_comm ((p.1 % _ - _) / _) _]; omega

private def subsetEquiv (b : ℕ) (d : Fin (b + 1)) :
    { S : Finset (Fin b) // S.card = d.1 } ≃ Fin (Nat.choose b d.1) :=
  Fintype.equivFinOfCardEq (by
    have hcard : Fintype.card { S : Finset (Fin b) // S.card = d.1 } =
        (Finset.powersetCard d.1 (Finset.univ : Finset (Fin b))).card := by
      rw [Fintype.card_subtype]; congr 1; ext S; simp [Finset.mem_powersetCard]
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

private def p10c_eBlock (R_blk b : ℕ) (hb : 1 ≤ b) : Fin R_blk × Fin b ≃ Fin (R_blk * b) where
  toFun rm := ⟨rm.1.1 * b + rm.2.1, by
    calc rm.1.1 * b + rm.2.1 < rm.1.1 * b + b := Nat.add_lt_add_left rm.2.2 _
      _ = (rm.1.1 + 1) * b := by ring
      _ ≤ R_blk * b := Nat.mul_le_mul_right _ rm.1.2⟩
  invFun sp := (⟨sp.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr sp.2⟩, ⟨sp.1 % b, Nat.mod_lt _ hb⟩)
  left_inv rm := Prod.ext
    (Fin.ext (by dsimp; rw [Nat.mul_comm rm.1.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt rm.2.2, add_zero]))
    (Fin.ext (by dsimp; rw [Nat.mul_comm rm.1.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt rm.2.2]))
  right_inv sp := Fin.ext (by dsimp; rw [Nat.mul_comm (sp.1 / b) b, Nat.div_add_mod])

private def p10c_histOf {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) : Fin (R_blk + 1) :=
  ⟨(Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma p10c_histOf_sum {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) :
    (∑ τ : Fin ν → Fin (b + 1), (p10c_histOf vec_τ τ).1) = R_blk := by
  dsimp only [p10c_histOf]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp

private def p10c_fiberOf {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) (i : Fin (p10c_histOf vec_τ τ).1) : Fin R_blk :=
  ((Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).orderIsoOfFin rfl i).1

private lemma p10c_fiberOf_mem {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (τ : Fin ν → Fin (b + 1)) (i : Fin (p10c_histOf vec_τ τ).1) :
    vec_τ (p10c_fiberOf vec_τ τ i) = τ := by
  have hmem := ((Finset.univ.filter fun r : Fin R_blk => vec_τ r = τ).orderIsoOfFin rfl i).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hmem

private def p10c_eFib {R_blk ν b : ℕ} (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)) :
    (Σ τ : Fin ν → Fin (b + 1), Fin (p10c_histOf vec_τ τ).1) ≃ Fin R_blk where
  toFun p := p10c_fiberOf vec_τ p.1 p.2
  invFun r := ⟨vec_τ r, ((Finset.univ.filter fun r' : Fin R_blk => vec_τ r' = vec_τ r).orderIsoOfFin rfl).symm ⟨r, by simp⟩⟩
  left_inv p := by
    have hmem : vec_τ (p10c_fiberOf vec_τ p.1 p.2) = p.1 := p10c_fiberOf_mem vec_τ p.1 p.2
    refine Sigma.ext hmem ?_
    have htrans : ∀ (τ₁ τ₂ : Fin ν → Fin (b + 1)) (h : τ₁ = τ₂) (j : Fin (p10c_histOf vec_τ τ₂).1),
        HEq (((Finset.univ.filter fun r' => vec_τ r' = τ₁).orderIsoOfFin rfl).symm
          ⟨p10c_fiberOf vec_τ τ₂ j, by simp [h, p10c_fiberOf_mem]⟩) j := by
      rintro τ₁ _ rfl j; apply heq_of_eq
      exact ((Finset.univ.filter fun r' => vec_τ r' = τ₁).orderIsoOfFin rfl).symm_apply_apply j
    exact htrans _ _ hmem p.2
  right_inv r := congrArg Subtype.val
    (((Finset.univ.filter fun r' : Fin R_blk => vec_τ r' = vec_τ r).orderIsoOfFin rfl).apply_symm_apply ⟨r, by simp⟩)

private def p10c_TofIdx {ν b : ℕ} (τ : Fin ν → Fin (b + 1))
    (idx : ∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) (m : Fin b) : Finset (Fin ν) :=
  Finset.univ.filter fun κ : Fin ν => m ∈ ((subsetEquiv b (τ κ)).symm (idx κ)).1

private abbrev p10c_okFA {R_blk ν b : ℕ} (hb : 1 ≤ b) (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (κ : Fin ν) {eA : ℕ} (F_A_κ : StrictPartPow (R_blk * b) eA) : Prop :=
  (∀ (r : Fin R_blk) (m : Fin b),
    F_A_κ.1 (p10c_eBlock R_blk b hb (r, m)) = {0} ∨ F_A_κ.1 (p10c_eBlock R_blk b hb (r, m)) = ∅) ∧
  (∀ r : Fin R_blk,
    (Finset.univ.filter fun m : Fin b => 0 ∈ F_A_κ.1 (p10c_eBlock R_blk b hb (r, m))).card = (vec_τ r κ).1)

private abbrev p10c_okFB {R_blk ν M_B_max : ℕ} (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (κ : Fin ν) {eB : ℕ} (F_B_κ : StrictPartPow (2 * R_blk) eB) : Prop :=
  ∀ r : Fin R_blk,
    (∑ x ∈ F_B_κ.1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) = (h_B r κ).1 ∧
    (∑ x ∈ F_B_κ.1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) = (h_B r κ).1

private def p10c_pfA_term {K : Type} [Field K] {s_cell ν R_blk b : ℕ} (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (z_b : Fin s_cell → K) (ξ_b : Fin ν → K)
    (I_ch : Fin (R_blk * b) → Fin s_cell → Finset ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (idx : ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1)) : K :=
  (∏ sp : Fin (R_blk * b),
    let rm := (p10c_eBlock R_blk b hb).symm sp
    let F_set : Fin ν → Finset ℕ := fun κ =>
      if rm.2 ∈ ((subsetEquiv b (vec_τ rm.1 κ)).symm (idx rm.1 κ)).1 then {0} else ∅
    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
      (cauchyVerts
        (m := Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1)) (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)))
        (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
            (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)) x))
          (fun i => ⟨I_ch sp i, by simp⟩) (fun κ => ⟨F_set κ, by simp⟩)))) *
  (∏ sp : Fin (R_blk * b),
    let rm := (p10c_eBlock R_blk b hb).symm sp
    let F_set : Fin ν → Finset ℕ := fun κ =>
      if rm.2 ∈ ((subsetEquiv b (vec_τ rm.1 κ)).symm (idx rm.1 κ)).1 then {0} else ∅
    pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
      (cauchyVerts
        (m := Fin.append (fun _ => 0) (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)))
        (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0)
            (fun κ => ∑ x ∈ F_set κ, (2 * x + 1)) x))
          (fun _ => ⟨∅, by simp⟩) (fun κ => ⟨F_set κ, by simp⟩))))

private lemma p10c_lhs_expand {K : Type} [Field K] {s_cell ν R_blk b : ℕ} (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (z_b : Fin s_cell → K) (ξ_b : Fin ν → K)
    (α α' : Finset (Fin ν) → K) (N_gen : ℕ)
    (hα'_supp : ∀ T : Finset (Fin ν), α' T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0)
    (hhyb : ∀ I : Fin s_cell → Finset ℕ,
      (∑ T : Finset (Fin ν), α T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
            (List.finRange s_cell).flatMap fun i => ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
      ∑ T : Finset (Fin ν), α' T *
        (pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (cauchyVerts
            (m := Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1)) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I i, (2 * x + 1))
                (fun κ => if κ ∈ T then 1 else 0) x))
              (fun i => ⟨I i, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩))) *
         pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
          (cauchyVerts
            (m := Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0))
            (Fin.addCases (motive := fun x => StrictPart (Fin.append (fun _ => 0) (fun κ => if κ ∈ T then 1 else 0) x))
              (fun _ => ⟨∅, by simp⟩)
              (fun κ => ⟨if κ ∈ T then {0} else ∅, by simp only [Fin.append_right]; split_ifs <;> simp⟩)))))
    (I_ch : Fin (R_blk * b) → Fin s_cell → Finset ℕ) :
    (∏ sp : Fin (R_blk * b),
      ∑ T : Finset (Fin ν), α T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
            (List.finRange s_cell).flatMap fun i => ((I_ch sp i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
    ∑ vec_τ : Fin R_blk → Fin ν → Fin (b + 1),
      if ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen then
        ∑ idx : ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1),
          (∏ r : Fin R_blk, ∏ m : Fin b, α' (p10c_TofIdx (vec_τ r) (idx r) m)) *
          p10c_pfA_term hb z_P ξ_P z_b ξ_b I_ch vec_τ idx
      else 0 := by
  let eBlock := p10c_eBlock R_blk b hb
  rw [← Equiv.prod_comp eBlock]
  simp_rw [hhyb]
  rw [Fintype.prod_sum]
  let eT : (Σ vec_τ : Fin R_blk → Fin ν → Fin (b + 1),
      ∀ (r : Fin R_blk) (κ : Fin ν), Fin (Nat.choose b (vec_τ r κ).1)) ≃
      (Fin R_blk × Fin b → Finset (Fin ν)) :=
    { toFun := fun ⟨vec_τ, idx⟩ rm => p10c_TofIdx (vec_τ rm.1) (idx rm.1) rm.2
      invFun := fun T_mat =>
        ⟨fun r κ => ⟨(Finset.univ.filter fun m : Fin b => κ ∈ T_mat (r, m)).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,
         fun r κ => subsetEquiv b _ ⟨Finset.univ.filter fun m : Fin b => κ ∈ T_mat (r, m), rfl⟩⟩
      left_inv := fun ⟨vec_τ, idx⟩ => by
        have hv : (fun r κ => (⟨(Finset.univ.filter fun m : Fin b => κ ∈ p10c_TofIdx (vec_τ r) (idx r) m).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ : Fin (b + 1))) = vec_τ := by
          funext r κ; apply Fin.ext; dsimp only
          have hset : (Finset.univ.filter fun m : Fin b => κ ∈ p10c_TofIdx (vec_τ r) (idx r) m) =
              ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by ext m; simp [p10c_TofIdx]
          rw [hset]; exact ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
        have hidx_eq : ∀ (v₁ v₂ : Fin R_blk → Fin ν → Fin (b + 1)) (_ : v₁ = v₂)
            (f₁ : ∀ r κ, Fin (Nat.choose b (v₁ r κ).1)) (f₂ : ∀ r κ, Fin (Nat.choose b (v₂ r κ).1)),
            (∀ r κ, ((subsetEquiv b (v₁ r κ)).symm (f₁ r κ)).1 = ((subsetEquiv b (v₂ r κ)).symm (f₂ r κ)).1) →
            HEq f₁ f₂ := by
          rintro v₁ _ rfl f₁ f₂ h; rw [heq_eq_eq]; funext r κ
          exact (subsetEquiv b (v₁ r κ)).symm.injective (Subtype.ext (h r κ))
        exact Sigma.ext hv (hidx_eq _ _ hv _ _ fun r κ => by rw [Equiv.symm_apply_apply]; ext m; simp [p10c_TofIdx])
      right_inv := fun T_mat => funext fun ⟨r, m⟩ => by ext κ; simp [p10c_TofIdx] }
  rw [← Equiv.sum_comp eT, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun vec_τ _ => ?_
  by_cases hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen
  · rw [if_pos hτ_ok]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_prod_type]; rfl
    · unfold p10c_pfA_term
      rw [Finset.prod_mul_distrib, ← Equiv.prod_comp eBlock, ← Equiv.prod_comp eBlock]
      have hpf_congr : ∀ (z0 : Fin (s_cell + ν) → K) (m₁ m₂ : Fin (s_cell + ν) → ℕ)
          (I₁ : ∀ x, StrictPart (m₁ x)) (I₂ : ∀ x, StrictPart (m₂ x)),
          (∀ x, (I₁ x).1 = (I₂ x).1) →
          pfaffianList (cauchyPairEntry z0) (cauchyVerts I₁) =
          pfaffianList (cauchyPairEntry z0) (cauchyVerts I₂) := fun z0 _ _ I₁ I₂ hI => by
        congr 1; unfold cauchyVerts; refine List.flatMap_congr fun x _ => by rw [hI x]
      congr 1
      · refine Finset.prod_congr rfl fun rm _ => hpf_congr _ _ _ _ _ fun x => ?_
        cases x using Fin.addCases with
        | left i => simp only [Fin.addCases_left]
        | right κ =>
          simp only [Fin.addCases_right]
          rw [show (p10c_eBlock R_blk b hb).symm (eBlock rm) = rm from Equiv.symm_apply_apply eBlock rm]
          simp only [eT, Equiv.coe_fn_mk, p10c_TofIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      · refine Finset.prod_congr rfl fun rm _ => hpf_congr _ _ _ _ _ fun x => ?_
        cases x using Fin.addCases with
        | left i => simp only [Fin.addCases_left]
        | right κ =>
          simp only [Fin.addCases_right]
          rw [show (p10c_eBlock R_blk b hb).symm (eBlock rm) = rm from Equiv.symm_apply_apply eBlock rm]
          simp only [eT, Equiv.coe_fn_mk, p10c_TofIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [if_neg hτ_ok]
    refine Finset.sum_eq_zero fun idx _ => ?_
    push Not at hτ_ok; obtain ⟨r0, hr0⟩ := hτ_ok
    have h0 : ∃ m0 : Fin b, α' (p10c_TofIdx (vec_τ r0) (idx r0) m0) = 0 := by
      by_contra hall; push Not at hall
      have hsum_le : (∑ m : Fin b, (p10c_TofIdx (vec_τ r0) (idx r0) m).card) ≤ b * N_gen :=
        (Finset.sum_le_sum fun m _ => (hα'_supp _ (hall m)).1).trans (by simp)
      have hsum_eq : (∑ m : Fin b, (p10c_TofIdx (vec_τ r0) (idx r0) m).card) = ∑ κ : Fin ν, (vec_τ r0 κ).1 := by
        simp_rw [p10c_TofIdx, Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [← Finset.card_filter]
        have hset : (Finset.univ.filter fun m : Fin b => m ∈ ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).1) =
            ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).1 := by ext m; simp
        rw [hset]; exact ((subsetEquiv b (vec_τ r0 κ)).symm (idx r0 κ)).2
      omega
    obtain ⟨m0, hm0⟩ := h0
    exact Finset.prod_eq_zero (Finset.mem_univ (r0, m0)) (by dsimp only [eT, Equiv.coe_fn_mk]; rw [hm0, zero_mul])

private def p10c_plantTable {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ} (hb : 1 ≤ b)
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
    (s_br : (Fin ν → Fin (b + 1)) → Fin N_max)
    (E_A_ch : Fin ν → Fin (R_blk * b + 1))
    (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
    (κ : Fin ν) (sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool)
    (F_A_κ : StrictPartPow (R_blk * b) (E_A_ch κ).1)
    (F_B_κ : StrictPartPow (2 * R_blk) (E_B_ch κ).1) : K :=
  match p10c_decodeSel R_blk ν b M_B_max sel with
  | none => 0
  | some (vτ, hB) =>
    if hglob : p10c_histOf vτ = hist ∧
        (∀ r, (∑ κ', (vτ r κ').1) ≤ b * N_gen) ∧
        (∀ r κ', (hB r κ').1 ≤ M_κ (vτ r) κ') ∧
        (∀ τ, (hist τ).1 = 0 → (s_br τ).1 = 0) ∧
        p10c_okFA hb vτ κ F_A_κ ∧ p10c_okFB hB κ F_B_κ then
      ∏ τ : Fin ν → Fin (b + 1),
        if hpos : 1 ≤ (p10c_histOf vτ τ).1 then
          have hτ_le : (∑ κ', (τ κ').1) ≤ b * N_gen := by
            rw [← p10c_fiberOf_mem vτ τ ⟨0, hpos⟩]; exact hglob.2.1 _
          let h_fib : Fin (p10c_histOf vτ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1) := fun i κ' =>
            ⟨(hB (p10c_fiberOf vτ τ i) κ').1, Nat.lt_succ_of_le
              (le_of_le_of_eq (hglob.2.2.1 (p10c_fiberOf vτ τ i) κ')
                (congrArg (fun x => M_κ x κ') (p10c_fiberOf_mem vτ τ i)))⟩
          let w₀_fib : ∀ i : Fin (p10c_histOf vτ τ).1, StrictPart (h_fib i κ).1 := fun i =>
            ⟨F_B_κ.1 ⟨2 * (p10c_fiberOf vτ τ i).1, by omega⟩, (hglob.2.2.2.2.2 (p10c_fiberOf vτ τ i)).1⟩
          let w₁_fib : ∀ i : Fin (p10c_histOf vτ τ).1, StrictPart (h_fib i κ).1 := fun i =>
            ⟨F_B_κ.1 ⟨2 * (p10c_fiberOf vτ τ i).1 + 1, by omega⟩, (hglob.2.2.2.2.2 (p10c_fiberOf vτ τ i)).2⟩
          let idx_fib : Fin (p10c_histOf vτ τ).1 → Fin (Nat.choose b (τ κ).1) := fun i =>
            subsetEquiv b (τ κ) ⟨Finset.univ.filter fun m : Fin b =>
              0 ∈ F_A_κ.1 (p10c_eBlock R_blk b hb (p10c_fiberOf vτ τ i, m)),
              (hglob.2.2.2.2.1.2 (p10c_fiberOf vτ τ i)).trans
                (congrArg (fun x => (x κ).1) (p10c_fiberOf_mem vτ τ i))⟩
          L_plant τ hτ_le (p10c_histOf vτ τ).1 hpos κ (s_br τ) h_fib w₀_fib w₁_fib idx_fib
        else 1
    else 0

private def p10c_hB_core {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ}
    (ξ : Fin ν → K) (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1))
    (hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ)
    (s_br : (Fin ν → Fin (b + 1)) → Fin N_max)
    (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) : K :=
  ∑ w₀ : ∀ κ r, StrictPart (h_B r κ).1, ∑ w₁ : ∀ κ r, StrictPart (h_B r κ).1,
    (∏ κ : Fin ν, ∏ τ : Fin ν → Fin (b + 1),
      if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
        have hτ_le : (∑ κ', (τ κ').1) ≤ b * N_gen := by
          rw [← p10c_fiberOf_mem vec_τ τ ⟨0, hpos⟩]; exact hτ_ok _
        let h_fib : Fin (p10c_histOf vec_τ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1) := fun i κ' =>
          ⟨(h_B (p10c_fiberOf vec_τ τ i) κ').1, Nat.lt_succ_of_le
            (le_of_le_of_eq (hhB (p10c_fiberOf vec_τ τ i) κ')
              (congrArg (fun x => M_κ x κ') (p10c_fiberOf_mem vec_τ τ i)))⟩
        L_plant τ hτ_le (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h_fib
          (fun i => w₀ κ (p10c_fiberOf vec_τ τ i))
          (fun i => w₁ κ (p10c_fiberOf vec_τ τ i))
          (fun i => ⟨(idx (p10c_fiberOf vec_τ τ i) κ).1,
            Nat.lt_of_lt_of_eq (idx (p10c_fiberOf vec_τ τ i) κ).2
              (congrArg (fun x => Nat.choose b (x κ).1) (p10c_fiberOf_mem vec_τ τ i))⟩)
      else 1) *
    (∏ r : Fin R_blk,
      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₀ κ r)) *
      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₁ κ r)))

private lemma p10c_collapse_hB {K : Type} [Field K] {s_cell ν R_blk b N_max N_gen M_B_max E_B_tot_cap : ℕ}
    (hν : 1 < ν) (hb : 1 ≤ b)
    (z_P : Fin s_cell → K) (ξ_P : Fin ν → K) (z_b : Fin s_cell → K) (ξ_b : Fin ν → K) (ξ : Fin ν → K)
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hEB_cap : ∀ (vec_τ : Fin R_blk → Fin ν → Fin (b + 1)),
      (∀ r, (∑ κ, (vec_τ r κ).1) ≤ b * N_gen) →
      ∀ (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)),
      (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) →
      (∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1) ≤ E_B_tot_cap)
    (I_ch : Fin (R_blk * b) → Fin s_cell → Finset ℕ)
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)) :
    let BType := Fin ν → Fin (b + 1)
    let plantTable := p10c_plantTable (R_blk := R_blk) (N_max := N_max) (N_gen := N_gen) (M_B_max := M_B_max) hb M_κ L_plant
    (∑ hist : BType → Fin (R_blk + 1), ∑ s_br : BType → Fin N_max,
      ∑ E_A_ch : Fin ν → Fin (R_blk * b + 1), ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
        if (∑ τ : BType, (hist τ).1) = R_blk ∧
           (∑ κ : Fin ν, (E_A_ch κ).1) ≤ R_blk * b * N_gen ∧
           (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
           (∀ κ : Fin ν, (E_B_ch κ).1 % 2 = 0) then
          ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch κ).1,
            ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
              if ∀ (κ : Fin ν) (r : Fin R_blk),
                    (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ
                  (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) *
                (∏ sp : Fin (R_blk * b),
                  pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                    (cauchyVerts
                      (m := Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                        (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                      (Fin.addCases
                        (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                        (fun i => ⟨I_ch sp i, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                (∏ sp : Fin (R_blk * b),
                  pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                    (cauchyVerts
                      (m := Fin.append (fun _ => 0) (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                      (Fin.addCases
                        (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                        (fun _ => ⟨∅, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                (∏ sp' : Fin (2 * R_blk),
                  pfaffianList (cauchyPairEntry ξ)
                    (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                      (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
              else 0
        else 0) =
    if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
      ∑ s_br : BType → Fin N_max,
        if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
          ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
            p10c_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx *
            p10c_pfA_term hb z_P ξ_P z_b ξ_b I_ch vec_τ idx
        else 0
    else 0 := by
  intro BType plantTable
  dsimp only [p10c_hB_core]
  let κ0 : Fin ν := ⟨0, by omega⟩
  let eBlock := p10c_eBlock R_blk b hb
  let EA0 : Fin ν → Fin (R_blk * b + 1) := fun κ =>
    ⟨∑ r : Fin R_blk, (vec_τ r κ).1, Nat.lt_succ_of_le (
      (Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (vec_τ r κ).2).trans (by simp))⟩
  let EB0 : Fin ν → Fin (2 * R_blk * M_B_max + 1) := fun κ =>
    ⟨2 * ∑ r : Fin R_blk, (h_B r κ).1, Nat.lt_succ_of_le (by
      have hle : (∑ r : Fin R_blk, (h_B r κ).1) ≤ R_blk * M_B_max :=
        (Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (h_B r κ).2).trans (by simp)
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle)⟩
  let e2r : Fin R_blk × Fin 2 ≃ Fin (2 * R_blk) :=
    { toFun := fun ⟨r, p⟩ => ⟨2 * r.1 + p.1, by omega⟩
      invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
      left_inv := fun ⟨r, p⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun sp => Fin.ext (by dsimp; omega) }
  rw [Finset.sum_eq_single (p10c_histOf vec_τ)]
  · by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
    · rw [dif_pos hhB]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr]
        have hEA_uniq : ∀ (E_A : Fin ν → Fin (R_blk * b + 1)) (F_A : ∀ κ, StrictPartPow (R_blk * b) (E_A κ).1),
            (∀ κ, p10c_okFA hb vec_τ κ (F_A κ)) → E_A = EA0 := by
          intro E_A F_A hok
          funext κ; apply Fin.ext; dsimp only [EA0]
          rw [← (F_A κ).2, ← Equiv.sum_comp eBlock, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← (hok κ).2 r, Finset.card_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          rcases (hok κ).1 r m with h0 | h0 <;> simp [eBlock, h0]
        have hEB_uniq : ∀ (E_B : Fin ν → Fin (2 * R_blk * M_B_max + 1)) (F_B : ∀ κ, StrictPartPow (2 * R_blk) (E_B κ).1),
            (∀ κ, p10c_okFB h_B κ (F_B κ)) → E_B = EB0 := by
          intro E_B F_B hok
          funext κ; apply Fin.ext; dsimp only [EB0]
          rw [← (F_B κ).2, ← Equiv.sum_comp e2r, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_two]
          have h1 := (hok κ r).1; have h2 := (hok κ r).2
          have hs0 : e2r (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [e2r])
          have hs1 : e2r (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [e2r])
          rw [hs0, hs1, h1, h2]; omega
        rw [Finset.sum_eq_single EA0]
        · rw [Finset.sum_eq_single EB0]
          · have hcond_ok : (∑ τ : BType, (p10c_histOf vec_τ τ).1) = R_blk ∧
                (∑ κ : Fin ν, (EA0 κ).1) ≤ R_blk * b * N_gen ∧
                (∑ κ : Fin ν, (EB0 κ).1) ≤ E_B_tot_cap ∧
                (∀ κ : Fin ν, (EB0 κ).1 % 2 = 0) := by
              refine ⟨p10c_histOf_sum vec_τ, ?_, hEB_cap vec_τ hτ_ok h_B hhB, fun κ => by dsimp [EB0]; omega⟩
              dsimp only [EA0]; rw [Finset.sum_comm]
              have hsum_r : (∑ r : Fin R_blk, ∑ κ : Fin ν, (vec_τ r κ).1) ≤ R_blk * (b * N_gen) :=
                (Finset.sum_le_sum fun r _ => hτ_ok r).trans (by simp)
              nlinarith
            rw [if_pos hcond_ok]
            let mkFA (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) (κ : Fin ν) :
                StrictPartPow (R_blk * b) (EA0 κ).1 :=
              ⟨fun sp =>
                let rm := eBlock.symm sp
                if rm.2 ∈ ((subsetEquiv b (vec_τ rm.1 κ)).symm (idx rm.1 κ)).1 then {0} else ∅, by
                rw [← Equiv.sum_comp eBlock, Fintype.sum_prod_type]
                dsimp only [EA0]
                refine Finset.sum_congr rfl fun r _ => ?_
                have hcard := ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
                rw [← hcard, Finset.card_eq_sum_ones]
                have hsum_m : (∑ m : Fin b, ∑ x ∈ (if (eBlock.symm (eBlock (r, m))).2 ∈
                    ((subsetEquiv b (vec_τ (eBlock.symm (eBlock (r, m))).1 κ)).symm
                      (idx (eBlock.symm (eBlock (r, m))).1 κ)).1 then ({0} : Finset ℕ) else ∅), (2 * x + 1)) =
                    ∑ m : Fin b, if m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 then 1 else 0 :=
                  Finset.sum_congr rfl fun m _ => by rw [Equiv.symm_apply_apply]; split_ifs <;> simp
                rw [hsum_m, ← Finset.sum_filter]
                have hfilt : (Finset.univ.filter fun m : Fin b => m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1) =
                    ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by ext m; simp
                rw [hfilt]⟩
            let mkFB (w₀ w₁ : ∀ κ r, StrictPart (h_B r κ).1) (κ : Fin ν) :
                StrictPartPow (2 * R_blk) (EB0 κ).1 :=
              ⟨fun sp' => if sp'.1 % 2 = 0 then (w₀ κ ⟨sp'.1 / 2, by omega⟩).1 else (w₁ κ ⟨sp'.1 / 2, by omega⟩).1, by
                rw [← Equiv.sum_comp e2r, Fintype.sum_prod_type]
                dsimp only [EB0]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Fin.sum_univ_two]
                have h0 : (e2r (r, 0)).1 % 2 = 0 := by dsimp [e2r]; omega
                have h1 : (e2r (r, 1)).1 % 2 ≠ 0 := by dsimp [e2r]; omega
                have hd0 : (⟨(e2r (r, 0)).1 / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp [e2r]; omega)
                have hd1 : (⟨(e2r (r, 1)).1 / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp [e2r]; omega)
                rw [if_pos h0, if_neg h1, hd0, hd1, (w₀ κ r).2, (w₁ κ r).2]; omega⟩
            have hmkFA_inj : Function.Injective mkFA := fun idx₁ idx₂ h => by
              funext r κ; apply (subsetEquiv b (vec_τ r κ)).symm.injective; apply Subtype.ext; ext m
              have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) (eBlock (r, m))
              dsimp only [mkFA] at hsp; rw [Equiv.symm_apply_apply] at hsp
              by_cases h1 : m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx₁ r κ)).1 <;>
                by_cases h2 : m ∈ ((subsetEquiv b (vec_τ r κ)).symm (idx₂ r κ)).1 <;>
                simp [h1, h2] at hsp ⊢
            have hmkFB_inj : Function.Injective (fun p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1) => mkFB p.1 p.2) := by
              rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ h
              refine Prod.ext (funext fun κ => funext fun r => Subtype.ext ?_)
                (funext fun κ => funext fun r => Subtype.ext ?_)
              · have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) ⟨2 * r.1, by omega⟩
                dsimp only [mkFB] at hsp
                have hm : (2 * r.1) % 2 = 0 := by omega
                have hd : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                rw [if_pos hm, if_pos hm, hd] at hsp; exact hsp
              · have hsp := congrFun (congrArg Subtype.val (congrFun h κ)) ⟨2 * r.1 + 1, by omega⟩
                dsimp only [mkFB] at hsp
                have hm : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                have hd : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                rw [if_neg hm, if_neg hm, hd] at hsp; exact hsp
            have hFA_img : ∀ F_A : ∀ κ, StrictPartPow (R_blk * b) (EA0 κ).1,
                (∀ κ, p10c_okFA hb vec_τ κ (F_A κ)) → ∃ idx, mkFA idx = F_A := by
              intro F_A hok
              refine ⟨fun r κ => subsetEquiv b (vec_τ r κ) ⟨Finset.univ.filter fun m : Fin b =>
                0 ∈ (F_A κ).1 (eBlock (r, m)), (hok κ).2 r⟩, ?_⟩
              funext κ; apply Subtype.ext; funext sp; dsimp only [mkFA]
              set rm := eBlock.symm sp
              rw [Equiv.symm_apply_apply]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hrm_eq : eBlock rm = sp := Equiv.apply_symm_apply eBlock sp
              rw [hrm_eq]
              have hok_rm := (hok κ).1 rm.1 rm.2; rw [hrm_eq] at hok_rm
              rcases hok_rm with h0 | h0 <;> simp [h0]
            have hFB_img : ∀ F_B : ∀ κ, StrictPartPow (2 * R_blk) (EB0 κ).1,
                (∀ κ, p10c_okFB h_B κ (F_B κ)) →
                ∃ p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1), mkFB p.1 p.2 = F_B := by
              intro F_B hok
              refine ⟨(fun κ r => ⟨(F_B κ).1 ⟨2 * r.1, by omega⟩, (hok κ r).1⟩,
                       fun κ r => ⟨(F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (hok κ r).2⟩), ?_⟩
              funext κ; apply Subtype.ext; funext sp'; dsimp only [mkFB]
              split_ifs <;> exact congrArg (F_B κ).1 (Fin.ext (by dsimp; omega))
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkFA))]
            · rw [Finset.sum_image (fun _ _ _ _ h => hmkFA_inj h)]
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : (∀ κ r, StrictPart (h_B r κ).1) × (∀ κ r, StrictPart (h_B r κ).1) => mkFB p.1 p.2))]
              · rw [Finset.sum_image (fun _ _ _ _ h => hmkFB_inj h), Fintype.sum_prod_type]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₀ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₁ _ => ?_
                have hpar_FB : ∀ (κ : Fin ν) (r : Fin R_blk),
                    (∑ x ∈ (mkFB w₀ w₁ κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                    (∑ x ∈ (mkFB w₀ w₁ κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 := fun κ r => by
                  dsimp only [mkFB]
                  have h0 : (2 * r.1) % 2 = 0 := by omega
                  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                  have hd0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  rw [if_pos h0, if_neg h1, hd0, hd1, (w₀ κ r).2, (w₁ κ r).2]
                rw [if_pos hpar_FB]
                have hokFA_mk : ∀ κ, p10c_okFA hb vec_τ κ (mkFA idx κ) := fun κ => by
                  refine ⟨fun r m => ?_, fun r => ?_⟩
                  · dsimp only [mkFA]; rw [Equiv.symm_apply_apply]; split_ifs <;> simp
                  · dsimp only [mkFA]
                    have hset : (Finset.univ.filter fun m : Fin b =>
                        0 ∈ (if (eBlock.symm (eBlock (r, m))).2 ∈
                            ((subsetEquiv b (vec_τ (eBlock.symm (eBlock (r, m))).1 κ)).symm
                              (idx (eBlock.symm (eBlock (r, m))).1 κ)).1
                          then ({0} : Finset ℕ) else ∅)) =
                        ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).1 := by
                      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [Equiv.symm_apply_apply]
                      split_ifs with hm <;> simp [hm]
                    rw [show p10c_eBlock R_blk b hb = eBlock from rfl, hset]
                    exact ((subsetEquiv b (vec_τ r κ)).symm (idx r κ)).2
                have hokFB_mk : ∀ κ, p10c_okFB h_B κ (mkFB w₀ w₁ κ) := fun κ r => by
                  dsimp only [mkFB]
                  have h0 : (2 * r.1) % 2 = 0 := by omega
                  have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                  have hd0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                  rw [if_pos h0, if_neg h1, hd0, hd1]; exact ⟨(w₀ κ r).2, (w₁ κ r).2⟩
                have htab_eq : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br EA0 EB0 κ
                    (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (mkFA idx κ) (mkFB w₀ w₁ κ)) =
                    ∏ κ : Fin ν, ∏ τ : BType,
                      if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
                        have hτ_le : (∑ κ', (τ κ').1) ≤ b * N_gen := by
                          rw [← p10c_fiberOf_mem vec_τ τ ⟨0, hpos⟩]; exact hτ_ok _
                        let h_fib : Fin (p10c_histOf vec_τ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1) := fun i κ' =>
                          ⟨(h_B (p10c_fiberOf vec_τ τ i) κ').1, Nat.lt_succ_of_le
                            (le_of_le_of_eq (hhB (p10c_fiberOf vec_τ τ i) κ')
                              (congrArg (fun x => M_κ x κ') (p10c_fiberOf_mem vec_τ τ i)))⟩
                        L_plant τ hτ_le (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h_fib
                          (fun i => w₀ κ (p10c_fiberOf vec_τ τ i))
                          (fun i => w₁ κ (p10c_fiberOf vec_τ τ i))
                          (fun i => ⟨(idx (p10c_fiberOf vec_τ τ i) κ).1,
                            Nat.lt_of_lt_of_eq (idx (p10c_fiberOf vec_τ τ i) κ).2
                              (congrArg (fun x => Nat.choose b (x κ).1) (p10c_fiberOf_mem vec_τ τ i))⟩)
                      else 1 := by
                  refine Finset.prod_congr rfl fun κ _ => ?_
                  dsimp only [plantTable, p10c_plantTable]
                  have hglob_mk : p10c_histOf vec_τ = p10c_histOf vec_τ ∧
                      (∀ r, (∑ κ', (vec_τ r κ').1) ≤ b * N_gen) ∧
                      (∀ r κ', (h_B r κ').1 ≤ M_κ (vec_τ r) κ') ∧
                      (∀ τ, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0) ∧
                      p10c_okFA hb vec_τ κ (mkFA idx κ) ∧ p10c_okFB h_B κ (mkFB w₀ w₁ κ) :=
                    ⟨rfl, hτ_ok, hhB, hsbr, hokFA_mk κ, hokFB_mk κ⟩
                  rw [p10c_decodeSel_encodeSel]; dsimp only; rw [dif_pos hglob_mk]
                  refine Finset.prod_congr rfl fun τ _ => ?_
                  by_cases hpos : 1 ≤ (p10c_histOf vec_τ τ).1
                  · rw [dif_pos hpos, dif_pos hpos]
                    congr 1
                    · funext i; apply Subtype.ext; dsimp only [mkFB]
                      have h0 : (2 * (p10c_fiberOf vec_τ τ i).1) % 2 = 0 := by omega
                      have hd0 : (⟨(2 * (p10c_fiberOf vec_τ τ i).1) / 2, by omega⟩ : Fin R_blk) = p10c_fiberOf vec_τ τ i :=
                        Fin.ext (by dsimp; omega)
                      rw [if_pos h0, hd0]
                    · funext i; apply Subtype.ext; dsimp only [mkFB]
                      have h1 : (2 * (p10c_fiberOf vec_τ τ i).1 + 1) % 2 ≠ 0 := by omega
                      have hd1 : (⟨(2 * (p10c_fiberOf vec_τ τ i).1 + 1) / 2, by omega⟩ : Fin R_blk) = p10c_fiberOf vec_τ τ i :=
                        Fin.ext (by dsimp; omega)
                      rw [if_neg h1, hd1]
                    · funext i
                      have hmem := p10c_fiberOf_mem vec_τ τ i
                      apply (subsetEquiv b (τ κ)).symm.injective
                      rw [Equiv.symm_apply_apply]; apply Subtype.ext; ext m
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkFA]
                      rw [show eBlock.symm (p10c_eBlock R_blk b hb (p10c_fiberOf vec_τ τ i, m)) =
                          (p10c_fiberOf vec_τ τ i, m) from Equiv.symm_apply_apply eBlock _]
                      have hsub_eq : ∀ (d₁ d₂ : Fin (b + 1)) (hd : d₁ = d₂) (x : Fin (Nat.choose b d₁.1)),
                          ((subsetEquiv b d₂).symm ⟨x.1, Nat.lt_of_lt_of_eq x.2 (congrArg (fun d => Nat.choose b d.1) hd)⟩).1 =
                          ((subsetEquiv b d₁).symm x).1 := by rintro d₁ _ rfl x; rfl
                      rw [hsub_eq (vec_τ (p10c_fiberOf vec_τ τ i) κ) (τ κ) (congrFun hmem κ) (idx (p10c_fiberOf vec_τ τ i) κ)]
                      split_ifs with hm <;> simp [hm]
                  · rw [dif_neg hpos, dif_neg hpos]
                have hpfB_eq : (∏ sp' : Fin (2 * R_blk),
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => ∑ x ∈ (mkFB w₀ w₁ κ).1 sp', (2 * x + 1))
                      (fun κ => ⟨(mkFB w₀ w₁ κ).1 sp', rfl⟩))) =
                    ∏ r : Fin R_blk,
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₀ κ r)) *
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_B r κ).1) (fun κ => w₁ κ r)) := by
                  rw [← Equiv.prod_comp e2r, Fintype.prod_prod_type]
                  refine Finset.prod_congr rfl fun r _ => ?_
                  rw [Fin.prod_univ_two]
                  have hpf_B_congr : ∀ (m₁ m₂ : Fin ν → ℕ) (I₁ : ∀ κ, StrictPart (m₁ κ)) (I₂ : ∀ κ, StrictPart (m₂ κ)),
                      (∀ κ, (I₁ κ).1 = (I₂ κ).1) →
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts I₁) =
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts I₂) := fun _ _ _ _ hI => by
                    congr 1; unfold cauchyVerts; refine List.flatMap_congr fun κ _ => by rw [hI κ]
                  congr 1
                  · refine hpf_B_congr _ _ _ _ fun κ => ?_
                    dsimp only [mkFB, e2r, Equiv.coe_fn_mk, Fin.val_zero]
                    have h0 : (2 * r.1 + 0) % 2 = 0 := by omega
                    have hd0 : (⟨(2 * r.1 + 0) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                    rw [if_pos h0, hd0]
                  · refine hpf_B_congr _ _ _ _ fun κ => ?_
                    dsimp only [mkFB, e2r, Equiv.coe_fn_mk, Fin.val_one]
                    have h1 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
                    have hd1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin R_blk) = r := Fin.ext (by dsimp; omega)
                    rw [if_neg h1, hd1]
                rw [htab_eq, hpfB_eq]
                unfold p10c_pfA_term
                dsimp only [mkFA, eBlock]
                ring
              · intro F_B _ hnot; split_ifs
                · have hnot_ok : ∃ κ, ¬ p10c_okFB h_B κ (F_B κ) := by
                    by_contra hall; push Not at hall; obtain ⟨p, hp⟩ := hFB_img F_B hall
                    exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
                  obtain ⟨κ1, hκ1⟩ := hnot_ok
                  have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br EA0 EB0 κ
                      (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (mkFA idx κ) (F_B κ)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                      dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
                      rw [dif_neg (fun h => hκ1 h.2.2.2.2.2)])
                  rw [h0, zero_mul, zero_mul, zero_mul]
                · rfl
            · intro F_A _ hnot; refine Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
              · have hnot_ok : ∃ κ, ¬ p10c_okFA hb vec_τ κ (F_A κ) := by
                  by_contra hall; push Not at hall; obtain ⟨idx, hidx⟩ := hFA_img F_A hall
                  exact hnot (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩)
                obtain ⟨κ1, hκ1⟩ := hnot_ok
                have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br EA0 EB0 κ
                    (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                    dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
                    rw [dif_neg (fun h => hκ1 h.2.2.2.2.1)])
                rw [h0, zero_mul, zero_mul, zero_mul]
              · rfl
          · intro E_B _ hne; split_ifs
            · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
              · have hnot_ok : ∃ κ, ¬ p10c_okFB h_B κ (F_B κ) := by
                  by_contra hall; push Not at hall; exact hne (hEB_uniq E_B F_B hall)
                obtain ⟨κ1, hκ1⟩ := hnot_ok
                have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br EA0 E_B κ
                    (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                    dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
                    rw [dif_neg (fun h => hκ1 h.2.2.2.2.2)])
                rw [h0, zero_mul, zero_mul, zero_mul]
              · rfl
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro E_A _ hne; refine Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
          · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
            · have hnot_ok : ∃ κ, ¬ p10c_okFA hb vec_τ κ (F_A κ) := by
                by_contra hall; push Not at hall; exact hne (hEA_uniq E_A F_A hall)
              obtain ⟨κ1, hκ1⟩ := hnot_ok
              have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br E_A E_B κ
                  (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ κ1) (by
                  dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
                  rw [dif_neg (fun h => hκ1 h.2.2.2.2.1)])
              rw [h0, zero_mul, zero_mul, zero_mul]
            · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hsbr]
        refine Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_; split_ifs
        · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
          · have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br E_A E_B κ
                (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ κ0) (by
                dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
                rw [dif_neg (fun h => hsbr h.2.2.2.1)])
            rw [h0, zero_mul, zero_mul, zero_mul]
          · rfl
        · rfl
    · rw [dif_neg hhB]
      refine Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
      split_ifs
      · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
        · have h0 : (∏ κ : Fin ν, plantTable (p10c_histOf vec_τ) s_br E_A E_B κ
              (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ κ0) (by
              dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
              rw [dif_neg (fun h => hhB h.2.2.1)])
          rw [h0, zero_mul, zero_mul, zero_mul]
        · rfl
      · rfl
  · intro hist _ hne
    refine Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
    split_ifs
    · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
      · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ
            (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ κ0) (by
            dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
            rw [dif_neg (fun h => hne h.1.symm)])
        rw [h0, zero_mul, zero_mul, zero_mul]
      · rfl
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma p10c_fiber_plant {K : Type} [Field K] {ν R_blk b N_max N_gen M_B_max : ℕ}
    (hNmax : 1 ≤ N_max) (ξ : Fin ν → K)
    (M_κ : (Fin ν → Fin (b + 1)) → Fin ν → ℕ)
    (hM_le_max : ∀ τ : Fin ν → Fin (b + 1), (∑ κ, (τ κ).1) ≤ b * N_gen → ∀ κ, M_κ τ κ ≤ M_B_max)
    (c_J : ∀ τ : Fin ν → Fin (b + 1), (∀ κ, Fin (Nat.choose b (τ κ).1)) → K)
    (L_plant : ∀ (τ : Fin ν → Fin (b + 1)), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
      ∀ (d : ℕ), 1 ≤ d → ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → K)
    (hL_plant : ∀ (τ : Fin ν → Fin (b + 1)) (hτ : (∑ κ, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d)
        (idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1)),
        (∏ r : Fin d, c_J τ (fun κ => idx κ r)) =
          ∑ s : Fin N_max, ∑ h : Fin d → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
              ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                (∏ κ, L_plant τ hτ d hd κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                (∏ r : Fin d,
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                  pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))
    (vec_τ : Fin R_blk → Fin ν → Fin (b + 1))
    (hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen)
    (idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1)) :
    let BType := Fin ν → Fin (b + 1)
    (∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
        ∑ s_br : BType → Fin N_max,
          if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
            p10c_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
          else 0
      else 0) =
    ∏ r : Fin R_blk, c_J (vec_τ r) (idx r) := by
  intro BType; dsimp only [p10c_hB_core]
  let eFib := p10c_eFib vec_τ
  let hτ_of : ∀ (τ : BType), 1 ≤ (p10c_histOf vec_τ τ).1 → (∑ κ', (τ κ').1) ≤ b * N_gen :=
    fun τ hpos => by rw [← p10c_fiberOf_mem vec_τ τ ⟨0, hpos⟩]; exact hτ_ok _
  let idxFib (τ : BType) (κ : Fin ν) (i : Fin (p10c_histOf vec_τ τ).1) : Fin (Nat.choose b (τ κ).1) :=
    ⟨(idx (p10c_fiberOf vec_τ τ i) κ).1,
      Nat.lt_of_lt_of_eq (idx (p10c_fiberOf vec_τ τ i) κ).2
        (congrArg (fun x => Nat.choose b (x κ).1) (p10c_fiberOf_mem vec_τ τ i))⟩
  let HFib := ∀ τ : BType, Fin (p10c_histOf vec_τ τ).1 → ∀ κ : Fin ν, Fin (M_κ τ κ + 1)
  have hRHS_expand : (∏ r : Fin R_blk, c_J (vec_τ r) (idx r)) =
      ∑ s_br : BType → Fin N_max,
        if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
          ∑ h_all : HFib,
            ∑ w₀ : ∀ τ κ i, StrictPart (h_all τ i κ).1, ∑ w₁ : ∀ τ κ i, StrictPart (h_all τ i κ).1,
              ∏ τ : BType,
                if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
                  (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) (h_all τ)
                    (fun i => w₀ τ κ i) (fun i => w₁ τ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (p10c_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₀ τ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₁ τ κ i)))
                else 1
        else 0 := by
    have hrhs_fib : (∏ r : Fin R_blk, c_J (vec_τ r) (idx r)) =
        ∏ τ : BType,
          ∑ s : Fin N_max,
            if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
              ∑ h : Fin (p10c_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
                ∑ w₀ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
                  ∑ w₁ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
                    (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ s h
                      (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                    (∏ i : Fin (p10c_histOf vec_τ τ).1,
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
            else if s.1 = 0 then 1 else 0 := by
      rw [← Equiv.prod_comp eFib, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun τ _ => ?_
      by_cases hpos : 1 ≤ (p10c_histOf vec_τ τ).1
      · simp_rw [dif_pos hpos]
        have hcJ_eq : (∏ i : Fin (p10c_histOf vec_τ τ).1, c_J (vec_τ (eFib ⟨τ, i⟩)) (idx (eFib ⟨τ, i⟩))) =
            ∏ i : Fin (p10c_histOf vec_τ τ).1, c_J τ (fun κ => idxFib τ κ i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hcast : ∀ (τ₁ τ₂ : BType) (h : τ₁ = τ₂) (x : ∀ κ, Fin (Nat.choose b (τ₁ κ).1)),
              c_J τ₁ x = c_J τ₂ (fun κ => ⟨(x κ).1, Nat.lt_of_lt_of_eq (x κ).2
                (congrArg (fun t => Nat.choose b (t κ).1) h)⟩) := by rintro τ₁ _ rfl x; rfl
          exact hcast _ _ (p10c_fiberOf_mem vec_τ τ i) (idx (p10c_fiberOf vec_τ τ i))
        rw [hcJ_eq]; exact hL_plant τ (hτ_of τ hpos) _ hpos (idxFib τ)
      · simp_rw [dif_neg hpos]
        have hempty : (Finset.univ : Finset (Fin (p10c_histOf vec_τ τ).1)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro i; have hi := i.2; omega
        rw [hempty, Finset.prod_empty, Finset.sum_eq_single ⟨0, hNmax⟩]
        · simp
        · intro s _ hs; rw [if_neg (fun h => hs (Fin.ext h))]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrhs_fib, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s_br _ => ?_
    by_cases hsbr : ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
    · rw [if_pos hsbr]
      have hrw_h : ∀ τ : BType,
          (if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
            ∑ h : Fin (p10c_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
              ∑ w₀ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
                ∑ w₁ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
                  (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h
                    (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (p10c_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
           else if (s_br τ).1 = 0 then (1 : K) else 0) =
          ∑ h : Fin (p10c_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
            ∑ w₀ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
              ∑ w₁ : ∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1,
                if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
                  (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h
                    (fun i => w₀ κ i) (fun i => w₁ κ i) (idxFib τ κ)) *
                  (∏ i : Fin (p10c_histOf vec_τ τ).1,
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₀ κ i)) *
                    pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h i κ).1) (fun κ => w₁ κ i)))
                else 1 := fun τ => by
        by_cases hpos : 1 ≤ (p10c_histOf vec_τ τ).1
        · simp only [dif_pos hpos]
        · simp only [dif_neg hpos, if_pos (hsbr τ (by omega))]
          have : Unique (Fin (p10c_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1)) :=
            ⟨⟨fun i => (by have hi := i.2; omega : False).elim⟩, fun f => funext fun i => (by have hi := i.2; omega : False).elim⟩
          have : ∀ h : Fin (p10c_histOf vec_τ τ).1 → ∀ κ, Fin (M_κ τ κ + 1),
              Unique (∀ κ, ∀ i : Fin (p10c_histOf vec_τ τ).1, StrictPart (h i κ).1) := fun _ =>
            ⟨⟨fun _ i => (by have hi := i.2; omega : False).elim⟩, fun f => funext fun _ => funext fun i => (by have hi := i.2; omega : False).elim⟩
          simp
      rw [Finset.prod_congr rfl (fun τ _ => hrw_h τ), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun h_all _ => ?_
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun w₀ _ => Fintype.prod_sum _
    · rw [if_neg hsbr]; push Not at hsbr; obtain ⟨τ0, hτ0, hs0⟩ := hsbr
      exact Finset.prod_eq_zero (Finset.mem_univ τ0) (by rw [dif_neg (by omega), if_neg hs0])
  rw [hRHS_expand]
  let mkHB (h_all : HFib) : Fin R_blk → Fin ν → Fin (M_B_max + 1) := fun r κ =>
    let p := eFib.symm r
    ⟨(h_all p.1 p.2 κ).1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ (h_all p.1 p.2 κ).2)
      (hM_le_max p.1 (hτ_ok r) κ))⟩
  have hmkHB_inj : Function.Injective mkHB := fun h₁ h₂ heq => by
    funext τ i κ; apply Fin.ext
    have hr := congrArg Fin.val (congrFun (congrFun heq (p10c_fiberOf vec_τ τ i)) κ)
    dsimp only [mkHB] at hr
    have hinv : eFib.symm (p10c_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
    have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (p10c_histOf vec_τ τ).1) (_ : p₁ = p₂) (f : HFib),
        (f p₁.1 p₁.2 κ).1 = (f p₂.1 p₂.2 κ).1 := by rintro p₁ _ rfl _; rfl
    rw [hcast _ _ hinv h₁, hcast _ _ hinv h₂] at hr; exact hr
  have hmkHB_ok : ∀ h_all : HFib, ∀ r κ, (mkHB h_all r κ).1 ≤ M_κ (vec_τ r) κ := fun h_all r κ =>
    Nat.le_of_lt_succ (h_all (eFib.symm r).1 (eFib.symm r).2 κ).2
  have hmkHB_img : ∀ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) → ∃ h_all : HFib, mkHB h_all = h_B := fun h_B hhB =>
    ⟨fun τ i κ => ⟨(h_B (p10c_fiberOf vec_τ τ i) κ).1, Nat.lt_succ_of_le
        (le_of_le_of_eq (hhB (p10c_fiberOf vec_τ τ i) κ)
          (congrArg (fun x => M_κ x κ) (p10c_fiberOf_mem vec_τ τ i)))⟩,
     funext fun r => funext fun κ => Fin.ext (congrArg (fun x => (h_B x κ).1) (eFib.right_inv r))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkHB))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hmkHB_inj h)]
    trans ∑ h_all : HFib, ∑ s_br : BType → Fin N_max,
      if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
        ∑ w₀ : ∀ τ κ i, StrictPart (h_all τ i κ).1, ∑ w₁ : ∀ τ κ i, StrictPart (h_all τ i κ).1,
          ∏ τ : BType,
            if hpos : 1 ≤ (p10c_histOf vec_τ τ).1 then
              (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) (h_all τ)
                (fun i => w₀ τ κ i) (fun i => w₁ τ κ i) (idxFib τ κ)) *
              (∏ i : Fin (p10c_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₀ τ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h_all τ i κ).1) (fun κ => w₁ τ κ i)))
            else 1
      else 0
    · refine Finset.sum_congr rfl fun h_all _ => ?_
      rw [dif_pos (hmkHB_ok h_all)]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr, if_pos hsbr]
        have hval_eq : ∀ τ i κ, (mkHB h_all (p10c_fiberOf vec_τ τ i) κ).1 = (h_all τ i κ).1 := fun τ i κ => by
          dsimp only [mkHB]
          have hinv : eFib.symm (p10c_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
          have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (p10c_histOf vec_τ τ).1) (_ : p₁ = p₂),
              (h_all p₁.1 p₁.2 κ).1 = (h_all p₂.1 p₂.2 κ).1 := by rintro p₁ _ rfl; rfl
          exact hcast _ _ hinv
        let eW : (∀ κ r, StrictPart (mkHB h_all r κ).1) ≃ (∀ τ κ i, StrictPart (h_all τ i κ).1) :=
          { toFun := fun w τ κ i => ⟨(w κ (p10c_fiberOf vec_τ τ i)).1, (w κ (p10c_fiberOf vec_τ τ i)).2.trans (hval_eq τ i κ)⟩
            invFun := fun w' κ r => ⟨(w' (eFib.symm r).1 κ (eFib.symm r).2).1, (w' (eFib.symm r).1 κ (eFib.symm r).2).2⟩
            left_inv := fun w => funext fun κ => funext fun r => Subtype.ext (congrArg (fun x => (w κ x).1) (eFib.right_inv r))
            right_inv := fun w' => funext fun τ => funext fun κ => funext fun i => Subtype.ext (by
              dsimp only
              have hinv : eFib.symm (p10c_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
              have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (p10c_histOf vec_τ τ).1) (_ : p₁ = p₂),
                  (w' p₁.1 κ p₁.2).1 = (w' p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
              exact hcast _ _ hinv) }
        rw [← Equiv.sum_comp eW.symm]
        refine Finset.sum_congr rfl fun w₀ _ => ?_
        rw [← Equiv.sum_comp eW.symm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.prod_comm, ← Equiv.prod_comp eFib, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ => ?_
        by_cases hpos : 1 ≤ (p10c_histOf vec_τ τ).1
        · rw [dif_pos hpos]; simp only [dif_pos hpos]
          have hfib_eq : (fun i κ' => (⟨(mkHB h_all (p10c_fiberOf vec_τ τ i) κ').1,
              Nat.lt_succ_of_le (le_of_le_of_eq (hmkHB_ok h_all (p10c_fiberOf vec_τ τ i) κ')
                (congrArg (fun x => M_κ x κ') (p10c_fiberOf_mem vec_τ τ i)))⟩ : Fin (M_κ τ κ' + 1))) = h_all τ :=
            funext fun i => funext fun κ' => Fin.ext (hval_eq τ i κ')
          have hgen_eq : ∀ (h₁ h₂ : Fin (p10c_histOf vec_τ τ).1 → ∀ κ', Fin (M_κ τ κ' + 1)) (_ : h₁ = h₂)
              (a₀ a₁ : ∀ κ i, StrictPart (h₁ i κ).1) (b₀ b₁ : ∀ κ i, StrictPart (h₂ i κ).1),
              (∀ κ i, (a₀ κ i).1 = (b₀ κ i).1) → (∀ κ i, (a₁ κ i).1 = (b₁ κ i).1) →
              (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h₁ (a₀ κ) (a₁ κ) (idxFib τ κ)) *
              (∏ i : Fin (p10c_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₁ i κ).1) (fun κ => a₀ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₁ i κ).1) (fun κ => a₁ κ i))) =
              (∏ κ, L_plant τ (hτ_of τ hpos) (p10c_histOf vec_τ τ).1 hpos κ (s_br τ) h₂ (b₀ κ) (b₁ κ) (idxFib τ κ)) *
              (∏ i : Fin (p10c_histOf vec_τ τ).1,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₂ i κ).1) (fun κ => b₀ κ i)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h₂ i κ).1) (fun κ => b₁ κ i))) := by
            rintro h₁ _ rfl a₀ a₁ b₀ b₁ h0 h1
            have ha0 : a₀ = b₀ := funext fun κ => funext fun i => Subtype.ext (h0 κ i)
            have ha1 : a₁ = b₁ := funext fun κ => funext fun i => Subtype.ext (h1 κ i)
            rw [ha0, ha1]
          refine hgen_eq _ _ hfib_eq _ _ _ _ (fun κ i => ?_) (fun κ i => ?_)
          · dsimp only [eW]
            have hinv : eFib.symm (p10c_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
            have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (p10c_histOf vec_τ τ).1) (_ : p₁ = p₂),
                (w₀ p₁.1 κ p₁.2).1 = (w₀ p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
            exact hcast _ _ hinv
          · dsimp only [eW]
            have hinv : eFib.symm (p10c_fiberOf vec_τ τ i) = ⟨τ, i⟩ := eFib.left_inv ⟨τ, i⟩
            have hcast : ∀ (p₁ p₂ : Σ τ : BType, Fin (p10c_histOf vec_τ τ).1) (_ : p₁ = p₂),
                (w₁ p₁.1 κ p₁.2).1 = (w₁ p₂.1 κ p₂.2).1 := by rintro p₁ _ rfl; rfl
            exact hcast _ _ hinv
        · have hempty : (Finset.univ : Finset (Fin (p10c_histOf vec_τ τ).1)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro i; have hi := i.2; omega
          rw [dif_neg hpos]; simp only [dif_neg hpos, Finset.prod_const_one, one_mul, hempty, Finset.prod_empty]
      · rw [if_neg hsbr, if_neg hsbr]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s_br _ => ?_
      by_cases hsbr : ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
      · rw [if_pos hsbr]; refine Finset.sum_congr rfl fun _ _ => if_pos hsbr
      · rw [if_neg hsbr]; exact Finset.sum_eq_zero fun _ _ => if_neg hsbr
  · intro h_B _ hnot
    by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
    · obtain ⟨h_all, hh⟩ := hmkHB_img h_B hhB
      exact (hnot (Finset.mem_image.mpr ⟨h_all, Finset.mem_univ _, hh⟩)).elim
    · rw [dif_neg hhB]

private lemma p10c_single_chunk {K : Type} [Field K] [Fintype K]
    (s_cell M_gen : ℕ) (hν : 1 < s_cell * M_gen)
    (z_P : Fin s_cell → K) (ξ_P : Fin (s_cell * M_gen) → K)
    (z_b : Fin s_cell → K) (ξ_b : Fin (s_cell * M_gen) → K)
    (ξ : Fin (s_cell * M_gen) → K)
    (hpf_nz : ∀ T : Finset (Fin (s_cell * M_gen)), T.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)
    (b N_max_br : ℕ) (hb : 1 ≤ b) (hNmax : 1 ≤ N_max_br)
    (hBinom : ∀ (τ : Fin (s_cell * M_gen) → Fin (b + 1)) (N_gen : ℕ),
      (∑ κ : Fin (s_cell * M_gen), (τ κ).1) ≤ b * N_gen →
      let ν := s_cell * M_gen
      let u : Fin ν → ℝ := fun κ =>
        (1 : ℝ) / (ν : ℝ) +
          min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
            (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
      (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
      (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
      (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))
    (hPlant : ∀ (τ : Fin (s_cell * M_gen) → Fin (b + 1)) (u : Fin (s_cell * M_gen) → ℝ),
      (∀ κ, 1 / ((s_cell * M_gen : ℕ) : ℝ) ≤ u κ ∧ u κ ≤ 2) →
      (∀ κ, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
      ∀ (c_J : (∀ κ, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
        let M_κ : Fin (s_cell * M_gen) → ℕ := fun κ =>
          Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
        ∃ L : ∀ κ : Fin (s_cell * M_gen), Fin N_max_br →
            ∀ h : Fin d → ∀ κ', Fin (M_κ κ' + 1),
              (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
              (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
          ∀ idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1),
            (∏ r : Fin d, c_J (fun κ => idx κ r)) =
              ∑ s : Fin N_max_br, ∑ h : Fin d → ∀ κ, Fin (M_κ κ + 1),
                ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                  ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
                    (∏ κ, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                    (∏ r : Fin d,
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                      pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))
    (R_blk N_gen : ℕ) (α : Finset (Fin (s_cell * M_gen)) → K)
    (hα_supp : ∀ T : Finset (Fin (s_cell * M_gen)), α T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) :
    let ν := s_cell * M_gen
    let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
    let BType := Fin ν → Fin (b + 1)
    let E_B_tot_cap :=
      Nat.ceil (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
    ∃ plantTable :
      ∀ (_hist : BType → Fin (R_blk + 1)) (_s_br : BType → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1)) (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν), (Fin (p10c_selW R_blk ν b M_B_max) → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 → StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K,
      ∀ I_ch : Fin (R_blk * b) → Fin s_cell → Finset ℕ,
        (∏ sp : Fin (R_blk * b),
          ∑ T : Finset (Fin ν), α T *
            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                (List.finRange s_cell).flatMap fun i => ((I_ch sp i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
        ∑ hist : BType → Fin (R_blk + 1),
          if (∑ τ : BType, (hist τ).1) = R_blk then
            ∑ s_br : BType → Fin N_max_br,
              ∑ E_A_ch : Fin ν → Fin (R_blk * b + 1),
                ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
                  if (∑ κ : Fin ν, (E_A_ch κ).1) ≤ R_blk * b * N_gen ∧
                     (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
                     (∀ κ : Fin ν, (E_B_ch κ).1 % 2 = 0) then
                    ∑ sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool,
                      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch κ).1,
                        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
                          if ∀ (κ : Fin ν) (r : Fin R_blk),
                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                            (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
                            (∏ sp : Fin (R_blk * b),
                              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                (cauchyVerts
                                  (m := Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                  (Fin.addCases
                                    (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                    (fun i => ⟨I_ch sp i, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                            (∏ sp : Fin (R_blk * b),
                              pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                                (cauchyVerts
                                  (m := Fin.append (fun _ => 0) (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                  (Fin.addCases
                                    (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                    (fun _ => ⟨∅, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                            (∏ sp' : Fin (2 * R_blk),
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                          else 0
                  else 0
          else 0 := by
  intro ν M_B_max BType E_B_tot_cap
  obtain ⟨hα'_supp, hhyb⟩ := part10c_hybrid_1species z_P ξ_P z_b ξ_b hpf_nz α hα_supp
  let α' : Finset (Fin ν) → K := fun T =>
    if T.card % 2 = 0 then α T / pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) else 0
  let uOf (τ : BType) (κ : Fin ν) : ℝ :=
    (1 : ℝ) / (ν : ℝ) + min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
      (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
  let M_κ (τ : BType) (κ : Fin ν) : ℕ :=
    Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst) ^ 2)
  have hM_le_max : ∀ (τ : BType), (∑ κ, (τ κ).1) ≤ b * N_gen → ∀ κ, M_κ τ κ ≤ M_B_max := by
    intro τ hτ κ
    have hu := (hBinom τ N_gen hτ).1 κ
    have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlam_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
    have hu0 : 0 ≤ uOf τ κ := le_trans (by positivity) hu.1
    have hmul : 2 * Real.log 2 * uOf τ κ ≤ 4 * Real.log 2 := by nlinarith [hu.2, hlog_pos]
    have hbase_nn : 0 ≤ (b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst := by positivity
    have hbase_le : (b : ℝ) * (2 * Real.log 2 * uOf τ κ) / lambdaConst ≤
        (b : ℝ) * (4 * Real.log 2) / lambdaConst := by gcongr
    exact Nat.floor_mono (by gcongr)
  have hEB_cap : ∀ (vec_τ : Fin R_blk → BType), (∀ r, (∑ κ, (vec_τ r κ).1) ≤ b * N_gen) →
      ∀ (h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1)), (∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ) →
      (∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1) ≤ E_B_tot_cap := by
    intro vec_τ hτ_ok h_B hhB_le
    have hreal : ((∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ) ≤
        2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
          (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
      rw [Nat.cast_sum]
      have hswap_sum : (∑ κ : Fin ν, ((2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ)) =
          2 * ∑ r : Fin R_blk, ∑ κ : Fin ν, ((h_B r κ).1 : ℝ) := by
        simp_rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
      rw [hswap_sum]
      have hper_r : ∀ r : Fin R_blk, (∑ κ : Fin ν, ((h_B r κ).1 : ℝ)) ≤
          (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
            (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
        intro r
        have hbin := hBinom (vec_τ r) N_gen (hτ_ok r)
        have hC_nn : 0 ≤ 2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2 := by positivity
        calc ∑ κ : Fin ν, ((h_B r κ).1 : ℝ)
            ≤ ∑ κ : Fin ν, (M_κ (vec_τ r) κ : ℝ) := Finset.sum_le_sum fun κ _ => Nat.cast_le.mpr (hhB_le r κ)
          _ ≤ ∑ κ : Fin ν, (2 * ((b : ℝ) * (2 * Real.log 2 * uOf (vec_τ r) κ) / lambdaConst) ^ 2) :=
              Finset.sum_le_sum fun κ _ => Nat.floor_le (by positivity)
          _ = (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * ∑ κ : Fin ν, (uOf (vec_τ r) κ) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ => by ring
          _ ≤ (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * ∑ κ : Fin ν, (2 * uOf (vec_τ r) κ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => ?_) hC_nn
              have hu := hbin.1 κ; have hu0 : 0 ≤ uOf (vec_τ r) κ := le_trans (by positivity) hu.1; nlinarith [hu.2]
          _ = (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) * (2 * ∑ κ : Fin ν, uOf (vec_τ r) κ) := by
              rw [← Finset.mul_sum]
          _ ≤ (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbin.2.2 (by norm_num)) hC_nn
      calc 2 * ∑ r : Fin R_blk, ∑ κ : Fin ν, ((h_B r κ).1 : ℝ)
          ≤ 2 * ∑ _r : Fin R_blk, ((2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
              (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hper_r r) (by norm_num)
        _ = 2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
              (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hceil : ((∑ κ : Fin ν, 2 * ∑ r : Fin R_blk, (h_B r κ).1 : ℕ) : ℝ) ≤ (E_B_tot_cap : ℝ) :=
      le_trans hreal (Nat.le_ceil _)
    exact_mod_cast hceil
  let c_J (τ : BType) (idx : ∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) : K :=
    ∏ m : Fin b, α' (p10c_TofIdx τ idx m)
  let L_plant (τ : BType) (hτ : (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d) :
      ∀ κ : Fin ν, Fin N_max_br → ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ τ κ' + 1),
        (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
        (Fin d → Fin (Nat.choose b (τ κ).1)) → K :=
    (hPlant τ (uOf τ) (hBinom τ N_gen hτ).1 (hBinom τ N_gen hτ).2.1 (c_J τ) d hd).choose
  have hL_plant : ∀ (τ : BType) (hτ : (∑ κ, (τ κ).1) ≤ b * N_gen) (d : ℕ) (hd : 1 ≤ d)
      (idx : ∀ κ, Fin d → Fin (Nat.choose b (τ κ).1)),
      (∏ r : Fin d, c_J τ (fun κ => idx κ r)) =
        ∑ s : Fin N_max_br, ∑ h : Fin d → ∀ κ, Fin (M_κ τ κ + 1),
          ∑ w₀ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
            ∑ w₁ : ∀ κ, ∀ r : Fin d, StrictPart (h r κ).1,
              (∏ κ, L_plant τ hτ d hd κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
              (∏ r : Fin d,
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))) :=
    fun τ hτ d hd => (hPlant τ (uOf τ) (hBinom τ N_gen hτ).1 (hBinom τ N_gen hτ).2.1 (c_J τ) d hd).choose_spec
  let plantTable := p10c_plantTable (R_blk := R_blk) (N_max := N_max_br) (N_gen := N_gen) (M_B_max := M_B_max) hb M_κ L_plant
  refine ⟨plantTable, fun I_ch => ?_⟩
  rw [p10c_lhs_expand hb z_P ξ_P z_b ξ_b α α' N_gen hα'_supp hhyb I_ch]
  symm
  let κ0 : Fin ν := ⟨0, by omega⟩
  let innerTerm (hist : BType → Fin (R_blk + 1)) (s_br : BType → Fin N_max_br)
      (E_A_ch : Fin ν → Fin (R_blk * b + 1)) (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
      (sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool) : K :=
    if (∑ τ : BType, (hist τ).1) = R_blk ∧
       (∑ κ : Fin ν, (E_A_ch κ).1) ≤ R_blk * b * N_gen ∧
       (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧
       (∀ κ : Fin ν, (E_B_ch κ).1 % 2 = 0) then
      ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch κ).1,
        ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
          if ∀ (κ : Fin ν) (r : Fin R_blk),
                (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
            (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
            (∏ sp : Fin (R_blk * b),
              pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                (cauchyVerts
                  (m := Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                  (Fin.addCases
                    (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                    (fun i => ⟨I_ch sp i, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
            (∏ sp : Fin (R_blk * b),
              pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                (cauchyVerts
                  (m := Fin.append (fun _ => 0) (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                  (Fin.addCases
                    (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                      (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                    (fun _ => ⟨∅, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
            (∏ sp' : Fin (2 * R_blk),
              pfaffianList (cauchyPairEntry ξ)
                (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                  (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
          else 0
    else 0
  have hreord :
      (∑ hist : BType → Fin (R_blk + 1),
        if (∑ τ : BType, (hist τ).1) = R_blk then
          ∑ s_br : BType → Fin N_max_br, ∑ E_A_ch : Fin ν → Fin (R_blk * b + 1),
            ∑ E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1),
              if (∑ κ : Fin ν, (E_A_ch κ).1) ≤ R_blk * b * N_gen ∧
                 (∑ κ : Fin ν, (E_B_ch κ).1) ≤ E_B_tot_cap ∧ (∀ κ : Fin ν, (E_B_ch κ).1 % 2 = 0) then
                ∑ sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool,
                  ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch κ).1,
                    ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch κ).1,
                      if ∀ (κ : Fin ν) (r : Fin R_blk),
                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                        (∏ κ : Fin ν, plantTable hist s_br E_A_ch E_B_ch κ sel (F_A κ) (F_B κ)) *
                        (∏ sp : Fin (R_blk * b),
                          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                            (cauchyVerts
                              (m := Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                              (Fin.addCases
                                (motive := fun x => StrictPart (Fin.append (fun i => ∑ x ∈ I_ch sp i, (2 * x + 1))
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                (fun i => ⟨I_ch sp i, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                        (∏ sp : Fin (R_blk * b),
                          pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                            (cauchyVerts
                              (m := Fin.append (fun _ => 0) (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                              (Fin.addCases
                                (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                (fun _ => ⟨∅, by simp⟩) (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                        (∏ sp' : Fin (2 * R_blk),
                          pfaffianList (cauchyPairEntry ξ)
                            (cauchyVerts (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                              (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                      else 0
              else 0
        else 0) =
      ∑ sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool,
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, innerTerm hist s_br E_A_ch E_B_ch sel := by
    trans ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, ∑ sel, innerTerm hist s_br E_A_ch E_B_ch sel
    · refine Finset.sum_congr rfl fun hist _ => ?_
      by_cases hh : (∑ τ : BType, (hist τ).1) = R_blk
      · rw [if_pos hh]
        refine Finset.sum_congr rfl fun s_br _ => Finset.sum_congr rfl fun E_A _ => Finset.sum_congr rfl fun E_B _ => ?_
        dsimp only [innerTerm]
        by_cases hc : (∑ κ : Fin ν, (E_A κ).1) ≤ R_blk * b * N_gen ∧
            (∑ κ : Fin ν, (E_B κ).1) ≤ E_B_tot_cap ∧ (∀ κ : Fin ν, (E_B κ).1 % 2 = 0)
        · rw [if_pos hc]; refine Finset.sum_congr rfl fun sel _ => by rw [if_pos ⟨hh, hc⟩]
        · rw [if_neg hc]; symm; exact Finset.sum_eq_zero fun sel _ => if_neg (fun h => hc h.2)
      · rw [if_neg hh]; symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by dsimp only [innerTerm]; rw [if_neg (fun h => hh h.1)]
    trans ∑ hist, ∑ s_br, ∑ E_A, ∑ sel, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ hist, ∑ s_br, ∑ sel, ∑ E_A, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    trans ∑ hist, ∑ sel, ∑ s_br, ∑ E_A, ∑ E_B, innerTerm hist s_br E_A E_B sel
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hreord]
  let enc := fun p : (Fin R_blk → BType) × (Fin R_blk → Fin ν → Fin (M_B_max + 1)) =>
    p10c_encodeSel R_blk ν b M_B_max p.1 p.2
  have henc_inj : Function.Injective enc := fun p₁ p₂ h => by
    have h1 := congrArg (p10c_decodeSel R_blk ν b M_B_max) h
    rw [p10c_decodeSel_encodeSel, p10c_decodeSel_encodeSel] at h1; exact Option.some.inj h1
  have hsel_eq :
      (∑ sel : Fin (p10c_selW R_blk ν b M_B_max) → Bool,
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch, innerTerm hist s_br E_A_ch E_B_ch sel) =
      ∑ vec_τ : Fin R_blk → BType, ∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
        ∑ hist, ∑ s_br, ∑ E_A_ch, ∑ E_B_ch,
          innerTerm hist s_br E_A_ch E_B_ch (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image enc))]
    · rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
    · intro sel _ hnot
      have hnone : p10c_decodeSel R_blk ν b M_B_max sel = none := by
        cases hdec : p10c_decodeSel R_blk ν b M_B_max sel with
        | none => rfl
        | some p =>
          exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (p10c_encodeSel_eq_of_decodeSel R_blk ν b M_B_max sel p.1 p.2 hdec).symm⟩
      refine Finset.sum_eq_zero fun hist _ => Finset.sum_eq_zero fun s_br _ =>
        Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
      dsimp only [innerTerm]; split_ifs
      · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
        · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ sel (F_A κ) (F_B κ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ κ0) (by dsimp only [plantTable, p10c_plantTable]; rw [hnone])
          rw [h0, zero_mul, zero_mul, zero_mul]
        · rfl
      · rfl
  rw [hsel_eq]
  refine Finset.sum_congr rfl fun vec_τ _ => ?_
  by_cases hτ_ok : ∀ r : Fin R_blk, (∑ κ : Fin ν, (vec_τ r κ).1) ≤ b * N_gen
  · rw [if_pos hτ_ok]
    refine (Finset.sum_congr rfl fun h_B (_ : h_B ∈ Finset.univ) =>
      p10c_collapse_hB hν hb z_P ξ_P z_b ξ_b ξ M_κ L_plant hEB_cap I_ch vec_τ hτ_ok h_B).trans ?_
    trans ∑ h_B : Fin R_blk → Fin ν → Fin (M_B_max + 1),
      ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
        (if hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ then
          ∑ s_br : BType → Fin N_max_br,
            if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
              p10c_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
            else 0
         else 0) * p10c_pfA_term hb z_P ξ_P z_b ξ_b I_ch vec_τ idx
    · refine Finset.sum_congr rfl fun h_B _ => ?_
      by_cases hhB : ∀ r κ, (h_B r κ).1 ≤ M_κ (vec_τ r) κ
      · rw [dif_pos hhB]
        have hpush : ∀ s_br : BType → Fin N_max_br,
            (if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
              ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
                p10c_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx *
                p10c_pfA_term hb z_P ξ_P z_b ξ_b I_ch vec_τ idx
             else 0) =
            ∑ idx : ∀ r κ, Fin (Nat.choose b (vec_τ r κ).1),
              (if ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0 then
                p10c_hB_core ξ M_κ L_plant vec_τ hτ_ok h_B hhB s_br idx
               else 0) * p10c_pfA_term hb z_P ξ_P z_b ξ_b I_ch vec_τ idx := fun s_br => by
          by_cases hsbr : ∀ τ : BType, (p10c_histOf vec_τ τ).1 = 0 → (s_br τ).1 = 0
          · rw [if_pos hsbr]; refine Finset.sum_congr rfl fun idx _ => by rw [if_pos hsbr]
          · rw [if_neg hsbr]; symm; exact Finset.sum_eq_zero fun idx _ => by rw [if_neg hsbr, zero_mul]
        rw [Finset.sum_congr rfl (fun s_br _ => hpush s_br), Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => by rw [dif_pos hhB, Finset.sum_mul]
      · rw [dif_neg hhB]; symm; exact Finset.sum_eq_zero fun idx _ => by rw [dif_neg hhB, zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.sum_mul]; congr 1
      exact p10c_fiber_plant hNmax ξ M_κ hM_le_max c_J L_plant hL_plant vec_τ hτ_ok idx
  · rw [if_neg hτ_ok]
    refine Finset.sum_eq_zero fun h_B _ => Finset.sum_eq_zero fun hist _ =>
      Finset.sum_eq_zero fun s_br _ => Finset.sum_eq_zero fun E_A _ => Finset.sum_eq_zero fun E_B _ => ?_
    dsimp only [innerTerm]; split_ifs
    · refine Finset.sum_eq_zero fun F_A _ => Finset.sum_eq_zero fun F_B _ => ?_; split_ifs
      · have h0 : (∏ κ : Fin ν, plantTable hist s_br E_A E_B κ
            (p10c_encodeSel R_blk ν b M_B_max vec_τ h_B) (F_A κ) (F_B κ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ κ0) (by
            dsimp only [plantTable, p10c_plantTable]; rw [p10c_decodeSel_encodeSel]; dsimp only
            rw [dif_neg (fun h => hτ_ok h.2.1)])
        rw [h0, zero_mul, zero_mul, zero_mul]
      · rfl
    · rfl

/-- **Part (10c):** Full `M_ch`-chunked hybrid `(A_even, A_odd, B)` cell planting identity. -/
private lemma part10c :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
      (s_cell M_gen : ℕ), 1 ≤ s_cell → 1 ≤ M_gen →
    let ν := s_cell * M_gen
    ∀ (hν : 1 < ν) (z_P : Fin s_cell → K) (ξ_P : Fin ν → K)
      (z_b : Fin s_cell → K) (ξ_b : Fin ν → K) (ξ : Fin ν → K),
      Function.Injective (Fin.append z_P ξ_P) →
      Function.Injective (Fin.append z_b ξ_b) →
      Function.Injective ξ →
      (∀ T : Finset (Fin ν), T.card % 2 = 0 →
        pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
      ∀ (b N_max_br : ℕ), 1 ≤ b → 1 ≤ N_max_br →
        (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
          let u : Fin ν → ℝ := fun κ =>
            (1 : ℝ) / (ν : ℝ) + min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
              (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
          (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
          (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
          (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
        (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
          (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
          (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
          ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
            let M_κ : Fin ν → ℕ := fun κ =>
              Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
            ∃ L : ∀ κ : Fin ν, Fin N_max_br →
                ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                  (∀ r : Fin d, StrictPart (h r κ).1) → (∀ r : Fin d, StrictPart (h r κ).1) →
                  (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
              ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                  ∑ s : Fin N_max_br, ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                    ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                      ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                        (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                        (∏ r : Fin d,
                          pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                          pfaffianList (cauchyPairEntry ξ) (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
        ∀ (R_blk M_ch N_gen : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
          let R' := R_blk * M_ch
          let R := R' * b
          ∀ (α : Finset (Fin ν) → K),
            (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) →
            let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
            let BType := Fin ν → Fin (b + 1)
            let E_B_tot_cap :=
              Nat.ceil (2 * (R_blk : ℝ) * (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
            ∃ (selW : ℕ)
              (plantTable :
                ∀ (_hist : BType → Fin (R_blk + 1)) (_s_br : BType → Fin N_max_br)
                  (E_A_ch : Fin ν → Fin (R_blk * b + 1)) (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                  (κ : Fin ν), (Fin selW → Bool) →
                  StrictPartPow (R_blk * b) (E_A_ch κ).1 → StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
              selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
              ∀ (I_A : Fin R → Fin s_cell → Finset ℕ),
                (∏ sp : Fin R,
                  ∑ T : Finset (Fin ν), α T *
                    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                      (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                        (List.finRange s_cell).flatMap fun i =>
                          ((I_A sp i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
                ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                  if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                    ∑ s_br : Fin M_ch → BType → Fin N_max_br,
                      ∑ E_A_ch : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
                        ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                          if (∀ j : Fin M_ch,
                                (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ R_blk * b * N_gen ∧
                                (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                (∀ κ : Fin ν, (E_B_ch j κ).1 % 2 = 0)) then
                            ∏ j : Fin M_ch,
                              ∑ sel : Fin selW → Bool,
                                ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch j κ).1,
                                  ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                    if ∀ (κ : Fin ν) (r : Fin R_blk),
                                          (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                          (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                                      (∏ κ : Fin ν,
                                        plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                          sel (F_A κ) (F_B κ)) *
                                      (∏ sp : Fin (R_blk * b),
                                        let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                                          have hj := j.2; have hsp := sp.2
                                          have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                                          rw [hR]
                                          calc j.1 * (R_blk * b) + sp.1
                                              < j.1 * (R_blk * b) + R_blk * b := by omega
                                            _ = (j.1 + 1) * (R_blk * b) := by ring
                                            _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                                        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                          (cauchyVerts
                                            (m := Fin.append
                                              (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                              (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                            (Fin.addCases
                                              (motive := fun x => StrictPart (Fin.append
                                                (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                              (fun i => ⟨I_A spFull i, by simp⟩)
                                              (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                      (∏ sp : Fin (R_blk * b),
                                        pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                                          (cauchyVerts
                                            (m := Fin.append (fun _ => 0)
                                              (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                            (Fin.addCases
                                              (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                              (fun _ => ⟨∅, by simp⟩)
                                              (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                      (∏ sp' : Fin (2 * R_blk),
                                        pfaffianList (cauchyPairEntry ξ)
                                          (cauchyVerts
                                            (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                            (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                    else 0
                          else 0
                  else 0 := by
  intro p _ K _ _ _ s_cell M_gen _hs _hM ν hν z_P ξ_P z_b ξ_b ξ _h1 _h2 _h3 hpf_nz b N_max_br hb hNmax hBinom hPlant
    R_blk M_ch N_gen hRblk _hMch R' R α hα_supp M_B_max BType E_B_tot_cap
  obtain ⟨plantTable, hsingle⟩ := p10c_single_chunk s_cell M_gen hν z_P ξ_P z_b ξ_b ξ hpf_nz
    b N_max_br hb hNmax hBinom hPlant R_blk N_gen α hα_supp
  refine ⟨p10c_selW R_blk ν b M_B_max, plantTable, le_rfl, fun I_A => ?_⟩
  have hR_eq : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
  have hRb_pos : 0 < R_blk * b := Nat.mul_pos hRblk hb
  let eChunk : Fin M_ch × Fin (R_blk * b) ≃ Fin R :=
    { toFun := fun ⟨j, m⟩ => ⟨j.1 * (R_blk * b) + m.1, by
        rw [hR_eq]
        calc j.1 * (R_blk * b) + m.1 < j.1 * (R_blk * b) + R_blk * b := Nat.add_lt_add_left m.2 _
          _ = (j.1 + 1) * (R_blk * b) := by ring
          _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ j.2⟩
      invFun := fun sp =>
        (⟨sp.1 / (R_blk * b), (Nat.div_lt_iff_lt_mul hRb_pos).mpr (hR_eq ▸ sp.2)⟩,
         ⟨sp.1 % (R_blk * b), Nat.mod_lt _ hRb_pos⟩)
      left_inv := fun ⟨j, m⟩ => Prod.ext
        (Fin.ext (by dsimp; rw [Nat.mul_comm j.1 (R_blk * b), Nat.mul_add_div hRb_pos, Nat.div_eq_of_lt m.2, add_zero]))
        (Fin.ext (by dsimp; rw [Nat.mul_comm j.1 (R_blk * b), Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]))
      right_inv := fun sp => Fin.ext (by dsimp; rw [Nat.mul_comm (sp.1 / (R_blk * b)) (R_blk * b), Nat.div_add_mod]) }
  rw [← Equiv.prod_comp eChunk, Fintype.prod_prod_type]
  rw [Finset.prod_congr rfl fun j _ => hsingle (fun sp => I_A (eChunk (j, sp)))]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun hist _ => ?_
  by_cases hh : ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk
  · rw [if_pos hh, Finset.prod_congr rfl fun j _ => if_pos (hh j), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s_br _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun E_A_ch _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun E_B_ch _ => ?_
    by_cases hcond : ∀ j : Fin M_ch,
        (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ R_blk * b * N_gen ∧
        (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
        (∀ κ : Fin ν, (E_B_ch j κ).1 % 2 = 0)
    · rw [if_pos hcond]; refine Finset.prod_congr rfl fun j _ => by rw [if_pos (hcond j)]; rfl
    · rw [if_neg hcond]; obtain ⟨j0, hj0⟩ := not_forall.mp hcond
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
  · rw [if_neg hh]; obtain ⟨j0, hj0⟩ := not_forall.mp hh
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)

/-! ## Section 4: Part (10d) — Exact `ℕ` width bounds for `A_odd`, `vec_P`, and `selW` -/

private lemma p10d_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  omega

/-- **Part (10d):** Exact `ℕ` width bounds for `A_odd`, crossing-parity bundle, and `selW`. -/
private lemma part10d (g ℓ_ar D F b P M_ch T R_blk : ℕ)
    (hg : 1 ≤ g) (_hℓ : 1 ≤ ℓ_ar) (hD_big : 1000 * (g + 1) ^ 2 + 10000 ≤ D) :
    let c : ℕ := 2 * (ℓ_ar + 1) + 25
    let a_sc : ℕ := F ^ 3
    let s_cell : ℕ := 1 + 100 * D + g
    let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
    let ν : ℕ := s_cell * M_gen
    let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
    let R' : ℕ := R_blk * M_ch
    let R : ℕ := R' * b
    let H_en : ℕ := R * a_sc ^ 2
    let w_min : ℕ := (T + D ^ c - 1) / D ^ c
    let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
    M_ch = D ^ (2 * (ℓ_ar + 1) + 10) →
    max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F →
    1 ≤ R_blk → 1 ≤ b → b = F * P →
    R * a_sc ≤ T →
    2 * a_sc * b * M_ch * D ^ c ≤ T →
    (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b →
    1000 * F * (R * (1000 * (g + 1) * D * a_sc)) ≤ H_en ∧
    (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
      1000 * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
    500 * ((650000 * g * D ^ 2) * (R_blk * b)) ≤ w_min ∧
    10000 * (R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))) ≤ w_min := by
  intro c a_sc s_cell M_gen ν M_B_max R' R H_en w_min E_cell_cap
    hMch hF hRblk hb _hbFP hRaT hT0 hselb
  have hD_ge : 10000 ≤ D := by omega
  have hD_pos : 1 ≤ D := by omega
  have hDc_pos : 0 < D ^ c := Nat.pow_pos hD_pos
  have hMch_pos : 1 ≤ M_ch := by rw [hMch]; exact Nat.pow_pos hD_pos
  have hF_pow : D ^ (1000 * (ℓ_ar + 2)) ≤ F := le_trans (le_max_left _ _) hF
  have hF_lin : 10000 * (g + 1) * D ≤ F := le_trans (le_max_right _ _) hF
  have hD_le_F : D ≤ F := le_trans (le_self_pow₀ hD_pos (by omega)) hF_pow
  have hF_pos : 1 ≤ F := le_trans hD_pos hD_le_F
  have hF_le_asc : F ≤ a_sc := le_self_pow₀ hF_pos (by norm_num)
  have hT_le_wDc : T ≤ w_min * D ^ c := by
    have hdiv := Nat.div_add_mod (T + D ^ c - 1) (D ^ c)
    have hmod := Nat.mod_lt (T + D ^ c - 1) hDc_pos
    have hcomm : D ^ c * w_min = w_min * D ^ c := Nat.mul_comm _ _
    dsimp only [w_min] at hcomm ⊢; omega
  have hw_ge_div : T / D ^ c ≤ w_min := Nat.div_le_div_right (by omega)
  have hw_ge_2a : 2 * a_sc * b * M_ch ≤ w_min := le_trans (by
    rw [Nat.le_div_iff_mul_le hDc_pos]; exact hT0) hw_ge_div
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `1000 * F * (R * (1000 * (g + 1) * D * a_sc)) ≤ H_en`
    have h100_F : 100 ≤ F := by omega
    have hF2 : 1000000 * (g + 1) * D ≤ F ^ 2 := by
      calc 1000000 * (g + 1) * D = (10000 * (g + 1) * D) * 100 := by ring
        _ ≤ F * F := Nat.mul_le_mul hF_lin h100_F
        _ = F ^ 2 := by ring
    have hF3 : 1000000 * (g + 1) * D * F ≤ a_sc := by
      calc 1000000 * (g + 1) * D * F ≤ F ^ 2 * F := Nat.mul_le_mul_right F hF2
        _ = a_sc := by dsimp only [a_sc]; ring
    calc 1000 * F * (R * (1000 * (g + 1) * D * a_sc))
        = R * a_sc * (1000000 * (g + 1) * D * F) := by ring
      _ ≤ R * a_sc * a_sc := Nat.mul_le_mul_left _ hF3
      _ = H_en := by dsimp only [H_en]; ring
  · -- (2) `F * E_odd ≤ E_cell_cap → 1000 * (3 * √(2 * R_blk * b * E_odd) + 3) ≤ w_min`
    intro E_odd hFE
    have hcoef_le_F : 72000000 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c) ≤ F := by
      have hg2 : (1 + 5 * g) * (g + 1) ≤ D := by
        have h1 : 1 + 5 * g ≤ 6 * (g + 1) := by omega
        have h2 : (1 + 5 * g) * (g + 1) ≤ 6 * (g + 1) ^ 2 := by nlinarith only [h1]
        omega
      have hc4 : 72000000 * 700000 ≤ D ^ 4 := by
        calc 72000000 * 700000 ≤ 10000 ^ 4 := by norm_num
          _ ≤ D ^ 4 := Nat.pow_le_pow_left hD_ge 4
      calc 72000000 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c)
          = (72000000 * 700000) * ((1 + 5 * g) * (g + 1)) * D ^ 2 * D ^ (2 * c) := by ring
        _ ≤ D ^ 4 * D * D ^ 2 * D ^ (2 * c) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc4 hg2))
        _ = D ^ (2 * c + 7) := by rw [show D ^ 4 * D * D ^ 2 = D ^ 7 by ring, ← pow_add]; congr 1; omega
        _ ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right hD_pos (by dsimp only [c]; omega)
        _ ≤ F := hF_pow
    have hmul_F : F * (36000000 * (2 * (R_blk * b) * E_odd) * (D ^ c) ^ 2) ≤ F * T ^ 2 := by
      have hDc2 : (D ^ c) ^ 2 = D ^ (2 * c) := by rw [← pow_mul]; congr 1; ring
      have hRa_eq : R_blk * b * H_en = (R_blk * b * a_sc) ^ 2 * M_ch := by
        dsimp only [H_en, R, R']; ring
      have hMch_le_sq : M_ch ≤ M_ch ^ 2 := le_self_pow₀ hMch_pos (by norm_num)
      calc F * (36000000 * (2 * (R_blk * b) * E_odd) * (D ^ c) ^ 2)
          = 72000000 * (R_blk * b) * (F * E_odd) * D ^ (2 * c) := by rw [hDc2]; ring
        _ ≤ 72000000 * (R_blk * b) * E_cell_cap * D ^ (2 * c) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFE)
        _ = (72000000 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c)) *
              (R_blk * b * H_en) := by dsimp only [E_cell_cap]; ring
        _ ≤ F * ((R_blk * b * a_sc) ^ 2 * M_ch) := by rw [hRa_eq]; exact Nat.mul_le_mul_right _ hcoef_le_F
        _ ≤ F * ((R_blk * b * a_sc) ^ 2 * M_ch ^ 2) :=
            Nat.mul_le_mul_left F (Nat.mul_le_mul_left _ hMch_le_sq)
        _ = F * (R * a_sc) ^ 2 := by dsimp only [R, R']; ring
        _ ≤ F * T ^ 2 := Nat.mul_le_mul_left F (Nat.pow_le_pow_left hRaT 2)
    have hmul : 36000000 * (2 * (R_blk * b) * E_odd) * (D ^ c) ^ 2 ≤ T ^ 2 :=
      Nat.le_of_mul_le_mul_left hmul_F hF_pos
    have h6000 : 6000 * Nat.sqrt (2 * (R_blk * b) * E_odd) * D ^ c ≤ T := by
      refine p10d_sq_le_sq ?_
      calc (6000 * Nat.sqrt (2 * (R_blk * b) * E_odd) * D ^ c) ^ 2
          = 36000000 * (Nat.sqrt (2 * (R_blk * b) * E_odd)) ^ 2 * (D ^ c) ^ 2 := by ring
        _ ≤ 36000000 * (2 * (R_blk * b) * E_odd) * (D ^ c) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sqrt_le' _))
        _ ≤ T ^ 2 := hmul
    have hsqrt_half : 6000 * Nat.sqrt (2 * (R_blk * b) * E_odd) ≤ w_min :=
      le_trans ((Nat.le_div_iff_mul_le hDc_pos).mpr h6000) hw_ge_div
    have hw_ge_6000 : 6000 ≤ w_min := by
      have ha3000 : 3000 ≤ a_sc := le_trans (by omega : 3000 ≤ F) hF_le_asc
      have hbm : 1 ≤ b * M_ch := Nat.mul_pos hb hMch_pos
      calc 6000 = 2 * 3000 * 1 := by norm_num
        _ ≤ 2 * a_sc * (b * M_ch) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha3000) hbm
        _ = 2 * a_sc * b * M_ch := by ring
        _ ≤ w_min := hw_ge_2a
    omega
  · -- (3) `500 * ((650000 * g * D ^ 2) * (R_blk * b)) ≤ w_min`
    have hcoef_le_F : 500 * 650000 * g * D ^ 2 * D ^ c ≤ F := by
      have hc3 : 500 * 650000 ≤ D ^ 3 := by
        calc 500 * 650000 ≤ 10000 ^ 3 := by norm_num
          _ ≤ D ^ 3 := Nat.pow_le_pow_left hD_ge 3
      have hg_D : g ≤ D := by
        have hgsq : g ≤ (g + 1) ^ 2 := by nlinarith
        omega
      calc 500 * 650000 * g * D ^ 2 * D ^ c
          = (500 * 650000) * g * D ^ 2 * D ^ c := by ring
        _ ≤ D ^ 3 * D * D ^ 2 * D ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc3 hg_D))
        _ = D ^ (c + 6) := by rw [show D ^ 3 * D * D ^ 2 = D ^ 6 by ring, ← pow_add]; congr 1; omega
        _ ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right hD_pos (by dsimp only [c]; omega)
        _ ≤ F := hF_pow
    have hmul : 500 * ((650000 * g * D ^ 2) * (R_blk * b)) * D ^ c ≤ w_min * D ^ c := by
      have hF_le_Ma : F ≤ M_ch * a_sc := le_trans hF_le_asc (Nat.le_mul_of_pos_left a_sc hMch_pos)
      calc 500 * ((650000 * g * D ^ 2) * (R_blk * b)) * D ^ c
          = (R_blk * b) * (500 * 650000 * g * D ^ 2 * D ^ c) := by ring
        _ ≤ (R_blk * b) * (M_ch * a_sc) := Nat.mul_le_mul_left _ (le_trans hcoef_le_F hF_le_Ma)
        _ = R * a_sc := by dsimp only [R, R']; ring
        _ ≤ T := hRaT
        _ ≤ w_min * D ^ c := hT_le_wDc
    exact Nat.le_of_mul_le_mul_right hmul hDc_pos
  · -- (4) `10000 * (R_blk * (ν * (log2 (b + 1) + 1) + ν * (log2 (M_B_max + 1) + 1))) ≤ w_min`
    have h10000_Ma : 10000 ≤ M_ch * a_sc :=
      le_trans (le_trans hD_ge hD_le_F) (le_trans hF_le_asc (Nat.le_mul_of_pos_left a_sc hMch_pos))
    have hmul : 10000 * (R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))) * D ^ c ≤
        w_min * D ^ c := by
      calc 10000 * (R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))) * D ^ c
          = 10000 * R_blk * ((ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c) := by ring
        _ ≤ 10000 * R_blk * b := Nat.mul_le_mul_left _ hselb
        _ = (R_blk * b) * 10000 := by ring
        _ ≤ (R_blk * b) * (M_ch * a_sc) := Nat.mul_le_mul_left _ h10000_Ma
        _ = R * a_sc := by dsimp only [R, R']; ring
        _ ≤ T := hRaT
        _ ≤ w_min * D ^ c := hT_le_wDc
    exact Nat.le_of_mul_le_mul_right hmul hDc_pos

end SimpleOmega94.LocalConcStep10

open SimpleOmega94 SimpleOmega94.LocalConcStep10

theorem solution :
    -- (10a) Unoccupied-cell gauge normalization for `local_conc_step6.1`'s `locForm`
    (∀ (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
        (hOfQ : ℕ → ℕ) (_hh0 : hOfQ 0 = 0)
        (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q)),
      let s_cell : ℕ := 1 + 100 * D + g
      let h6 := local_conc_step6.1 D g numCols hD hg hOfQ encOfQ
      let locQ := Classical.choose h6
      let _locNbrCol := Classical.choose (Classical.choose_spec h6)
      let locForm := Classical.choose (Classical.choose_spec (Classical.choose_spec h6))
      ∃ gOcc : ∀ (K : Type) [Field K],
          Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K,
        (∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool),
          nbrPres myCol = true →
          (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
          ∀ s : Fin s_cell,
            locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0) ∧
        ∀ (K : Type) [Field K] (R numHost : ℕ), 1 ≤ R →
          ∀ (adj : Fin numHost → Fin numHost → Bool),
            (∀ u v, adj u v = adj v u) →
            (∀ u, adj u u = false) →
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
            ∀ (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v →
                (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
              ∀ (occ : Fin numHost → Bool),
                let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
                let nbrOcc (h : Fin numHost) (c : Fin numCols) : Bool :=
                  match nbrOf h c with | none => false | some h' => occ h'
                ∀ (hZero : ∀ (h : Fin numHost) (s : Fin s_cell),
                    locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                      (fun _ _ _ => 0) s = 0),
                  (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
                    (locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                      (fun _ _ _ => 0)
                      (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
                        change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
                          hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                            (fun _ _ _ => 0) s)
                        rw [hZero h s]
                        exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
                  ∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = true),
                    (gOcc K (col h) (nbrPres h) (nbrOcc h)) ^ R) ∧
    -- (10b) Extended Pfaffian planting span + exact global `H_seams` seam-energy forcing
    ((∀ (K : Type) [Field K] (s M_gen N_max : ℕ), 1 ≤ s → 1 ≤ M_gen →
        let ν := s * M_gen
        ∀ (z : Fin s → K) (ξ : Fin ν → K),
          Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
          ∀ (h : Fin s → ℕ), (∀ i, h i % 2 = 0 ∧ h i < 2 * M_gen) →
            (∑ i : Fin s, Nat.sqrt (h i)) ≤ N_max →
            ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
              ∃ α : Finset (Fin ν) → K,
                (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_max ∧ T.card % 2 = 0) ∧
                ∀ (I : Fin s → Finset ℕ),
                  (∀ i : Fin s, ∀ m ∈ I i, m < M_gen) →
                  (∑ i : Fin s, (I i).card) ≤ N_max →
                  (∑ T : Finset (Fin ν), α T *
                    pfaffianList (cauchyPairEntry (Fin.append z ξ))
                      (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                        (List.finRange s).flatMap fun i =>
                          ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
                  if hEq : ∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i then
                    L (fun i => ⟨I i, hEq i⟩)
                  else 0) ∧
     (∀ (K : Type) [Field K] (numHost g s_vert M_gen N_max R : ℕ),
        1 ≤ g → 1 ≤ s_vert → 1 ≤ M_gen → 1 ≤ R →
        let s_cell : ℕ := s_vert + g
        let ν : ℕ := s_cell * M_gen
        ∀ (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
          ∀ (seamAt : Fin numHost → Fin g → Option SeamIdx),
            (∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂) →
            (∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h) →
            (∀ e : SeamIdx,
              (∃ r : Fin g, seamAt e.1.1 r = some e) ∧
              (∃ r : Fin g, seamAt e.1.2 r = some e)) →
            ∀ (h_vert : Fin numHost → Fin s_vert → ℕ)
              (h_seam : SeamIdx → ℕ),
              (∀ h i, h_vert h i % 2 = 0 ∧ h_vert h i < 2 * M_gen) →
              (∀ e, h_seam e % 2 = 0) →
              let h_cell (h : Fin numHost) (s : Fin s_cell) : ℕ :=
                if hs : s.1 < s_vert then h_vert h ⟨s.1, hs⟩
                else match seamAt h ⟨s.1 - s_vert, by omega⟩ with
                  | none => 0
                  | some e => h_seam e
              ∀ (_hSeamSum : ∀ h : Fin numHost,
                  (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
                (_hNmax : ∀ h : Fin numHost,
                  (∑ i : Fin s_vert, Nat.sqrt (h_vert h i)) +
                  Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e)
                    ≤ N_max)
                (z : Fin s_cell → K) (ξ : Fin ν → K),
                Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
                ∀ (L : ∀ h : Fin numHost, (∀ s : Fin s_cell, StrictPart (h_cell h s)) → K)
                  (α : Fin numHost → Finset (Fin ν) → K),
                  (∀ (h : Fin numHost) (I : Fin s_cell → Finset ℕ),
                    (∀ s, ∀ m ∈ I s, m < M_gen) →
                    (∑ s : Fin s_cell, (I s).card) ≤ N_max →
                    (∑ T : Finset (Fin ν), α h T *
                      pfaffianList (cauchyPairEntry (Fin.append z ξ))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun s =>
                            ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))) =
                    if hEq : ∀ s : Fin s_cell, (∑ m ∈ I s, (2 * m + 1)) = h_cell h s then
                      L h (fun s => ⟨I s, hEq s⟩)
                    else 0) →
                  ∀ (I_vert : ∀ h : Fin numHost, Fin R → ∀ i : Fin s_vert, StrictPart (h_vert h i)),
                    (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (h_seam e),
                      ∏ h : Fin numHost, ∏ sp : Fin R,
                        L h (fun s =>
                          if hs : s.1 < s_vert then
                            ⟨(I_vert h sp ⟨s.1, hs⟩).1, by simp [h_cell, hs, (I_vert h sp _).2]⟩
                          else
                            (match hm : seamAt h ⟨s.1 - s_vert, by omega⟩ with
                            | none => ⟨∅, by simp [h_cell, hs, hm]⟩
                            | some e => ⟨(I_seam e sp).1, by simp [h_cell, hs, hm, (I_seam e sp).2]⟩))) =
                    ∑ a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e),
                      ∏ h : Fin numHost, ∏ sp : Fin R,
                        ∑ T : Finset (Fin ν), α h T *
                          pfaffianList (cauchyPairEntry (Fin.append z ξ))
                            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                              (List.finRange s_cell).flatMap fun s =>
                                ((if hs : s.1 < s_vert then (I_vert h sp ⟨s.1, hs⟩).1
                                  else (match seamAt h ⟨s.1 - s_vert, by omega⟩ with
                                    | none => (∅ : Finset ℕ)
                                    | some e => (a e).1 sp)).sort (· ≤ ·)).map
                                  fun m => (Fin.castAdd ν s, m)))) ∧
    -- (10c) Hybrid `(A_even, A_odd, B)` chunked cell planting identity for arbitrary `I_A` & `N_gen`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
        (s_cell M_gen : ℕ), 1 ≤ s_cell → 1 ≤ M_gen →
      let ν := s_cell * M_gen
      ∀ (_hν : 1 < ν)
        (z_P : Fin s_cell → K) (ξ_P : Fin ν → K)
        (z_b : Fin s_cell → K) (ξ_b : Fin ν → K)
        (ξ : Fin ν → K),
        Function.Injective (Fin.append z_P ξ_P) →
        Function.Injective (Fin.append z_b ξ_b) →
        Function.Injective ξ →
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
        ∀ (b N_max_br : ℕ), 1 ≤ b → 1 ≤ N_max_br →
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
          (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
            ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
              let M_κ : Fin ν → ℕ := fun κ =>
                Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
              ∃ L : ∀ κ : Fin ν, Fin N_max_br →
                  ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
                ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                  (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                    ∑ s : Fin N_max_br,
                      ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                        ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                          ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                            (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                            (∏ r : Fin d,
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
          ∀ (R_blk M_ch N_gen : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
            let R' := R_blk * M_ch
            let R := R' * b
            ∀ (α : Finset (Fin ν) → K),
              (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) →
              let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
              let BType := Fin ν → Fin (b + 1)
              let E_B_tot_cap :=
                Nat.ceil (2 * (R_blk : ℝ) *
                  (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                  (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
              ∃ (selW : ℕ)
                (plantTable :
                  ∀ (_hist : BType → Fin (R_blk + 1))
                    (_s_br : BType → Fin N_max_br)
                    (E_A_ch : Fin ν → Fin (R_blk * b + 1))
                    (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                    (κ : Fin ν),
                    (Fin selW → Bool) →
                    StrictPartPow (R_blk * b) (E_A_ch κ).1 →
                    StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
                selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) +
                  ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
                ∀ (I_A : Fin R → Fin s_cell → Finset ℕ),
                  (∏ sp : Fin R,
                    ∑ T : Finset (Fin ν), α T *
                      pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun i =>
                            ((I_A sp i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
                  ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                    if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                      ∑ s_br : Fin M_ch → BType → Fin N_max_br,
                        ∑ E_A_ch : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
                          ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                            if (∀ j : Fin M_ch,
                                  (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ R_blk * b * N_gen ∧
                                  (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                  (∀ κ : Fin ν, (E_B_ch j κ).1 % 2 = 0)) then
                              ∏ j : Fin M_ch,
                                ∑ sel : Fin selW → Bool,
                                  ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch j κ).1,
                                    ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                      if ∀ (κ : Fin ν) (r : Fin R_blk),
                                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                                        (∏ κ : Fin ν,
                                          plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                            sel (F_A κ) (F_B κ)) *
                                        (∏ sp : Fin (R_blk * b),
                                          let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                                            have hj := j.2; have hsp := sp.2
                                            have hR : R = M_ch * (R_blk * b) := by
                                              dsimp only [R, R']; ring
                                            rw [hR]
                                            calc j.1 * (R_blk * b) + sp.1
                                                < j.1 * (R_blk * b) + R_blk * b := by omega
                                              _ = (j.1 + 1) * (R_blk * b) := by ring
                                              _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                                          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                            (cauchyVerts
                                              (m := Fin.append
                                                (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                              (Fin.addCases
                                                (motive := fun x => StrictPart (Fin.append
                                                  (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                (fun i => ⟨I_A spFull i, by simp⟩)
                                                (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                        (∏ sp : Fin (R_blk * b),
                                          pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                                            (cauchyVerts
                                              (m := Fin.append (fun _ => 0)
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                              (Fin.addCases
                                                (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                (fun _ => ⟨∅, by simp⟩)
                                                (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                        (∏ sp' : Fin (2 * R_blk),
                                          pfaffianList (cauchyPairEntry ξ)
                                            (cauchyVerts
                                              (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                              (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                      else 0
                            else 0
                    else 0) ∧
    -- (10d) `A_odd` energy/width, crossing-parity bundle width, and `selW` width bounds
    (∀ (g ℓ_ar D F b P M_ch T R_blk : ℕ),
      1 ≤ g → 1 ≤ ℓ_ar → 1000 * (g + 1) ^ 2 + 10000 ≤ D →
      let c : ℕ := 2 * (ℓ_ar + 1) + 25
      let a_sc : ℕ := F ^ 3
      let s_cell : ℕ := 1 + 100 * D + g
      let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
      let ν : ℕ := s_cell * M_gen
      let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
      let R' : ℕ := R_blk * M_ch
      let R : ℕ := R' * b
      let H_en : ℕ := R * a_sc ^ 2
      let w_min : ℕ := (T + D ^ c - 1) / D ^ c
      let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
      M_ch = D ^ (2 * (ℓ_ar + 1) + 10) →
      max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F →
      1 ≤ R_blk → 1 ≤ b → b = F * P →
      R * a_sc ≤ T →
      2 * a_sc * b * M_ch * D ^ c ≤ T →
      (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b →
      1000 * F * (R * (1000 * (g + 1) * D * a_sc)) ≤ H_en ∧
      (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
        1000 * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
      500 * ((650000 * g * D ^ 2) * (R_blk * b)) ≤ w_min ∧
      10000 * (R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))) ≤ w_min) :=
  ⟨part10a, ⟨part10b_planting_span_ext, part10b_global_seam_forcing⟩, part10c, part10d⟩
