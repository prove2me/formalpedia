-- Prove2me | Definitions.hex_7c.hex_88.Def_ALMC_023
-- name    : ALMC_023
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:20:22.500159+00:00
-- url     : https://prove2.me/theorems/7c8851be-6c75-58f1-98d0-547e538de4bc
-- title:
--   Almost-linear modular composition library, part 023
-- statement:
--   Part `ALMC_023` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.M.DFIface`, `Solutions.M.AL1Scatter`, `Solutions.M.Need_MAL1`, `Solutions.M.AL1Hensel`, `Solutions.M.AL1Lift` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_024`, `Definitions.Def_ALMC_028`, `Definitions.Def_ALMC_029`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_b9.hex_1d.Def_ALMC_024
import Definitions.hex_05.hex_36.Def_ALMC_028
import Definitions.hex_29.hex_a0.Def_ALMC_029

section

end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC DivisionFree
def scatL {I O : Type} [Fintype O] (L : O → List I) : DivisionFree.Circuit I O :=
  .comp (.bundle fun o => Circuit.sumList ((L o).map fun i => Circuit.wire (fun _ : PUnit => i)))
    (.wire fun o : O => (o, PUnit.unit))
theorem sumList_wires_counts {I : Type} (l : List I) :
    (Circuit.sumList (l.map fun i => Circuit.wire (fun _ : PUnit => i))).additions = l.length ∧
    (Circuit.sumList (l.map fun i => Circuit.wire (fun _ : PUnit => i))).negations = 0 ∧
    (Circuit.sumList (l.map fun i => Circuit.wire (fun _ : PUnit => i))).multiplications = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Circuit.sumList, Circuit.sum, Circuit.additions, Circuit.negations,
        Circuit.multiplications, h1, h2, h3] <;> omega
theorem scatL_eval {I O : Type} [Fintype O] (L : O → List I) {R : Type} [CommRing R]
    (x : I → R) (o : O) : (scatL L).eval x o = ((L o).map x).sum := by
  simp [scatL, Circuit.sumList_eval, List.map_map, Function.comp_def]
theorem scatL_muls {I O : Type} [Fintype O] (L : O → List I) :
    (scatL L).multiplications = 0 := by
  simp [scatL, Circuit.multiplications, (sumList_wires_counts _).2.2]
theorem scatL_lins {I O : Type} [Fintype O] (L : O → List I) :
    (scatL L).additions + (scatL L).negations = ∑ o, (L o).length := by
  simp [scatL, Circuit.additions, Circuit.negations, (sumList_wires_counts _).1,
    (sumList_wires_counts _).2.1]
theorem rep_transfer {I O : Type} {a b : ℕ} {F : AlmostLinearModComp.Composition.Circuit} {C C' : DivisionFree.Circuit I O}
    {eI : I ≃ Fin a} {eO : O ≃ Fin b} (h : Rep F C' eI eO)
    (hm : C'.multiplications = C.multiplications)
    (hl : C'.additions + C'.negations = C.additions + C.negations)
    (he : ∀ (R : Type) [CommRing R] (x : I → R) (o : O), C'.eval x o = C.eval x o) :
    Rep F C eI eO where
  valid := h.valid
  len := h.len
  muls := h.muls.trans hm
  lins := h.lins.trans hl
  eval R _ x := by rw [h.eval R x]; congr 1; funext k; exact he R x _
theorem scatL_perm {I O : Type} [Fintype O] (L₁ L₂ : O → List I) (hp : ∀ o, (L₁ o).Perm (L₂ o)) :
    (scatL L₁).multiplications = (scatL L₂).multiplications ∧
    (scatL L₁).additions + (scatL L₁).negations = (scatL L₂).additions + (scatL L₂).negations ∧
    ∀ (R : Type) [CommRing R] (x : I → R) (o : O), (scatL L₁).eval x o = (scatL L₂).eval x o := by
  refine ⟨by rw [scatL_muls, scatL_muls], ?_, ?_⟩
  · rw [scatL_lins, scatL_lins]
    exact Finset.sum_congr rfl fun o _ => (hp o).length_eq
  · intro R _ x o
    rw [scatL_eval, scatL_eval]
    exact ((hp o).map x).sum_eq
theorem scatter_eq_scatL {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (f : I → O) :
    Fourier.scatter f = scatL (fun o => (Finset.univ.filter fun i => f i = o).toList) := rfl
def mScatterProg (cI cO : ℕ) (f : ℕ → ℕ) : List Instr :=
  pcomp (pbundle ((List.range cO).map fun o =>
      mSumList (((List.range cI).filter fun k => f k = o).map fun k => [.wire [k]])))
    [.wire ((List.range cO).map fun o => o)]
def mScatter (cI cO : ℕ) (f : ℕ → ℕ) : List Instr := [.flat (flatten (mScatterProg cI cO f))]
theorem mScatterProg_rep {I O : Type} [Fintype O] [HasEnum I] [HasEnum O] (f' : ℕ → ℕ) :
    PRep (mScatterProg (HasEnum.card I) (HasEnum.card O) f')
      (scatL (fun o : O => ((List.finRange (HasEnum.card I)).filter
        (fun k => f' k.val = (en O o).val)).map (en I).symm)) (en I) (en O) := by
  unfold mScatterProg scatL
  refine rep_comp (rep_bundle (eO := eUnit) (en O) _ (fun o => ?_))
    (rep_wire_map _ _ _ _ (fun o => by simp [eProd]))
  apply mSumList_rep
  have e : (List.range (HasEnum.card I)).filter (fun k => decide (f' k = (en O o).val)) =
      ((List.finRange (HasEnum.card I)).filter (fun k => decide (f' k.val = (en O o).val))).map
        Fin.val := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  rw [e, List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro k _
  exact rep_wire' _ _ eUnit _ rfl (fun u => by simp)
theorem mScatter_rep {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [HasEnum I] [HasEnum O] (f : I → O) (f' : ℕ → ℕ)
    (hf : ∀ i, f' (en I i).val = (en O (f i)).val) :
    PRep (mScatter (HasEnum.card I) (HasEnum.card O) f') (Fourier.scatter f) (en I) (en O) := by
  apply PRep.flat
  rw [scatter_eq_scatL]
  have hp : ∀ o : O, (((List.finRange (HasEnum.card I)).filter
      (fun k => f' k.val = (en O o).val)).map (en I).symm).Perm
      (Finset.univ.filter fun i => f i = o).toList := by
    intro o
    rw [List.perm_ext_iff_of_nodup]
    · intro i
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have := hf ((en I).symm k)
        simp only [Equiv.apply_symm_apply] at this
        rw [this] at hk
        exact (en O).injective (Fin.ext hk)
      · rintro rfl
        exact ⟨en I i, by rw [hf], by simp⟩
    · exact (List.Nodup.filter _ (List.nodup_finRange _)).map (en I).symm.injective
    · exact Finset.nodup_toList _
  obtain ⟨h1, h2, h3⟩ := scatL_perm _ _ hp
  exact rep_transfer (mScatterProg_rep (I := I) f').flatten_rep h1 h2 h3
end AlmostLinearModComp.Composition.M
end
section

end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree AlmostLinear AlmostLinear.Hensel
theorem div_pair (i j q : ℕ) (hj : j < q) : (i * q + j) / q = i := by
  have hq : 0 < q := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hj, Nat.zero_add]
theorem mod_pair (i j q : ℕ) (hj : j < q) : (i * q + j) % q = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem en_lt {α : Type} [HasEnum α] (x : α) : (en α x).val < HasEnum.card α := (en α x).isLt
theorem div_pair' (i j q : ℕ) (hj : j < q) : (j + q * i) / q = i := by
  rw [Nat.add_comm, Nat.mul_comm]; exact div_pair i j q hj
theorem mod_pair' (i j q : ℕ) (hj : j < q) : (j + q * i) % q = j := by
  rw [Nat.add_comm, Nat.mul_comm]; exact mod_pair i j q hj
theorem blk_lt {n q : ℕ} (a : Fin n) (b : Fin q) : q * a.val + b.val < n * q := by
  have h1 : q * a.val + b.val < q * (a.val + 1) := by rw [Nat.mul_succ]; omega
  have h2 : q * (a.val + 1) ≤ q * n := Nat.mul_le_mul_left _ a.isLt
  rw [Nat.mul_comm n q]; omega
def mRestrict (cP n q h : ℕ) : List Instr :=
  [.wire ((List.range (cP + n * h)).map fun k =>
    if k < cP then k else cP + (k - cP) / h * q + (k - cP) % h)]
theorem mRestrict_rep {P : Type} [HasEnum P] (n q h : ℕ) (hh : h ≤ q) :
    PRep (mRestrict (HasEnum.card P) n q h) (restrict (P := P) n q h hh)
      (en (P ⊕ Block n q)) (en (P ⊕ Block n h)) := by
  unfold mRestrict restrict
  refine rep_wire_map _ _ _ _ (fun o => ?_)
  rcases o with p | ⟨i, j⟩
  · have := en_lt p
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, this]) <;> (try ring_nf) <;> (try omega)))
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mPad (cP n h q : ℕ) : List Instr :=
  ppair [.wire (List.range cP)]
    (pcomp (pbundle ((List.range n).map fun i =>
        pcomp [.wire ((List.range h).map fun j => cP + (i * h + j))] (mResize h q)))
      [.wire (List.range (n * q))])
theorem mPad_rep {P : Type} [HasEnum P] (n h q : ℕ) :
    PRep (mPad (HasEnum.card P) n h q) (pad (P := P) n h q)
      (en (P ⊕ Block n h)) (en (P ⊕ Block n q)) := by
  unfold mPad pad
  refine rep_pair (rep_wire_range _ _ _ _ rfl (fun p => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))) ?_
  refine rep_comp (rep_bundle (eO := en (Fin q)) (en (Fin n)) _ (fun i => ?_)) ?_
  · refine rep_comp ?_ (mResize_rep h q)
    exact rep_wire_map _ _ _ _ (fun j => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))
  · exact rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))
def mJoin (n q h : ℕ) : List Instr :=
  [.wire ((List.range (n * q)).map fun k =>
    if k % q < h then k / q * h + k % q else n * h + (k / q * (q - h) + (k % q - h)))]
theorem mJoin_rep (n q h : ℕ) (hh : h ≤ q) :
    PRep (mJoin n q h) (join n q h hh) (en (Block n h ⊕ Block n (q - h))) (en (Block n q)) := by
  unfold mJoin join
  refine rep_wire_map _ _ _ _ (fun o => ?_)
  obtain ⟨i, j⟩ := o
  by_cases hj : j.val < h
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, hj]) <;> (try ring_nf) <;> (try omega)))
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, hj]) <;> (try ring_nf) <;> (try omega)))
def mResidualHigh (n q h : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (n * (q - h))).map fun k =>
      mSum [.wire [k / (q - h) * q + (h + k % (q - h))]]
        (mNegative [.wire [n * q + (k / (q - h) * q + (h + k % (q - h)))]])))
    [.wire (List.range (n * (q - h)))]
theorem mResidualHigh_rep (n q h : ℕ) (hh : h ≤ q) :
    PRep (mResidualHigh n q h) (residualHigh n q h hh)
      (en (Block n q ⊕ Block n q)) (en (Block n (q - h))) := by
  unfold mResidualHigh residualHigh
  refine rep_comp (rep_bundle (eO := FC.eUnit) (en (Block n (q - h))) _ (fun x => ?_)) ?_
  · obtain ⟨i, j⟩ := x
    refine mSum_rep ?_ (mNegative_rep ?_)
    · refine rep_wire' _ _ FC.eUnit _ rfl (fun u => ?_)
      (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
    · refine rep_wire' _ _ FC.eUnit _ rfl (fun u => ?_)
      (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
  · exact rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))
def mStep (cP n q h : ℕ) (low high action : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range (cP + n * q))] (pcomp (mRestrict cP n q h) low))
    (pcomp
      (ppair [.wire (List.range (cP + n * q + n * h))]
        (pcomp [.wire ((List.range (cP + n * h)).map fun k => if k < cP then k else k + n * q)]
          (pcomp (mPad cP n h q) action)))
      (pcomp
        (ppair [.wire ((List.range (n * h)).map fun k => cP + n * q + k)]
          (pcomp
            (ppair [.wire (List.range cP)]
              (pcomp [.wire ((List.range (n * q + n * q)).map fun k =>
                  if k < n * q then cP + k else cP + n * q + n * h + (k - n * q))]
                (mResidualHigh n q h)))
            high))
        (mJoin n q h)))
theorem mStep_rep {P : Type} [HasEnum P] [Fintype P] (n q h : ℕ) (hh : h ≤ q)
    {low high action : List Instr}
    {lowC : DivisionFree.Circuit (P ⊕ Block n h) (Block n h)}
    {highC : DivisionFree.Circuit (P ⊕ Block n (q - h)) (Block n (q - h))}
    {actionC : DivisionFree.Circuit (P ⊕ Block n q) (Block n q)}
    (h1 : PRep low lowC (en _) (en _)) (h2 : PRep high highC (en _) (en _))
    (h3 : PRep action actionC (en _) (en _)) :
    PRep (mStep (HasEnum.card P) n q h low high action) (Hensel.step n q h hh lowC highC actionC)
      (en (P ⊕ Block n q)) (en (Block n q)) := by
  unfold mStep Hensel.step
  refine rep_comp (eJ := en ((P ⊕ Block n q) ⊕ Block n h))
    (rep_pair (rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
    (rep_comp (mRestrict_rep n q h hh) h1)) ?_
  refine rep_comp (eJ := en (((P ⊕ Block n q) ⊕ Block n h) ⊕ Block n q))
    (rep_pair (rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))) ?_) ?_
  · refine rep_comp (rep_wire_map _ _ _ _ (fun x => ?_)) (rep_comp (mPad_rep n h q) h3)
    rcases x with p | i
    · have := en_lt p; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, this]) <;> (try ring_nf) <;> (try omega)))
    · have := en_lt i; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, this]) <;> (try ring_nf) <;> (try omega)))
  · refine rep_comp (rep_pair (rep_wire_map _ _ _ _ (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))) ?_) (mJoin_rep n q h hh)
    refine rep_comp (rep_pair (rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))) ?_) h2
    refine rep_comp (rep_wire_map _ _ _ _ (fun x => ?_)) (mResidualHigh_rep n q h hh)
    rcases x with ⟨a, b⟩ | ⟨a, b⟩
    · have := blk_lt a b; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
    · have := blk_lt a b; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mSolve (cP n : ℕ) (base : List Instr) (action : ℕ → List Instr) (q : ℕ) : List Instr :=
  if q = 0 then [.const 0 0]
  else if q = 1 then base
  else mStep cP n q (q / 2) (mSolve cP n base action (q / 2))
    (mSolve cP n base action (q - q / 2)) (action q)
termination_by q
decreasing_by all_goals omega
theorem mSolve_rep {P : Type} [HasEnum P] [Fintype P] (n : ℕ) {base : List Instr}
    {action : ℕ → List Instr} {baseC : DivisionFree.Circuit (P ⊕ Block n 1) (Block n 1)}
    {actionC : ∀ q, DivisionFree.Circuit (P ⊕ Block n q) (Block n q)}
    (hb : PRep base baseC (en _) (en _)) (ha : ∀ q, PRep (action q) (actionC q) (en _) (en _))
    (q : ℕ) :
    PRep (mSolve (HasEnum.card P) n base action q) (solve n baseC actionC q)
      (en (P ⊕ Block n q)) (en (Block n q)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [mSolve]
    by_cases h0 : q = 0
    · subst h0
      rw [solve_zero, if_pos rfl]
      exact PRep.zero _ _
    by_cases h1 : q = 1
    · subst h1
      rw [solve_one, if_neg (by decide), if_pos rfl]
      exact hb
    rw [if_neg h0, if_neg h1, solve_step n q (by omega)]
    exact mStep_rep n q (q / 2) _ (ih _ (by omega)) (ih _ (by omega)) (ha q)
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition FC PF DivisionFree DivisionFree.PolynomialArithmetic
def cntM (gs : List RingGate) : ℕ := (gs.filter RingGate.isMul).length
def cntL (gs : List RingGate) : ℕ := (gs.filter (fun g => !RingGate.isMul g)).length
theorem cntM_append (gs hs : List RingGate) : cntM (gs ++ hs) = cntM gs + cntM hs := by
  simp [cntM, List.filter_append]
theorem cntL_append (gs hs : List RingGate) : cntL (gs ++ hs) = cntL gs + cntL hs := by
  simp [cntL, List.filter_append]
theorem cntM_cons (g : RingGate) (gs : List RingGate) :
    cntM (g :: gs) = (if RingGate.isMul g then 1 else 0) + cntM gs := by
  unfold cntM; rw [List.filter_cons]; split <;> simp_all; omega
theorem cntL_cons (g : RingGate) (gs : List RingGate) :
    cntL (g :: gs) = (if RingGate.isMul g then 0 else 1) + cntL gs := by
  unfold cntL; rw [List.filter_cons]; split <;> simp_all; omega
theorem cntM_linGates (q : ℕ) (op : Wire → Wire → RingGate) (hop : ∀ u v, RingGate.isMul (op u v) = false)
    (la lb : List Wire) : cntM (linGates q op la lb) = 0 := by
  simp [cntM, linGates, List.filter_map, Function.comp_def, hop]
theorem cntL_linGates (q : ℕ) (op : Wire → Wire → RingGate) (hop : ∀ u v, RingGate.isMul (op u v) = false)
    (la lb : List Wire) : cntL (linGates q op la lb) = q := by
  simp [cntL, linGates, List.filter_map, Function.comp_def, hop]
theorem cntM_subst (σ : ℕ → Wire) (off : ℕ) (gs : List RingGate) :
    cntM (gs.map (RingGate.subst σ off)) = cntM gs := by
  simp [cntM, List.filter_map, Function.comp_def]
theorem cntL_subst (σ : ℕ → Wire) (off : ℕ) (gs : List RingGate) :
    cntL (gs.map (RingGate.subst σ off)) = cntL gs := by
  simp [cntL, List.filter_map, Function.comp_def]
theorem liftG_cnt (q : ℕ) (M : Circuit) (st : LS) (g : RingGate) :
    cntM (liftG q M st g).gates = cntM st.gates + (if RingGate.isMul g then cntM M.gates else 0) ∧
    cntL (liftG q M st g).gates = cntL st.gates + (if RingGate.isMul g then cntL M.gates else q) := by
  cases g with
  | add a b =>
    simp only [liftG, cntM_append, cntL_append, cntM_linGates q RingGate.add (fun _ _ => rfl),
      cntL_linGates q RingGate.add (fun _ _ => rfl)]; simp [RingGate.isMul]
  | sub a b =>
    simp only [liftG, cntM_append, cntL_append, cntM_linGates q RingGate.sub (fun _ _ => rfl),
      cntL_linGates q RingGate.sub (fun _ _ => rfl)]; simp [RingGate.isMul]
  | mul a b =>
    simp only [liftG, cntM_append, cntL_append, cntM_subst, cntL_subst]; simp [RingGate.isMul]
theorem foldl_cnt (q : ℕ) (M : Circuit) (gs : List RingGate) : ∀ st : LS,
    cntM (gs.foldl (liftG q M) st).gates = cntM st.gates + cntM gs * cntM M.gates ∧
    cntL (gs.foldl (liftG q M) st).gates =
      cntL st.gates + q * cntL gs + cntM gs * cntL M.gates := by
  induction gs with
  | nil => intro st; simp [cntM, cntL]
  | cons g gs ih =>
    intro st
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (liftG q M st g)
    obtain ⟨h3, h4⟩ := liftG_cnt q M st g
    rw [h1, h2, h3, h4, cntM_cons, cntL_cons]
    by_cases hg : RingGate.isMul g <;> simp only [hg, if_true, if_false, Bool.false_eq_true] <;> constructor <;> ring
theorem muls_flatLift (q : ℕ) (M F : Circuit) : muls (flatLift q M F) = muls F * muls M := by
  have := (foldl_cnt q M F.gates ⟨[], []⟩).1
  simpa [cntM, muls, flatLift, liftState] using this
theorem lins_flatLift (q : ℕ) (M F : Circuit) :
    lins (flatLift q M F) = q * lins F + muls F * lins M := by
  have := (foldl_cnt q M F.gates ⟨[], []⟩).2
  simpa [cntM, cntL, muls, lins, flatLift, liftState] using this
theorem liftG_tab_length (q : ℕ) (M : Circuit) (st : LS) (g : RingGate) :
    (liftG q M st g).tab.length = st.tab.length + 1 := by
  cases g <;> simp [liftG]
theorem foldl_tab_length (q : ℕ) (M : Circuit) (gs : List RingGate) : ∀ st : LS,
    (gs.foldl (liftG q M) st).tab.length = st.tab.length + gs.length := by
  induction gs with
  | nil => intro st; simp
  | cons g gs ih => intro st; simp only [List.foldl_cons, ih, liftG_tab_length]; simp; omega
structure VInv (A : ℕ) (st : LS) : Prop where
  gates : ∀ i (h : i < st.gates.length), (st.gates[i]).valid A i
  tab : ∀ e ∈ st.tab, ∀ w ∈ e, w.valid A st.gates.length
theorem liftW_valid {q a : ℕ} {st : LS} (V : VInv (a * q) st) {w : Wire}
    (hw : w.valid a st.tab.length) : ∀ w' ∈ liftW q st.tab w, w'.valid (a * q) st.gates.length := by
  intro w' hw'
  cases w with
  | input i =>
    simp only [liftW, List.mem_map, List.mem_range] at hw'
    obtain ⟨j, hj, rfl⟩ := hw'
    have hi : i < a := hw
    show i * q + j < a * q
    have : (i + 1) * q ≤ a * q := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  | integer z =>
    simp only [liftW, List.mem_map, List.mem_range] at hw'
    obtain ⟨j, -, rfl⟩ := hw'; trivial
  | gate k =>
    have hk : k < st.tab.length := hw
    simp only [liftW, List.getD_eq_getElem _ _ hk] at hw'
    exact V.tab _ (List.getElem_mem hk) _ hw'
theorem getD_valid {l : List Wire} {A p j : ℕ} (h : ∀ w ∈ l, w.valid A p) :
    (l.getD j (.integer 0)).valid A p := by
  rcases getD_mem_or (l := l) (j := j) (d := .integer 0) with h' | h'
  · exact h _ h'
  · rw [h']; trivial
theorem VInv.step {q a : ℕ} {M : Circuit} (hMv : Valid M (2 * q)) {st : LS}
    (V : VInv (a * q) st) {g : RingGate} (hg : g.valid a st.tab.length) :
    VInv (a * q) (liftG q M st g) := by
  have hlinW : ∀ (op : Wire → Wire → RingGate),
      (∀ u v p, (op u v).valid (a * q) p ↔ u.valid (a * q) p ∧ v.valid (a * q) p) →
      ∀ u v : Wire, u.valid a st.tab.length → v.valid a st.tab.length →
      VInv (a * q) ⟨st.gates ++ linGates q op (liftW q st.tab u) (liftW q st.tab v),
        st.tab ++ [newWires q st.gates.length]⟩ := by
    intro op hop u v hu hv
    have hlen : (linGates q op (liftW q st.tab u) (liftW q st.tab v)).length = q := by
      simp [linGates]
    constructor
    · intro i h
      have := (valid_gates_append st.gates (linGates q op (liftW q st.tab u) (liftW q st.tab v))
        (a * q)).2 ⟨V.gates, ?_⟩
      · exact this i h
      · intro j hj
        simp only [linGates, List.getElem_map, List.getElem_range]
        exact (hop _ _ _).2 ⟨Wire.valid_mono (getD_valid (liftW_valid V hu)) (by omega),
          Wire.valid_mono (getD_valid (liftW_valid V hv)) (by omega)⟩
    · intro e he w hw
      rcases List.mem_append.mp he with he | he
      · exact Wire.valid_mono (V.tab e he w hw) (by simp)
      · simp at he; subst he
        simp only [newWires, List.mem_map, List.mem_range] at hw
        obtain ⟨j, hj, rfl⟩ := hw
        show st.gates.length + j < (st.gates ++ _).length
        simp [hlen, hj]
  cases g with
  | add u v => exact hlinW RingGate.add (fun _ _ _ => Iff.rfl) u v hg.1 hg.2
  | sub u v => exact hlinW RingGate.sub (fun _ _ _ => Iff.rfl) u v hg.1 hg.2
  | mul u v =>
    set σ := liftSub q st.tab u v
    have hσ : ∀ i, (σ i).valid (a * q) st.gates.length := by
      intro i
      apply getD_valid
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact liftW_valid V hg.1 w hw
      · exact liftW_valid V hg.2 w hw
    have hsw : ∀ (w : Wire) (r : ℕ), w.valid (2 * q) r →
        (Wire.subst σ st.gates.length w).valid (a * q) (st.gates.length + r) := by
      intro w r hw
      cases w with
      | input i => exact Wire.valid_mono (hσ i) (by omega)
      | integer z => trivial
      | gate j => show j + st.gates.length < st.gates.length + r; have : j < r := hw; omega
    show VInv (a * q) ⟨st.gates ++ M.gates.map (RingGate.subst σ st.gates.length),
      st.tab ++ [M.outputs.map (Wire.subst σ st.gates.length)]⟩
    constructor
    · intro i h
      have := (valid_gates_append st.gates (M.gates.map (RingGate.subst σ st.gates.length))
        (a * q)).2 ⟨V.gates, ?_⟩
      · exact this i h
      · intro j hj
        have hj' : j < M.gates.length := by simpa using hj
        rw [List.getElem_map]
        have hg' := hMv.1 ⟨j, hj'⟩
        simp only at hg'
        revert hg'
        cases M.gates[j] with
        | add x y => exact fun h => ⟨hsw _ _ h.1, hsw _ _ h.2⟩
        | sub x y => exact fun h => ⟨hsw _ _ h.1, hsw _ _ h.2⟩
        | mul x y => exact fun h => ⟨hsw _ _ h.1, hsw _ _ h.2⟩
    · intro e he w hw
      rcases List.mem_append.mp he with he | he
      · exact Wire.valid_mono (V.tab e he w hw) (by simp)
      · simp at he; subst he
        simp only [List.mem_map] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw
        have := hsw w0 _ (hMv.2 w0 hw0)
        simpa using this
theorem VInv.foldl {q a : ℕ} {M : Circuit} (hMv : Valid M (2 * q)) (gs : List RingGate) :
    ∀ st : LS, VInv (a * q) st →
      (∀ i (h : i < gs.length), (gs[i]).valid a (st.tab.length + i)) →
      VInv (a * q) (gs.foldl (liftG q M) st) := by
  induction gs with
  | nil => intro st V _; exact V
  | cons g gs ih =>
    intro st V hgs
    simp only [List.foldl_cons]
    apply ih _ (V.step hMv (by
      have h0 := hgs 0 (by simp)
      rw [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0))
    intro i h
    rw [liftG_tab_length]
    have := hgs (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rwa [show st.tab.length + (i + 1) = st.tab.length + 1 + i by omega] at this
theorem valid_flatLift {q a : ℕ} {M F : Circuit} (hMv : Valid M (2 * q)) (hF : Valid F a) :
    Valid (flatLift q M F) (a * q) := by
  have V := VInv.foldl (a := a) hMv F.gates ⟨[], []⟩
    ⟨fun i h => by simp at h, fun e he => by simp at he⟩ (by
      intro i h; simpa using hF.1 ⟨i, h⟩)
  have htab : (liftState q M F.gates).tab.length = F.gates.length := by
    simpa [liftState] using foldl_tab_length q M F.gates ⟨[], []⟩
  refine ⟨fun i => V.gates i.val i.isLt, ?_⟩
  intro w hw
  simp only [flatLift, List.mem_flatMap] at hw
  obtain ⟨w0, hw0, hw⟩ := hw
  exact liftW_valid V (by have := hF.2 w0 hw0; rw [← htab] at this; exact this) w hw
theorem flatLift_outputs_length {q : ℕ} {M F : Circuit} (hMout : M.outputs.length = q) :
    (flatLift q M F).outputs.length = F.outputs.length * q := by
  have I : ∀ e ∈ (liftState q M F.gates).tab, e.length = q := by
    have : ∀ (gs : List RingGate) (st : LS), (∀ e ∈ st.tab, e.length = q) →
        ∀ e ∈ (gs.foldl (liftG q M) st).tab, e.length = q := by
      intro gs
      induction gs with
      | nil => intro st h; exact h
      | cons g gs ih =>
        intro st h
        apply ih
        intro e he
        cases g <;> simp only [liftG, List.mem_append, List.mem_singleton] at he <;>
          rcases he with he | rfl <;> first | exact h e he | simp [newWires, hMout]
    exact this _ _ (by simp)
  simp only [flatLift, List.length_flatMap, liftW_length I]
  simp [List.sum_replicate, List.map_const', Nat.mul_comm]
theorem truncatedLiftAux_multiplications {I O : Type} (q : ℕ) (C : DivisionFree.Circuit I O)
    (fO : Fintype O) :
    (truncatedLiftAux.{0} q fO C).multiplications =
      C.multiplications * (fastMultiplier.{0} q).circuit.multiplications := by
  classical
  induction C with
  | wire s => simp [truncatedLiftAux]
  | zero => simp [truncatedLiftAux]
  | integer z => simp [truncatedLiftAux]
  | add => simp [truncatedLiftAux, Circuit.truncatedLiftAdd]
  | neg => simp [truncatedLiftAux, Circuit.truncatedLiftNeg]
  | mul => simp [truncatedLiftAux, Circuit.truncatedLiftMul]
  | comp first second ihf ihs =>
    simp only [truncatedLiftAux, Circuit.comp_multiplications, ihf, ihs]; ring
  | pair left right ihl ihr =>
    simp only [truncatedLiftAux, Circuit.comp_multiplications, Circuit.pair_multiplications,
      Circuit.wire_multiplications, Nat.add_zero, ihl, ihr]; ring
  | @bundle I J O inst branches ih =>
    by_cases hj : Nonempty J
    · simp only [truncatedLiftAux, dif_pos hj, Circuit.comp_multiplications,
        Circuit.bundle_multiplications, Circuit.wire_multiplications, Nat.add_zero, ih,
        Finset.sum_mul]
    · letI : IsEmpty J := not_nonempty_iff.mp hj
      simp [truncatedLiftAux, hj]
theorem truncatedLift_multiplications {I O : Type} [Fintype O] (q : ℕ)
    (C : DivisionFree.Circuit I O) :
    (truncatedLift.{0} q C).multiplications =
      C.multiplications * (fastMultiplier.{0} q).circuit.multiplications :=
  truncatedLiftAux_multiplications q C inferInstance
theorem truncatedLift_lins {I O : Type} [Fintype O] (q : ℕ) (C : DivisionFree.Circuit I O) :
    (truncatedLift.{0} q C).additions + (truncatedLift.{0} q C).negations =
      q * (C.additions + C.negations) + C.multiplications *
        ((fastMultiplier.{0} q).circuit.additions + (fastMultiplier.{0} q).circuit.negations) := by
  have h1 := truncatedLift_cost.{0} q C
  have h2 := truncatedLift_multiplications q C
  unfold DivisionFree.Circuit.cost Multiplier.cost at h1
  unfold DivisionFree.Circuit.cost at h1
  rw [h2] at h1
  nlinarith [h1]
theorem eProd_symm_mk {J O : Type} {k b : ℕ} (eJ : J ≃ Fin k) (eO : O ≃ Fin b) (i : ℕ)
    (hi : i < k * b) :
    (eProd eJ eO).symm ⟨i, hi⟩ =
      (eJ.symm ⟨i / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)⟩,
        eO.symm ⟨i % b, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hi))⟩) := by
  rw [Equiv.symm_apply_eq]
  simp only [eProd, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  ext; simp [finProdFinEquiv]
  have h := Nat.div_add_mod i b
  rw [Nat.mul_comm] at h
  linarith
theorem mul_hyp {q : ℕ} {M : Circuit}
    (hM : Rep M (fastMultiplier.{0} q).circuit (en (Bool × Fin q)) (en (Fin q)))
    (R : Type) [CommRing R] (u v : List R) (hu : u.length = q) (hv : v.length = q) :
    phi q (leval M (u ++ v)) = phi q u * phi q v := by
  let x' : Bool × Fin q → R := fun p => if p.1 then v.getD p.2.val 0 else u.getD p.2.val 0
  have hin : (List.ofFn fun k => x' ((en (Bool × Fin q)).symm k)) = u ++ v := by
    apply List.ext_getElem
    · simp [hu, hv]; omega
    · intro k h1 h2
      simp only [List.getElem_ofFn]
      have hk : k < 2 * q := by simpa using h1
      have e := eProd_symm_mk (en Bool) (en (Fin q)) k (by simpa using hk)
      show x' ((eProd (en Bool) (en (Fin q))).symm ⟨k, _⟩) = _
      rw [e]
      by_cases hkq : k < q
      · have h0 : k / q = 0 := Nat.div_eq_of_lt hkq
        have hm : k % q = k := Nat.mod_eq_of_lt hkq
        rw [List.getElem_append_left (by omega)]
        simp [x', en, HasEnum.e, eBool, h0, hm,
          List.getElem?_eq_getElem (show k < u.length by omega)]
      · have hq : 0 < q := by omega
        have h1' : k / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hm : k % q = k - q := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [List.getElem_append_right (by omega)]
        simp [x', en, HasEnum.e, eBool, h1', hm, hu,
          List.getElem?_eq_getElem (show k - q < v.length by omega)]
  have he := hM.eval R x'
  rw [hin] at he
  rw [he]
  have hfun : (fun j : Fin q => (List.ofFn fun k =>
      (fastMultiplier.{0} q).circuit.eval x' ((en (Fin q)).symm k)).getD j.val 0) =
      mulVector (fun j => x' (false, j)) (fun j => x' (true, j)) := by
    funext j
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_ofFn]
    show (fastMultiplier.{0} q).circuit.eval x' j = _
    rw [fastMultiplier_correct]
    simp [mulVector]
  unfold phi
  rw [hfun, toTruncated_mulVector]
  rfl
theorem rep_flatLift {I O : Type} [Fintype O] {a b q : ℕ} {F M : Circuit}
    {C : DivisionFree.Circuit I O} {eI : I ≃ Fin a} {eO : O ≃ Fin b} (hF : Rep F C eI eO)
    (hM : Rep M (fastMultiplier.{0} q).circuit (en (Bool × Fin q)) (en (Fin q))) :
    Rep (flatLift q M F) (truncatedLift.{0} q C) (eProd eI (Equiv.refl (Fin q)))
      (eProd eO (Equiv.refl (Fin q))) := by
  have hMout : M.outputs.length = q := hM.len
  have hMv : Valid M (2 * q) := hM.valid
  refine ⟨valid_flatLift hMv hF.valid, ?_, ?_, ?_, ?_⟩
  · rw [flatLift_outputs_length hMout, hF.len]
  · rw [muls_flatLift, hF.muls, hM.muls, truncatedLift_multiplications]
  · rw [lins_flatLift, hF.lins, hF.muls, hM.lins, truncatedLift_lins]
  · intro R _ x
    set X : List R := List.ofFn fun k => x ((eProd eI (Equiv.refl (Fin q))).symm k)
    let y : I → TruncatedRing R q := fun i => toTruncated (fun j => x (i, j))
    set xT : List (TruncatedRing R q) := List.ofFn fun k => y (eI.symm k)
    have hx : ∀ i, phi q ((List.range q).map fun j => X.getD (i * q + j) 0) = xT.getD i 0 := by
      intro i
      rw [phi_map_range]
      by_cases hi : i < a
      · rw [List.getD_eq_getElem _ _ (by simpa [xT] using hi)]
        simp only [xT, List.getElem_ofFn]
        congr 1; funext j
        have hk : i * q + j.val < a * q := by
          have : (i + 1) * q ≤ a * q := Nat.mul_le_mul_right _ hi
          rw [Nat.succ_mul] at this; have := j.isLt; omega
        rw [List.getD_eq_getElem _ _ (by simpa [X] using hk)]
        simp only [X, List.getElem_ofFn]
        rw [eProd_symm_mk eI (Equiv.refl (Fin q)) _ hk]
        have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
        have h1 : (i * q + j.val) / q = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt j.isLt]; simp
        have h2 : (i * q + j.val) % q = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        simp only [h1, h2, Equiv.refl_symm, Equiv.refl_apply]
      · rw [List.getD_eq_default _ _ (by simpa [xT] using hi)]
        have : (fun j : Fin q => X.getD (i * q + j.val) 0) = fun _ => 0 := by
          funext j
          apply List.getD_eq_default
          simp only [X, List.length_ofFn]
          have : a * q ≤ i * q := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [this]; exact toTruncated_zero
    have hFeval := hF.eval (TruncatedRing R q) y
    apply List.ext_getElem
    · simp [leval_length, flatLift_outputs_length hMout, hF.len]
    · intro k h1 h2
      have hk : k < b * q := by simpa using h2
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      have ho : k / q < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
      have hj : k % q < q := Nat.mod_lt _ hq
      simp only [List.getElem_ofFn]
      rw [eProd_symm_mk eO (Equiv.refl (Fin q)) k hk]
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      have hblock := flatLift_block hx hMout hM.valid.outOK
        (mul_hyp hM R) F (k / q) (by rw [hF.len]; exact ho)
      rw [show xT = List.ofFn (fun k => y (eI.symm k)) from rfl, hFeval,
        List.getD_eq_getElem _ _ (by simpa using ho), List.getElem_ofFn] at hblock
      rw [show (C.eval y (eO.symm ⟨k / q, ho⟩)) =
        toTruncated (fun j => (truncatedLift.{0} q C).eval x (eO.symm ⟨k / q, ho⟩, j)) from
        (Circuit.truncatedLift_correct q C x _).symm] at hblock
      rw [phi_map_range] at hblock
      have hinj := congrFun (toTruncated_injective q hblock) ⟨k % q, hj⟩
      simp only at hinj
      rw [← hinj, List.getD_eq_getElem _ _ (by rw [Nat.mul_comm, Nat.div_add_mod]; exact h1)]
      congr 1
      exact (Nat.div_add_mod' k q).symm
def mTruncatedLift (q : ℕ) (p : List Instr) : List Instr :=
  [.flat (flatLift q (flatten (mFastMultiplier q)) (flatten p))]
theorem mTruncatedLift_rep {I O : Type} [Fintype O] {a b : ℕ} {p : List Instr}
    {C : DivisionFree.Circuit I O} {eI : I ≃ Fin a} {eO : O ≃ Fin b} (q : ℕ)
    (h : PRep p C eI eO) :
    PRep (mTruncatedLift q p) (truncatedLift.{0} q C) (FC.eProd eI (Equiv.refl (Fin q)))
      (FC.eProd eO (Equiv.refl (Fin q))) :=
  PRep.flat (rep_flatLift h.flatten_rep (mFastMultiplier_rep q).flatten_rep)
end AlmostLinearModComp.Composition.M
end


