-- Prove2me | Definitions.hex_6f.hex_18.Def_ALMC_015
-- name    : ALMC_015
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:02:44.265554+00:00
-- url     : https://prove2.me/theorems/6f1821bf-f639-5c76-b3dd-780ca8f23d5e
-- title:
--   Almost-linear modular composition library, part 015
-- statement:
--   Part `ALMC_015` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Circuit.PartialWire`, `Solutions.M.Combinators`, `Solutions.M.DFVec`, `Solutions.PF.PolyDFVec` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_014`, `Definitions.Def_ALMC_020`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_94.hex_99.Def_ALMC_014
import Definitions.hex_e4.hex_28.Def_ALMC_020

section
namespace DivisionFree.Circuit
def partialWire {I O : Type} [Fintype I] (select : O → Option I) :
    Circuit I O :=
  .comp (.pair (.wire id) (.zero : Circuit I PUnit))
    (.wire fun o => (select o).elim (Sum.inr PUnit.unit) Sum.inl)
@[simp] theorem partialWire_eval {R : Type*} [Ring R]
    {I O : Type} [Fintype I] (select : O → Option I)
    (input : I → R) (o : O) :
    (partialWire select).eval input o = (select o).elim 0 input := by
  cases h : select o <;> simp [partialWire, h]
@[simp] theorem partialWire_cost {I O : Type} [Fintype I]
    (select : O → Option I) : (partialWire select).cost = 0 := by
  simp [partialWire]
@[simp] theorem partialWire_multiplications {I O : Type} [Fintype I]
    (select : O → Option I) : (partialWire select).multiplications = 0 := by
  simp [partialWire]
@[simp] theorem partialWire_constantBits {I O : Type} [Fintype I]
    (select : O → Option I) : (partialWire select).constantBits = 0 := by
  simp [partialWire, Circuit.constantBits]
end DivisionFree.Circuit
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC
def pcomp (P Q : List Instr) : List Instr := P ++ Q ++ [.comp]
def ppair (P Q : List Instr) : List Instr := P ++ Q ++ [.pair]
def pbundle (L : List (List Instr)) : List Instr := L.flatten ++ [.bundle L.length]
variable {I J O P : Type} {a b c k : ℕ}
@[simp] theorem eSum_inl_val (eO : O ≃ Fin b) (eP : P ≃ Fin c) (o : O) :
    (eSum eO eP (.inl o)).val = (eO o).val := rfl
@[simp] theorem eSum_inr_val (eO : O ≃ Fin b) (eP : P ≃ Fin c) (p : P) :
    (eSum eO eP (.inr p)).val = b + (eP p).val := rfl
@[simp] theorem eProd_val (eJ : J ≃ Fin k) (eO : O ≃ Fin b) (j : J) (o : O) :
    (eProd eJ eO (j, o)).val = (eJ j).val * b + (eO o).val := by
  show (finProdFinEquiv (eJ j, eO o)).val = _
  simp [finProdFinEquiv]; ring
@[simp] theorem eUnit_val (u : PUnit) : (eUnit u).val = 0 := rfl
@[simp] theorem eBool_val (x : Bool) : (eBool x).val = if x then 1 else 0 := by cases x <;> rfl
theorem rep_comp [Fintype J] {p q : List Instr} {f : DivisionFree.Circuit I J}
    {g : DivisionFree.Circuit J O} {eI : I ≃ Fin a} {eJ : J ≃ Fin c} {eO : O ≃ Fin b}
    (h1 : PRep p f eI eJ) (h2 : PRep q g eJ eO) : PRep (pcomp p q) (.comp f g) eI eO :=
  PRep.comp h1 h2
theorem rep_pair {p q : List Instr} {l : DivisionFree.Circuit I O}
    {r : DivisionFree.Circuit I P} {eI : I ≃ Fin a} {eO : O ≃ Fin b} {eP : P ≃ Fin c}
    (h1 : PRep p l eI eO) (h2 : PRep q r eI eP) :
    PRep (ppair p q) (.pair l r) eI (eSum eO eP) :=
  PRep.pair h1 h2
theorem rep_bundle' [Fintype J] {br : J → DivisionFree.Circuit I O} {eI : I ≃ Fin a}
    (eJ : J ≃ Fin k) {eO : O ≃ Fin b} (f : ℕ → List Instr) (L : List (List Instr))
    (hL : L = (List.range k).map f)
    (h : ∀ j, PRep (f (eJ j).val) (br j) eI eO) :
    PRep (pbundle L) (.bundle br) eI (eProd eJ eO) := by
  subst hL
  have e : pbundle ((List.range k).map f) =
      (List.ofFn fun i : Fin k => f i.val).flatten ++ [.bundle k] := by
    unfold pbundle
    congr 2
    · apply List.ext_getElem <;> simp
    · simp
  rw [e]
  exact PRep.bundle eJ (fun i : Fin k => f i.val) h
theorem rep_bundle [Fintype J] {br : J → DivisionFree.Circuit I O} {eI : I ≃ Fin a}
    (eJ : J ≃ Fin k) {eO : O ≃ Fin b} (f : ℕ → List Instr)
    (h : ∀ j, PRep (f (eJ j).val) (br j) eI eO) :
    PRep (pbundle ((List.range k).map f)) (.bundle br) eI (eProd eJ eO) :=
  rep_bundle' eJ f _ rfl h
theorem rep_bundle_fin {br : Fin k → DivisionFree.Circuit I O} {eI : I ≃ Fin a} {eO : O ≃ Fin b}
    (f : ℕ → List Instr) (L : List (List Instr)) (hL : L = (List.range k).map f)
    (h : ∀ j : Fin k, PRep (f j.val) (br j) eI eO) :
    PRep (pbundle L) (.bundle br) eI (eProd (en (Fin k)) eO) :=
  rep_bundle' (en (Fin k)) f L hL h
theorem rep_wire' (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b) (t : List ℕ)
    (hlen : t.length = b) (h : ∀ o, t[(eO o).val]? = some (eI (select o)).val) :
    PRep [.wire t] (.wire select) eI eO := by
  apply PRep.wire
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have := h (eO.symm ⟨i, by simpa [hlen] using h1⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [List.getElem?_eq_getElem h1] at this
    simpa using this
theorem rep_wire_map' (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b) (f : ℕ → ℕ)
    (t : List ℕ) (ht : t = (List.range b).map f)
    (h : ∀ o, f (eO o).val = (eI (select o)).val) :
    PRep [.wire t] (.wire select) eI eO := by
  subst ht
  exact rep_wire' select eI eO _ (by simp) (fun o => by simp [h o])
theorem rep_wire_map (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b) (f : ℕ → ℕ)
    (h : ∀ o, f (eO o).val = (eI (select o)).val) :
    PRep [.wire ((List.range b).map f)] (.wire select) eI eO :=
  rep_wire_map' select eI eO f _ rfl h
theorem en_fin_eq (n : ℕ) : en (Fin n) = Equiv.refl (Fin n) := rfl
theorem en_sum_eq (α β : Type) [HasEnum α] [HasEnum β] : en (α ⊕ β) = eSum (en α) (en β) := rfl
theorem en_prod_eq (α β : Type) [HasEnum α] [HasEnum β] : en (α × β) = eProd (en α) (en β) := rfl
theorem en_bool_eq : en Bool = eBool := rfl
theorem en_punit_eq : en PUnit = eUnit := rfl
def eZ (m : ℕ) [NeZero m] : ZMod m ≃ Fin m := (ZMod.finEquiv m).symm.toEquiv
theorem en_zmod_eq (m : ℕ) [NeZero m] : en (ZMod m) = eZ m := rfl
theorem eZ_val (m : ℕ) [NeZero m] (z : ZMod m) : (eZ m z).val = z.val := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne m))).symm⟩
  rfl
theorem finEquiv_symm_val (m : ℕ) [NeZero m] (z : ZMod m) :
    (((ZMod.finEquiv m).symm z : Fin m) : ℕ) = z.val := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne m))).symm⟩
  rfl

theorem rep_wire_range (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b)
    (t : List ℕ) (ht : t = List.range b) (h : ∀ o, (eI (select o)).val = (eO o).val) :
    PRep [.wire t] (.wire select) eI eO := by
  subst ht
  exact rep_wire' _ _ _ _ (by simp) (fun o => by simp [h o])
def mSum (p q : List Instr) : List Instr := pcomp (ppair p q) (pcomp [.wire [0, 1]] [.add])
theorem mSum_rep {p q : List Instr} {l r : DivisionFree.Circuit I PUnit} {eI : I ≃ Fin a}
    (h1 : PRep p l eI eUnit) (h2 : PRep q r eI eUnit) :
    PRep (mSum p q) (DivisionFree.Circuit.sum l r) eI eUnit := by
  unfold mSum DivisionFree.Circuit.sum
  refine rep_comp (rep_pair h1 h2) (rep_comp ?_ PRep.add)
  refine rep_wire' _ _ _ _ rfl ?_
  intro o; cases o <;> rfl
def mNegative (p : List Instr) : List Instr := pcomp p [.neg]
theorem mNegative_rep {p : List Instr} {l : DivisionFree.Circuit I PUnit} {eI : I ≃ Fin a}
    (h : PRep p l eI eUnit) : PRep (mNegative p) (DivisionFree.Circuit.negative l) eI eUnit :=
  rep_comp h PRep.neg
def mSumList : List (List Instr) → List Instr
  | [] => [.const 0 1]
  | p :: ps => mSum p (mSumList ps)
theorem mSumList_rep {eI : I ≃ Fin a} :
    ∀ (ps : List (List Instr)) (cs : List (DivisionFree.Circuit I PUnit)),
      List.Forall₂ (fun p c => PRep p c eI eUnit) ps cs →
      PRep (mSumList ps) (DivisionFree.Circuit.sumList cs) eI eUnit
  | [], [], _ => PRep.zero eI eUnit
  | p :: ps, c :: cs, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    exact mSum_rep h1 (mSumList_rep ps cs h2)
def mPartialWire (a : ℕ) (t : List ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range a)] [.const 0 1]) [.wire t]
theorem mPartialWire_rep [HasEnum I] [HasEnum O] [Fintype I] (select : O → Option I)
    (t : List ℕ) (hlen : t.length = HasEnum.card O)
    (ht : ∀ o, t[(en O o).val]? =
      some ((select o).elim (HasEnum.card I) (fun i => (en I i).val))) :
    PRep (mPartialWire (HasEnum.card I) t) (DivisionFree.Circuit.partialWire select)
      (en I) (en O) := by
  unfold mPartialWire DivisionFree.Circuit.partialWire
  refine rep_comp (eJ := eSum (en I) eUnit) (rep_pair ?_ (PRep.zero _ _)) ?_
  · exact rep_wire_range _ _ _ _ (by rfl) (fun i => rfl)
  · refine rep_wire' _ _ _ t hlen (fun o => ?_)
    rw [ht o]
    cases select o <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC DivisionFree DivisionFree.PolynomialArithmetic
def mResize (n m : ℕ) : List Instr :=
  pcomp (pbundle ((List.range m).map fun i => if i < n then [.wire [i]] else [.const 0 1]))
    [.wire (List.range m)]
theorem mResize_rep (n m : ℕ) :
    PRep (mResize n m) (resize n m) (en (Fin n)) (en (Fin m)) := by
  unfold mResize resize
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ (by rfl) ?_) ?_
  · intro i
    by_cases h : (i : ℕ) < n
    · rw [if_pos h, dif_pos h]; exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
    · rw [if_neg h, dif_neg h]; exact PRep.zero _ _
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mReverseVector (n : ℕ) : List Instr := [.wire ((List.range n).map fun i => n - 1 - i)]
theorem mReverseVector_rep (n : ℕ) :
    PRep (mReverseVector n) (reverseVector n) (en (Fin n)) (en (Fin n)) := by
  unfold mReverseVector reverseVector
  exact rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> omega)
def mHighReverse (n : ℕ) : List Instr := [.wire ((List.range n).map fun i => 2 * n - 1 - i)]
theorem mHighReverse_rep (n : ℕ) :
    PRep (mHighReverse n) (highReverse n) (en (Fin (2 * n))) (en (Fin n)) := by
  unfold mHighReverse highReverse
  exact rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mReverseMonicPrefix (n : ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range n)] [.const 1 1])
    (pcomp (pbundle ((List.range n).map fun i => if i = 0 then [.wire [n]] else [.wire [n - i]]))
      [.wire (List.range n)])
theorem mReverseMonicPrefix_rep (n : ℕ) :
    PRep (mReverseMonicPrefix n) (reverseMonicPrefix n) (en (Fin n)) (en (Fin n)) := by
  unfold mReverseMonicPrefix reverseMonicPrefix
  refine rep_comp (eJ := eSum (en (Fin n)) eUnit)
    (rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))) (PRep.integer _ _ _)) ?_
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ (by rfl) ?_) ?_
  · intro i
    by_cases h : (i : ℕ) = 0
    · rw [if_pos h, dif_pos h]; exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
    · rw [if_neg h, dif_neg h]; exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mVectorSub (n : ℕ) : List Instr :=
  pcomp (pbundle ((List.range n).map fun i => mSum [.wire [i]] (mNegative [.wire [n + i]])))
    [.wire (List.range n)]
theorem mVectorSub_rep (n : ℕ) :
    PRep (mVectorSub n) (vectorSub n) (en (Bool × Fin n)) (en (Fin n)) := by
  unfold mVectorSub vectorSub
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ (by rfl) ?_) ?_
  · intro i
    refine mSum_rep ?_ (mNegative_rep ?_)
    · exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
    · exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> omega)
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mTwoMinus (n : ℕ) : List Instr :=
  pcomp (pbundle ((List.range n).map fun i =>
      mSum (if i = 0 then [.const 2 1] else [.const 0 1]) (mNegative [.wire [i]])))
    [.wire (List.range n)]
theorem mTwoMinus_rep (n : ℕ) :
    PRep (mTwoMinus n) (twoMinus n) (en (Fin n)) (en (Fin n)) := by
  unfold mTwoMinus twoMinus
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ (by rfl) ?_) ?_
  · intro i
    refine mSum_rep ?_ (mNegative_rep ?_)
    · by_cases h : (i : ℕ) = 0
      · rw [if_pos h, if_pos h]; exact PRep.integer _ _ _
      · rw [if_neg h, if_neg h]; exact PRep.zero _ _
    · exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mCoefficientTerm (n j i : ℕ) : List Instr := pcomp [.wire [i, n + (j - i)]] [.mul]
theorem mCoefficientTerm_rep (n : ℕ) (j : Fin n) (i : Fin (j.val + 1)) :
    PRep (mCoefficientTerm n j.val i.val) (coefficientTerm n j i) (en (Bool × Fin n)) eUnit := by
  unfold mCoefficientTerm coefficientTerm
  refine rep_comp ?_ PRep.mul
  refine rep_wire' _ _ _ _ (by rfl) (fun o => ?_)
  cases o <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
def mCoefficientCircuit (n j : ℕ) : List Instr :=
  mSumList ((List.range (j + 1)).map (mCoefficientTerm n j))
theorem mCoefficientCircuit_rep (n : ℕ) (j : Fin n) :
    PRep (mCoefficientCircuit n j.val) (coefficientCircuit n j) (en (Bool × Fin n)) eUnit := by
  unfold mCoefficientCircuit coefficientCircuit
  apply mSumList_rep
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun k h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact mCoefficientTerm_rep n j ⟨k, by simpa using h1⟩
def mSchoolbook (n : ℕ) : List Instr :=
  pcomp (pbundle ((List.range n).map (mCoefficientCircuit n))) [.wire (List.range n)]
theorem mSchoolbook_rep (n : ℕ) :
    PRep (mSchoolbook n) (schoolbook n) (en (Bool × Fin n)) (en (Fin n)) := by
  unfold mSchoolbook schoolbook
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ (by rfl) ?_) ?_
  · intro i
    exact mCoefficientCircuit_rep n i
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mPaddingCircuit (n : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (2 * (2 * n))).map fun k =>
      if k % (2 * n) < n then [.wire [k / (2 * n) * n + k % (2 * n)]] else [.const 0 1]))
    [.wire (List.range (2 * (2 * n)))]
theorem mPaddingCircuit_rep (n : ℕ) :
    PRep (mPaddingCircuit n) (paddingCircuit n) (en (Bool × Fin n)) (en (Bool × Fin (2 * n))) := by
  unfold mPaddingCircuit paddingCircuit
  refine rep_comp (rep_bundle' (en (Bool × Fin (2 * n))) _ _ (by rfl) (eO := eUnit) ?_) ?_
  · rintro ⟨x, i⟩
    have hi := i.isLt
    have hval : ((en (Bool × Fin (2 * n))) (x, i)).val = (if x then 1 else 0) * (2 * n) + i.val := by
      cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
    have hm : ((en (Bool × Fin (2 * n))) (x, i)).val % (2 * n) = i.val := by
      rw [hval, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
    have hd : ((en (Bool × Fin (2 * n))) (x, i)).val / (2 * n) = if x then 1 else 0 := by
      rw [hval, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; simp
    by_cases h : (i : ℕ) < n
    · rw [if_pos (by rw [hm]; exact h), dif_pos h, hm, hd]
      exact rep_wire' _ _ _ _ (by rfl) (fun _ => by cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
    · rw [if_neg (by rw [hm]; exact h), dif_neg h]; exact PRep.zero _ _
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mFullSchoolbookCircuit (n : ℕ) : List Instr := pcomp (mPaddingCircuit n) (mSchoolbook (2 * n))
theorem mFullSchoolbookCircuit_rep (n : ℕ) :
    PRep (mFullSchoolbookCircuit n) (fullSchoolbookCircuit n)
      (en (Bool × Fin n)) (en (Fin (2 * n))) :=
  rep_comp (mPaddingCircuit_rep n) (mSchoolbook_rep (2 * n))
end AlmostLinearModComp.Composition.M
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem mdTab_pt {n : γ → ℕ} {f : γ → ℕ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary) :
    ComputableTidilyInPolyTime (fun x => (List.range (n x)).map (f x)) encIn (encList encUnary) :=
  ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hn) hf
theorem mdMapR_pt {n : γ → ℕ} {f : γ → ℕ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encProg) :
    ComputableTidilyInPolyTime (fun x => (List.range (n x)).map (f x)) encIn (encList encProg) :=
  ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hn) hf
theorem mdFlatR_pt {n : γ → ℕ} {f : γ → ℕ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encProg) :
    ComputableTidilyInPolyTime (fun x => ((List.range (n x)).map (f x)).flatten) encIn encProg :=
  (ComputableTidilyInPolyTime.flatten encInstr).comp (mdMapR_pt hn hf)
theorem mdWireTab_pt {n : γ → ℕ} {f : γ → ℕ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire ((List.range (n x)).map (f x))]) encIn encProg := by
  have h := mdTab_pt hn hf
  fun_prop
theorem mdWireRange_pt {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire (List.range (n x))]) encIn encProg := by
  have h := mdWireTab_pt (f := fun _ k => k) hn (by fun_prop)
  simpa using h
theorem mdWire1_pt {i : γ → ℕ} (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire [i x]]) encIn encProg := by
  fun_prop
@[fun_prop] theorem pcomp_pt' {P Q : γ → List Instr}
    (hP : ComputableTidilyInPolyTime P encIn encProg) (hQ : ComputableTidilyInPolyTime Q encIn encProg) :
    ComputableTidilyInPolyTime (fun x => pcomp (P x) (Q x)) encIn encProg := by
  have e : (fun x => pcomp (P x) (Q x)) = fun x => P x ++ Q x ++ [Instr.comp] := rfl
  rw [e]; fun_prop
@[fun_prop] theorem ppair_pt' {P Q : γ → List Instr}
    (hP : ComputableTidilyInPolyTime P encIn encProg) (hQ : ComputableTidilyInPolyTime Q encIn encProg) :
    ComputableTidilyInPolyTime (fun x => ppair (P x) (Q x)) encIn encProg := by
  have e : (fun x => ppair (P x) (Q x)) = fun x => P x ++ Q x ++ [Instr.pair] := rfl
  rw [e]; fun_prop
theorem pbundle_pt' {L : γ → List (List Instr)}
    (hL : ComputableTidilyInPolyTime L encIn (encList encProg)) :
    ComputableTidilyInPolyTime (fun x => pbundle (L x)) encIn encProg := by
  have e : (fun x => pbundle (L x)) = fun x => (L x).flatten ++ [Instr.bundle (L x).length] := rfl
  rw [e]
  have h1 : ComputableTidilyInPolyTime (fun x => (L x).flatten) encIn encProg :=
    (ComputableTidilyInPolyTime.flatten encInstr).comp hL
  have h2 : ComputableTidilyInPolyTime (fun x => (L x).length) encIn encUnary :=
    (ComputableTidilyInPolyTime.length encProg).comp hL
  have h3 : ComputableTidilyInPolyTime (fun x => [Instr.bundle (L x).length]) encIn encProg := by
    fun_prop
  exact ComputableTidilyInPolyTime.listAppend' h1 h3
theorem pbundleR_pt {n : γ → ℕ} {f : γ → ℕ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encProg) :
    ComputableTidilyInPolyTime (fun x => pbundle ((List.range (n x)).map (f x))) encIn encProg :=
  pbundle_pt' (mdMapR_pt hn hf)
@[fun_prop] theorem mSum_pt' {P Q : γ → List Instr}
    (hP : ComputableTidilyInPolyTime P encIn encProg) (hQ : ComputableTidilyInPolyTime Q encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mSum (P x) (Q x)) encIn encProg := by
  have e : (fun x => mSum (P x) (Q x)) = fun x =>
      pcomp (ppair (P x) (Q x)) (pcomp [Instr.wire [0, 1]] [Instr.add]) := rfl
  rw [e]; fun_prop
@[fun_prop] theorem mNegative_pt' {P : γ → List Instr}
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mNegative (P x)) encIn encProg := by
  have e : (fun x => mNegative (P x)) = fun x => pcomp (P x) [Instr.neg] := rfl
  rw [e]; fun_prop
def mdSumTail : List Instr := pcomp [Instr.wire [0, 1]] [Instr.add]
theorem mSumList_eq (l : List (List Instr)) :
    mSumList l = l.flatten ++ [Instr.const 0 1] ++
      (List.replicate l.length ([Instr.pair] ++ mdSumTail ++ [Instr.comp])).flatten := by
  induction l with
  | nil => simp [mSumList]
  | cons p ps ih =>
    rw [mSumList, ih, mSum, List.length_cons, List.replicate_succ', List.flatten_append]
    simp [pcomp, ppair, mdSumTail]
theorem mSumList_pt' {L : γ → List (List Instr)}
    (hL : ComputableTidilyInPolyTime L encIn (encList encProg)) :
    ComputableTidilyInPolyTime (fun x => mSumList (L x)) encIn encProg := by
  have e : (fun x => mSumList (L x)) = fun x => (L x).flatten ++ [Instr.const 0 1] ++
      (List.replicate (L x).length ([Instr.pair] ++ mdSumTail ++ [Instr.comp])).flatten := by
    funext x; exact mSumList_eq _
  rw [e]
  have h1 : ComputableTidilyInPolyTime (fun x => (L x).flatten) encIn encProg :=
    (ComputableTidilyInPolyTime.flatten encInstr).comp hL
  have hl : ComputableTidilyInPolyTime (fun x => (L x).length) encIn encUnary :=
    (ComputableTidilyInPolyTime.length encProg).comp hL
  have h2 : ComputableTidilyInPolyTime
      (fun x => (List.replicate (L x).length ([Instr.pair] ++ mdSumTail ++ [Instr.comp])).flatten)
      encIn encProg :=
    (ComputableTidilyInPolyTime.flatten encInstr).comp
      (ComputableTidilyInPolyTime.replicate hl (ComputableTidilyInPolyTime.const _))
  exact ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' h1 (ComputableTidilyInPolyTime.const _)) h2
theorem mPartialWire_pt' {a : γ → ℕ} {t : γ → List ℕ}
    (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (ht : ComputableTidilyInPolyTime t encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => mPartialWire (a x) (t x)) encIn encProg := by
  have e : (fun x => mPartialWire (a x) (t x)) = fun x =>
      pcomp (ppair [Instr.wire (List.range (a x))] [Instr.const 0 1]) [Instr.wire (t x)] := rfl
  rw [e]
  have h1 := mdWireRange_pt ha
  fun_prop
theorem mdDecEq_pt {l r : γ → ℕ} (hl : ComputableTidilyInPolyTime l encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (l x = r x)) encIn encBool :=
  ComputableTidilyInPolyTime.of_enc_eq (ComputableTidilyInPolyTime.unary_beq hl hr)
    (fun x => by by_cases h : l x = r x <;> simp [h])
@[fun_prop] theorem mResize_pt' {n m : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mResize (n x) (m x)) encIn encProg := by
  have e : (fun x => mResize (n x) (m x)) = fun x =>
      pcomp (pbundle ((List.range (m x)).map fun i =>
        if i < n x then [Instr.wire [i]] else [Instr.const 0 1])) [Instr.wire (List.range (m x))] := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      if p.2 < n p.1 then [Instr.wire [p.2]] else [Instr.const 0 1]) (encPair encIn encUnary) encProg := by
    have h2 : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) h2) (by fun_prop) (by fun_prop)
  have hb := pbundleR_pt (f := fun x i => if i < n x then [Instr.wire [i]] else [Instr.const 0 1]) hm hc
  have hw := mdWireRange_pt hm
  fun_prop
@[fun_prop] theorem mReverseVector_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mReverseVector (n x)) encIn encProg :=
  mdWireTab_pt (f := fun x i => n x - 1 - i) hn (by fun_prop)
@[fun_prop] theorem mHighReverse_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mHighReverse (n x)) encIn encProg :=
  mdWireTab_pt (f := fun x i => 2 * n x - 1 - i) hn (by fun_prop)
@[fun_prop] theorem mReverseMonicPrefix_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mReverseMonicPrefix (n x)) encIn encProg := by
  have e : (fun x => mReverseMonicPrefix (n x)) = fun x =>
      pcomp (ppair [Instr.wire (List.range (n x))] [Instr.const 1 1])
        (pcomp (pbundle ((List.range (n x)).map fun i =>
          if i = 0 then [Instr.wire [n x]] else [Instr.wire [n x - i]])) [Instr.wire (List.range (n x))]) := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      if p.2 = 0 then [Instr.wire [n p.1]] else [Instr.wire [n p.1 - p.2]])
      (encPair encIn encUnary) encProg :=
    ComputableTidilyInPolyTime.ite_decide (mdDecEq_pt (by fun_prop) (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hb := pbundleR_pt (f := fun x i => if i = 0 then [Instr.wire [n x]] else [Instr.wire [n x - i]])
    hn hc
  have hw := mdWireRange_pt hn
  fun_prop
@[fun_prop] theorem mVectorSub_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mVectorSub (n x)) encIn encProg := by
  have e : (fun x => mVectorSub (n x)) = fun x =>
      pcomp (pbundle ((List.range (n x)).map fun i => mSum [Instr.wire [i]] (mNegative [Instr.wire [n x + i]])))
        [Instr.wire (List.range (n x))] := rfl
  rw [e]
  have hb := pbundleR_pt (f := fun x i => mSum [Instr.wire [i]] (mNegative [Instr.wire [n x + i]])) hn
    (by fun_prop)
  have hw := mdWireRange_pt hn
  fun_prop
@[fun_prop] theorem mTwoMinus_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mTwoMinus (n x)) encIn encProg := by
  have e : (fun x => mTwoMinus (n x)) = fun x =>
      pcomp (pbundle ((List.range (n x)).map fun i =>
        mSum (if i = 0 then [Instr.const 2 1] else [Instr.const 0 1]) (mNegative [Instr.wire [i]])))
        [Instr.wire (List.range (n x))] := rfl
  rw [e]
  have hb := pbundleR_pt (f := fun x i =>
      mSum (if i = 0 then [Instr.const 2 1] else [Instr.const 0 1]) (mNegative [Instr.wire [i]])) hn
    (by
      have hi : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
          if p.2 = 0 then [Instr.const 2 1] else [Instr.const 0 1]) (encPair encIn encUnary) encProg :=
        ComputableTidilyInPolyTime.ite_decide (mdDecEq_pt (by fun_prop) (by fun_prop))
          (by fun_prop) (by fun_prop)
      fun_prop)
  have hw := mdWireRange_pt hn
  fun_prop
@[fun_prop] theorem mCoefficientTerm_pt' {n j i : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hj : ComputableTidilyInPolyTime j encIn encUnary) (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mCoefficientTerm (n x) (j x) (i x)) encIn encProg := by
  have e : (fun x => mCoefficientTerm (n x) (j x) (i x)) = fun x =>
      pcomp [Instr.wire [i x, n x + (j x - i x)]] [Instr.mul] := rfl
  rw [e]; fun_prop
@[fun_prop] theorem mCoefficientCircuit_pt' {n j : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mCoefficientCircuit (n x) (j x)) encIn encProg := by
  have e : (fun x => mCoefficientCircuit (n x) (j x)) = fun x =>
      mSumList ((List.range (j x + 1)).map (fun i => mCoefficientTerm (n x) (j x) i)) := rfl
  rw [e]
  exact mSumList_pt' (mdMapR_pt (f := fun x i => mCoefficientTerm (n x) (j x) i) (by fun_prop)
    (by fun_prop))
@[fun_prop] theorem mSchoolbook_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mSchoolbook (n x)) encIn encProg := by
  have e : (fun x => mSchoolbook (n x)) = fun x =>
      pcomp (pbundle ((List.range (n x)).map fun j => mCoefficientCircuit (n x) j))
        [Instr.wire (List.range (n x))] := rfl
  rw [e]
  have hb := pbundleR_pt (f := fun x j => mCoefficientCircuit (n x) j) hn (by fun_prop)
  have hw := mdWireRange_pt hn
  fun_prop
@[fun_prop] theorem mPaddingCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPaddingCircuit (n x)) encIn encProg := by
  have e : (fun x => mPaddingCircuit (n x)) = fun x =>
      pcomp (pbundle ((List.range (2 * (2 * n x))).map fun k =>
        if k % (2 * n x) < n x then [Instr.wire [k / (2 * n x) * n x + k % (2 * n x)]]
        else [Instr.const 0 1])) [Instr.wire (List.range (2 * (2 * n x)))] := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      if p.2 % (2 * n p.1) < n p.1 then [Instr.wire [p.2 / (2 * n p.1) * n p.1 + p.2 % (2 * n p.1)]]
      else [Instr.const 0 1]) (encPair encIn encUnary) encProg := by
    have hlt : ComputableTidilyInPolyTime (fun p : γ × ℕ => decide (p.2 % (2 * n p.1) < n p.1))
        (encPair encIn encUnary) encBool := by
      have h1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2 % (2 * n p.1))
          (encPair encIn encUnary) encUnary := by fun_prop
      have h2 : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1)
          (encPair encIn encUnary) encUnary := by fun_prop
      exact ComputableTidilyInPolyTime.unary_lt' h1 h2
    exact ComputableTidilyInPolyTime.ite_decide hlt (by fun_prop) (by fun_prop)
  have hb := pbundleR_pt (n := fun x => 2 * (2 * n x)) (f := fun x k =>
      if k % (2 * n x) < n x then [Instr.wire [k / (2 * n x) * n x + k % (2 * n x)]]
      else [Instr.const 0 1]) (by fun_prop) hc
  have hw := mdWireRange_pt (n := fun x => 2 * (2 * n x)) (by fun_prop)
  fun_prop
@[fun_prop] theorem mFullSchoolbookCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mFullSchoolbookCircuit (n x)) encIn encProg := by
  have e : (fun x => mFullSchoolbookCircuit (n x)) = fun x =>
      pcomp (mPaddingCircuit (n x)) (mSchoolbook (2 * n x)) := rfl
  rw [e]; fun_prop
end
theorem mResize_pt : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => mResize p.1 p.2)
    (encPair encUnary encUnary) encProg := mResize_pt' (by fun_prop) (by fun_prop)
theorem mReverseVector_pt : ComputableTidilyInPolyTime mReverseVector encUnary encProg :=
  mReverseVector_pt' (n := fun x => x) (by fun_prop)
theorem mHighReverse_pt : ComputableTidilyInPolyTime mHighReverse encUnary encProg :=
  mHighReverse_pt' (n := fun x => x) (by fun_prop)
theorem mReverseMonicPrefix_pt : ComputableTidilyInPolyTime mReverseMonicPrefix encUnary encProg :=
  mReverseMonicPrefix_pt' (n := fun x => x) (by fun_prop)
theorem mVectorSub_pt : ComputableTidilyInPolyTime mVectorSub encUnary encProg :=
  mVectorSub_pt' (n := fun x => x) (by fun_prop)
theorem mTwoMinus_pt : ComputableTidilyInPolyTime mTwoMinus encUnary encProg :=
  mTwoMinus_pt' (n := fun x => x) (by fun_prop)
theorem mSchoolbook_pt : ComputableTidilyInPolyTime mSchoolbook encUnary encProg :=
  mSchoolbook_pt' (n := fun x => x) (by fun_prop)
theorem mPaddingCircuit_pt : ComputableTidilyInPolyTime mPaddingCircuit encUnary encProg :=
  mPaddingCircuit_pt' (n := fun x => x) (by fun_prop)
theorem mFullSchoolbookCircuit_pt : ComputableTidilyInPolyTime mFullSchoolbookCircuit encUnary encProg :=
  mFullSchoolbookCircuit_pt' (n := fun x => x) (by fun_prop)
theorem mSum_pt : ComputableTidilyInPolyTime (fun p : List Instr × List Instr => mSum p.1 p.2)
    (encPair encProg encProg) encProg := mSum_pt' (by fun_prop) (by fun_prop)
theorem mNegative_pt : ComputableTidilyInPolyTime mNegative encProg encProg :=
  mNegative_pt' (P := fun x => x) (by fun_prop)
theorem mSumList_pt : ComputableTidilyInPolyTime mSumList (encList encProg) encProg :=
  mSumList_pt' (L := fun x => x) (by fun_prop)
theorem mPartialWire_pt : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => mPartialWire p.1 p.2)
    (encPair encUnary (encList encUnary)) encProg := mPartialWire_pt' (by fun_prop) (by fun_prop)
end AlmostLinearModComp.Composition.PF
end


