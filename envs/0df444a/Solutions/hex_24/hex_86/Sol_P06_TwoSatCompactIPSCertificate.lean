-- Prove2me | solution 1 for P06_TwoSatCompactIPSCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:58:10.257906+00:00
-- url     : https://prove2.me/submissions/ac04e0e8-2bd3-474d-a3ab-3dfb2d8f6e50

import Definitions.hex_2f.hex_c0.Def_P06_TwoSatCompactIPSModel
import Theorems.hex_9a.hex_86.Thm_P06_TwoSatSimpleConflictPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Basic

-- Source module: PathEdgeLemma
namespace BalancedImplicationsLinearMass

/-- The edge multiplier used by the path construction converts a unit-clause
violation into the corresponding implication defect; for a binary edge the
multiplier is one. -/
theorem PathEdge.weightedViolation_eq_defect {n m : ℕ}
    (f : CNF n m) (e : PathEdge n m) (h : e.realizes f) :
    (if e.unit then literalValue e.source else 1) *
      clauseViolation (f e.clause) = e.defect := by
  have h11 : (1 : Poly n) + 1 = 0 := by
    change MvPolynomial.C (1 : F2) + MvPolynomial.C (1 : F2) = 0
    rw [← map_add, show (1 : F2) + 1 = 0 by decide]
    simp
  by_cases hu : e.unit
  · have hr := h
    simp [PathEdge.realizes, hu] at hr
    rcases hr with ⟨ht, hc⟩
    have hcomp : literalValue (e.source.1, !e.source.2) =
        1 + literalValue e.source := by
      rcases e.source with ⟨i, b⟩
      cases b <;> simp [literalValue, ← add_assoc, h11]
    rw [if_pos hu, hc, PathEdge.defect, implicationDefect, ht, hcomp]
    simp [← add_assoc, h11]
  · have hr := h
    simp [PathEdge.realizes, hu] at hr
    rw [if_neg hu, one_mul, hr, PathEdge.defect]

end BalancedImplicationsLinearMass

-- Source module: BalancedClauseLift
noncomputable section
open scoped BigOperators

namespace BalancedImplicationsLinearMass

/-- The polynomial indicating that variable `i` takes Boolean value `b`. -/
def bitIndicator {n : ℕ} (i : Fin n) (b : Bool) : Poly n :=
  if b then MvPolynomial.X i else 1 + MvPolynomial.X i

/-- The falsification factor of a literal is the indicator for the value that
makes that literal false. -/
def literalFalsificationFactor {n : ℕ} (l : Literal n) : Poly n :=
  1 + literalValue l

/-- The indicator of a partial assignment on a selected set of variables. -/
def liftDelta {n : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) (s : Finset (Fin n)) : Poly n :=
  ∏ i ∈ s, bitIndicator i (extendAssignment fixed a i)

/-- A fixed literal is satisfied by the branch assignment. -/
def fixedLiteralSatisfied {n : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) (l : Literal n) : Prop :=
  l.1 ∈ fixed ∧ extendAssignment fixed a l.1 = l.2

/-- The branch multiplier is zero when the clause is already satisfied by a
fixed variable. Otherwise it matches the branch on fixed variables absent
from the clause. -/
def clauseWeight {n : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) (c : Clause n) : Poly n :=
  open Classical in if ∃ l ∈ c, fixedLiteralSatisfied fixed a l then 0 else
    ∏ i ∈ fixed \ c.image Prod.fst,
      bitIndicator i (extendAssignment fixed a i)

theorem bitIndicator_totalDegree_le_one {n : ℕ} (i : Fin n) (b : Bool) :
    (bitIndicator i b).totalDegree ≤ 1 := by
  cases b with
  | true => simp [bitIndicator]
  | false => exact (MvPolynomial.totalDegree_add 1 _).trans (by simp)

theorem clauseWeight_totalDegree_le {n : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) (c : Clause n) :
    (clauseWeight fixed a c).totalDegree ≤ fixed.card := by
  classical
  by_cases h : ∃ l ∈ c, fixedLiteralSatisfied fixed a l
  · simp [clauseWeight, h]
  · rw [clauseWeight, if_neg h]
    calc
      (∏ i ∈ fixed \ c.image Prod.fst,
          bitIndicator i (extendAssignment fixed a i)).totalDegree
          ≤ ∑ i ∈ fixed \ c.image Prod.fst,
              (bitIndicator i (extendAssignment fixed a i)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ fixed \ c.image Prod.fst, (1 : ℕ) :=
        Finset.sum_le_sum fun i hi => bitIndicator_totalDegree_le_one i _
      _ = (fixed \ c.image Prod.fst).card := by simp
      _ ≤ fixed.card := Finset.card_le_card Finset.sdiff_subset

end BalancedImplicationsLinearMass

-- Source module: BalancedWeights
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial
variable {n m : ℕ}

def restrHom (F : Finset (Fin n)) (a : FixedAssignment F) : Poly n →+* Poly n :=
  eval₂Hom C (fun i => if i ∈ F then C (if extendAssignment F a i then 1 else 0) else X i)

theorem delta_degree (F : Finset (Fin n)) (a : FixedAssignment F) (S : Finset (Fin n)) :
    (liftDelta F a S).totalDegree ≤ S.card := by
  apply (totalDegree_finsetProd _ _).trans; simpa using Finset.sum_le_sum (s:=S) (fun i _ => bitIndicator_totalDegree_le_one i (extendAssignment F a i))

private theorem bit_partition {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Fin n) :
    (∑ a : ι → Bool, ∏ i : ι, bitIndicator (v i) (a i)) = 1 := by
  have hsum := Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => bitIndicator (v i) b)
  have hb (i : ι) : (∑ b : Bool, bitIndicator (v i) b) = 1 := by
    rw [Fintype.sum_bool]
    exact show (X (v i) : Poly n) + (1 + X (v i)) = 1 by
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  exact hsum.symm.trans (Finset.prod_eq_one (fun i _ => hb i))

theorem delta_sums_one (F : Finset (Fin n)) : (∑ a : FixedAssignment F, liftDelta F a F) = 1 := by
  classical
  have hterm (a : FixedAssignment F) : liftDelta F a F = ∏ i : F, bitIndicator i (a i) := by
    rw [liftDelta,Finset.prod_subtype F (fun i => Iff.rfl)]; apply Finset.prod_congr rfl
    intro i _; simp [extendAssignment,i.property]
  let e : FixedAssignment F ≃ (F → Bool) := ⟨fun a i => a i,fun a i => a i,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.sum_equiv e (fun a => liftDelta F a F) (fun x : F → Bool => ∏ i : F, bitIndicator i (x i)) hterm).trans
    (bit_partition (fun i : F => i.val))

theorem fixedCard (F : Finset (Fin n)) : Fintype.card (FixedAssignment F) = 2^F.card := by
  unfold FixedAssignment; simp

private theorem restrict_factor_free (F : Finset (Fin n)) (a : FixedAssignment F) (l : Literal n) (hl : l.1 ∉ F) :
    restrHom F a (literalFalsificationFactor l) = literalFalsificationFactor l := by
  cases e : l.2 <;> simp [restrHom,literalFalsificationFactor,literalValue,hl,e]

private theorem restrict_factor_yes (F : Finset (Fin n)) (a : FixedAssignment F) (l : Literal n)
    (hl : fixedLiteralSatisfied F a l) : restrHom F a (literalFalsificationFactor l) = 0 := by
  obtain ⟨hi,hb⟩ := hl
  cases e : l.2 <;> simp [restrHom, literalFalsificationFactor,literalValue,hi,hb,e,CharTwo.add_self_eq_zero,←add_assoc]

private theorem fixed_factor_no (F : Finset (Fin n)) (a : FixedAssignment F) (l : Literal n)
    (hi : l.1 ∈ F) (h : ¬ fixedLiteralSatisfied F a l) :
    literalFalsificationFactor l = bitIndicator l.1 (extendAssignment F a l.1) ∧
    restrHom F a (literalFalsificationFactor l) = 1 := by
  have hne : extendAssignment F a l.1 ≠ l.2 := fun e => h ⟨hi,e⟩
  cases e : l.2 <;> cases hb : extendAssignment F a l.1 <;>
    simp_all [literalFalsificationFactor,literalValue,restrHom,bitIndicator,CharTwo.add_self_eq_zero,← add_assoc]

theorem clauseWeight_id (F : Finset (Fin n)) (a : FixedAssignment F) (cls : Clause n) :
    clauseWeight F a cls * clauseViolation cls = liftDelta F a F * restrictPoly F (extendAssignment F a) (clauseViolation cls) := by
  classical
  change clauseWeight F a cls * (∏ l ∈ cls, literalFalsificationFactor l) =
    liftDelta F a F * restrHom F a (∏ l ∈ cls, literalFalsificationFactor l)
  rw [map_prod]
  by_cases hs : ∃ l ∈ cls, fixedLiteralSatisfied F a l
  · obtain ⟨l,hl,hy⟩ := hs
    rw [clauseWeight,if_pos ⟨l,hl,hy⟩,zero_mul,Finset.prod_eq_zero hl (restrict_factor_yes F a l hy),mul_zero]
  · let T := cls.filter (fun l => l.1 ∈ F)
    let V := cls.filter (fun l => l.1 ∉ F)
    let I := T.image Prod.fst
    have fixedOK (l : Literal n) (hl : l ∈ T) := fixed_factor_no F a l (Finset.mem_filter.mp hl).2
      (fun hy => hs ⟨l,(Finset.mem_filter.mp hl).1,hy⟩)
    have hsub : I ⊆ F := by intro i hi; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp hl).2
    have hdiff : F \ cls.image Prod.fst = F \ I := by
      ext i; simp only [Finset.mem_sdiff, I, T, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hi,hnot⟩; exact ⟨hi, fun ⟨l,⟨h1,_⟩,he⟩ => hnot ⟨l,h1,he⟩⟩
      · rintro ⟨hi,hnot⟩; exact ⟨hi,fun ⟨l,h1,he⟩ => hnot ⟨l,⟨h1,he ▸ hi⟩,he⟩⟩
    have hinj : Set.InjOn Prod.fst (↑T : Set (Literal n)) := by
      intro l hl z hz eq
      have h1 : extendAssignment F a l.1 ≠ l.2 := fun e => hs ⟨l,(Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2,e⟩
      have h2 : extendAssignment F a z.1 ≠ z.2 := fun e => hs ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2,e⟩
      apply Prod.ext eq; rw [eq] at h1
      exact (by decide : ∀ x y z : Bool, z ≠ x → z ≠ y → x = y) _ _ _ h1 h2
    have hv : (∏ l ∈ T,literalFalsificationFactor l) = liftDelta F a I := by
      unfold liftDelta I; rw [Finset.prod_image hinj]; apply Finset.prod_congr rfl; exact fun l hl => (fixedOK l hl).1
    have h1 : (∏ l ∈ T,restrHom F a (literalFalsificationFactor l)) = 1 := Finset.prod_eq_one (fun l hl => (fixedOK l hl).2)
    have hfree : (∏ l ∈ V,restrHom F a (literalFalsificationFactor l)) = ∏ l ∈ V,literalFalsificationFactor l := by
      apply Finset.prod_congr rfl; exact fun l hl => restrict_factor_free F a l (Finset.mem_filter.mp hl).2
    have split (f : Literal n → Poly n) : (∏ l ∈ cls, f l) = (∏ l ∈ T, f l) * ∏ l ∈ V, f l :=
      (Finset.prod_filter_mul_prod_filter_not cls _ _).symm
    rw [clauseWeight,if_neg hs,hdiff,split literalFalsificationFactor,split (fun l => restrHom F a (literalFalsificationFactor l)),h1,one_mul,hfree,hv,←mul_assoc]
    congr 1; exact Finset.prod_sdiff hsub

theorem restrict_boolean (F : Finset (Fin n)) (a : FixedAssignment F) (i : Fin n) :
    restrHom F a (booleanAxiom i) = if i ∈ F then 0 else booleanAxiom i := by
  by_cases hi : i ∈ F <;> cases h : extendAssignment F a i <;> simp [restrHom,booleanAxiom,hi,h,CharTwo.add_self_eq_zero]

end BalancedImplicationsLinearMass

-- Source module: BalancedLinear
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial
variable {n m : ℕ}

abbrev Ph (n m : ℕ) := Fin m ⊕ Fin n
def ph (j : Ph n m) : CertPoly n m := X (.inr j)
def linForm (q : Ph n m → Poly n) : CertPoly n m := ∑ j, renameVariables (q j) * ph j
def IsLin (f : CertPoly n m) : Prop := ∃ q, f = linForm q

theorem linForm_split (q : Ph n m → Poly n) : linForm q = linearIPSForm (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  simp [linForm,linearIPSForm,ph,placeholder,booleanPlaceholder,Function.comp_def]

theorem split_linForm (q : Fin m → Poly n) (r : Fin n → Poly n) : linearIPSForm q r = linForm (Sum.elim q r) := by
  simp [linForm_split,Function.comp_def]

theorem isLin_zero : IsLin (0 : CertPoly n m) := by refine ⟨fun _ => 0, ?_⟩; simp [linForm,renameVariables]
theorem isLin_var (v : Ph n m) : IsLin (ph v) := by
  classical
  refine ⟨fun j => if j=v then 1 else 0,?_⟩; simp [linForm,renameVariables]

theorem isLin_add {f g : CertPoly n m} (hf : IsLin f) (hg : IsLin g) : IsLin (f+g) := by
  obtain ⟨q,rfl⟩ := hf; obtain ⟨r,rfl⟩ := hg
  refine ⟨fun v => q v+r v,?_⟩; simp only [linForm,renameVariables,map_add,add_mul,Finset.sum_add_distrib]
theorem isLin_mul (u : Poly n) {f : CertPoly n m} (h : IsLin f) : IsLin (renameVariables u * f) := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨fun j => u*q j,?_⟩; simp only [linForm,renameVariables,map_mul,Finset.mul_sum,mul_assoc]

def plug (vals : Ph n m → Poly n) : CertPoly n m →+* Poly n := eval₂Hom C (Sum.elim X vals)
@[simp] theorem plug_rename (vals : Ph n m → Poly n) (f : Poly n) : plug vals (renameVariables f) = f := by
  unfold plug renameVariables; rw [eval₂Hom_rename]; exact eval₂_eta f
@[simp] theorem plug_ph (vals : Ph n m → Poly n) (v : Ph n m) : plug vals (ph v) = vals v := by simp [plug,ph]
@[simp] theorem plug_linForm (vals : Ph n m → Poly n) (q : Ph n m → Poly n) : plug vals (linForm q) = ∑ v, q v * vals v := by
  simp only [linForm,map_sum,map_mul,plug_rename,plug_ph]

theorem zero_eq_plug (f : CertPoly n m) : zeroPlaceholders f = plug (fun _ => 0) f := by
  apply congrArg (fun a => eval₂ C a f); funext v; cases v <;> rfl

def gens (f : CNF n m) : Ph n m → Poly n := Sum.elim (fun j => clauseViolation (f j)) booleanAxiom

theorem sub_eq_plug (f : CNF n m) (p : CertPoly n m) : substituteClauses f p = plug (gens f) p := by
  apply congrArg (fun a => eval₂ C a p); funext v; rcases v with i | j | i <;> rfl

def branchGens (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) : Ph n m → Poly n :=
  fun v => restrictPoly F (extendAssignment F a) (gens f v)

theorem branch_eq_plug (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (p : CertPoly n m) :
    substituteRestrictedAxioms F a (fun j => restrictPoly F (extendAssignment F a) (clauseViolation (f j))) p =
    plug (branchGens F a f) p := by
  apply congrArg (fun a => eval₂ C a p); funext v; rcases v with i | j | i <;> rfl

theorem linNull {f : CertPoly n m} (h : IsLin f) : zeroPlaceholders f = 0 := by
  obtain ⟨q,rfl⟩ := h; rw [zero_eq_plug,plug_linForm]; simp

def diagMap (w : Ph n m → Poly n) : CertPoly n m →+* CertPoly n m :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i)) (fun v => renameVariables (w v) * ph v))
@[simp] theorem diag_rename (w : Ph n m → Poly n) (q : Poly n) : diagMap w (renameVariables q) = renameVariables q := by
  unfold diagMap renameVariables; rw [eval₂Hom_rename, rename_eq_aeval]; rfl
@[simp] theorem diag_ph (w : Ph n m → Poly n) (v : Ph n m) : diagMap w (ph v) = renameVariables (w v) * ph v := by simp [diagMap,ph]
theorem diag_linForm (w q : Ph n m → Poly n) : diagMap w (linForm q) = linForm (fun v => w v * q v) := by
  simp only [linForm,map_sum,map_mul,diag_rename,diag_ph]; apply Finset.sum_congr rfl; intro j _
  unfold renameVariables; rw [map_mul]; ac_rfl

theorem balanced_sum_degree {ι τ : Type} (s : Finset ι) (f : ι → MvPolynomial τ F2) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (totalDegree_add _ _).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

theorem kill_degree {ι : Type} (g : ι → MvPolynomial ι F2) (hg : ∀v, g v = X v ∨ g v = 0) (f : MvPolynomial ι F2) :
    ((eval₂Hom C g) f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum,map_sum]
  apply balanced_sum_degree; intro e he
  by_cases hall : ∀ i ∈ e.support, g i = X i
  · have hprod : e.prod (fun i k => (g i)^k) = e.prod (fun i k => (X i : MvPolynomial ι F2)^k) :=
      Finsupp.prod_congr (fun i hi => by rw [hall i hi])
    rw [eval₂Hom_monomial,hprod,← monomial_eq]
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree he)
  · push_neg at hall
    obtain ⟨j,hj,hneq⟩ := hall
    have hj0 := (hg j).resolve_left hneq
    have hjexp := Finsupp.mem_support_iff.mp hj
    rw [eval₂Hom_monomial,Finsupp.prod,Finset.prod_eq_zero hj (by rw [hj0,zero_pow hjexp]),mul_zero]; simp

theorem linTerm_degree (q : Ph n m → Poly n) (v : Ph n m) : (renameVariables (q v) * ph v).totalDegree ≤ (linForm q).totalDegree := by
  classical
  let w (j : Ph n m) : Poly n := if j=v then 1 else 0
  have hkill : (diagMap w (linForm q)).totalDegree ≤ (linForm q).totalDegree := by
    apply kill_degree; intro z; rcases z with i | j
    · exact Or.inl rfl
    · by_cases h : j=v <;> simp [w,h,ph,renameVariables]
  have hpoint : diagMap w (linForm q) = renameVariables (q v) * ph v := by
    rw [diag_linForm]; unfold linForm
    rw [Finset.sum_eq_single v]
    · simp [w]
    · intro j _ hj; simp [w,hj,renameVariables]
    · simp
  rwa [hpoint] at hkill

theorem diag_degree (w q : Ph n m → Poly n) (b d : ℕ) (hw : ∀ i, (w i).totalDegree ≤ b)
    (h : (linForm q).totalDegree ≤ d) : (diagMap w (linForm q)).totalDegree ≤ b+d := by
  rw [diag_linForm]; unfold linForm; apply balanced_sum_degree; intro i _
  simp only [renameVariables,map_mul,mul_assoc]
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add ((totalDegree_rename_le _ _).trans (hw i)) ((linTerm_degree q i).trans h)

end BalancedImplicationsLinearMass

-- Source module: BalancedCircuit
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
namespace BC
open MvPolynomial
variable {n m : ℕ}

inductive Node (n m i : ℕ) where
  | zero | one | var (v : CertVar n m) | plus (a b : Fin i) | times (a b : Fin i)

def Node.val {i} (g : Node n m i) (f : ℕ → CertPoly n m) : CertPoly n m := match g with
  | .zero => 0 | .one => 1 | .var v => X v | .plus a b => f a + f b | .times a b => f a * f b

def Node.cost {i} (g : Node n m i) : ℕ := match g with | .plus .. | .times .. => 1 | _ => 0

theorem Node.localVal {i} (g : Node n m i) {f h : ℕ → CertPoly n m} (eq : ∀ j < i, f j = h j) : g.val f = g.val h := by
  cases g <;> simp [Node.val, eq]

structure Tape (n m : ℕ) where
  len : ℕ
  g : (i : ℕ) → Node n m i
  f : ℕ → CertPoly n m
  ok : ∀ i < len, f i = (g i).val f

def Tape.cost (T : Tape n m) : ℕ := ∑ i ∈ Finset.range T.len, (T.g i).cost

def Tape.empty (n m : ℕ) : Tape n m := ⟨0,fun _ => .zero,fun _ => 0,by simp⟩

def Tape.push (T : Tape n m) (g : Node n m T.len) : Tape n m where
  len := T.len+1
  g i := if h : i = T.len then h ▸ g else T.g i
  f i := if i = T.len then g.val T.f else T.f i
  ok i hi := by
    by_cases he : i = T.len
    · subst i; simp only [if_pos, dif_pos]; apply Node.localVal
      intro j hj; rw [if_neg (by omega)]
    · have hlt : i < T.len := by omega
      simp only [he, if_neg, dif_neg, T.ok i hlt]
      apply Node.localVal; intro j hj; rw [if_neg (by omega)]

theorem Tape.cost_push (T : Tape n m) (g : Node n m T.len) : (T.push g).cost = T.cost + g.cost := by
  unfold Tape.cost; change (∑ i ∈ Finset.range (T.len+1), ((T.push g).g i).cost) = _
  rw [Finset.sum_range_succ]; congr 1
  · apply Finset.sum_congr rfl; intro i hi
    have hl := Finset.mem_range.mp hi; simp [Tape.push, show i ≠ T.len by omega]
  · simp [Tape.push]

def Node.toGate {k : ℕ} {i : Fin k} (g : Node n m i.val) : DAGGate n m k i := match g with
  | .zero => .zero | .one => .one | .var v => .variable v | .plus a b => .add a b | .times a b => .mul a b

@[simp] theorem Node.toGate_cost {k : ℕ} {i : Fin k} (g : Node n m i.val) : dagGateCost g.toGate = g.cost := by cases g <;> rfl

def Tape.real (T : Tape n m) (out : Fin T.len) : ArithmeticCircuit n m where
  nodes k i := if i.val < T.len then (T.g i).toGate else .zero
  values i := if i < T.len then T.f i else 0
  correct k i := by
    by_cases hi : i.val < T.len
    · simp only [if_pos hi]
      have h := T.ok i hi
      cases e : T.g i.val with
      | zero => simpa [e, Node.val, Node.toGate] using h
      | one => simpa [e, Node.val, Node.toGate] using h
      | var v => simpa [e, Node.val, Node.toGate] using h
      | plus a b => simpa [e, Node.val, Node.toGate, hi, a.isLt.trans hi, b.isLt.trans hi] using h
      | times a b => simpa [e, Node.val, Node.toGate, hi, a.isLt.trans hi, b.isLt.trans hi] using h
    · simp [hi]
  outputK := T.len
  outputIndex := out

theorem Tape.real_cost (T : Tape n m) (i : Fin T.len) : (T.real i).gateCount = T.cost := by
  unfold ArithmeticCircuit.gateCount Tape.cost
  change (∑ j : Fin T.len, dagGateCost (if j.val < T.len then (T.g j).toGate else DAGGate.zero)) = _
  simp only [dif_pos, Fin.is_lt, if_true, Node.toGate_cost]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (T.g j).cost) T.len

def Has (T : Tape n m) (z : CertPoly n m) : Prop := ∃ i : Fin T.len, T.f i = z
structure Extension (T U : Tape n m) (b : ℕ) : Prop where
  bound : U.cost ≤ T.cost+b
  keep : ∀ {z}, Has T z → Has U z

def Make (T : Tape n m) (b : ℕ) (want : Tape n m → Prop) : Prop := ∃ U, Extension T U b ∧ want U

theorem Extension.refl (T : Tape n m) : Extension T T 0 := ⟨by simp,id⟩
theorem Extension.trans {T U V : Tape n m} {a b} (h : Extension T U a) (k : Extension U V b) : Extension T V (a+b) :=
  ⟨by have := h.bound; have := k.bound; omega, fun v => k.keep (h.keep v)⟩
theorem Extension.weaken {T U : Tape n m} {a b} (h : Extension T U a) (le : a≤b) : Extension T U b :=
  ⟨by have := h.bound; omega,h.keep⟩
theorem Make.weaken {T : Tape n m} {a b post} (h : Make T a post) (le : a≤b) : Make T b post := by
  obtain ⟨U,e,hh⟩ := h; exact ⟨U,e.weaken le,hh⟩
theorem Make.bind {T : Tape n m} {a b post post'} (h : Make T a post) (k : ∀ U, Extension T U a → post U → Make U b post') : Make T (a+b) post' := by
  obtain ⟨U,e,hu⟩ := h; obtain ⟨V,j,hv⟩ := k U e hu; exact ⟨V,e.trans j,hv⟩

theorem emit (T : Tape n m) (g : Node n m T.len) : Make T g.cost (fun U => Has U (g.val T.f)) := by
  refine ⟨T.push g,⟨(T.cost_push g).le,?_⟩,?_⟩
  · rintro z ⟨i,hi⟩; refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,?_⟩
    simpa [Tape.push, ne_of_lt i.isLt] using hi
  · exact ⟨⟨T.len, Nat.lt_succ_self _⟩,by simp [Tape.push]⟩

theorem zero (T : Tape n m) : Make T 0 (fun U => Has U 0) := emit T .zero
theorem one (T : Tape n m) : Make T 0 (fun U => Has U 1) := emit T .one
theorem var (T : Tape n m) (v : CertVar n m) : Make T 0 (fun U => Has U (X v)) := emit T (.var v)
theorem plus {T : Tape n m} {y z} (hy : Has T y) (hz : Has T z) : Make T 1 (fun U => Has U (y+z)) := by
  obtain ⟨i,rfl⟩ := hy; obtain ⟨j,rfl⟩ := hz; exact emit T (.plus i j)
theorem times {T : Tape n m} {y z} (hy : Has T y) (hz : Has T z) : Make T 1 (fun U => Has U (y*z)) := by
  obtain ⟨i,rfl⟩ := hy; obtain ⟨j,rfl⟩ := hz; exact emit T (.times i j)

theorem realize {d : ℕ} {z : CertPoly n m} (h : Make (Tape.empty n m) d (fun U => Has U z)) :
    ∃ c : ArithmeticCircuit n m, c.output = z ∧ c.gateCount ≤ d := by
  obtain ⟨U,e,i,hi⟩ := h
  refine ⟨U.real i, ?_, ?_⟩
  · simpa [ArithmeticCircuit.output, Tape.real, i.isLt] using hi
  · rw [Tape.real_cost]; simpa [Tape.cost, Tape.empty] using e.bound

end BC
end BalancedImplicationsLinearMass

-- Source module: BalancedReplay
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass.BC
open MvPolynomial
variable {n m : ℕ}

theorem collect {ι : Type} (f : ι → CertPoly n m) (d : ℕ)
    (hf : ∀ i T, Make T d (fun U => Has U (f i))) (l : List ι) (T : Tape n m) :
    Make T (d*l.length) (fun U => ∀ i ∈ l, Has U (f i)) := by
  induction l generalizing T with
  | nil => exact ⟨T,(Extension.refl _).weaken (by simp),by simp⟩
  | cons i l ih =>
    obtain ⟨U,e,hu⟩ := ih T; obtain ⟨V,j,hv⟩ := hf i U
    refine ⟨V,(e.trans j).weaken (by simp [Nat.mul_succ]),?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact j.keep (hu x hx)

theorem collectUniv {ι : Type} [Fintype ι] (f : ι → CertPoly n m) (d : ℕ)
    (hf : ∀ i T, Make T d (fun U => Has U (f i))) (T : Tape n m) :
    Make T (d*Fintype.card ι) (fun U => ∀ i, Has U (f i)) := by
  simpa using collect f d hf (Finset.univ.toList) T

theorem sumGates {ι : Type} (f : ι → CertPoly n m) (d : ι → ℕ)
    (hf : ∀ i T, Make T (d i) (fun U => Has U (f i))) (l : List ι) (T : Tape n m) :
    Make T ((l.map d).sum+l.length) (fun U => Has U (l.map f).sum) := by
  induction l generalizing T with
  | nil => simpa using zero T
  | cons i l ih =>
    obtain ⟨U,e,hu⟩ := ih T; obtain ⟨V,j,hv⟩ := hf i U
    obtain ⟨W,k,hw⟩ := plus hv (j.keep hu)
    exact ⟨W,((e.trans j).trans k).weaken (by simp; omega),by simpa using hw⟩

def weight (c : ArithmeticCircuit n m) (i : ℕ) := if hi : i < c.outputK then dagGateCost (c.nodes c.outputK ⟨i,hi⟩) else 0

theorem replay (c : ArithmeticCircuit n m) (φ : CertPoly n m →+* CertPoly n m) (T : Tape n m)
    (hv : ∀ v, Has T (φ (X v))) : Make T c.gateCount (fun U => Has U (φ c.output)) := by
  have aux (l : ℕ) (hl : l ≤ c.outputK) : Make T (∑ i ∈ Finset.range l, weight c i)
      (fun U => ∀ i < l, Has U (φ (c.values i))) := by
    induction l with
    | zero => exact ⟨T,(Extension.refl T).weaken (by simp),by simp⟩
    | succ l ih =>
      have hi : l < c.outputK := by omega
      obtain ⟨U,e,hu⟩ := ih (by omega)
      let i : Fin c.outputK := ⟨l,hi⟩
      have hcorrect := c.correct c.outputK i
      have step : Make U (weight c l) (fun V => Has V (φ (c.values l))) := by
        have hw : weight c l = dagGateCost (c.nodes c.outputK i) := dif_pos hi
        rw [hw]; cases hnode : c.nodes c.outputK i with
        | zero =>
          have hh : c.values l = 0 := by simpa only [hnode] using hcorrect
          rw [hh,map_zero]; exact zero U
        | one =>
          have hh : c.values l = 1 := by simpa only [hnode] using hcorrect
          rw [hh,map_one]; exact one U
        | «variable» v =>
          have hh : c.values l = X v := by simpa only [hnode] using hcorrect
          rw [hh]; exact ⟨U,Extension.refl _,e.keep (hv v)⟩
        | add a b =>
          have hh : c.values l = c.values a.val + c.values b.val := by simpa only [hnode] using hcorrect
          rw [hh,map_add]; exact plus (hu a.val a.isLt) (hu b.val b.isLt)
        | mul a b =>
          have hh : c.values l = c.values a.val * c.values b.val := by simpa only [hnode] using hcorrect
          rw [hh,map_mul]; exact times (hu a.val a.isLt) (hu b.val b.isLt)
      obtain ⟨V,j,hz⟩ := step
      refine ⟨V,(e.trans j).weaken (by rw [Finset.sum_range_succ]),?_⟩
      intro k hk; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | rfl
      · exact j.keep (hu k hl)
      · exact hz
  obtain ⟨U,e,hu⟩ := aux c.outputK le_rfl
  have cost : (∑ i ∈ Finset.range c.outputK, weight c i) = c.gateCount := by
    rw [← Fin.sum_univ_eq_sum_range]; simp [weight, ArithmeticCircuit.gateCount]
  rw [cost] at e
  exact ⟨U,e,hu c.outputIndex c.outputIndex.isLt⟩

end BalancedImplicationsLinearMass.BC

-- Source module: BalancedLiftAlgebra
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial
variable {n m : ℕ}

def branchWeights (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) : Ph n m → Poly n :=
  Sum.elim (fun j => clauseWeight F a (f j)) (fun i => if i ∈ F then 0 else liftDelta F a F)

theorem branchWeights_id (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (j : Ph n m) :
    branchWeights F a f j * gens f j = liftDelta F a F * branchGens F a f j := by
  cases j with
  | inl j => exact clauseWeight_id F a (f j)
  | inr i =>
    change (if i ∈ F then 0 else liftDelta F a F) * booleanAxiom i = liftDelta F a F * restrHom F a (booleanAxiom i)
    rw [restrict_boolean]; split <;> simp_all

theorem branchWeights_deg (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (j : Ph n m) :
    (branchWeights F a f j).totalDegree ≤ F.card := by
  cases j with
  | inl j => exact clauseWeight_totalDegree_le F a (f j)
  | inr i => by_cases hi : i ∈ F <;> simp [branchWeights,hi,delta_degree]

theorem one_lifted_branch (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (d : ℕ)
    (z : CertPoly n m) (h : IsBranchIPSCertificate f F a d z) :
    IsLin (diagMap (branchWeights F a f) z) ∧ plug (gens f) (diagMap (branchWeights F a f) z) = liftDelta F a F ∧
    (diagMap (branchWeights F a f) z).totalDegree ≤ F.card+d := by
  obtain ⟨⟨q,r,hz,_,_,_⟩,_,he,hd⟩ := h
  rw [split_linForm] at hz
  subst z
  rw [branch_eq_plug,plug_linForm] at he
  let qs := Sum.elim q r
  let ws := branchWeights F a f
  refine ⟨⟨_,diag_linForm _ _⟩, ?_, diag_degree _ _ _ _ (branchWeights_deg F a f) hd⟩
  rw [diag_linForm,plug_linForm]
  calc (∑ v, (ws v*qs v)*gens f v) = ∑ v, qs v*(ws v*gens f v) := by apply Finset.sum_congr rfl; intro v _; ac_rfl
       _ = ∑ v, liftDelta F a F * (qs v * branchGens F a f v) := by
         apply Finset.sum_congr rfl; intro v _; dsimp only [ws]; rw [branchWeights_id]; ac_rfl
       _ = _ := by rw [←Finset.mul_sum]; change liftDelta F a F * (∑ v, Sum.elim q r v * branchGens F a f v) = _; rw [he,mul_one]

theorem isLin_sum {ι : Type} (s : Finset ι) (f : ι → CertPoly n m) (h : ∀i∈s, IsLin (f i)) : IsLin (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isLin_zero (n:=n) (m:=m))
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact isLin_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem linearIPS_of_spec (f : CNF n m) (d : ℕ) (p : CertPoly n m) (h : IsLin p)
    (e : plug (gens f) p = 1) (hd : p.totalDegree ≤ d) : IsPlaceholderLinearIPSCertificate f d p := by
  obtain ⟨q,hq⟩ := h
  exact ⟨⟨q ∘ Sum.inl,q ∘ Sum.inr,hq.trans (linForm_split q)⟩,linNull ⟨q,hq⟩,(sub_eq_plug ..).trans e,hd⟩

end BalancedImplicationsLinearMass

-- Source module: BalancedLiftCircuit
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial BC
variable {n m : ℕ}

theorem emitBit (T : Tape n m) (i : Fin n) (b : Bool) : Make T 1 (fun U => Has U (renameVariables (bitIndicator i b))) := by
  cases b with
  | true => simpa [renameVariables,bitIndicator] using (BC.var T (.inl i)).weaken (show 0≤1 by decide)
  | false =>
    obtain ⟨U,e,hu⟩ := BC.one T; obtain ⟨V,j,hv⟩ := BC.var U (.inl i)
    obtain ⟨W,k,hw⟩ := BC.plus (j.keep hu) hv
    exact ⟨W,(e.trans j).trans k,by simpa [renameVariables,bitIndicator] using hw⟩

theorem emitDelta (F : Finset (Fin n)) (a : FixedAssignment F) (s : Finset (Fin n)) (T : Tape n m) :
    Make T (2*s.card) (fun U => Has U (renameVariables (liftDelta F a s))) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simpa [liftDelta,renameVariables] using BC.one T
  | @insert i s hi ih =>
    obtain ⟨U,e,hu⟩ := ih T; obtain ⟨V,j,hv⟩ := emitBit U i (extendAssignment F a i)
    obtain ⟨W,k,hw⟩ := BC.times hv (j.keep hu)
    refine ⟨W,((e.trans j).trans k).weaken (by rw [Finset.card_insert_of_notMem hi]; omega),?_⟩
    simpa [liftDelta,Finset.prod_insert hi,renameVariables] using hw

theorem emitClauseInput (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (j : Fin m) (T : Tape n m) :
    Make T (2*F.card+1) (fun U => Has U (diagMap (branchWeights F a f) (ph (.inl j)))) := by
  classical
  rw [diag_ph]
  by_cases h : ∃ l ∈ f j, fixedLiteralSatisfied F a l
  · change Make T _ (fun U => Has U (renameVariables (clauseWeight F a (f j)) * ph (.inl j)))
    rw [clauseWeight,if_pos h]; simpa only [renameVariables,map_zero,zero_mul] using (BC.zero T).weaken (Nat.zero_le (2*F.card+1))
  · let s := F \ (f j).image Prod.fst
    have hs : s.card ≤ F.card := Finset.card_le_card Finset.sdiff_subset
    obtain ⟨U,e,hu⟩ := emitDelta F a s T
    obtain ⟨V,t,hv⟩ := BC.var U (.inr (.inl j))
    obtain ⟨W,k,hw⟩ := BC.times (t.keep hu) hv
    refine ⟨W,((e.trans t).trans k).weaken (by omega),?_⟩
    change Has W (renameVariables (clauseWeight F a (f j)) * ph (.inl j))
    rw [clauseWeight,if_neg h]; exact hw

theorem emitBoolInputs (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (l : List (Fin n))
    (T : Tape n m) (hd : Has T (renameVariables (liftDelta F a F))) :
    Make T l.length (fun U => ∀ i∈l, Has U (diagMap (branchWeights F a f) (ph (.inr i)))) := by
  induction l generalizing T with
  | nil => exact ⟨T,Extension.refl _,by simp⟩
  | cons i l ih =>
    obtain ⟨U,e,hu⟩ := ih T hd
    have next : Make U 1 (fun V => Has V (diagMap (branchWeights F a f) (ph (.inr i)))) := by
      rw [diag_ph]; by_cases hi : i ∈ F
      · simpa [branchWeights,hi,renameVariables] using (BC.zero U).weaken (by decide : 0≤1)
      · obtain ⟨V,j,hv⟩ := BC.var U (.inr (.inr i)); obtain ⟨W,k,hw⟩ := BC.times (j.keep (e.keep hd)) hv
        exact ⟨W,j.trans k,by simpa [branchWeights,hi,ph] using hw⟩
    obtain ⟨V,j,hv⟩ := next
    refine ⟨V,e.trans j,?_⟩
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact hv; exact j.keep (hu z hz)

def extraCost (b n m : ℕ) := 2*b + n + m*(2*b+1)

theorem runLift (F : Finset (Fin n)) (a : FixedAssignment F) (f : CNF n m) (C : ArithmeticCircuit n m) (T : Tape n m) :
    Make T (C.gateCount + extraCost F.card n m) (fun U => Has U (diagMap (branchWeights F a f) C.output)) := by
  let φ := diagMap (branchWeights F a f)
  obtain ⟨U,e,hu⟩ := collectUniv (fun j : Fin m => φ (ph (.inl j))) (2*F.card+1) (emitClauseInput F a f) T
  obtain ⟨V,j,hδ⟩ := emitDelta F a F U
  have hbool := emitBoolInputs F a f (Finset.univ : Finset (Fin n)).toList V hδ
  simp only [Finset.length_toList,Finset.card_univ,Fintype.card_fin,Finset.mem_toList,Finset.mem_univ,true_implies] at hbool
  obtain ⟨W,k,hw⟩ := hbool
  obtain ⟨Y,l,hy⟩ := collectUniv (fun i : Fin n => (X (.inl i) : CertPoly n m)) 0 (fun i P => BC.var P (.inl i)) W
  have inputs : ∀v, Has Y (φ (X v)) := by
    rintro (i | z | i)
    · simpa [φ,diagMap] using hy i
    · exact l.keep (k.keep (j.keep (hu z)))
    · exact l.keep (hw i)
  obtain ⟨Z,h,hz⟩ := replay C φ Y inputs
  refine ⟨Z,(((((e.trans j).trans k).trans l).trans h)).weaken ?_,hz⟩
  simp [extraCost,Nat.mul_comm (2*F.card+1) m]; omega

end BalancedImplicationsLinearMass

-- Source module: BalancedBranchComplete
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial BC

theorem complete_branch_synthesis : BranchSynthesisStatement := by
  classical
  refine ⟨4,?_⟩
  intro n m f F d B h
  have hnon : 0 < n+m := by
    by_contra! hnm
    obtain rfl : n=0 := by omega
    obtain rfl : m=0 := by omega
    let a : FixedAssignment F := fun _ => false
    obtain ⟨z,⟨⟨q,r,hz,_,_,_⟩,_,he,_⟩,_⟩ := h a
    have hzero : z=0 := by simpa [linearIPSForm] using hz
    simpa [hzero,substituteRestrictedAxioms] using he
  choose z hb C hC hsize using h
  let lift (a : FixedAssignment F) := diagMap (branchWeights F a f) (z a)
  let tot : CertPoly n m := ∑ a, lift a
  have local_spec := fun a => one_lifted_branch F a f d (z a) (hb a)
  have hlin : IsLin tot := isLin_sum _ _ (fun a _ => (local_spec a).1)
  have hgen : plug (gens f) tot = 1 := by
    unfold tot; rw [map_sum]; exact (Finset.sum_congr rfl (fun a _ => (local_spec a).2.1)).trans (delta_sums_one F)
  have hdeg : tot.totalDegree ≤ F.card+d := balanced_sum_degree _ _ _ (fun a _ => (local_spec a).2.2)
  let D := extraCost F.card n m
  have hmake (a : FixedAssignment F) (T : Tape n m) : Make T (B a + D) (fun U => Has U (lift a)) := by
    have hrun := runLift F a f (C a) T
    rw [hC a] at hrun
    exact hrun.weaken (Nat.add_le_add_right (hsize a) D)
  have htotal := sumGates lift (fun a => B a+D) hmake (Finset.univ : Finset (FixedAssignment F)).toList (Tape.empty n m)
  simp only [Finset.sum_map_toList,Finset.length_toList,Finset.card_univ,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,fixedCard] at htotal
  obtain ⟨C,hout,hg⟩ := realize htotal
  refine ⟨tot,C,hout,linearIPS_of_spec f _ tot hlin hgen hdeg,?_⟩
  let b := F.card
  let mass := b+n+m*(2*b+1)*(1+Nat.log2 (b+1))
  have hsmall : m ≤ m*(2*b+1) := Nat.le_mul_of_pos_right m (by omega)
  have hh : m*(2*b+1) ≤ m*(2*b+1)*(1+Nat.log2 (b+1)) := Nat.le_mul_of_pos_right _ (by omega)
  have hu : D+1 ≤ 4*mass := by dsimp only [D,extraCost,mass,b] at *; omega
  apply hg.trans
  change (∑ a, B a)+2^b*D+2^b ≤ (∑ a, B a)+4*2^b*mass
  rw [Nat.add_assoc,←Nat.mul_succ]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left (2^b) hu).trans_eq (by ring)) _

end BalancedImplicationsLinearMass

-- Source module: BalancedPathsJoin
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial BC

def PathReady (K : ℕ) : Prop := ∀ {n m L : ℕ} (p : ImplicationPath n m L), 0 < L →
  ∀ (units : Bool), (units = false → ∀ i, (p.edge i).unit=false) →
  ∀ h : ℕ, L ≤ 2^h → ∃ z : CertPoly n m,
  IsLin z ∧ plug (gens p.formula) z = implicationDefect (literalValue (p.vertex 0)) (literalValue (p.vertex (Fin.last L))) ∧
  z.totalDegree ≤ (if units then 2 else 1)+h ∧ ∀ T, Make T (K*L) (fun U => Has U z)

theorem length_le_balanced_power (L : ℕ) : L ≤ 2 ^ ceilLog2 L := by
  unfold ceilLog2; split
  · simpa
  · have hh := Nat.lt_log2_self (n:=L-1)
    rw [Nat.add_comm 1]; omega

theorem literal_complement {n : ℕ} (p q : Literal n) (hx : p.1=q.1) (hb : p.2≠q.2) :
    literalValue q = 1+literalValue p := by
  rcases p with ⟨i,b⟩; rcases q with ⟨j,c⟩; change i=j at hx; subst j; change b≠c at hb
  cases b <;> cases c <;> simp_all [literalValue,←add_assoc,CharTwo.add_self_eq_zero]

theorem paths_from_ready {K : ℕ} (ready : PathReady K) : BalancedPathsStatement := by
  classical
  refine ⟨K+1,?_⟩
  intro n m l r f left right hl hr hlpos hrpos hends _ _ _
  obtain ⟨p,q,hpq,hb,h1,h2,h3,h4⟩ := hends
  let L := max l r
  let h := ceilLog2 L
  let clean := (∀ i, (left.edge i).unit = false) ∧ (∀ i, (right.edge i).unit = false)
  let u := !(decide clean)
  have hc : u=false → clean := by simp [u]
  obtain ⟨z,hz,ez,dz,gz⟩ := ready left hlpos u (fun v => (hc v).1) h ((Nat.le_max_left l r).trans (length_le_balanced_power L))
  obtain ⟨y,hy,ey,dy,gy⟩ := ready right hrpos u (fun v => (hc v).2) h ((Nat.le_max_right l r).trans (length_le_balanced_power L))
  rw [hl,h1,h2] at ez; rw [hr,h3,h4] at ey
  have identity : plug (gens f) (z+y) = 1 := by
    rw [map_add,ez,ey,literal_complement p q hpq hb,complementary_endpoint_identity]
  have total := (totalDegree_add z y).trans (max_le dz dy)
  have size : Make (Tape.empty n m) (K*l+K*r+1) (fun T => Has T (z+y)) := by
    obtain ⟨Q,e,hq⟩ := gz (Tape.empty n m)
    obtain ⟨R,j,hr'⟩ := gy Q
    obtain ⟨S,i,hs⟩ := BC.plus (j.keep hq) hr'
    exact ⟨S,(e.trans j).trans i,hs⟩
  obtain ⟨C,ho,hs⟩ := realize size
  refine ⟨C,?_,?_,?_⟩
  · rw [ho]; obtain ⟨a,ha⟩ := isLin_add hz hy
    refine ⟨⟨a ∘ Sum.inl, a ∘ Sum.inr,ha.trans (linForm_split a)⟩,linNull (isLin_add hz hy),(sub_eq_plug ..).trans identity,?_⟩
    exact total.trans (by unfold sourceDegreeBound; change (if u then 2 else 1)+h ≤ 2+h; cases u <;> simp)
  · intro hclean; rw [ho]; have hu : u=false := by simp [u,show clean from hclean]
    simpa only [hu,Bool.false_eq_true,if_false,sourceDegreeBoundWithoutUnits] using total
  · apply hs.trans; rw [Nat.add_mul,Nat.mul_add,one_mul]; omega

end BalancedImplicationsLinearMass

-- Source module: BalancedPhysicalPiece
noncomputable section
open scoped BigOperators
namespace BalancedImplicationsLinearMass
open MvPolynomial BC
variable {n m ℓ : ℕ}

theorem emitLiteral (x : Literal n) (T : Tape n m) : Make T 1 (fun U => Has U (renameVariables (literalValue x))) := emitBit T x.1 x.2

theorem complement_is_literal (x : Literal n) : 1+literalValue x = literalValue (x.1,!x.2) :=
  (literal_complement x (x.1,!x.2) rfl (by change x.2 ≠ !x.2; cases x.2 <;> decide)).symm

theorem literal_degree (x : Literal n) : (literalValue x).totalDegree ≤ 1 := bitIndicator_totalDegree_le_one x.1 x.2

def endpoint (p : ImplicationPath n m ℓ) (s : ℕ) (h : s ≤ ℓ) : Literal n := p.vertex ⟨s,by omega⟩

def Piece (p : ImplicationPath n m ℓ) (s L : ℕ) (hs : s+L ≤ ℓ) (D : ℕ) : Prop :=
  ∃z : CertPoly n m, IsLin z ∧ plug (gens p.formula) z = implicationDefect (literalValue (endpoint p s (by omega))) (literalValue (endpoint p (s+L) hs)) ∧
    z.totalDegree ≤ D ∧ ∀ T, Make T (8*L-5) (fun U => Has U z)

theorem one_piece (p : ImplicationPath n m ℓ) (s : ℕ) (hs : s+1 ≤ ℓ) (u : Bool) (hu : u=false → ∀i,(p.edge i).unit=false) :
    Piece p s 1 hs (if u then 2 else 1) := by
  let i : Fin ℓ := ⟨s,by omega⟩
  let e := p.edge i
  let j : Ph n m := Sum.inl e.clause
  have hdef := PathEdge.weightedViolation_eq_defect p.formula e (p.realizes i)
  obtain ⟨he1,he2⟩ := p.incident i
  have hsrc : e.source = endpoint p s (by omega) := he1
  have hdst : e.target = endpoint p (s+1) hs := he2
  by_cases h : e.unit=true
  · have hunit : u=true := by cases e' : u <;> simp_all [e]
    refine ⟨renameVariables (literalValue e.source)*ph j,isLin_mul _ (isLin_var _),?_,?_,?_⟩
    · rw [map_mul,plug_rename,plug_ph]; change literalValue e.source * clauseViolation (p.formula e.clause) = _
      simpa only [h,if_true,PathEdge.defect,hsrc,hdst] using hdef
    · rw [hunit]; change _ ≤ 2; apply (totalDegree_mul _ _).trans
      have hx : (renameVariables (m:=m) (literalValue e.source)).totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (literal_degree _)
      have hp : (ph j).totalDegree = 1 := totalDegree_X _
      omega
    · intro T; obtain ⟨U,t,hx⟩ := emitLiteral e.source T; obtain ⟨V,r,hv⟩ := BC.var U (.inr j)
      obtain ⟨W,w,hw⟩ := BC.times (r.keep hx) hv; exact ⟨W,((t.trans r).trans w).weaken (by decide),hw⟩
  · have he : e.unit=false := Bool.eq_false_of_not_eq_true h
    refine ⟨ph j,isLin_var _,?_,?_,?_⟩
    · rw [plug_ph]; change clauseViolation (p.formula e.clause) = _
      simpa only [he,Bool.false_eq_true,if_false,one_mul,PathEdge.defect,hsrc,hdst] using hdef
    · cases u <;> simp [ph]
    · intro T; exact (BC.var T (.inr j)).weaken (by decide)

theorem combine_piece (p : ImplicationPath n m ℓ) (s A B : ℕ) (ha : 0<A) (hb : 0<B) (hs : s+(A+B) ≤ ℓ)
    (d : ℕ) (h1 : Piece p s A (by omega) d) (h2 : Piece p (s+A) B (by omega) d) : Piece p s (A+B) hs (d+1) := by
  obtain ⟨z,hz,ez,dz,gz⟩ := h1; obtain ⟨y,hy,ey,dy,gy⟩ := h2
  let a := endpoint p s (by omega)
  let b := endpoint p (s+A) (by omega)
  let c := endpoint p (s+(A+B)) hs
  change plug (gens p.formula) z = implicationDefect (literalValue a) (literalValue b) at ez
  have ey' : plug (gens p.formula) y = implicationDefect (literalValue b) (literalValue c) := by simpa only [c,b,Nat.add_assoc] using ey
  let cf := 1+literalValue c
  let af := literalValue a
  refine ⟨renameVariables cf*z + renameVariables af*y,isLin_add (isLin_mul _ hz) (isLin_mul _ hy),?_,?_,?_⟩
  · simp only [map_add,map_mul,plug_rename,ez,ey']; exact (midpoint_identity ..).symm
  · have hc : cf.totalDegree ≤ 1 := by dsimp only [cf]; rw [complement_is_literal]; exact literal_degree _
    have hcd := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n m) cf).trans hc
    have had := (totalDegree_rename_le (Sum.inl : Fin n → CertVar n m) af).trans (literal_degree a)
    apply (totalDegree_add _ _).trans; apply max_le <;> apply (totalDegree_mul _ _).trans <;> unfold renameVariables <;> omega
  · intro T
    obtain ⟨U,e,hz'⟩ := gz T; obtain ⟨V,f,hy'⟩ := gy U
    obtain ⟨W,g,hc'⟩ := emitLiteral (c.1,!c.2) V
    rw [←complement_is_literal] at hc'
    obtain ⟨S,j,hcz⟩ := BC.times hc' (g.keep (f.keep hz'))
    obtain ⟨R,i,ha'⟩ := emitLiteral a S
    obtain ⟨P,k,hay⟩ := BC.times ha' (i.keep (j.keep (g.keep hy')))
    obtain ⟨Q,l,hh⟩ := BC.plus (k.keep (i.keep hcz)) hay
    exact ⟨Q,((((((e.trans f).trans g).trans j).trans i).trans k).trans l).weaken (by omega),hh⟩

end BalancedImplicationsLinearMass

-- Source module: BalancedComplete
noncomputable section
namespace BalancedImplicationsLinearMass
open BC

theorem physical_ready : PathReady 8 := by
  intro n m ℓ p hℓ u hu h hc
  let d := if u then 2 else 1
  have widen {s L : ℕ} {hs : s+L≤ℓ} {a b : ℕ} (z : Piece p s L hs a) (le : a≤b) : Piece p s L hs b := by
    obtain ⟨v,i,e,deg,g⟩ := z; exact ⟨v,i,e,deg.trans le,g⟩
  have pieces (t : ℕ) : ∀ s L, (hSL : s+L≤ℓ) → 0<L → L≤2^t → Piece p s L hSL (d+t) := by
    induction t with
    | zero =>
      intro s L hs hpos hcap; have hL : L=1 := by simp at hcap; omega
      subst L; exact one_piece p s hs u hu
    | succ t ih =>
      intro s L hs hpos hcap
      by_cases hL : L=1
      · subst L; exact widen (one_piece p s hs u hu) (Nat.le_add_right _ _)
      · let a := L/2
        let b := L-a
        have hab : a+b=L := by dsimp [a,b]; omega
        have ha : 0<a := by dsimp [a]; omega
        have hb : 0<b := by dsimp [a,b]; omega
        rw [pow_succ] at hcap
        have hca : a≤2^t := by dsimp [a]; omega
        have hcb : b≤2^t := by dsimp [a,b]; omega
        have first := ih s a (by omega) ha hca
        have last := ih (s+a) b (by omega) hb hcb
        have hpiece := combine_piece p s a b ha hb (by omega) (d+t) first last
        simpa only [hab,Nat.add_assoc] using hpiece
  obtain ⟨z,hl,he,hd,hg⟩ := pieces h 0 ℓ (by omega) hℓ hc
  refine ⟨z,hl,?_,hd,fun T => (hg T).weaken (by omega)⟩
  rw [show Fin.last ℓ = (⟨ℓ,by omega⟩ : Fin (ℓ+1)) from Fin.ext rfl]
  simpa [endpoint] using he

theorem complete_balanced_implications : FullStatement := ⟨paths_from_ready physical_ready,complete_branch_synthesis⟩

end BalancedImplicationsLinearMass


noncomputable section
open BalancedImplicationsLinearMass

namespace TwoSatCompactCertificate

def emptyCircuit {n m : ℕ} (j : Fin m) : ArithmeticCircuit n m where
  nodes := fun _ _ => .variable (.inr (.inl j))
  values := fun _ => placeholder n m j
  correct := by intro k i; rfl
  outputK := 1
  outputIndex := 0

theorem empty_compact {n m : ℕ} (f : CNF n m) (j : Fin m) (h : f j = ∅) :
    IsPlaceholderLinearIPSCertificate f (sourceDegreeBound (2 * n))
      (emptyCircuit (n := n) j).output ∧ (emptyCircuit (n := n) j).gateCount = 0 := by
  classical
  have hout : (emptyCircuit (n := n) j).output = emptyClauseCertificate j := rfl
  have hlin : IsLin (emptyClauseCertificate (n := n) j) := by
    simpa [emptyClauseCertificate, placeholder, ph] using (isLin_var (n := n) (m := m) (Sum.inl j))
  obtain ⟨w, hw⟩ := hlin
  have hlinear : ∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n,
      emptyClauseCertificate j = linearIPSForm q r :=
    ⟨w ∘ Sum.inl, w ∘ Sum.inr, hw.trans (linForm_split w)⟩
  obtain ⟨hzero, hsub⟩ := emptyClause_placeholder_identity f j h
  have hdegree : (emptyClauseCertificate (n := n) j).totalDegree ≤ sourceDegreeBound (2 * n) := by
    simp only [emptyClauseCertificate, placeholder, MvPolynomial.totalDegree_X]
    unfold sourceDegreeBound
    omega
  constructor
  · rw [hout]
    exact ⟨hlinear, hzero, hsub, hdegree⟩
  · simp [ArithmeticCircuit.gateCount, emptyCircuit, dagGateCost]


end TwoSatCompactCertificate

noncomputable section
open BalancedImplicationsLinearMass

namespace TwoSatCompactCertificate

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).2 ((Nat.log2_self_le ha).trans h)

private theorem ceilLog2_mono {a b : ℕ} (h : a ≤ b) :
    ceilLog2 a ≤ ceilLog2 b := by
  by_cases ha : a ≤ 1
  · simp [ceilLog2, ha]
  · have hb : ¬ b ≤ 1 := by omega
    simp only [ceilLog2, ha, hb, ↓reduceIte]
    exact Nat.add_le_add_left (log2_mono (Nat.sub_le_sub_right h 1)) 1

/-- A nonempty-clause unsatisfiable 2-CNF has a logarithmic-degree IPS
certificate with a linear number of arithmetic DAG gates. -/
theorem nonempty_compact :
    ∃ C : ℕ, ∀ {n : ℕ} (F : TwoSatImplicationPaths.Formula n),
      (∀ c ∈ F, c.card ≤ 2) → (∀ c ∈ F, c.Nonempty) →
      (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
      ∃ c : ArithmeticCircuit n F.length,
        IsPlaceholderLinearIPSCertificate (TwoSatIndexedBridge.indexedFormula F)
          (sourceDegreeBound (2 * n)) c.output ∧ c.gateCount ≤ C * (n + 1) := by
  obtain ⟨C, hpaths⟩ := BalancedImplicationsLinearMass.complete_balanced_implications.1
  refine ⟨4 * C, ?_⟩
  intro n F hwidth hne hunsat
  obtain ⟨v, L₁, L₂, p, q, hp, hq, hL₁, hL₂, hp0, hplast, hq0, hqlast,
    hpinj, hqinj, h₁bound, h₂bound⟩ := P06_TwoSatSimpleConflictPaths F hwidth hne hunsat
  have hends : ∃ x y : Literal n, x.1 = y.1 ∧ x.2 ≠ y.2 ∧
      p.vertex 0 = x ∧ p.vertex (Fin.last L₁) = y ∧
      q.vertex 0 = y ∧ q.vertex (Fin.last L₂) = x := by
    exact ⟨(v, true), (v, false), rfl, by simp, hp0, hplast, hq0, hqlast⟩
  have hw : ∀ j, ((TwoSatIndexedBridge.indexedFormula F) j).card ≤ 2 := by
    intro j
    exact hwidth (F.get j) (List.get_mem F j)
  obtain ⟨c, hc, _, hg⟩ := hpaths n F.length L₁ L₂ _ p q hp hq hL₁ hL₂ hends hpinj hqinj hw
  obtain ⟨hlinear, hzero, hsub, hdegree⟩ := hc
  have hdeg : sourceDegreeBound (max L₁ L₂) ≤ sourceDegreeBound (2 * n) := by
    unfold sourceDegreeBound
    exact Nat.add_le_add_left (ceilLog2_mono (by omega)) 2
  refine ⟨c, ⟨hlinear, hzero, hsub, hdegree.trans hdeg⟩, ?_⟩
  have hlen : L₁ + L₂ ≤ 4 * (n + 1) := by omega
  calc
    c.gateCount ≤ C * (L₁ + L₂) := hg
    _ ≤ C * (4 * (n + 1)) := Nat.mul_le_mul_left C hlen
    _ = 4 * C * (n + 1) := by ac_rfl

/-- Empty clauses use a single input placeholder; all other formulas use
the two bounded simple implication paths. -/
theorem complete_compact :
    ∃ C : ℕ, ∀ {n : ℕ} (F : TwoSatImplicationPaths.Formula n),
      (∀ c ∈ F, c.card ≤ 2) →
      (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
      ∃ c : ArithmeticCircuit n F.length,
        IsPlaceholderLinearIPSCertificate (TwoSatIndexedBridge.indexedFormula F)
          (sourceDegreeBound (2 * n)) c.output ∧ c.gateCount ≤ C * (n + 1) := by
  classical
  obtain ⟨C, hnonempty⟩ := nonempty_compact
  refine ⟨C, ?_⟩
  intro n F hwidth hunsat
  by_cases he : ∃ j : Fin F.length, F.get j = ∅
  · obtain ⟨j, hj⟩ := he
    have hc := empty_compact (TwoSatIndexedBridge.indexedFormula F) j hj
    exact ⟨emptyCircuit j, hc.1, by rw [hc.2]; omega⟩
  · have hne : ∀ c ∈ F, c.Nonempty := by
      intro c hc
      obtain ⟨j, hj⟩ := List.get_of_mem hc
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hz
      apply he
      exact ⟨j, hj.trans hz⟩
    exact hnonempty F hwidth hne hunsat


end TwoSatCompactCertificate

theorem solution : P06TwoSatCompactIPS.Statement :=
  TwoSatCompactCertificate.complete_compact

#print axioms solution
