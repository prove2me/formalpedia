-- Prove2me | Definitions.hex_a9.hex_2e.Def_BorderSite433
-- name    : BorderSite433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T15:53:00.409411+00:00
-- url     : https://prove2.me/theorems/a92e3e08-901f-56eb-a6fd-654a7fb66aad
-- title:
--   Site schedules for aligned tensor-network shortening
-- statement:
--   A site schedule specifies a calibrated series of network shortening rounds and terminal motions. The conditions on the schedule fix the successive levels, the input routes, and the geometric and tensor requirements on every measured execution. These definitions include the network, finite catalog, route and saved history data needed to state those conditions. Adapted from OpenAI's Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/ShortenEnrichedSiteEpoch.lean#L28-L81

import Mathlib
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.RationalHitting.StackLanguage
section

namespace OAI

namespace RationalHitting.TMTime
open Turing

def exec {α : Type*} (step : α → Option α) : ℕ → α → Option α
  | 0,a => some a
  | t+1,a => (step a).bind (exec step t)

@[simp] lemma exec_zero {α : Type*} (step : α → Option α) (a : α) : exec step 0 a = some a := rfl

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

@[simp] theorem halts (M : Λ → TM1.Stmt Γ Λ σ) (a : TM1.Cfg Γ Λ σ)
    (h : TM1.step M a = none) : TM0.step (TM1to0.tr M) (TM1to0.trCfg M a) = none := by
  rcases a with ⟨l,v,T⟩
  cases l <;> simp_all [TM1.step,TM1to0.trCfg,TM0.step,TM1to0.tr]

end OneToZero
end RationalHitting.TMTime

namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

inductive Program (K : Type) where
  | skip : Program K
  | push : K → Bool → Program K
  | drop : K → Program K
  | transfer : K → K → Program K
  | seq : Program K → Program K → Program K
  | branch : K → Program K → Program K → Program K → Program K
  | loop : K → Program K → Program K
  deriving DecidableEq

abbrev Store (K : Type) := K → List Bool
abbrev Labels (K : Type) := Option (List (Program K))

/-- Move one head symbol if present, popping the first register before
updating the second, including when both registers coincide. -/
def transfer (a b : K) (s : Store K) : Store K :=
  match (s a).head? with
  | none => s
  | some x => Function.update (Function.update s a (s a).tail) b
      (x :: (Function.update s a (s a).tail) b)

inductive Eval : Program K → Store K → Store K → ℕ → Prop where
  | skip (s : Store K) : Eval .skip s s 1
  | push (k : K) (b : Bool) (s : Store K) :
    Eval (.push k b) s (Function.update s k (b::s k)) 1
  | drop (k : K) (s : Store K) : Eval (.drop k) s (Function.update s k (s k).tail) 1
  | transfer (a b : K) (s : Store K) : Eval (.transfer a b) s (transfer a b s) 1
  | seq {p q : Program K} {s u v : Store K} {t w : ℕ} :
    Eval p s u t → Eval q u v w → Eval (.seq p q) s v (1+t+w)
  | branchNone {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} :
    s k = [] → Eval p s v t → Eval (.branch k p q r) s v (1+t)
  | branchFalse {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} {ls : List Bool} :
    s k = false::ls → Eval q s v t → Eval (.branch k p q r) s v (1+t)
  | branchTrue {k : K} {p q r : Program K} {s v : Store K} {t : ℕ} {ls : List Bool} :
    s k = true::ls → Eval r s v t → Eval (.branch k p q r) s v (1+t)
  | whileNil {k : K} {p : Program K} {s : Store K} :
    s k = [] → Eval (.loop k p) s s 1
  | whileCons {k : K} {p : Program K} {s u v : Store K} {t w : ℕ} :
    s k ≠ [] → Eval p s u t → Eval (.loop k p) u v w → Eval (.loop k p) s v (1+t+w)

variable (K) in
abbrev Stmt := TM2.Stmt (fun _ : K => Bool) (Labels K) (Option Bool)

def jump (ps : List (Program K)) : Stmt K :=
  .load (fun _ => none) (.goto (fun _ => some ps))

def instruction : List (Program K) → Stmt K
  | [] => .halt
  | .skip :: ps => jump ps
  | .push k b :: ps => .push k (fun _ => b) (jump ps)
  | .drop k :: ps => .pop k (fun _ _ => none) (jump ps)
  | .transfer a b :: ps => .peek a (fun _ x => x)
      (.branch (fun x => x.isSome)
        (.pop a (fun v _ => v) (.push b (fun v => v.getD false) (jump ps))) (jump ps))
  | .seq p q :: ps => jump (p::q::ps)
  | .branch k p q r :: ps => .peek k (fun _ x => x)
      (.branch (fun x => x.isNone) (jump (p::ps))
        (.branch (fun x => x.getD false) (jump (r::ps)) (jump (q::ps))))
  | .loop k p :: ps => .peek k (fun _ x => x)
      (.branch (fun x => x.isNone) (jump ps) (jump (p::.loop k p::ps)))

def machine (p : Program K) : Labels K → Stmt K
  | none => jump [p]
  | some ps => instruction ps

def cfg (ps : List (Program K)) (s : Store K) : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) :=
  ⟨some (some ps),none,s⟩

@[simp] theorem jump_eval (ps : List (Program K)) (v : Option Bool) (s : Store K) :
    TM2.stepAux (jump ps) v s = cfg ps s := rfl

/-- Possible jump targets; inspecting a head has only three finite cases. -/
def successors : List (Program K) → Finset (List (Program K))
  | [] => ∅
  | .skip :: ps => {ps}
  | .push _ _ :: ps | .drop _ :: ps | .transfer _ _ :: ps => {ps}
  | .seq p q :: ps => {p::q::ps}
  | .branch _ p q r :: ps => {p::ps,q::ps,r::ps}
  | .loop k p :: ps => {ps,p::.loop k p::ps}

/-- Finite control locations, computed structurally, despite unbounded loop
iteration counts. -/
def locations : Program K → List (Program K) → Finset (List (Program K))
  | p@(.skip),ps | p@(.push ..),ps | p@(.drop ..),ps | p@(.transfer ..),ps => {p::ps,ps}
  | p@(.seq a b),ps => insert (p::ps) (locations a (b::ps) ∪ locations b ps)
  | p@(.branch _ a b c),ps => insert (p::ps) (locations a ps ∪ locations b ps ∪ locations c ps)
  | p@(.loop _ a),ps => insert (p::ps) (insert ps (locations a (p::ps)))

@[simp] theorem entry_mem (p : Program K) (ps : List (Program K)) : p::ps ∈ locations p ps := by
  cases p <;> simp [locations]

@[simp] theorem exit_mem (p : Program K) (ps : List (Program K)) : ps ∈ locations p ps := by
  induction p generalizing ps <;> simp_all [locations]

lemma root_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) : successors (p::ps) ⊆ S := by
  cases p with
  | skip | push k b | drop k | transfer a b => simpa [successors] using hs (exit_mem _ _)
  | seq a b => simpa [successors] using hs (by simp [locations])
  | branch k a b c =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations]),hs (by simp [locations])⟩
  | loop k a =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations])⟩

lemma locations_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) (hk : successors ps ⊆ S) :
    ∀ l ∈ locations p ps, successors l ⊆ S := by
  induction p generalizing ps S with
  | skip | push k b | drop k | transfer a b =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact root_closed _ _ _ hs
    · exact hk
  | seq a b iha ihb =>
    have hb : locations b ps ⊆ S := fun l hl => hs (by simp [locations,hl])
    have ha : locations a (b::ps) ⊆ S := fun l hl => hs (by simp [locations,hl])
    have hb' := ihb ps S hb hk
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|hl|hl
    · exact root_closed _ _ _ hs
    · exact iha (b::ps) S ha (hb' _ (entry_mem b ps)) l hl
    · exact hb' l hl
  | branch k a b c iha ihb ihc =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|(hl|hl)|hl
    · exact root_closed _ _ _ hs
    · exact iha ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihb ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihc ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
  | loop k a ih =>
    intro l hl
    simp only [locations,Finset.mem_insert] at hl
    rcases hl with rfl|rfl|hl
    · exact root_closed _ _ _ hs
    · exact hk
    · exact ih _ S (fun x hx => hs (by simp [locations,hx])) (root_closed _ _ _ hs) l hl

def support (p : Program K) : Finset (Labels K) := insert none ((locations p []).image some)

lemma instruction_supported (S : Finset (Labels K)) (ps : List (Program K))
    (h : ∀ q ∈ successors ps, some q ∈ S) : TM2.SupportsStmt S (instruction ps) := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    cases p <;> simp only [instruction,TM2.SupportsStmt,jump,successors,
      Finset.mem_insert,Finset.mem_singleton] at * <;> aesop

theorem machine_supported (p : Program K) : TM2.Supports (machine p) (support p) := by
  constructor
  · exact Finset.mem_insert_self _ _
  · intro q hq
    simp only [support,Finset.mem_insert,Finset.mem_image] at hq
    rcases hq with rfl|⟨ps,hps,rfl⟩
    · simp only [machine,jump,TM2.SupportsStmt]
      intro v
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨[p],entry_mem p [],rfl⟩)
    · apply instruction_supported
      intro qs hqs
      have hh := locations_closed p [] (locations p []) (fun _ h => h)
        (by simp [successors]) ps hps hqs
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qs,hh,rfl⟩)

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.VPVNP.RAMSortNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

end Map

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Games.Reindexing
section

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Games

open scoped BigOperators

structure FiniteDistribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1

namespace FiniteDistribution

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

def probability (μ : FiniteDistribution Ω) (event : Ω → Bool) : ℝ :=
  ∑ x, if event x then μ.weight x else 0

@[simp] theorem probability_true (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => true) = 1 := by
  simpa [probability] using μ.normalized

@[simp] theorem probability_false (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => false) = 0 := by
  simp [probability]

def transport (μ : FiniteDistribution Ω) (equiv : Ω ≃ Γ) : FiniteDistribution Γ where
  weight y := μ.weight (equiv.symm y)
  nonnegative y := μ.nonnegative (equiv.symm y)
  normalized := by rw [equiv.symm.sum_comp, μ.normalized]

def iid (μ : FiniteDistribution Ω) (n : Nat) : FiniteDistribution (Fin n → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonnegative x := Finset.prod_nonneg fun i _ => μ.nonnegative (x i)
  normalized := by rw [← Fintype.sum_pow, μ.normalized, one_pow]

end FiniteDistribution

abbrev Strategy (Q₁ Q₂ A₁ A₂ : Type*) := (Q₁ → A₁) × (Q₂ → A₂)

structure Game (Q₁ Q₂ A₁ A₂ : Type*) [Fintype Q₁] [Fintype Q₂]
    [Fintype A₁] [Fintype A₂] where
  questions : FiniteDistribution (Q₁ × Q₂)
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool

namespace Game

section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def wins (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂)
    (questions : Q₁ × Q₂) : Bool :=
  G.accepts questions.1 questions.2 (strategy.1 questions.1) (strategy.2 questions.2)

def success (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂) : ℝ :=
  G.questions.probability (G.wins strategy)

def tupleQuestionEquiv (n : Nat) :
    (Fin n → Q₁ × Q₂) ≃ (Fin n → Q₁) × (Fin n → Q₂) where
  toFun questions := (fun i => (questions i).1, fun i => (questions i).2)
  invFun questions := fun i => (questions.1 i, questions.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def repetition (G : Game Q₁ Q₂ A₁ A₂) (n : Nat) :
    Game (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { questions := (G.questions.iid n).transport (tupleQuestionEquiv n)
      accepts := fun x y a b => decide (∀ i, G.accepts (x i) (y i) (a i) (b i) = true) }

@[simp] theorem repetition_question_weight (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (questions : (Fin n → Q₁) × (Fin n → Q₂)) :
    (G.repetition n).questions.weight questions =
      ∏ i, G.questions.weight (questions.1 i, questions.2 i) := rfl

@[simp] theorem repetition_accepts_iff (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (G.repetition n).accepts x y a b = true ↔
      ∀ i, G.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [repetition]

def coordinateWin (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (coordinate : Fin n) (questions : (Fin n → Q₁) × (Fin n → Q₂)) : Bool :=
  G.accepts (questions.1 coordinate) (questions.2 coordinate)
    (strategy.1 questions.1 coordinate) (strategy.2 questions.2 coordinate)

def selectedWins (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) (questions : (Fin n → Q₁) × (Fin n → Q₂)) : Bool := by
  classical
  exact decide (∀ i ∈ selected, G.coordinateWin strategy i questions = true)

@[simp] theorem selectedWins_empty (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (questions : (Fin n → Q₁) × (Fin n → Q₂)) :
    G.selectedWins strategy ∅ questions = true := by
  simp [selectedWins]

end

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]

def value (G : Game Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty G.success

theorem exists_optimal_strategy (G : Game Q₁ Q₂ A₁ A₂) :
    ∃ strategy : Strategy Q₁ Q₂ A₁ A₂, G.success strategy = G.value := by
  classical
  obtain ⟨strategy, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Strategy Q₁ Q₂ A₁ A₂))) Finset.univ_nonempty G.success
  exact ⟨strategy, h.symm⟩

omit [Nonempty A₁] [Nonempty A₂] in
theorem success_repetition_zero (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin 0 → Q₁) (Fin 0 → Q₂) (Fin 0 → A₁) (Fin 0 → A₂)) :
    (G.repetition 0).success strategy = 1 := by
  have h : (G.repetition 0).wins strategy = fun _ => true := by
    funext questions
    simp [wins, repetition]
  unfold success
  rw [h, FiniteDistribution.probability_true]

@[simp] theorem value_repetition_zero (G : Game Q₁ Q₂ A₁ A₂) :
    (G.repetition 0).value = 1 := by
  obtain ⟨strategy, h⟩ := (G.repetition 0).exists_optimal_strategy
  rw [← h]
  exact G.success_repetition_zero strategy

end Game

end BinPackingGames.Foundations.Games

namespace BinPackingGames.Foundations.Games.FiniteDistribution

section

open scoped BigOperators

variable {Seed Ω : Type*} [Fintype Seed] [Fintype Ω]

end

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

def totalVariation (μ ν : FiniteDistribution Ω) : ℝ :=
  (∑ x, |μ.weight x - ν.weight x|) / 2

end BinPackingGames.Foundations.Games.FiniteDistribution

namespace BinPackingGames.Foundations.Games

open scoped BigOperators

namespace FiniteDistribution

variable {Ω : Type*} [Fintype Ω]

def condition (μ : FiniteDistribution Ω) (given : Ω → Bool)
    (positive : 0 < μ.probability given) : FiniteDistribution Ω where
  weight x := if given x then μ.weight x / μ.probability given else 0
  nonnegative x := by
    split
    · exact div_nonneg (μ.nonnegative x) positive.le
    · exact le_rfl
  normalized := by
    calc
      _ = (∑ x, if given x then μ.weight x else 0) / μ.probability given := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : given x = true <;> simp [hx]
      _ = 1 := div_self (ne_of_gt positive)

theorem probability_condition (μ : FiniteDistribution Ω) (given event : Ω → Bool)
    (positive : 0 < μ.probability given) :
    (μ.condition given positive).probability event =
      μ.probability (fun x => given x && event x) / μ.probability given := by
  simp only [probability, condition, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hg : given x = true <;> by_cases he : event x = true <;> simp [hg, he]

@[simp] theorem probability_condition_given (μ : FiniteDistribution Ω)
    (given : Ω → Bool) (positive : 0 < μ.probability given) :
    (μ.condition given positive).probability given = 1 := by
  rw [μ.probability_condition]
  simpa only [Bool.and_self] using div_self (ne_of_gt positive)

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  {n : Nat}

def selectedSuccess (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) : ℝ :=
  (G.repetition n).questions.probability (G.selectedWins strategy selected)

@[simp] theorem selectedSuccess_empty (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    G.selectedSuccess strategy ∅ = 1 := by
  have h : G.selectedWins strategy ∅ = fun _ => true :=
    funext (G.selectedWins_empty strategy)
  rw [selectedSuccess, h, FiniteDistribution.probability_true]

end Game

namespace FiniteDistribution
variable {Ω Γ Q A : Type*} [Fintype Ω] [Fintype Γ] [Fintype Q] [Fintype A]

end FiniteDistribution

namespace Game
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]

variable [Nonempty A₁] [Nonempty A₂]

end Game
end BinPackingGames.Foundations.Games

namespace BinPackingGames.Foundations.Games.FiniteDistribution
open scoped BigOperators

end BinPackingGames.Foundations.Games.FiniteDistribution

namespace BinPackingGames.Foundations.Games

open scoped BigOperators

namespace FiniteDistribution

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
variable [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

end Game
end BinPackingGames.Foundations.Games

end

end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The integral quaternion order used for tile addresses. -/
abbrev Order := QuaternionAlgebra ℤ 2 0 3

/-- The reduced norm of the quaternion order, equal to the determinant in its real split model. -/
def norm (x : Order) : ℤ := x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2

/-- Reduced norm respects multiplication, including noncommuting arguments. -/
theorem norm_mul (x y : Order) : norm (x * y) = norm x * norm y := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [norm, QuaternionAlgebra.mk_mul_mk]
  ring

theorem three_dvd_pair {a b t : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * t) :
    3 ∣ a ∧ 3 ∣ b := by
  have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at modEq
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at modEq
  have test : ∀ (x y : ZMod 3), x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ modEq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

theorem descend {a b c d : ℤ}
    (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0) :
    ∃ a' b' c' d' : ℤ, a = 3 * a' ∧ b = 3 * b' ∧ c = 3 * c' ∧ d = 3 * d' ∧
      a' ^ 2 - 2 * b' ^ 2 - 3 * c' ^ 2 + 6 * d' ^ 2 = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    three_dvd_pair (a := a) (b := b) (t := c ^ 2 - 2 * d ^ 2) (by linarith)
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ :=
    three_dvd_pair (a := c) (b := d) (t := a' ^ 2 - 2 * b' ^ 2) (by linarith)
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linarith⟩

/-- Every integral quaternion with vanishing norm vanishes. -/
theorem eq_zero_of_norm_eq_zero (x : Order) (h : norm x = 0) : x = 0 := by
  rcases x with ⟨a, b, c, d⟩
  change a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 at h
  generalize hm : a.natAbs + b.natAbs + c.natAbs + d.natAbs = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    obtain ⟨a', b', c', d', rfl, rfl, rfl, rfl, hh⟩ := descend h
    simp only [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hm
    by_cases zero : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs = 0
    · have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by
        simpa only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero, and_assoc] using zero
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      rfl
    · have smaller := ih _ (show a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < m by omega)
          a' b' c' d' hh rfl
      change (QuaternionAlgebra.mk a' b' c' d' : Order) = ⟨0, 0, 0, 0⟩ at smaller
      cases smaller
      rfl

/-- The scalar leading coefficient in a positive-depth norm-one layer is zero mod seven. -/
theorem leading_scalar_dvd (l : ℕ) (x : Order) (h : norm (1 + (7 : ℤ) ^ (l+1) • x) = 1) :
    7 ∣ x.re := by
  let s : ℤ := 7 ^ l
  have hs : s ≠ 0 := pow_ne_zero l (by decide : (7 : ℤ) ≠ 0)
  have hn : 7*s * (2*x.re + 7*s * norm x) = 0 := by
    rcases x with ⟨a,b,c,d⟩
    simp only [norm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, pow_succ] at h
    dsimp [s, norm]
    linarith
  have eqn := (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (by decide) hs)
  have : 2 * x.re = -(7 * (s * norm x)) := by linarith
  omega

/-- First imaginary generator of the integral order. -/
def basisI : Order := ⟨0, 1, 0, 0⟩
/-- The second generating direction of the integral order. -/
def basisJ : Order := ⟨0, 0, 1, 0⟩
/-- The product of the two generating directions. -/
def basisK : Order := ⟨0, 0, 0, 1⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzLayers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The principal congruence expansion with specified leading coefficient and depth. -/
def atDepth (d : ℕ) (x : Order) : Order := 1 + (7 : ℤ)^d • x

/-- An integral quaternion representing a residue modulo seven. -/
def SevenEq (x y : Order) : Prop := ∃ t : Order, x = y + (7 : ℤ) • t

/-- A depth-`d` element of norm one with first coefficient equal to `v` modulo seven. -/
def Realized (d : ℕ) (v : Order) : Prop :=
  ∃ x : Order, norm (atDepth d x) = 1 ∧ SevenEq x v

/-- Products at fixed depth add their leading coefficients. -/
theorem depth_mul (d : ℕ) (x y : Order) :
    atDepth d x * atDepth d y = atDepth d (x + y + (7 : ℤ)^d • (x * y)) := by
  simp only [atDepth, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Scalar conjugation of the principal congruence expansion. -/
theorem star_atDepth (d : ℕ) (x : Order) : star (atDepth d x) = atDepth d (star x) := by
  change star (1 + (7 : ℤ)^d • x) = 1 + (7 : ℤ)^d • star x
  rw [star_add, star_one]
  congr 1
  exact map_zsmul (starAddEquiv : Order ≃+ Order) _ _

/-- Conjugation is an inverse on integral norm-one quaternions. -/
theorem mul_star_eq_one (x : Order) (h : norm x = 1) : x * star x = 1 := by
  rw [QuaternionAlgebra.mul_star_eq_coe]
  change (QuaternionAlgebra.coe _ : Order) = QuaternionAlgebra.coe (1 : ℤ)
  congr 1
  rcases x with ⟨a,b,c,d⟩
  simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm] at *
  linarith

/-- Sevenfold powering raises depth by one with the same leading coefficient. -/
theorem depth_seventh (d : ℕ) (x : Order) :
    ∃ y : Order, (atDepth (d+1) x)^7 = atDepth (d+2) y ∧ SevenEq y x := by
  let s : ℤ := 7^d
  let t : Order :=
    (3*s) • x^2 + (35*s^2) • x^3 + (245*s^3) • x^4 +
    (1029*s^4) • x^5 + (2401*s^5) • x^6 + (2401*s^6) • x^7
  refine ⟨x + (7 : ℤ) • t, ?_, t, rfl⟩
  have expand (z : Order) : (1+z)^7 = 1 + (7 : ℤ) • z + (21 : ℤ) • z^2 +
      (35 : ℤ) • z^3 + (35 : ℤ) • z^4 + (21 : ℤ) • z^5 + (7 : ℤ) • z^6 + z^7 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    noncomm_ring
  simp only [atDepth, expand, smul_pow, smul_smul, t, smul_add, pow_succ' (7:ℤ)]
  simp only [s]
  simp only [add_assoc]
  repeat' apply congrArg₂ (HAdd.hAdd : Order → Order → Order)
  all_goals first | rfl | (apply congrArg (fun z : ℤ => z • _); ring)

/-- The bracket is the leading coefficient of the quaternion group commutator. -/
theorem depth_commutator (d e : ℕ) (x y : Order)
    (hx : norm (atDepth (d+1) x) = 1) (hy : norm (atDepth (e+1) y) = 1) :
    ∃ z : Order,
      atDepth (d+1) x * atDepth (e+1) y * star (atDepth (d+1) x) * star (atDepth (e+1) y) =
        atDepth (d+e+2) z ∧ SevenEq z (x*y - y*x) := by
  let a := atDepth (d+1) x
  let b := atDepth (e+1) y
  let v := x*y - y*x
  have ha : a * star a = 1 := mul_star_eq_one _ hx
  have hb : b * star b = 1 := mul_star_eq_one _ hy
  have diff : a*b - b*a = (7:ℤ)^(d+e+2) • v := by
    have pow_eq : (7:ℤ)^(d+e+2) = (7:ℤ)^(d+1) * 7^(e+1) := by
      rw [← pow_add]; congr 1; omega
    simp only [a,b,v,atDepth, pow_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, smul_sub]
    rw [mul_comm ((7:ℤ)^(e+1)) ((7:ℤ)^(d+1))]
    abel
  refine ⟨v * (star a * star b), ?_, ?_⟩
  · change a*b*star a*star b = 1 + (7:ℤ)^(d+e+2) • (v * (star a * star b))
    rw [← smul_mul_assoc, ← diff, sub_mul]
    have cancel : (b*a) * (star a * star b) = 1 := by
      calc
        _ = b * (a * star a) * star b := by noncomm_ring
        _ = 1 := by rw [ha, mul_one, hb]
    rw [cancel, mul_assoc (a*b), add_sub_cancel]
  · let u := (7 : ℤ)^d • star x
    let w := (7 : ℤ)^e • star y
    have astar : star a = 1 + (7 : ℤ) • u := by
      change star (atDepth (d+1) x) = _
      rw [star_atDepth]
      simp only [atDepth,u,smul_smul,pow_succ']
    have bstar : star b = 1 + (7 : ℤ) • w := by
      change star (atDepth (e+1) y) = _
      rw [star_atDepth]
      simp only [atDepth,w,smul_smul,pow_succ']
    refine ⟨v * (w + u + (7 : ℤ) • (u*w)), ?_⟩
    rw [astar,bstar]
    simp only [v, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      sub_mul, smul_sub]
    abel

/-- Equality of leading residues is transitive. -/
theorem SevenEq.trans {x y z : Order} (hxy : SevenEq x y) (hyz : SevenEq y z) : SevenEq x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨v + u, by rw [smul_add, add_assoc]⟩

/-- Multiplication of two residues respects their representatives. -/
theorem SevenEq.mul {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x*y) (x'*y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u*y' + x'*w + (7 : ℤ) • (u*w), by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel⟩

/-- Subtraction of residues respects representatives. -/
theorem SevenEq.sub {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x-y) (x'-y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u-w, by rw [smul_sub]; abel⟩

/-- Powers preserve norm one. -/
theorem norm_pow (x : Order) (k : ℕ) : norm (x^k) = norm x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k hk => rw [pow_succ, norm_mul, hk, pow_succ]

/-- Quaternion conjugation preserves norm. -/
theorem norm_star (x : Order) : norm (star x) = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [norm]

/-- Realizability depends only on the specified residue. -/
theorem Realized.congr {d : ℕ} {x y : Order} (hx : Realized d x) (hxy : SevenEq x y) :
    Realized d y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,h.trans hxy⟩

/-- The norm-one layer is closed under addition of first coefficients. -/
theorem Realized.add {d : ℕ} {x y : Order} (hx : Realized (d+1) x) (hy : Realized (d+1) y) :
    Realized (d+1) (x+y) := by
  obtain ⟨a,ha,⟨u,hu⟩⟩ := hx
  obtain ⟨b,hb,⟨w,hw⟩⟩ := hy
  refine ⟨a + b + (7 : ℤ)^(d+1) • (a*b), ?_, ?_⟩
  · rw [← depth_mul (d+1) a b, norm_mul, ha, hb, one_mul]
  · refine ⟨u + w + (7 : ℤ)^d • (a*b), ?_⟩
    rw [hu,hw,pow_succ',smul_add,smul_add,smul_smul]
    abel

/-- Integer multiplicities generated by repetition in a positive-depth layer. -/
theorem Realized.nsmul {d : ℕ} {x : Order} (hx : Realized (d+1) x) (n : ℕ) :
    Realized (d+1) (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨0, by simp only [atDepth, smul_zero, add_zero]; rfl, 0, by simp⟩
  | succ n h => simpa only [succ_nsmul] using h.add hx

/-- Every realizable residue lifts unchanged one level further. -/
theorem Realized.raise {d : ℕ} {v : Order} (h : Realized (d+1) v) : Realized (d+2) v := by
  obtain ⟨x,hx,hv⟩ := h
  obtain ⟨y, he, hr⟩ := depth_seventh d x
  exact ⟨y,by rw [← he,norm_pow,hx,one_pow],hr.trans hv⟩

/-- Taking a commutator realizes the bracket in the sum of the two depths. -/
theorem Realized.bracket {d e : ℕ} {v w : Order}
    (hv : Realized (d+1) v) (hw : Realized (e+1) w) :
    Realized (d+e+2) (v*w - w*v) := by
  obtain ⟨x,hx,hv⟩ := hv
  obtain ⟨y,hy,hw⟩ := hw
  obtain ⟨z,he,hr⟩ := depth_commutator d e x y hx hy
  exact ⟨z,by rw [← he]; simp only [norm_mul,norm_star,hx,hy,one_mul],
    hr.trans ((hv.mul hw).sub (hw.mul hv))⟩

theorem basisI_one : Realized 1 basisI := by
  have h : Realized 1 ((3 : ℕ) • basisI) :=
    ⟨⟨14,10,0,0⟩,rfl,⟨2,1,0,0⟩,rfl⟩
  exact (h.nsmul 5).congr ⟨⟨0,2,0,0⟩,rfl⟩

theorem basisJ_one : Realized 1 basisJ := by
  have h : Realized 1 ((5 : ℕ) • basisJ) :=
    ⟨⟨2688,0,1552,0⟩,rfl,⟨384,0,221,0⟩,rfl⟩
  exact (h.nsmul 3).congr ⟨⟨0,0,2,0⟩,rfl⟩

/-- Starting at depth two, each of the three imaginary basis coefficients occurs. -/
theorem basis_realized (d : ℕ) :
    Realized (d+2) basisI ∧ Realized (d+2) basisJ ∧ Realized (d+2) basisK := by
  induction d with
  | zero =>
    have h := (basisI_one.bracket basisJ_one).nsmul 4
    exact ⟨basisI_one.raise,basisJ_one.raise,h.congr ⟨⟨0,0,0,1⟩,rfl⟩⟩
  | succ d h => exact ⟨h.1.raise,h.2.1.raise,h.2.2.raise⟩

/-- Every triple of mod-seven imaginary coordinates occurs at every depth at least two. -/
theorem imaginary_realized (d : ℕ) (a b c : Fin 7) :
    Realized (d+2) (a.val • basisI + b.val • basisJ + c.val • basisK) := by
  obtain ⟨hi,hj,hk⟩ := basis_realized d
  exact ((hi.nsmul a.val).add (hj.nsmul b.val)).add (hk.nsmul c.val)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A norm-one quaternion as a unit, with inverse its conjugate. -/
def normUnit (x : Order) (h : norm x = 1) : Orderˣ :=
  ⟨x, star x, mul_star_eq_one x h, star_comm_self.eq.trans (mul_star_eq_one x h)⟩

/-- Inverse in the unit group agrees with quaternion conjugation at norm one. -/
theorem inverse_star (u : Orderˣ) (h : norm u = 1) :
    (↑u⁻¹ : Order) = star (u : Order) := by
  calc
    _ = (↑u⁻¹ : Order) * ((u : Order) * star (u : Order)) := by rw [mul_star_eq_one _ h, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The norm-one principal congruence subgroup of level `7^d`. -/
def gamma (d : ℕ) : Subgroup Orderˣ where
  carrier := {u | norm u = 1 ∧ ∃ x, (u : Order) = atDepth d x}
  one_mem' := ⟨rfl, 0, by simp [atDepth]⟩
  mul_mem' := by
    rintro a b ⟨ha,x,hx⟩ ⟨hb,y,hy⟩
    exact ⟨by simp only [Units.val_mul,norm_mul,ha,hb,one_mul],
      _,by rw [Units.val_mul,hx,hy,depth_mul]⟩
  inv_mem' := by
    rintro a ⟨ha,x,hx⟩
    exact ⟨by rw [inverse_star a ha,norm_star,ha],
      star x,by rw [inverse_star a ha,hx,star_atDepth]⟩

/-- Conjugation by any integral unit preserves all principal norm-one congruence levels. -/
instance gammaNormal (d : ℕ) : (gamma d).Normal where
  conj_mem := by
    rintro x ⟨hx,y,hy⟩ g
    have hg : norm (g : Order) * norm (↑g⁻¹ : Order) = 1 := by
      rw [← norm_mul,Units.mul_inv]; rfl
    refine ⟨?_,(g : Order)*y*(↑g⁻¹ : Order),?_⟩
    · simp only [Units.val_mul,norm_mul,hx,mul_one,hg]
    · rw [Units.val_mul,Units.val_mul,hy]
      simp only [atDepth,mul_add,add_mul,mul_one,Units.mul_inv,mul_smul_comm,smul_mul_assoc]

/-- The deck group of the level-`7^d` cover over the first congruence level. -/
abbrev Deck (d : ℕ) := gamma 1 ⧸ (gamma d).subgroupOf (gamma 1)

/-- An integral coefficient is uniquely determined by its full congruence expansion. -/
theorem atDepth_inj (d : ℕ) : Function.Injective (atDepth d) := by
  intro x y h
  have hv : (7 : ℤ)^d • x = (7 : ℤ)^d • y := add_left_cancel h
  have hn : (7 : ℤ)^d ≠ 0 := pow_ne_zero d (by decide)
  ext
  all_goals
    first
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.re hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imI hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imJ hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imK hv)

/-- The full integral coefficient at depth `d`, before reduction modulo seven. -/
noncomputable def coefficient (d : ℕ) (x : gamma d) : Order := x.2.2.choose

/-- The first integral coefficient reconstructs the full element at its specified level. -/
theorem coefficient_spec (d : ℕ) (x : gamma d) :
    (x.val.val : Order) = atDepth d (coefficient d x) := x.2.2.choose_spec

/-- Exact coefficient of a product at equal depths. -/
theorem coeff_mul (d : ℕ) (x y : gamma d) : coefficient d (x*y) =
    coefficient d x + coefficient d y + (7 : ℤ)^d • (coefficient d x * coefficient d y) := by
  apply atDepth_inj
  rw [← depth_mul,← coefficient_spec,← coefficient_spec,← coefficient_spec]
  rfl

/-- The three imaginary coefficients modulo seven. -/
def residues : Order →+ (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := (x.imI, x.imJ, x.imK)
  map_zero' := by simp
  map_add' x y := by ext <;> simp

/-- Multiples of seven vanish in each imaginary residue coordinate. -/
theorem residues_seven (x : Order) : residues ((7:ℤ) • x) = 0 := by
  change ((↑(7*x.imI) : ZMod 7), (↑(7*x.imJ) : ZMod 7), (↑(7*x.imK) : ZMod 7)) = (0,0,0)
  simp only [Int.cast_mul, Int.cast_ofNat, show (7 : ZMod 7) = 0 by decide, zero_mul]

/-- The imaginary residue vector respects the congruence relation modulo seven. -/
theorem residues_congr {x y : Order} (h : SevenEq x y) : residues x = residues y := by
  obtain ⟨u,rfl⟩ := h
  rw [map_add, residues_seven, add_zero]

/-- The homomorphism from a positive-depth group to its additive leading residues. -/
noncomputable def leading (d : ℕ) :
    gamma (d+1) →* Multiplicative (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := Multiplicative.ofAdd (residues (coefficient (d+1) x))
  map_one' := by
    change residues (coefficient (d+1) 1) = 0
    have hc : coefficient (d+1) 1 = 0 := by
      apply atDepth_inj
      rw [← coefficient_spec]
      simp [atDepth]
    rw [hc,map_zero]
  map_mul' x y := by
    change residues (coefficient (d+1) (x*y)) =
      residues (coefficient (d+1) x) + residues (coefficient (d+1) y)
    rw [coeff_mul,map_add,map_add,pow_succ',← smul_smul,residues_seven,add_zero]

/-- The leading homomorphism is surjective at every depth at least two. -/
theorem leading_surj (d : ℕ) : Function.Surjective (leading (d+1)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,hx,hr⟩ := imaginary_realized d ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ ⟨c.val,c.val_lt⟩
  let g : gamma (d+2) := ⟨normUnit (atDepth (d+2) x) hx, hx, x, rfl⟩
  have he : coefficient (d+2) g = x :=
    atDepth_inj _ (coefficient_spec (d+2) g).symm
  refine ⟨g,?_⟩
  change residues (coefficient (d+2) g) = (a,b,c)
  rw [he,residues_congr hr]
  ext <;> simp [residues,basisI,basisJ,basisK]

/-- Increasing depth by one gives a subgroup of the preceding level. -/
theorem gamma_next (d : ℕ) : gamma (d+1) ≤ gamma d := by
  rintro x ⟨hx,y,hy⟩
  exact ⟨hx,(7:ℤ) • y, by rw [hy]; simp only [atDepth, smul_smul, pow_succ]⟩

/-- The next congruence level is the kernel of the leading coefficient homomorphism. -/
theorem leading_kernel (d : ℕ) :
    (leading d).ker = (gamma (d+2)).subgroupOf (gamma (d+1)) := by
  ext x
  let y := coefficient (d+1) x
  have hy : x.val.val = atDepth (d+1) y := coefficient_spec _ x
  change residues y = 0 ↔ norm x.val.val = 1 ∧ ∃ z, x.val.val = atDepth (d+2) z
  constructor
  · intro h
    have nr : norm (atDepth (d+1) y) = 1 := hy ▸ x.2.1
    have hr := leading_scalar_dvd d y nr
    have hi : 7 ∣ y.imI := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg Prod.fst h)
    have hj : 7 ∣ y.imJ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.1) h)
    have hk : 7 ∣ y.imK := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.2) h)
    obtain ⟨r,hr⟩ := hr
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := hj
    obtain ⟨k,hk⟩ := hk
    let z : Order := ⟨r,i,j,k⟩
    have hz : y = (7 : ℤ) • z := QuaternionAlgebra.ext hr hi hj hk
    exact ⟨x.2.1,z,by rw [hy,hz]; simp only [atDepth,smul_smul,pow_succ]⟩
  · rintro ⟨_,z,hz⟩
    have he : y = (7:ℤ) • z := by
      apply atDepth_inj (d+1)
      rw [← hy,hz]
      simp only [atDepth,smul_smul,pow_succ]
    rw [he,residues_seven]

/-- Consecutive layers have index seven cubed once the lower depth is at least two. -/
theorem layer_relIndex (d : ℕ) : (gamma (d+3)).relIndex (gamma (d+2)) = 7^3 := by
  rw [Subgroup.relIndex, ← leading_kernel (d+1), Subgroup.index_eq_card]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (leading_surj d)).toEquiv]
  change Nat.card (ZMod 7 × ZMod 7 × ZMod 7) = _
  simp

/-- Number of deck addresses over the first congruence level. -/
noncomputable def tileCount (d : ℕ) : ℕ := (gamma d).relIndex (gamma 1)

/-- The first relative group has at least one and at most 343 elements. -/
theorem tileCount_two_bounds : 0 < tileCount 2 ∧ tileCount 2 ≤ 7^3 := by
  rw [tileCount, Subgroup.relIndex, ← leading_kernel 0, Subgroup.index_ker]
  refine ⟨Nat.card_pos, ?_⟩
  have h := Nat.card_le_card_of_injective (Subtype.val : (leading 0).range →
    Multiplicative (ZMod 7 × ZMod 7 × ZMod 7)) Subtype.val_injective
  change Nat.card (leading 0).range ≤ Nat.card (ZMod 7 × ZMod 7 × ZMod 7) at h
  simpa using h

/-- Every positive congruence level is contained in the base group. -/
theorem gamma_le_one (d : ℕ) : gamma (d+1) ≤ gamma 1 := by
  induction d with
  | zero => exact le_rfl
  | succ d h => exact (gamma_next _).trans h

/-- Exact multiplicative growth of the tile count in the stable range. -/
theorem tileCount_eq (d : ℕ) : tileCount (d+2) = (7^3)^d * tileCount 2 := by
  induction d with
  | zero => simp
  | succ d h =>
    have e := Subgroup.relIndex_mul_relIndex (gamma (d+3)) (gamma (d+2)) (gamma 1)
      (gamma_next (d+2)) (gamma_le_one (d+1))
    rw [layer_relIndex] at e
    change 7^3 * tileCount (d+2) = tileCount (d+3) at e
    rw [← e,h,pow_succ]
    ring

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMatrix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix
open scoped Matrix

/-- The real matrix algebra used to model the quaternion order. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Real splitting of the integral quaternion order. -/
noncomputable def split : Order →+* Mat where
  toFun x := !![(x.re : ℝ) + Real.sqrt 2*x.imI, 3*x.imJ + 3*Real.sqrt 2*x.imK;
                (x.imJ : ℝ) - Real.sqrt 2*x.imK, (x.re : ℝ) - Real.sqrt 2*x.imI]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.mk_mul_mk,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> rw [ht] <;> ring

/-- The reduced norm becomes the ordinary matrix determinant. -/
theorem det_split (x : Order) : (split x).det = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [Matrix.det_fin_two,split,norm]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The integral representation is faithful. -/
theorem split_injective : Function.Injective split := by
  intro x y h
  have h' : norm (x-y) = 0 := by
    have e := det_split (x-y)
    rw [map_sub,h,sub_self, Matrix.det_zero] at e
    exact_mod_cast e.symm
  exact sub_eq_zero.mp (eq_zero_of_norm_eq_zero _ h')

/-- A real special-linear representation of the level group. -/
noncomputable def gammaSL (d : ℕ) : gamma d →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun u := ⟨split (u : Orderˣ), by rw [det_split,u.2.1,Int.cast_one]⟩
  map_one' := Subtype.ext (map_one split)
  map_mul' x y := Subtype.ext (map_mul split x.val.val y.val.val)

/-- The represented congruence group acts faithfully in the real matrix model. -/
theorem gammaSL_injective (d : ℕ) : Function.Injective (gammaSL d) := by
  intro x y h
  exact Subtype.ext (Units.ext (split_injective (congrArg Subtype.val h)))

/-- The four coordinates of the basis matrices after multiplication on the right by `g`. -/
noncomputable def rightMatrix (g : Mat) : Matrix (Fin 4) (Fin 4) ℝ :=
  let t := Real.sqrt 2
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![a,t*a,3*c,3*t*c; b,t*b,3*d,3*t*d;
     c,-t*c,a,-t*a; d,-t*d,b,-t*b]

/-- The covolume determinant of the four integral quaternion basis matrices after translation. -/
theorem det_rightMatrix (g : Mat) : (rightMatrix g).det = 24 * g.det^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    show ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 by decide,
    show ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 by decide]
  simp [rightMatrix]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Multiplying an integral quaternion matrix on the right by `g` in row-major coordinates. -/
theorem rightMatrix_coordinates (g : Mat) (x : Order) :
    (rightMatrix g).mulVec ![(x.re:ℝ),x.imI,x.imJ,x.imK] =
      ![(split x*g) 0 0, (split x*g) 0 1, (split x*g) 1 0, (split x*g) 1 1] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      split, rightMatrix] <;> ring

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckRoutingWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The imaginary residue module in the congruence tower. -/
abbrev Layer := ZMod 7 × ZMod 7 × ZMod 7

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMinkowski
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix MeasureTheory MeasureTheory.Measure Set

/-- For every determinant-one matrix a nonzero integral quaternion translates into the cube
of radius three. This is the bounded-set assertion on page 15 of the manuscript. -/
theorem exists_bounded_translate (g : Mat) (hg : g.det = 1) :
    ∃ x : Order, x ≠ 0 ∧ ∀ i j, |(split x*g) i j| ≤ 3 := by
  classical
  let b := Pi.basisFun ℝ (Fin 4)
  let A := (rightMatrix g).toLin'
  let box := Icc (fun _ : Fin 4 => (-3 : ℝ)) (fun _ => 3)
  have hdet : A.det = 24 := by simp [A, LinearMap.det_toLin', det_rightMatrix,hg]
  have hD : volume (ZSpan.fundamentalDomain b) ≤ 1 := by
    calc
      _ ≤ volume (Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 1)) := by
        apply measure_mono
        intro v hv
        have h (i : Fin 4) : 0 ≤ v i ∧ v i < 1 := hv i
        exact ⟨fun i => (h i).1,fun i => (h i).2.le⟩
      _ = 1 := by simp [Real.volume_Icc_pi]
  have hbox : volume box = 1296 := by norm_num [box,Real.volume_Icc_pi,Fin.prod_univ_four]
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      volume (A ⁻¹' box) := by
    rw [Measure.addHaar_preimage_linearMap volume (hdet ▸ by norm_num),hdet,hbox]
    apply lt_of_le_of_lt (mul_le_mul_left hD _)
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num [Module.finrank_pi, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  have hs : ∀ x ∈ A ⁻¹' box, -x ∈ A ⁻¹' box := by
    intro x hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A x ∧ A x ≤ (fun _ => 3) at hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A (-x) ∧ A (-x) ≤ (fun _ => 3)
    rw [map_neg]
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hc : Convex ℝ (A ⁻¹' box) := (convex_Icc _ _).linear_preimage A
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hvol
  have hz (i : Fin 4) : ∃ z : ℤ, (z : ℝ) = v.val i :=
    ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mp v.property i
  choose f hf using hz
  let x : Order := ⟨f 0,f 1,f 2,f 3⟩
  have he : ![(x.re:ℝ),x.imI,x.imJ,x.imK] = v.val := by
    funext i; fin_cases i <;> exact hf _
  refine ⟨x,?_,?_⟩
  · intro hx
    apply hv
    apply Subtype.ext
    rw [← he,hx]
    funext i; fin_cases i <;> simp
  · have hcoord := rightMatrix_coordinates g x
    rw [he] at hcoord
    change A v.val ∈ box at hin
    change (rightMatrix g).mulVec v.val ∈ box at hin
    rw [hcoord] at hin
    intro i j
    fin_cases i <;> fin_cases j
    · exact abs_le.mpr ⟨hin.1 0,hin.2 0⟩
    · exact abs_le.mpr ⟨hin.1 1,hin.2 1⟩
    · exact abs_le.mpr ⟨hin.1 2,hin.2 2⟩
    · exact abs_le.mpr ⟨hin.1 3,hin.2 3⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Four quaternion coordinates modulo the level modulus. -/
abbrev Address (l : ℕ) := QuaternionAlgebra (ZMod (7^l)) 2 0 3

/-- Reduction of all four integral coordinates is a ring homomorphism. -/
def reduce (l : ℕ) : Order →+* Address l where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    ext <;> simp [QuaternionAlgebra.mk_mul_mk]
    ring

theorem reduce_sub_one (l : ℕ) (x : Order) :
    reduce l x = 1 ↔ ∃ y : Order, x = atDepth l y := by
  constructor
  · intro h
    have hn : reduce l (x-1) = 0 := by simp [map_sub,h]
    let v := x-1
    have div (f : Order → ℤ) (h : ((f v : ℤ) : ZMod (7^l)) = 0) : (7:ℤ)^l ∣ f v := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (f v) (7^l)).mp h
    obtain ⟨a,ha⟩ := div QuaternionAlgebra.re (congrArg QuaternionAlgebra.re hn)
    obtain ⟨b,hb⟩ := div QuaternionAlgebra.imI (congrArg QuaternionAlgebra.imI hn)
    obtain ⟨c,hc⟩ := div QuaternionAlgebra.imJ (congrArg QuaternionAlgebra.imJ hn)
    obtain ⟨d,hd⟩ := div QuaternionAlgebra.imK (congrArg QuaternionAlgebra.imK hn)
    let y : Order := ⟨a,b,c,d⟩
    have he : v = (7:ℤ)^l • y := QuaternionAlgebra.ext ha hb hc hd
    exact ⟨y, by change x = 1 + (7:ℤ)^l • y; rw [← he]; dsimp [v]; abel⟩
  · rintro ⟨y,rfl⟩
    have hz : (((7:ℤ)^l : ℤ) : ZMod (7^l)) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp)
    rw [atDepth, map_add, map_one]
    suffices h : reduce l ((7:ℤ)^l • y) = 0 by rw [h,add_zero]
    ext <;> change (((7:ℤ)^l * _ : ℤ) : ZMod (7^l)) = 0 <;> rw [Int.cast_mul,hz,zero_mul]

/-- Modular multiplication acts on tile addresses, taking a norm-one
quaternion to a unit in the residue ring. -/
def addressHom (l : ℕ) : gamma 1 →* (Address l)ˣ :=
  (Units.map (reduce l).toMonoidHom).comp (gamma 1).subtype

/-- Two words have the same four-residue address precisely when they have
the same endpoint in the deck quotient. -/
theorem addressHom_ker (l : ℕ) :
    (addressHom l).ker = (gamma l).subgroupOf (gamma 1) := by
  ext x
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change reduce l x.val.val = 1 ↔ norm x.val.val = 1 ∧ ∃ y, x.val.val = atDepth l y
  rw [reduce_sub_one, and_iff_right x.2.1]

/-- The faithful representation of each deck group by modular quaternion units. -/
def deckAddress (l : ℕ) : Deck l →* (Address l)ˣ :=
  QuotientGroup.lift _ (addressHom l) (by rw [addressHom_ker])

/-- The four coordinates uniquely determine the tile. -/
theorem deckAddress_injective (l : ℕ) : Function.Injective (deckAddress l) := by
  intro x y h
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) y
  have he := (addressHom l).eq_iff.mp (show addressHom l a = addressHom l b from h)
  rw [addressHom_ker] at he
  apply (QuotientGroup.mk' _).eq_iff.mpr
  rwa [QuotientGroup.ker_mk']

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckRouting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A fixed lift of a first-layer residue in the image of the leading map. -/
noncomputable def liftFirst (r : (leading 0).range) : gamma 1 :=
  ((leading 0).rangeRestrict_surjective r).choose

/-- A fixed lift of a residue at depth two or three. -/
noncomputable def liftBase (d : Fin 2) (r : Layer) : gamma (d.val+2) :=
  (leading_surj d.val (Multiplicative.ofAdd r)).choose

noncomputable def seeds : Finset Orderˣ := by
  classical
  exact (Finset.univ.image (fun r => (liftFirst r).val)) ∪
    Finset.univ.image (fun p : Fin 2 × Layer => (liftBase p.1 p.2).val)

/-- A symmetric finite subset of the level-one quaternion group, independent
of the depth at which it will be used. -/
noncomputable def routingGenerators : Finset Orderˣ := by
  classical
  exact seeds ∪ seeds.image (·⁻¹)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortPulse
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.StackWords
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

def clear (a : K) : Program K := .loop a (.drop a)
def reverse (a b : K) : Program K := .loop a (.transfer a b)

lemma eval_clear (a : K) (s : Store K) :
    Eval (clear a) s (update s a []) (2*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update s a [] = s := by ext k; by_cases hk : k=a <;> simp_all
    simpa [clear,he,hh] using (Eval.whileNil (p:=Program.drop a) he)
  | cons b l ih =>
    let s₁ := update s a l
    have h₁ : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
    have h₂ := ih s₁ (by simp [s₁])
    have hh : update s₁ a [] = update s a [] := by simp [s₁]
    have h := Eval.whileCons (by simp [he]) h₁ h₂
    convert h using 1 <;> simp_all [clear,s₁,Nat.mul_add,Nat.add_assoc] ; omega

lemma transfer_cons {a b : K} (hab : a ≠ b) (s : Store K) (x : Bool) (l : List Bool)
    (hs : s a = x::l) : transfer a b s = update (update s a l) b (x::s b) := by
  simp [transfer,hs,Ne.symm hab]

lemma eval_reverse {a b : K} (hab : a ≠ b) (s : Store K) :
    Eval (reverse a b) s (update (update s a []) b ((s a).reverse ++ s b))
      (2*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b) = s := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> simp_all
    simpa [reverse,he,hh] using (Eval.whileNil (p:=Program.transfer a b) he)
  | cons x l ih =>
    let s₁ := update (update s a l) b (x::s b)
    have ha : s₁ a = l := by simp [s₁,hab]
    have hb : s₁ b = x::s b := by simp [s₁]
    have h₁ : Eval (Program.transfer a b) s s₁ 1 := by
      simpa [transfer_cons hab s x l he,s₁] using Eval.transfer a b s
    have h₂ := ih s₁ ha
    have hh : update (update s₁ a []) b (l.reverse++s₁ b) =
        update (update s a []) b ((x::l).reverse++s b) := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;>
        simp_all [s₁,List.reverse_cons,List.append_assoc]
    have h := Eval.whileCons (by simp [he]) h₁ h₂
    convert h using 1 <;> simp_all [reverse,Nat.mul_add,Nat.add_assoc] ; omega

/-- Copy a nonempty head to another register without consuming it. -/
def copyHead (a b : K) : Program K := .branch a .skip (.push b false) (.push b true)

lemma eval_copyHead {a b : K} (s : Store K) (x : Bool) (l : List Bool) (hs : s a = x::l) :
    Eval (copyHead a b) s (update s b (x::s b)) 2 := by
  cases x with
  | false => exact Eval.branchFalse hs (Eval.push b false s)
  | true => exact Eval.branchTrue hs (Eval.push b true s)

/-- Two simultaneous reversed copies of a word, consuming the operand. -/
def duplicateReverse (a b c : K) : Program K :=
  .loop a (.seq (.transfer a b) (copyHead b c))

lemma eval_duplicateReverse {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s : Store K) :
    Eval (duplicateReverse a b c) s
      (update (update (update s a []) b ((s a).reverse++s b)) c ((s a).reverse++s c))
      (5*(s a).length+1) := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s a []) b (s b)) c (s c) = s := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkc : k=c <;> simp_all
    simpa [duplicateReverse,he,hh] using
      (Eval.whileNil (p:=Program.seq (.transfer a b) (copyHead b c)) he)
  | cons x l ih =>
    let s₁ := update (update s a l) b (x::s b)
    let s₂ := update s₁ c (x::s c)
    have h₁ : Eval (Program.transfer a b) s s₁ 1 := by
      simpa [transfer_cons hab s x l he,s₁] using Eval.transfer a b s
    have h₂ : Eval (copyHead b c) s₁ s₂ 2 := by
      simpa [s₂,s₁,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] using
        eval_copyHead (a:=b) (b:=c) s₁ x (s b) (by simp [s₁])
    have ha : s₂ a = l := by simp [s₂,s₁,hab,hac,]
    have ht := ih s₂ ha
    have hh : update (update (update s₂ a []) b (l.reverse++s₂ b)) c (l.reverse++s₂ c) =
        update (update (update s a []) b ((x::l).reverse++s b)) c ((x::l).reverse++s c) := by
      ext k
      by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkc : k=c <;>
        simp_all [s₂,s₁,List.reverse_cons,List.append_assoc]
    have h := Eval.whileCons (by simp [he]) (Eval.seq h₁ h₂) ht
    convert h using 1 <;> simp_all [duplicateReverse,Nat.mul_add,Nat.add_assoc] ; omega

/-- Copy an arbitrary binary word, restoring the operand and clearing
temporary storage; all registers have fixed indices. -/
def copy (a b tmp : K) : Program K :=
  .seq (clear b) (.seq (clear tmp) (.seq (reverse a tmp) (duplicateReverse tmp a b)))

lemma eval_copy {a b tmp : K} (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (s : Store K) :
    Eval (copy a b tmp) s (update (update s b (s a)) tmp [])
      (7*(s a).length+2*(s b).length+2*(s tmp).length+7) := by
  let s₁ := update s b []
  let s₂ := update s₁ tmp []
  let s₃ := update (update s₂ a []) tmp ((s₂ a).reverse++s₂ tmp)
  have h₁ := eval_clear b s
  have h₂ := eval_clear tmp s₁
  have h₃ := eval_reverse hat s₂
  have h₄ := eval_duplicateReverse (Ne.symm hat) (Ne.symm hbt) hab s₃
  have h := Eval.seq h₁ (Eval.seq h₂ (Eval.seq h₃ h₄))
  have hh : update (update (update s₃ tmp []) a ((s₃ tmp).reverse++s₃ a)) b
        ((s₃ tmp).reverse++s₃ b) = update (update s b (s a)) tmp [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkt : k=tmp <;>
      simp_all [s₃,s₂,s₁]
  change Eval (copy a b tmp) s
    (update (update (update s₃ tmp []) a ((s₃ tmp).reverse++s₃ a)) b
        ((s₃ tmp).reverse++s₃ b)) _ at h
  rw [hh] at h
  convert h using 1
  simp [s₃,s₂,s₁,hab,hat,Ne.symm hbt]
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

/-- Little-endian binary words; zero has the empty word. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | b::l => (if b then 1 else 0)+2*wordValue l

def incrementWord : List Bool → List Bool
  | [] => [true]
  | false::l => true::l
  | true::l => false::incrementWord l

@[simp] theorem incrementWord_value (l : List Bool) : wordValue (incrementWord l) = wordValue l+1 := by
  induction l with
  | nil => simp [incrementWord,wordValue]
  | cons b l ih => cases b <;> simp [incrementWord,wordValue,ih] <;> omega

def carrySplit : List Bool → ℕ × List Bool
  | [] => (0,[true])
  | false::l => (0,true::l)
  | true::l => let r := carrySplit l; (r.1+1,r.2)

theorem carrySplit_spec (l : List Bool) :
    incrementWord l = List.replicate (carrySplit l).1 false ++ (carrySplit l).2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => rfl
    | true => simp [incrementWord,carrySplit,List.replicate_succ,ih]

theorem carrySplit_length (l : List Bool) : (carrySplit l).1 ≤ l.length := by
  induction l with
  | nil => simp [carrySplit]
  | cons b l ih => cases b <;> simp [carrySplit] ; omega

theorem incrementWord_length (l : List Bool) : (incrementWord l).length ≤ l.length+1 := by
  induction l with
  | nil => simp [incrementWord]
  | cons b l ih => cases b <;> simp [incrementWord] ; omega

def incrementBody (a tmp flag : K) : Program K := .branch a
  (.seq (.push a true) (clear flag))
  (.seq (.drop a) (.seq (.push a true) (clear flag)))
  (.seq (.drop a) (.push tmp false))

def incrementLoop (a tmp flag : K) : Program K := .loop flag (incrementBody a tmp flag)

lemma eval_incrementLoop {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) (hf : s flag = [true]) :
    ∃ t ≤ 5*(s a).length+10, Eval (incrementLoop a tmp flag) s
      (update (update (update s a (carrySplit (s a)).2) tmp
        (List.replicate (carrySplit (s a)).1 false ++ s tmp)) flag []) t := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    let s₁ := update s a [true]
    have hf₁ : s₁ flag = [true] := by simp [s₁,Ne.symm haf,hf]
    have hclear : Eval (clear flag) s₁ (update s₁ flag []) 3 := by
      simpa [hf₁] using eval_clear flag s₁
    have hpush : Eval (Program.push a true) s s₁ 1 := by
      simpa [s₁,he] using Eval.push a true s
    have hb : Eval (incrementBody a tmp flag) s (update s₁ flag []) 6 :=
      Eval.branchNone he (Eval.seq hpush hclear)
    have halt : Eval (incrementLoop a tmp flag) (update s₁ flag []) (update s₁ flag []) 1 :=
      Eval.whileNil (by simp)
    have h := Eval.whileCons (by simp [hf]) hb halt
    have hh : update (update (update s a [true]) tmp (s tmp)) flag [] = update s₁ flag [] := by
      ext k
      by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;> simp_all [s₁]
    refine ⟨8,by simp,?_⟩
    simpa [incrementLoop,he,carrySplit,hh] using h
  | cons b l ih =>
    cases b with
    | false =>
      let s₁ := update s a l
      let s₂ := update s₁ a (true::l)
      have hf₂ : s₂ flag = [true] := by simp [s₂,s₁,Ne.symm haf,hf]
      have hclear : Eval (clear flag) s₂ (update s₂ flag []) 3 := by
        simpa [hf₂] using eval_clear flag s₂
      have hdrop : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hpush : Eval (Program.push a true) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push a true s₁
      have hb : Eval (incrementBody a tmp flag) s (update s₂ flag []) 8 :=
        Eval.branchFalse he (Eval.seq hdrop (Eval.seq hpush hclear))
      have halt : Eval (incrementLoop a tmp flag) (update s₂ flag []) (update s₂ flag []) 1 :=
        Eval.whileNil (by simp)
      have h := Eval.whileCons (by simp [hf]) hb halt
      have hh : update (update (update s a (true::l)) tmp (s tmp)) flag [] = update s₂ flag [] := by
        ext k
        by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;> simp_all [s₂,s₁]
      refine ⟨10,by simp,?_⟩
      simpa [incrementLoop,he,carrySplit,hh] using h
    | true =>
      let s₁ := update s a l
      let s₂ := update s₁ tmp (false::s tmp)
      have ha₂ : s₂ a = l := by simp [s₂,s₁,hat]
      have hf₂ : s₂ flag = [true] := by simp [s₂,s₁,Ne.symm haf,Ne.symm htf,hf]
      have hdrop : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hpush : Eval (Program.push tmp false) s₁ s₂ 1 := by simpa [s₂,s₁,Ne.symm hat] using Eval.push tmp false s₁
      have hb : Eval (incrementBody a tmp flag) s s₂ 4 :=
        Eval.branchTrue he (Eval.seq hdrop hpush)
      obtain ⟨t,ht,hev⟩ := ih s₂ hf₂ ha₂
      have h := Eval.whileCons (by simp [hf]) hb hev
      have hh :
        update (update (update s₂ a (carrySplit l).2) tmp
          (List.replicate (carrySplit l).1 false++s₂ tmp)) flag [] =
        update (update (update s a (carrySplit l).2) tmp
          (List.replicate ((carrySplit l).1+1) false++s tmp)) flag [] := by
        ext k
        by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
          simp_all [s₂,s₁,List.replicate_add,List.append_assoc]
      refine ⟨5+t,by simp only [List.length_cons] at *; omega,?_⟩
      simpa only [incrementLoop,ha₂,carrySplit,hh] using h

def increment (a tmp flag : K) : Program K :=
  .seq (clear tmp) (.seq (clear flag) (.seq (.push flag true)
    (.seq (incrementLoop a tmp flag) (reverse tmp a))))

lemma eval_increment {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ 7*(s a).length+2*(s tmp).length+2*(s flag).length+18,
      Eval (increment a tmp flag) s
        (update (update (update s a (incrementWord (s a))) tmp []) flag []) t := by
  let s₁ := update s tmp []
  let s₂ := update s₁ flag []
  let s₃ := update s₂ flag [true]
  have ha₃ : s₃ a = s a := by simp [s₃,s₂,s₁,hat,haf]
  have ht₃ : s₃ tmp = [] := by simp [s₃,s₂,s₁,htf]
  obtain ⟨t,ht,hloop⟩ := eval_incrementLoop hat haf htf s₃ (by simp [s₃])
  let s₄ := update (update (update s₃ a (carrySplit (s a)).2) tmp
        (List.replicate (carrySplit (s a)).1 false)) flag []
  change Eval (incrementLoop a tmp flag) s₃ _ t at hloop
  have hloop' : Eval (incrementLoop a tmp flag) s₃ s₄ t := by
    simpa [ha₃,ht₃,s₄] using hloop
  have h₁ := eval_clear tmp s
  have h₂ := eval_clear flag s₁
  have hp : Eval (Program.push flag true) s₂ s₃ 1 := by simpa [s₂,s₃] using Eval.push flag true s₂
  have hrev := eval_reverse (Ne.symm hat) s₄
  have h := Eval.seq h₁ (Eval.seq h₂ (Eval.seq hp (Eval.seq hloop' hrev)))
  have hfinal : update (update s₄ tmp []) a ((s₄ tmp).reverse++s₄ a) =
      update (update (update s a (incrementWord (s a))) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₄,s₃,s₂,s₁,carrySplit_spec]
  rw [hfinal] at h
  refine ⟨_,?_,h⟩
  have hc := carrySplit_length (s a)
  simp only [ha₃] at ht
  simp [s₄,s₃,s₂,s₁,htf,Ne.symm htf]
  omega

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinaryAddition
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_head_tail (l : List Bool) :
    wordValue l = (if l.headD false then 1 else 0)+2*wordValue l.tail := by
  cases l with
  | nil => rfl
  | cons b l => rfl

/-- Grade-school addition, scanning the second operand one bit at a time.
The first operand is shifted after adding the incoming low bit. -/
def addWord : List Bool → List Bool → List Bool
  | a, [] => a
  | a, false::b => a.headD false :: addWord a.tail b
  | a, true::b => (incrementWord a).headD false :: addWord (incrementWord a).tail b

@[simp] theorem addWord_value (a b : List Bool) :
    wordValue (addWord a b) = wordValue a + wordValue b := by
  induction b generalizing a with
  | nil => simp [addWord,wordValue]
  | cons x b ih =>
    cases x with
    | false =>
      simp only [addWord,wordValue,Bool.false_eq_true,↓reduceIte,zero_add,ih]
      rw [wordValue_head_tail a]
      omega
    | true =>
      simp only [addWord,wordValue,↓reduceIte,ih]
      have hh := wordValue_head_tail (incrementWord a)
      rw [incrementWord_value] at hh
      omega

lemma incrementWord_tail_length (a : List Bool) : (incrementWord a).tail.length ≤ a.length := by
  have hh := incrementWord_length a
  rw [List.length_tail]
  omega

lemma addWord_length (a b : List Bool) : (addWord a b).length ≤ a.length+b.length := by
  induction b generalizing a with
  | nil => simp [addWord]
  | cons x b ih =>
    cases x with
    | false =>
      have hh := ih a.tail
      simp only [addWord,List.length_cons]
      have ht : a.tail.length ≤ a.length := by simp
      omega
    | true =>
      have hh := ih (incrementWord a).tail
      have ht := incrementWord_tail_length a
      simp only [addWord,List.length_cons]
      omega

/-- Emits one least-significant bit, supplying zero for an exhausted operand. -/
def emitLow (a out : K) : Program K :=
  .branch a (.push out false) (.transfer a out) (.transfer a out)

lemma eval_emitLow {a out : K} (hao : a ≠ out) (s : Store K) :
    Eval (emitLow a out) s
      (update (update s a (s a).tail) out ((s a).headD false::s out)) 2 := by
  cases he : s a with
  | nil =>
    have hh : update (update s a (s a).tail) out ((s a).headD false::s out) =
        update s out (false::s out) := by
      ext k; by_cases hka : k=a <;> by_cases hko : k=out <;> simp_all
    simp only [he] at hh
    rw [hh]
    exact Eval.branchNone he (Eval.push out false s)
  | cons x xs =>
    have ht := Eval.transfer a out s
    simp only [transfer,he,Function.update_of_ne (Ne.symm hao)] at ht
    cases x with
    | false => simpa [emitLow,he] using Eval.branchFalse he ht
    | true => simpa [emitLow,he] using Eval.branchTrue he ht

/-- Output invariant for the single pass: a reversed low part is on `out`. -/
def addSplit : List Bool → List Bool → List Bool × List Bool
  | a, [] => ([],a)
  | a, false::b =>
    let r := addSplit a.tail b
    (a.headD false::r.1,r.2)
  | a, true::b =>
    let r := addSplit (incrementWord a).tail b
    ((incrementWord a).headD false::r.1,r.2)

lemma addSplit_spec (a b : List Bool) : (addSplit a b).1++(addSplit a b).2 = addWord a b := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => cases x <;> simp [addSplit,addWord,ih]

lemma addSplit_first_length (a b : List Bool) : (addSplit a b).1.length = b.length := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih => cases x <;> simp [addSplit,ih]

def addBody (a b out tmp flag : K) : Program K :=
  .branch b .skip (.seq (.drop b) (emitLow a out))
    (.seq (.drop b) (.seq (increment a tmp flag) (emitLow a out)))

def addLoop (a b out tmp flag : K) : Program K := .loop b (addBody a b out tmp flag)

lemma eval_addLoop {a b out tmp flag : K}
    (hab : a ≠ b) (hao : a ≠ out) (hat : a ≠ tmp) (haf : a ≠ flag)
    (hbo : b ≠ out) (hbt : b ≠ tmp) (hbf : b ≠ flag)
    (hot : out ≠ tmp) (hof : out ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) (ht : s tmp = []) (hf : s flag = []) :
    ∃ t ≤ (s b).length*(7*(s a).length+25)+1,
      Eval (addLoop a b out tmp flag) s
        (update (update (update s a (addSplit (s a) (s b)).2) b []) out
          ((addSplit (s a) (s b)).1.reverse++s out)) t := by
  generalize he : s b = l
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s a (s a)) b []) out (s out) = s := by
      ext k; by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;> simp_all
    refine ⟨1,by simp,?_⟩
    change Eval (addLoop a b out tmp flag) s
      (update (update (update s a (s a)) b []) out (s out)) 1
    rw [hh]
    exact Eval.whileNil he
  | cons x l ih =>
    let s₁ := update s b l
    have hdrop : Eval (Program.drop b) s s₁ 1 := by simpa [s₁,he] using Eval.drop b s
    cases x with
    | false =>
      let s₂ := update (update s₁ a (s a).tail) out ((s a).headD false::s out)
      have hh : Eval (emitLow a out) s₁ s₂ 2 := by
        simpa [s₂,s₁,hab,Ne.symm hbo] using eval_emitLow hao s₁
      have hb : Eval (addBody a b out tmp flag) s s₂ 5 :=
        Eval.branchFalse he (Eval.seq hdrop hh)
      have hta : s₂ a = (s a).tail := by simp [s₂,hao]
      have htb : s₂ b = l := by simp [s₂,s₁,hbo,Ne.symm hab]
      have htt : s₂ tmp = [] := by simp [s₂,s₁,Ne.symm hot,Ne.symm hat,Ne.symm hbt,ht]
      have htf' : s₂ flag = [] := by simp [s₂,s₁,Ne.symm hof,Ne.symm haf,Ne.symm hbf,hf]
      obtain ⟨t,htime,hloop⟩ := ih s₂ htt htf' htb
      have h := Eval.whileCons (by simp [he]) hb hloop
      have hfinal :
        update (update (update s₂ a (addSplit (s₂ a) (s₂ b)).2) b []) out
          ((addSplit (s₂ a) (s₂ b)).1.reverse++s₂ out) =
        update (update (update s a (addSplit (s a) (false::l)).2) b []) out
          ((addSplit (s a) (false::l)).1.reverse++s out) := by
        ext k
        by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
          simp_all [s₂,s₁,addSplit,List.append_assoc]
      simp only [htb] at hfinal
      rw [hfinal] at h
      refine ⟨6+t,?_,by simpa [addLoop,he] using h⟩
      simp only [hta] at htime
      have hlen : (s a).tail.length ≤ (s a).length := by simp
      have hmul := Nat.mul_le_mul_left l.length (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hlen) 25)
      simp only [List.length_cons]
      nlinarith
    | true =>
      obtain ⟨u,hu,hinc⟩ := eval_increment hat haf htf s₁
      let s₂ := update (update (update s₁ a (incrementWord (s a))) tmp []) flag []
      have hii : Eval (increment a tmp flag) s₁ s₂ u := by simpa [s₂,s₁,hab] using hinc
      let s₃ := update (update s₂ a (incrementWord (s a)).tail) out
        ((incrementWord (s a)).headD false::s out)
      have hh : Eval (emitLow a out) s₂ s₃ 2 := by
        simpa [s₃,s₂,s₁,hat,haf,Ne.symm hao,Ne.symm hbo,hot,hof] using eval_emitLow hao s₂
      have hb : Eval (addBody a b out tmp flag) s s₃ (6+u) := by
        simpa [addBody,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (Eval.branchTrue he (Eval.seq hdrop (Eval.seq hii hh)))
      have hta : s₃ a = (incrementWord (s a)).tail := by simp [s₃,hao]
      have htb : s₃ b = l := by simp [s₃,s₂,s₁,hbo,hbt,hbf,Ne.symm hab]
      have htt : s₃ tmp = [] := by simp [s₃,s₂,Ne.symm hot,Ne.symm hat,htf]
      have htf' : s₃ flag = [] := by simp [s₃,s₂,Ne.symm hof,Ne.symm haf]
      obtain ⟨t,htime,hloop⟩ := ih s₃ htt htf' htb
      have h := Eval.whileCons (by simp [he]) hb hloop
      have hfinal :
        update (update (update s₃ a (addSplit (s₃ a) (s₃ b)).2) b []) out
          ((addSplit (s₃ a) (s₃ b)).1.reverse++s₃ out) =
        update (update (update s a (addSplit (s a) (true::l)).2) b []) out
          ((addSplit (s a) (true::l)).1.reverse++s out) := by
        ext k
        by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
        by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
          simp_all [s₃,s₂,s₁,addSplit,List.append_assoc]
      simp only [htb] at hfinal
      rw [hfinal] at h
      refine ⟨7+u+t,?_,by simpa [addLoop,he,←Nat.add_assoc] using h⟩
      simp only [hta] at htime
      have hlen := incrementWord_tail_length (s a)
      have hmul := Nat.mul_le_mul_left l.length (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hlen) 25)
      simp [s₁,hab,Ne.symm hbt,Ne.symm hbf,ht,hf] at hu
      simp only [List.length_cons]
      nlinarith

/-- Destructive binary addition. The second operand and all scratch words are
cleared; the first register holds the exact sum. -/
def add (a b out tmp flag : K) : Program K :=
  .seq (clear out) (.seq (clear tmp) (.seq (clear flag)
    (.seq (addLoop a b out tmp flag) (reverse out a))))

lemma eval_add {a b out tmp flag : K}
    (hab : a ≠ b) (hao : a ≠ out) (hat : a ≠ tmp) (haf : a ≠ flag)
    (hbo : b ≠ out) (hbt : b ≠ tmp) (hbf : b ≠ flag)
    (hot : out ≠ tmp) (hof : out ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ (s b).length*(7*(s a).length+27)+
        2*(s out).length+2*(s tmp).length+2*(s flag).length+9,
      Eval (add a b out tmp flag) s
        (update (update (update (update (update s a (addWord (s a) (s b))) b []) out []) tmp []) flag []) t := by
  let s₁ := update s out []
  let s₂ := update s₁ tmp []
  let s₃ := update s₂ flag []
  have ha₃ : s₃ a = s a := by simp [s₃,s₂,s₁,hao,hat,haf]
  have hb₃ : s₃ b = s b := by simp [s₃,s₂,s₁,hbo,hbt,hbf]
  have ho₃ : s₃ out = [] := by simp [s₃,s₂,s₁,hot,hof]
  obtain ⟨t,ht,hloop⟩ := eval_addLoop hab hao hat haf hbo hbt hbf hot hof htf s₃
    (by simp [s₃,s₂,htf]) (by simp [s₃])
  let s₄ := update (update (update s₃ a (addSplit (s a) (s b)).2) b []) out
      (addSplit (s a) (s b)).1.reverse
  have hlo : Eval (addLoop a b out tmp flag) s₃ s₄ t := by
    simpa [s₄,ha₃,hb₃,ho₃] using hloop
  have hrev := eval_reverse (Ne.symm hao) s₄
  have h := Eval.seq (eval_clear out s) (Eval.seq (eval_clear tmp s₁)
    (Eval.seq (eval_clear flag s₂) (Eval.seq hlo hrev)))
  have hfinal : update (update s₄ out []) a ((s₄ out).reverse++s₄ a) =
      update (update (update (update (update s a (addWord (s a) (s b))) b []) out []) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hko : k=out <;>
    by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₄,s₃,s₂,s₁,addSplit_spec]
  rw [hfinal] at h
  refine ⟨_,?_,h⟩
  rw [ha₃,hb₃] at ht
  simp [s₄,s₃,s₂,s₁,Ne.symm hot,Ne.symm hof,Ne.symm htf,addSplit_first_length]
  nlinarith

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinaryMultiply
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_append (a b : List Bool) :
    wordValue (a++b) = wordValue a + 2^a.length * wordValue b := by
  induction a with
  | nil => simp [wordValue]
  | cons x a ih => simp [wordValue,ih,pow_succ]; ring

/-- Removes the high zero bits of a most-significant-first word. -/
def trimMSD : List Bool → List Bool
  | [] => []
  | false::l => trimMSD l
  | true::l => true::l

lemma trimMSD_length (l : List Bool) : (trimMSD l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [trimMSD] ; omega

lemma trimMSD_reverse_value (l : List Bool) :
    wordValue (trimMSD l).reverse = wordValue l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [trimMSD,List.reverse_cons,wordValue_append,wordValue,ih]

def Canonical (l : List Bool) : Prop := l = [] ∨ ∃ w, l = w++[true]

lemma canonical_tail {b : Bool} {l : List Bool} (h : Canonical (b::l)) : Canonical l := by
  obtain h | ⟨w,hw⟩ := h
  · contradiction
  · cases w with
    | nil => simp only [List.nil_append,List.cons.injEq] at hw; exact Or.inl hw.2
    | cons x w =>
      simp only [List.cons_append,List.cons.injEq] at hw
      exact Or.inr ⟨w,hw.2⟩

lemma canonical_single {b : Bool} (h : Canonical [b]) : b = true := by
  obtain h | ⟨w,hw⟩ := h
  · contradiction
  · cases w with
    | nil => simpa using hw
    | cons a w =>
      have hl := congrArg List.length hw
      simp only [List.length_cons,List.length_append] at hl
      omega

lemma bits_wordValue (l : List Bool) (h : Canonical l) : (wordValue l).bits = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have htail := ih (canonical_tail h)
    have hz : wordValue l = 0 → b = true := by
      intro hh
      have hl : l = [] := by simpa [hh] using htail.symm
      subst l
      exact canonical_single h
    have he : wordValue (b::l) = Nat.bit b (wordValue l) := by
      cases b <;> simp [wordValue,Nat.bit] ; omega
    rw [he,Nat.bits_append_bit _ _ hz,htail]

lemma canonical_trim_reverse (l : List Bool) : Canonical (trimMSD l).reverse := by
  induction l with
  | nil => exact Or.inl rfl
  | cons b l ih =>
    cases b with
    | false => exact ih
    | true => exact Or.inr ⟨l.reverse,by simp [trimMSD]⟩

def normalizeWord (l : List Bool) : List Bool := (trimMSD l.reverse).reverse

@[simp] theorem normalizeWord_value (l : List Bool) : wordValue (normalizeWord l) = wordValue l := by
  simpa [normalizeWord] using trimMSD_reverse_value l.reverse

@[simp] theorem normalizeWord_eq_bits (l : List Bool) : normalizeWord l = (wordValue l).bits := by
  rw [← normalizeWord_value l]
  exact (bits_wordValue _ (canonical_trim_reverse l.reverse)).symm

lemma normalizeWord_length (l : List Bool) : (normalizeWord l).length = (wordValue l).size := by
  rw [normalizeWord_eq_bits,Nat.size_eq_bits_len]

def trimBody (a flag : K) : Program K := .branch a (clear flag) (.drop a) (clear flag)
def trimLoop (a flag : K) : Program K := .loop flag (trimBody a flag)

lemma eval_trimLoop {a flag : K} (haf : a ≠ flag) (s : Store K) (hf : s flag = [true]) :
    ∃ t ≤ 3*(s a).length+6,
      Eval (trimLoop a flag) s (update (update s a (trimMSD (s a))) flag []) t := by
  generalize he : s a = l
  induction l generalizing s with
  | nil =>
    have hh : update (update s a []) flag [] = update s flag [] := by
      ext k; by_cases hka : k=a <;> by_cases hkf : k=flag <;> simp_all
    have hc : Eval (clear flag) s (update s flag []) 3 := by simpa [hf] using eval_clear flag s
    have hb : Eval (trimBody a flag) s (update s flag []) 4 := Eval.branchNone he hc
    have halt : Eval (trimLoop a flag) (update s flag []) (update s flag []) 1 := Eval.whileNil (by simp)
    refine ⟨6,by simp,?_⟩
    simpa [trimLoop,he,trimMSD,hh] using Eval.whileCons (by simp [hf]) hb halt
  | cons b l ih =>
    cases b with
    | false =>
      let s₁ := update s a l
      have hh : s₁ flag = [true] := by simp [s₁,Ne.symm haf,hf]
      obtain ⟨t,ht,hloop⟩ := ih s₁ hh (by simp [s₁])
      have hd : Eval (Program.drop a) s s₁ 1 := by simpa [s₁,he] using Eval.drop a s
      have hb : Eval (trimBody a flag) s s₁ 2 := Eval.branchFalse he hd
      have h := Eval.whileCons (by simp [hf]) hb hloop
      refine ⟨3+t,by simp only [List.length_cons]; omega,?_⟩
      simpa [trimLoop,trimMSD,s₁] using h
    | true =>
      have hh : update (update s a (true::l)) flag [] = update s flag [] := by
        ext k; by_cases hka : k=a <;> by_cases hkf : k=flag <;> simp_all
      have hc : Eval (clear flag) s (update s flag []) 3 := by simpa [hf] using eval_clear flag s
      have hb : Eval (trimBody a flag) s (update s flag []) 4 := Eval.branchTrue he hc
      have halt : Eval (trimLoop a flag) (update s flag []) (update s flag []) 1 := Eval.whileNil (by simp)
      refine ⟨6,by simp,?_⟩
      simpa [trimLoop,trimMSD,hh] using Eval.whileCons (by simp [hf]) hb halt

def normalize (a tmp flag : K) : Program K :=
  .seq (clear tmp) (.seq (clear flag) (.seq (.push flag true)
    (.seq (reverse a tmp) (.seq (trimLoop tmp flag) (reverse tmp a)))))

lemma eval_normalize {a tmp flag : K} (hat : a ≠ tmp) (haf : a ≠ flag) (htf : tmp ≠ flag)
    (s : Store K) :
    ∃ t ≤ 7*(s a).length+2*(s tmp).length+2*(s flag).length+16,
      Eval (normalize a tmp flag) s
        (update (update (update s a (normalizeWord (s a))) tmp []) flag []) t := by
  let s₁ := update s tmp []
  let s₂ := update s₁ flag []
  let s₃ := update s₂ flag [true]
  let s₄ := update (update s₃ a []) tmp (s a).reverse
  have hr : Eval (reverse a tmp) s₃ s₄ (2*(s a).length+1) := by
    simpa [s₄,s₃,s₂,s₁,hat,haf,htf] using eval_reverse hat s₃
  obtain ⟨t,ht,htrim⟩ := eval_trimLoop htf s₄ (by simp [s₄,s₃,Ne.symm htf,Ne.symm haf])
  let s₅ := update (update s₄ tmp (trimMSD (s a).reverse)) flag []
  have htr : Eval (trimLoop tmp flag) s₄ s₅ t := by simpa [s₅,s₄] using htrim
  have hp : Eval (Program.push flag true) s₂ s₃ 1 := by simpa [s₃,s₂] using Eval.push flag true s₂
  have h := Eval.seq (eval_clear tmp s) (Eval.seq (eval_clear flag s₁)
    (Eval.seq hp (Eval.seq hr (Eval.seq htr (eval_reverse (Ne.symm hat) s₅)))))
  have heq : update (update s₅ tmp []) a ((s₅ tmp).reverse++s₅ a) =
      update (update (update s a (normalizeWord (s a))) tmp []) flag [] := by
    ext k
    by_cases hka : k=a <;> by_cases hkt : k=tmp <;> by_cases hkf : k=flag <;>
      simp_all [s₅,s₄,s₃,s₂,s₁,normalizeWord]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hl := trimMSD_length (s a).reverse
  simp [s₄] at ht
  simp [s₅,s₄,s₃,s₂,s₁,htf,Ne.symm htf]
  simp only [List.length_reverse] at hl
  omega

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinarySubtract
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Shift-and-add on explicit little-endian words. -/
def mulAccWord : List Bool → List Bool → List Bool → List Bool
  | _a, [], c => c
  | a, false::b, c => mulAccWord (false::a) b c
  | a, true::b, c => mulAccWord (false::a) b (addWord c a)

@[simp] theorem mulAccWord_value (a b c : List Bool) :
    wordValue (mulAccWord a b c) = wordValue c + wordValue a*wordValue b := by
  induction b generalizing a c with
  | nil => simp [mulAccWord,wordValue]
  | cons x b ih => cases x <;> simp [mulAccWord,wordValue,ih,addWord_value] <;> ring

lemma mulAccWord_length (a b c : List Bool) :
    (mulAccWord a b c).length ≤ c.length+b.length*(a.length+b.length) := by
  induction b generalizing a c with
  | nil => simp [mulAccWord]
  | cons x b ih =>
    cases x with
    | false =>
      have h := ih (false::a) c
      simp only [mulAccWord,List.length_cons] at *
      nlinarith
    | true =>
      have h := ih (false::a) (addWord c a)
      have hh := addWord_length c a
      simp only [mulAccWord,List.length_cons] at *
      nlinarith

/-- Registers: 0 multiplicand, 1 multiplier, 2 accumulator,
3 copied addend, 4/5/6 addition scratch, 7 copy scratch. -/
def mulBody : Program (Fin 8) := .branch 1 .skip
  (.seq (.drop 1) (.push 0 false))
  (.seq (.drop 1) (.seq (copy 0 3 7) (.seq (add 2 3 4 5 6) (.push 0 false))))

def mulLoop : Program (Fin 8) := .loop 1 mulBody

lemma eval_mulLoop (s : Store (Fin 8))
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) (A C : ℕ)
    (hA : (s 0).length+(s 1).length ≤ A)
    (hC : (s 2).length+(s 1).length*((s 0).length+(s 1).length) ≤ C) :
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+1,
      Eval mulLoop s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (mulAccWord (s 0) (s 1) (s 2))) t := by
  generalize he : s 1 = l at *
  induction l generalizing s with
  | nil =>
    have hh : update (update (update s 0 (s 0)) 1 []) 2 (s 2) = s := by
      ext k; fin_cases k <;> simp_all
    refine ⟨1,by simp,?_⟩
    change Eval mulLoop s (update (update (update s 0 (s 0)) 1 []) 2 (s 2)) 1
    rw [hh]
    exact Eval.whileNil he
  | cons x l ih =>
    let s₁ := update s 1 l
    have hd : Eval (Program.drop 1) s s₁ 1 := by simpa [s₁,he] using Eval.drop (1 : Fin 8) s
    cases x with
    | false =>
      let s₂ := update s₁ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 8) false s₁
      have hb : Eval mulBody s s₂ 4 := Eval.branchFalse he (Eval.seq hd hp)
      have hf₂ : ∀ k : Fin 8, 3 ≤ k.val → s₂ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₂,s₁]
      have hA₂ : (s₂ 0).length+(s₂ 1).length ≤ A := by simp [s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₂ : (s₂ 2).length+(s₂ 1).length*((s₂ 0).length+(s₂ 1).length) ≤ C := by
        simp [s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₂ hf₂ (by simp [s₂,s₁]) (by simpa [s₂,s₁] using hA₂) (by simpa [s₂,s₁] using hC₂)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₂ 0 (List.replicate l.length false++s₂ 0)) 1 [])
          2 (mulAccWord (s₂ 0) l (s₂ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (false::l) (s 2)) := by
        ext k; fin_cases k <;> simp [s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc]
      rw [heq] at h
      refine ⟨5+t,?_,by simpa [mulLoop] using h⟩
      simp only [List.length_cons]
      nlinarith
    | true =>
      have hc := eval_copy (a := (0 : Fin 8)) (b := 3) (tmp := 7) (by decide) (by decide) (by decide) s₁
      let s₂ := update (update s₁ 3 (s 0)) 7 []
      have hc' : Eval (copy 0 3 7) s₁ s₂ (7*(s 0).length+7) := by
        have h3 := hf 3 (by decide); have h7 := hf 7 (by decide)
        simpa [s₂,s₁,h3,h7] using hc
      obtain ⟨u,hu,ha⟩ := eval_add (a := (2 : Fin 8)) (b := 3) (out := 4) (tmp := 5) (flag := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) s₂
      let s₃ := update (update (update (update (update s₂ 2 (addWord (s 2) (s 0))) 3 []) 4 []) 5 []) 6 []
      have ha' : Eval (add 2 3 4 5 6) s₂ s₃ u := by simpa [s₃,s₂,s₁] using ha
      let s₄ := update s₃ 0 (false::s 0)
      have hp : Eval (Program.push 0 false) s₃ s₄ 1 := by
        simpa [s₄,s₃,s₂,s₁] using Eval.push (0 : Fin 8) false s₃
      have hb : Eval mulBody s s₄ (6+(7*(s 0).length+7)+u) := by
        convert (Eval.branchTrue (p := Program.skip)
          (q := Program.seq (.drop 1) (.push 0 false)) he
          (Eval.seq hd (Eval.seq hc' (Eval.seq ha' hp)))) using 1 <;> first | rfl | omega
      have hf₄ : ∀ k : Fin 8, 3 ≤ k.val → s₄ k = [] := by
        intro k hk; fin_cases k <;> simp_all [s₄,s₃,s₂,s₁]
      have hA₄ : (s₄ 0).length+(s₄ 1).length ≤ A := by simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hA; omega
      have hC₄ : (s₄ 2).length+(s₄ 1).length*((s₄ 0).length+(s₄ 1).length) ≤ C := by
        have hh := addWord_length (s 2) (s 0)
        simp [s₄,s₃,s₂,s₁]; simp only [List.length_cons] at hC
        nlinarith
      obtain ⟨t,ht,hloop⟩ := ih s₄ hf₄ (by simp [s₄,s₃,s₂,s₁]) (by simpa [s₄,s₃,s₂,s₁] using hA₄) (by simpa [s₄,s₃,s₂,s₁] using hC₄)
      have h := Eval.whileCons (by simp [he]) hb hloop
      have heq :
        update (update (update s₄ 0 (List.replicate l.length false++s₄ 0)) 1 [])
          2 (mulAccWord (s₄ 0) l (s₄ 2)) =
        update (update (update s 0 (List.replicate (l.length+1) false++s 0)) 1 [])
          2 (mulAccWord (s 0) (true::l) (s 2)) := by
        have h3 := hf 3 (by decide); have h4 := hf 4 (by decide)
        have h5 := hf 5 (by decide); have h6 := hf 6 (by decide); have h7 := hf 7 (by decide)
        ext k; fin_cases k <;> simp [s₄,s₃,s₂,s₁,mulAccWord,List.replicate_add,List.append_assoc,h3,h4,h5,h6,h7]
      rw [heq] at h
      refine ⟨7+(7*(s 0).length+7)+u+t,?_,by simpa [mulLoop,←Nat.add_assoc] using h⟩
      have ha0 : (s 0).length ≤ A := by simp only [List.length_cons] at hA; omega
      have hc0 : (s 2).length ≤ C := by omega
      have h4 := hf 4 (by decide); have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
      simp [s₂,s₁,h4,h5,h6] at hu
      have hmul := Nat.mul_le_mul ha0 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc0) 34)
      simp only [List.length_cons]
      nlinarith

/-- The normalized multiplication instruction; the accumulator starts at zero.
After execution register 2 is the canonical binary product. -/
def multiply : Program (Fin 8) := .seq mulLoop (normalize 2 5 6)

lemma eval_multiply (s : Store (Fin 8)) (hzero : s 2 = [])
    (hf : ∀ k : Fin 8, 3 ≤ k.val → s k = []) :
    let A := (s 0).length+(s 1).length
    let C := (s 1).length*A
    ∃ t ≤ (s 1).length*(A*(7*C+34)+23)+7*C+18,
      Eval multiply s
        (update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
          2 (wordValue (s 0)*wordValue (s 1)).bits) t := by
  dsimp only
  obtain ⟨t,ht,hloop⟩ := eval_mulLoop s hf ((s 0).length+(s 1).length)
    ((s 1).length*((s 0).length+(s 1).length)) (le_refl _) (by simp [hzero])
  let v := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
    2 (mulAccWord (s 0) (s 1) (s 2))
  obtain ⟨u,hu,hnorm⟩ := eval_normalize (a := (2 : Fin 8)) (tmp := 5) (flag := 6)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hloop hnorm
  have h5 := hf 5 (by decide); have h6 := hf 6 (by decide)
  have heq : update (update (update v 2 (normalizeWord (v 2))) 5 []) 6 [] =
      update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 [])
        2 (wordValue (s 0)*wordValue (s 1)).bits := by
    ext k; fin_cases k <;> simp [v,normalizeWord_eq_bits,mulAccWord_value,hzero,wordValue,h5,h6]
  rw [heq] at h
  refine ⟨1+t+u,?_,h⟩
  have hl := mulAccWord_length (s 0) (s 1) (s 2)
  simp [v,h5,h6,hzero] at hu
  simp [hzero] at hl
  omega

lemma wordValue_lt (l : List Bool) : wordValue l < 2^l.length := by
  induction l with
  | nil => simp [wordValue]
  | cons b l ih => cases b <;> simp [wordValue,pow_succ] <;> omega

lemma product_bits_length (a b : List Bool) :
    (wordValue a * wordValue b).bits.length ≤ a.length+b.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (wordValue_lt a) (wordValue_lt b)

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Boolean full-subtractor gate. -/
def differenceBit (x y c : Bool) : Bool := (x ^^ y) ^^ c
def borrowBit (x y c : Bool) : Bool := ((!x) && (y || c)) || (y && c)
def bitNat (x : Bool) : ℕ := if x then 1 else 0
@[simp] lemma bitNat_false : bitNat false = 0 := rfl
lemma wordValue_bit (x : Bool) (a : List Bool) : wordValue (x::a) = bitNat x+2*wordValue a := rfl
@[simp] lemma wordValue_nil : wordValue [] = 0 := rfl

lemma digit_subtract (x y c : Bool) :
    bitNat x + 2*bitNat (borrowBit x y c) =
      bitNat (differenceBit x y c)+bitNat y+bitNat c := by
  cases x <;> cases y <;> cases c <;> decide

/-- Fixed-width subtraction, returning the overflow borrow. Registers may have
leading zeros. Width is exactly the larger input word length. -/
def subtractWord : List Bool → List Bool → Bool → List Bool × Bool
  | [],[],c => ([],c)
  | x::a,b,c =>
    let u := subtractWord a b.tail (borrowBit x (b.headD false) c)
    (differenceBit x (b.headD false) c :: u.1,u.2)
  | [],y::b,c =>
    let u := subtractWord [] b (borrowBit false y c)
    (differenceBit false y c :: u.1,u.2)

lemma subtractWord_length (a b : List Bool) (c : Bool) :
    (subtractWord a b c).1.length = max a.length b.length := by
  fun_induction subtractWord a b c with
  | case1 c => simp []
  | case2 x a b c u ih =>
    cases b <;> simp_all [u,Nat.succ_max_succ]
  | case3 y b c u ih => simp_all [u]

lemma subtractWord_value (a b : List Bool) (c : Bool) :
    wordValue a + 2^(max a.length b.length)*bitNat (subtractWord a b c).2 =
      wordValue (subtractWord a b c).1 + wordValue b + bitNat c := by
  fun_induction subtractWord a b c with
  | case1 c => simp [wordValue]
  | case2 x a b c u ih =>
    have hd := digit_subtract x (b.headD false) c
    cases b <;>
      simp only [u,List.tail_nil,List.tail_cons,List.headD_nil,List.headD_cons,
        List.length_nil,List.length_cons,Nat.max_zero,Nat.succ_max_succ,
        pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at * <;>
      linear_combination 2*ih+hd
  | case3 y b c u ih =>
    have hd := digit_subtract false y c
    simp only [u,List.length_nil,List.length_cons,Nat.zero_max,
      pow_succ,wordValue_bit,wordValue_nil,bitNat_false] at *
    linear_combination 2*ih+hd

lemma subtractWord_borrow (a b : List Bool) :
    (subtractWord a b false).2 = true ↔ wordValue a < wordValue b := by
  have hv := subtractWord_value a b false
  have hx := wordValue_lt (subtractWord a b false).1
  rw [subtractWord_length] at hx
  have ha := (wordValue_lt a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left a.length b.length))
  have hb := (wordValue_lt b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right a.length b.length))
  cases he : (subtractWord a b false).2 <;> simp [he,bitNat] at hv ⊢ <;> omega

lemma subtractWord_nonnegative {a b : List Bool} (h : wordValue b ≤ wordValue a) :
    (subtractWord a b false).2 = false ∧
      wordValue (subtractWord a b false).1 = wordValue a-wordValue b := by
  have hn : (subtractWord a b false).2 = false := by
    cases he : (subtractWord a b false).2
    · rfl
    · have := (subtractWord_borrow a b).mp he; omega
  have hv := subtractWord_value a b false
  simp [hn,bitNat] at hv
  exact ⟨hn,by omega⟩

variable {K : Type} [DecidableEq K]

def readBit (k : K) (f : Bool → Program K) : Program K := .branch k (f false) (f false) (f true)
lemma eval_readBit (k : K) (f : Bool → Program K) (s v : Store K) (t : ℕ)
    (h : Eval (f ((s k).headD false)) s v t) : Eval (readBit k f) s v (1+t) := by
  cases he : s k with
  | nil => exact Eval.branchNone he (by simpa [he] using h)
  | cons b l =>
    cases b with
    | false => exact Eval.branchFalse he (by simpa [he] using h)
    | true => exact Eval.branchTrue he (by simpa [he] using h)

/-- Registers 0,1 input, 2 reverse output, 3 singleton borrow, 4 loop flag. -/
def subtractDigit : Program (Fin 5) :=
  readBit 0 fun x => readBit 1 fun y => readBit 3 fun c =>
    .seq (.drop 0) (.seq (.drop 1) (.seq (.drop 3)
      (.seq (.push 3 (borrowBit x y c)) (.push 2 (differenceBit x y c)))))

lemma eval_subtractDigit (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) :
    Eval subtractDigit s
      (update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
        3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
        2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)) 12 := by
  unfold subtractDigit
  apply eval_readBit (t := 11)
  apply eval_readBit (t := 10)
  apply eval_readBit (t := 9)
  let s₁ := update s 0 (s 0).tail
  let s₂ := update s₁ 1 (s 1).tail
  let s₃ := update s₂ 3 []
  have h1 := Eval.drop (0 : Fin 5) s
  have h2 := Eval.drop (1 : Fin 5) s₁
  have h3 : Eval (Program.drop 3) s₂ s₃ 1 := by simpa [s₃,s₂,s₁,hc] using Eval.drop (3 : Fin 5) s₂
  have h4 := Eval.push (3 : Fin 5) (borrowBit ((s 0).headD false) ((s 1).headD false) c) s₃
  have h4' : Eval (Program.push 3 (borrowBit ((s 0).headD false) ((s 1).headD false) c)) s₃
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c]) 1 := by simpa [s₃] using h4
  have h5 := Eval.push (2 : Fin 5) (differenceBit ((s 0).headD false) ((s 1).headD false) c)
    (update s₃ 3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
  simpa [s₃,s₂,s₁,hc] using Eval.seq h1 (Eval.seq h2 (Eval.seq h3 (Eval.seq h4' h5)))

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinaryDivision
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subtractBody : Program (Fin 5) :=
  .branch 0 (.branch 1 (clear 4) subtractDigit subtractDigit) subtractDigit subtractDigit

def subtractLoop : Program (Fin 5) := .loop 4 subtractBody

def subStep (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  update (update (update (update s 0 (s 0).tail) 1 (s 1).tail)
    3 [borrowBit ((s 0).headD false) ((s 1).headD false) c])
    2 (differenceBit ((s 0).headD false) ((s 1).headD false) c :: s 2)

def subFinish (s : Store (Fin 5)) (c : Bool) : Store (Fin 5) :=
  let r := subtractWord (s 0) (s 1) c
  update (update (update (update (update s 0 []) 1 []) 2 (r.1.reverse++s 2))
    3 [r.2]) 4 []

lemma eval_subtractLoop (s : Store (Fin 5)) (c : Bool) (hc : s 3 = [c]) (hf : s 4 = [true]) :
    ∃ t ≤ 15*((s 0).length+(s 1).length)+7,
      Eval subtractLoop s (subFinish s c) t := by
  generalize ha : s 0 = a, hb : s 1 = b
  induction a generalizing b c s with
  | nil =>
    induction b generalizing c s with
    | nil =>
      have hclear : Eval (clear 4) s (update s 4 []) 3 := by simpa [hf] using eval_clear (4 : Fin 5) s
      have hbody : Eval subtractBody s (update s 4 []) 5 :=
        Eval.branchNone ha (Eval.branchNone hb hclear)
      have h := Eval.whileCons (k := (4 : Fin 5)) (by simp [hf]) hbody (Eval.whileNil (k := (4 : Fin 5)) (p := subtractBody) (by simp))
      have heq : subFinish s c = update s 4 [] := by
        ext k; fin_cases k <;> simp [subFinish,ha,hb,subtractWord,hc]
      exact ⟨7,by simp,by simpa [subtractLoop,heq] using h⟩
    | cons y b ih =>
      let u := subStep s c
      have hcd : u 3 = [borrowBit false y c] := by simp [u,subStep,ha,hb]
      have hflag : u 4 = [true] := by simp [u,subStep,hf]
      obtain ⟨t,ht,hr⟩ := ih u (borrowBit false y c) hcd hflag
        (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
      have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
      have hbdy : Eval subtractBody s u 14 := by
        cases y with
        | false => exact Eval.branchNone ha (Eval.branchFalse hb hd)
        | true => exact Eval.branchNone ha (Eval.branchTrue hb hd)
      have heq : subFinish u (borrowBit false y c) = subFinish s c := by
        ext k; fin_cases k <;>
          simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
      rw [heq] at hr
      refine ⟨15+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
      simp [List.length_cons] at *
      omega
  | cons x a ih =>
    let u := subStep s c
    have hcd : u 3 = [borrowBit x (b.headD false) c] := by simp [u,subStep,ha,hb]
    have hflag : u 4 = [true] := by simp [u,subStep,hf]
    obtain ⟨t,ht,hr⟩ := ih u (borrowBit x (b.headD false) c) hcd hflag
      b.tail (by simp [u,subStep,ha]) (by simp [u,subStep,hb])
    have hd : Eval subtractDigit s u 12 := eval_subtractDigit s c hc
    have hbdy : Eval subtractBody s u 13 := by
      cases x with
      | false => exact Eval.branchFalse ha hd
      | true => exact Eval.branchTrue ha hd
    have heq : subFinish u (borrowBit x (b.headD false) c) = subFinish s c := by
      ext k; fin_cases k <;>
        simp [subFinish,u,subStep,ha,hb,subtractWord,List.reverse_cons,List.append_assoc]
    rw [heq] at hr
    refine ⟨14+t,?_,Eval.whileCons (by simp [hf]) hbdy hr⟩
    have hlen : b.tail.length ≤ b.length := by cases b <;> simp
    simp only [List.length_cons]
    omega

/-- Subtract and compare, destructively. Output register 2 has the little-endian
fixed-width modular difference; singleton register 3 is exactly the comparison
bit (true iff the first number was smaller). -/
def subtract : Program (Fin 5) :=
  .seq (clear 2) (.seq (clear 3) (.seq (clear 4) (.seq (.push 3 false)
    (.seq (.push 4 true) (.seq subtractLoop (reverse 2 0))))))

lemma eval_subtract (s : Store (Fin 5)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  let s₁ := update s 2 []
  let s₂ := update s₁ 3 []
  let s₃ := update s₂ 4 []
  let s₄ := update s₃ 3 [false]
  let s₅ := update s₄ 4 [true]
  obtain ⟨t,ht,hl⟩ := eval_subtractLoop s₅ false (by simp [s₅,s₄]) (by simp [s₅])
  have hr := eval_reverse (a := (2 : Fin 5)) (b := 0) (by decide) (subFinish s₅ false)
  have hp3 : Eval (Program.push 3 false) s₃ s₄ 1 := by simpa [s₄,s₃,s₂] using Eval.push (3 : Fin 5) false s₃
  have hp4 : Eval (Program.push 4 true) s₄ s₅ 1 := by simpa [s₅,s₄,s₃] using Eval.push (4 : Fin 5) true s₄
  have h := Eval.seq (eval_clear (2 : Fin 5) s) (Eval.seq (eval_clear (3 : Fin 5) s₁)
    (Eval.seq (eval_clear (4 : Fin 5) s₂) (Eval.seq hp3 (Eval.seq hp4 (Eval.seq hl hr)))))
  have heq : update (update (subFinish s₅ false) 2 []) 0
      (((subFinish s₅ false) 2).reverse++(subFinish s₅ false) 0) =
        update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 [] := by
    ext k; fin_cases k <;> simp [subFinish,s₅,s₄,s₃,s₂,s₁]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  have hlength := subtractWord_length (s 0) (s 1) false
  simp [s₅,s₄,s₃,s₂,s₁,subFinish] at *
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

lemma bitNat_le_one (x : Bool) : bitNat x ≤ 1 := by cases x <;> decide

def reduceWord (a b : List Bool) : List Bool × Bool :=
  let r := subtractWord a b false
  if r.2 then (normalizeWord a,false) else (normalizeWord r.1,true)

lemma normalize_length_of_lt (a : List Bool) (B : ℕ) (h : wordValue a < 2^B) :
    (normalizeWord a).length ≤ B := by
  rw [normalizeWord_length,Nat.size_le]
  exact h

lemma reduceWord_spec (a b : List Bool) (_hb : 0<wordValue b)
    (ha : wordValue a < 2*wordValue b) :
    wordValue (reduceWord a b).1 < wordValue b ∧
    wordValue (reduceWord a b).1+bitNat (reduceWord a b).2*wordValue b = wordValue a ∧
    (reduceWord a b).1.length ≤ b.length := by
  by_cases hl : wordValue a < wordValue b
  · have hc := (subtractWord_borrow a b).mpr hl
    simp only [reduceWord,hc,ite_true,normalizeWord_value,bitNat_false,zero_mul,add_zero,true_and]
    exact ⟨hl,normalize_length_of_lt a b.length (hl.trans (wordValue_lt b))⟩
  · obtain ⟨hc,hv⟩ := subtractWord_nonnegative (Nat.le_of_not_gt hl)
    have hs : wordValue (subtractWord a b false).1 < wordValue b := by omega
    simp only [reduceWord,hc,Bool.false_eq_true,ite_false,normalizeWord_value]
    refine ⟨hs,?_,normalize_length_of_lt _ _ (hs.trans (wordValue_lt b))⟩
    simp only [bitNat,ite_true,one_mul]
    omega

/-- Long division, scanning the original numerator most-significant-bit first.
The quotient and remainder registers remain ordinary little-endian words. -/
def divideDigits (b : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [],r,q => (r,q)
  | x::l,r,q =>
    let v := reduceWord (x::r) b
    divideDigits b l v.1 (v.2::q)

lemma divideDigits_spec (b l r q : List Bool) (hb : 0<wordValue b) (hr : wordValue r<wordValue b) :
    wordValue (divideDigits b l r q).1 < wordValue b ∧
    wordValue (divideDigits b l r q).2*wordValue b+wordValue (divideDigits b l r q).1 =
      (wordValue q*wordValue b+wordValue r)*2^l.length+wordValue l.reverse ∧
    (divideDigits b l r q).2.length = q.length+l.length ∧
    (divideDigits b l r q).1.length ≤ max r.length b.length := by
  induction l generalizing r q with
  | nil => simp [divideDigits,hr]
  | cons x l ih =>
    have hx := bitNat_le_one x
    have hc : wordValue (x::r) < 2*wordValue b := by rw [wordValue_bit]; omega
    obtain ⟨hv,he,hlen⟩ := reduceWord_spec (x::r) b hb hc
    obtain ⟨hv',he',hq',hl'⟩ := ih (reduceWord (x::r) b).1 ((reduceWord (x::r) b).2::q) hv
    refine ⟨hv',?_,?_,?_⟩
    · rw [wordValue_bit] at he he'
      simp only [divideDigits,List.length_cons]
      rw [he',List.reverse_cons,wordValue_append,wordValue_bit,wordValue_nil,mul_zero,add_zero,List.length_reverse]
      simp only [pow_succ]
      linear_combination (2^l.length)*he
    · simpa [divideDigits,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq'
    · exact hl'.trans (max_le (hlen.trans (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

lemma divideDigits_quotient_remainder (a b : List Bool) (hb : 0<wordValue b) :
    wordValue (divideDigits b a.reverse [] []).1 = wordValue a % wordValue b ∧
    wordValue (divideDigits b a.reverse [] []).2 = wordValue a / wordValue b := by
  obtain ⟨hr,he,_,_⟩ := divideDigits_spec b a.reverse [] [] hb (by simpa [wordValue] using hb)
  simp [wordValue] at he
  have hm := congrArg (fun k => k % wordValue b) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hr] at hm
  refine ⟨hm,?_⟩
  symm
  exact Nat.div_eq_of_lt_le (by omega) (by nlinarith only [he,hr])

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

def Program.rename (f : K → L) : Program K → Program L
  | .skip => .skip
  | .push k b => .push (f k) b
  | .drop k => .drop (f k)
  | .transfer a b => .transfer (f a) (f b)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch k a b c => .branch (f k) (a.rename f) (b.rename f) (c.rename f)
  | .loop k a => .loop (f k) (a.rename f)

lemma extend_update_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (k : K) (w : List Bool) :
    extend f (update s k w) S = update (extend f s S) (f k) w := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h
    by_cases ha : a=k
    · subst a; simp [hf.extend_apply]
    · have hfa : f a ≠ f k := fun h => ha (hf h)
      simp [hf.extend_apply,ha,hfa]
  · have hfk : l ≠ f k := fun he => h ⟨k,he.symm⟩
    simp [extend_apply' _ _ _ h,hfk]

lemma extend_transfer_store (f : K → L) (hf : Injective f) (s : Store K) (S : Store L)
    (a b : K) :
    extend f (transfer a b s) S = transfer (f a) (f b) (extend f s S) := by
  classical
  simp only [transfer,hf.extend_apply]
  cases he : (s a).head? with
  | none => rfl
  | some x =>
    rw [extend_update_store f hf,extend_update_store f hf]
    congr 1
    rw [←extend_update_store f hf,hf.extend_apply]

/-- Uniform register allocation: renaming injectively never changes time and
preserves every register outside its finite image. -/
theorem Eval.rename {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t)
    (f : K → L) (hf : Injective f) (S : Store L) :
    Eval (p.rename f) (extend f s S) (extend f v S) t := by
  classical
  induction h with
  | skip s => exact Eval.skip _
  | push k b s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.push (f k) b (extend f s S)
  | drop k s =>
    simpa [Program.rename,extend_update_store f hf,hf.extend_apply] using
      Eval.drop (f k) (extend f s S)
  | transfer a b s =>
    simpa [Program.rename,extend_transfer_store f hf] using Eval.transfer (f a) (f b) (extend f s S)
  | seq h1 h2 ih1 ih2 => exact Eval.seq ih1 ih2
  | branchNone he hh ih => exact Eval.branchNone (by simpa only [hf.extend_apply] using he) ih
  | branchFalse he hh ih => exact Eval.branchFalse (by simpa only [hf.extend_apply] using he) ih
  | branchTrue he hh ih => exact Eval.branchTrue (by simpa only [hf.extend_apply] using he) ih
  | whileNil he => exact Eval.whileNil (by simpa only [hf.extend_apply] using he)
  | whileCons he h1 h2 ih1 ih2 => exact Eval.whileCons (by simpa only [hf.extend_apply] using he) ih1 ih2

lemma extend_pull_store {K L : Type} [DecidableEq K] [DecidableEq L]
  (f : K → L) (hf : Function.Injective f) (S : RationalHitting.StackLanguage.Store L) :
  Function.extend f (fun k => S (f k)) S = S := by
  classical
  funext l
  by_cases h : ∃ a, f a = l
  · obtain ⟨a,rfl⟩ := h; exact hf.extend_apply ..
  · exact extend_apply' _ _ _ h

lemma eval_rename_from (f : K → L) (hf : Injective f) (S : Store L)
    {p : Program K} {v : Store K} {t : ℕ} (h : Eval p (fun k => S (f k)) v t) :
    Eval (p.rename f) S (extend f v S) t := by
  simpa only [extend_pull_store f hf S] using h.rename f hf S

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinaryGcd
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def subEmbed : Fin 5 ↪ Fin 10 := Fin.castAddEmb 5

def subtract10 : Program (Fin 10) := subtract.rename subEmbed

lemma eval_subtract10 (s : Store (Fin 10)) :
    ∃ t ≤ 17*((s 0).length+(s 1).length)+2*(s 2).length+2*(s 3).length+2*(s 4).length+19,
      Eval subtract10 s
        (update (update (update (update (update s 0 (subtractWord (s 0) (s 1) false).1) 1 []) 2 [])
          3 [(subtractWord (s 0) (s 1) false).2]) 4 []) t := by
  obtain ⟨t,ht,he⟩ := eval_subtract (fun k : Fin 5 => s (subEmbed k))
  have hh := eval_rename_from subEmbed subEmbed.injective s he
  refine ⟨t,ht,?_⟩
  have h0 : subEmbed 0 = 0 := by decide
  have h1 : subEmbed 1 = 1 := by decide
  have h2 : subEmbed 2 = 2 := by decide
  have h3 : subEmbed 3 = 3 := by decide
  have h4 : subEmbed 4 = 4 := by decide
  simpa only [subtract10,h0,h1,h2,h3,h4,extend_update_store subEmbed subEmbed.injective,
    extend_pull_store subEmbed subEmbed.injective] using hh

def reducePick : Program (Fin 10) :=
  .branch 3 .skip (.push 7 true) (.seq (copy 8 0 9) (.push 7 false))

lemma eval_reducePick (s : Store (Fin 10)) (c : Bool) (hc : s 3 = [c]) (h9 : s 9 = []) :
    ∃ t ≤ 7*(s 8).length+2*(s 0).length+10,
      Eval reducePick s
        (update (update s 0 (if c then s 8 else s 0)) 7 ((!c)::s 7)) t := by
  cases c with
  | false =>
    refine ⟨2,by omega,?_⟩
    simpa [reducePick] using (Eval.branchFalse (p := Program.skip)
      (r := Program.seq (copy 8 0 9) (.push 7 false)) hc (Eval.push (7 : Fin 10) true s))
  | true =>
    let u := update (update s 0 (s 8)) 9 []
    have hc' := eval_copy (a := (8 : Fin 10)) (b := 0) (tmp := 9) (by decide) (by decide) (by decide) s
    have hp : Eval (Program.push 7 false) u (update u 7 (false::s 7)) 1 := by
      simpa [u] using Eval.push (7 : Fin 10) false u
    have hh := Eval.branchTrue (p := Program.skip) (q := Program.push 7 true) hc (Eval.seq hc' hp)
    have heq : update u 7 (false::s 7) = update (update s 0 (s 8)) 7 (false::s 7) := by
      funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk9 : k=9 <;> simp_all [u]
    rw [heq] at hh
    refine ⟨7*(s 8).length+2*(s 0).length+10,le_refl _,?_⟩
    convert hh using 1 <;> simp [reducePick,h9,Nat.add_comm] ; omega

def reduceOnce : Program (Fin 10) :=
  .seq (copy 0 8 9) (.seq (copy 5 1 9) (.seq subtract10 (.seq reducePick
    (.seq (normalize 0 2 4) (.seq (clear 3) (clear 8))))))

def divScratch (s : Store (Fin 10)) : Prop :=
  s 1 = [] ∧ s 2 = [] ∧ s 3 = [] ∧ s 4 = [] ∧ s 8 = [] ∧ s 9 = []

lemma eval_reduceOnce (s : Store (Fin 10)) (hs : divScratch s) :
    ∃ t ≤ 100*((s 0).length+(s 5).length+1),
      Eval reduceOnce s (update (update s 0 (reduceWord (s 0) (s 5)).1)
        7 ((reduceWord (s 0) (s 5)).2::s 7)) t := by
  obtain ⟨h1,h2,h3,h4,h8,h9⟩ := hs
  let s₁ := update (update s 8 (s 0)) 9 []
  let s₂ := update (update s₁ 1 (s 5)) 9 []
  have hc0 : Eval (copy 0 8 9) s s₁ (7*(s 0).length+7) := by
    simpa [s₁,h8,h9] using eval_copy (a := (0 : Fin 10)) (b := 8) (tmp := 9) (by decide) (by decide) (by decide) s
  have hc5 : Eval (copy 5 1 9) s₁ s₂ (7*(s 5).length+7) := by
    simpa [s₂,s₁,h1] using eval_copy (a := (5 : Fin 10)) (b := 1) (tmp := 9) (by decide) (by decide) (by decide) s₁
  obtain ⟨t,ht,hd⟩ := eval_subtract10 s₂
  let r := subtractWord (s 0) (s 5) false
  let s₃ := update (update (update (update (update s₂ 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []
  have hd' : Eval subtract10 s₂ s₃ t := by simpa [s₃,r,s₂,s₁] using hd
  obtain ⟨u,hu,hp⟩ := eval_reducePick s₃ r.2 (by simp [s₃]) (by simp [s₃,s₂])
  let s₄ := update (update s₃ 0 (if r.2 then s 0 else r.1)) 7 ((!r.2)::s 7)
  have hp' : Eval reducePick s₃ s₄ u := by simpa [s₄,s₃,s₂,s₁] using hp
  obtain ⟨v,hv,hn⟩ := eval_normalize (a := (0 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) s₄
  let s₅ := update (update (update s₄ 0 (normalizeWord (s₄ 0))) 2 []) 4 []
  have hn' : Eval (normalize 0 2 4) s₄ s₅ v := hn
  let s₆ := update s₅ 3 []
  have hclear3 : Eval (clear 3) s₅ s₆ 3 := by simpa [s₆,s₅,s₄,s₃] using eval_clear (3 : Fin 10) s₅
  have hclear8 : Eval (clear 8) s₆ (update s₆ 8 []) (2*(s 0).length+1) := by
    simpa [s₆,s₅,s₄,s₃,s₂,s₁] using eval_clear (8 : Fin 10) s₆
  have heval := Eval.seq hc0 (Eval.seq hc5 (Eval.seq hd' (Eval.seq hp' (Eval.seq hn' (Eval.seq hclear3 hclear8)))))
  have heq : update s₆ 8 [] = update (update s 0 (reduceWord (s 0) (s 5)).1)
      7 ((reduceWord (s 0) (s 5)).2::s 7) := by
    funext k
    cases hr : r.2 <;> dsimp [r] at hr <;> fin_cases k <;>
      simp [s₆,s₅,s₄,s₃,s₂,s₁,reduceWord,r,hr,h1,h2,h3,h4,h8,h9]
  rw [heq] at heval
  refine ⟨_,?_,heval⟩
  have hlen : r.1.length = max (s 0).length (s 5).length := subtractWord_length ..
  have hchosen : (if r.2 then s 0 else r.1).length ≤ (s 0).length+(s 5).length := by
    cases r.2 <;> simp [hlen]
  simp [s₂,s₁,h2,h3,h4] at ht
  simp [s₃,s₂,s₁] at hu
  simp [s₄,s₃] at hv
  omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

/-- Remainder 0, denominator 5, unread MSD numerator 6, quotient 7. -/
def divBody : Program (Fin 10) :=
  readBit 6 fun x => .seq (.drop 6) (.seq (.push 0 x) reduceOnce)
def divLoop : Program (Fin 10) := .loop 6 divBody

lemma eval_divBody (s : Store (Fin 10)) (hs : divScratch s) (x : Bool) (l : List Bool)
    (h6 : s 6=x::l) :
    ∃ t ≤ 110*((s 0).length+(s 5).length+2),
      Eval divBody s (update (update (update s 6 l) 0 (reduceWord (x::s 0) (s 5)).1)
        7 ((reduceWord (x::s 0) (s 5)).2::s 7)) t := by
  let s₁ := update s 6 l
  let s₂ := update s₁ 0 (x::s 0)
  have hd : Eval (Program.drop 6) s s₁ 1 := by simpa [s₁,h6] using Eval.drop (6 : Fin 10) s
  have hp : Eval (Program.push 0 x) s₁ s₂ 1 := by simpa [s₂,s₁] using Eval.push (0 : Fin 10) x s₁
  have hs₂ : divScratch s₂ := by simpa [divScratch,s₂,s₁] using hs
  obtain ⟨t,ht,he⟩ := eval_reduceOnce s₂ hs₂
  have hh := eval_readBit 6 (fun x => Program.seq (.drop 6) (.seq (.push 0 x) reduceOnce)) s _ _
    (by simpa [h6] using Eval.seq hd (Eval.seq hp he))
  refine ⟨1+(2+(2+t)),?_,?_⟩
  · simp [s₂,s₁] at ht
    omega
  · simpa [divBody,s₂,s₁,update_idem] using hh

lemma eval_divLoop (s : Store (Fin 10)) (hs : divScratch s)
    (hb : 0<wordValue (s 5)) (hr : wordValue (s 0)<wordValue (s 5))
    (B : ℕ) (hB : (s 0).length ≤ B) (hbB : (s 5).length ≤ B) :
    ∃ t ≤ (s 6).length*(250*(B+1))+1,
      Eval divLoop s
        (update (update (update s 6 []) 0 (divideDigits (s 5) (s 6) (s 0) (s 7)).1)
          7 (divideDigits (s 5) (s 6) (s 0) (s 7)).2) t := by
  generalize h6 : s 6 = l
  induction l generalizing s with
  | nil =>
    have heq : update (update (update s 6 []) 0 (s 0)) 7 (s 7) = s := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> simp_all
    refine ⟨1,by simp,?_⟩
    simpa only [divideDigits,heq,divLoop] using (Eval.whileNil (p := divBody) h6)
  | cons x l ih =>
    let r := reduceWord (x::s 0) (s 5)
    let u := update (update (update s 6 l) 0 r.1) 7 (r.2::s 7)
    have hc : wordValue (x::s 0) < 2*wordValue (s 5) := by
      have hx := bitNat_le_one x
      rw [wordValue_bit]; omega
    obtain ⟨hr',_,hlen⟩ := reduceWord_spec (x::s 0) (s 5) hb hc
    obtain ⟨t,ht,he⟩ := eval_divBody s hs x l h6
    have hs' : divScratch u := by simpa [divScratch,u] using hs
    obtain ⟨v,hv,hloop⟩ := ih u hs' (by simpa [u] using hb) (by simpa [u,r] using hr')
      (by simpa [u,r] using hlen.trans hbB) (by simpa [u] using hbB) (by simp [u])
    have h := Eval.whileCons (by simp [h6]) he hloop
    have heq : update (update (update u 6 []) 0 (divideDigits (u 5) l (u 0) (u 7)).1)
        7 (divideDigits (u 5) l (u 0) (u 7)).2 =
        update (update (update s 6 []) 0 (divideDigits (s 5) (x::l) (s 0) (s 7)).1)
        7 (divideDigits (s 5) (x::l) (s 0) (s 7)).2 := by
      funext k; by_cases hk6 : k=6 <;> by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;>
        simp_all [u,r,divideDigits]
    rw [heq] at h
    refine ⟨1+t+v,?_,h⟩
    simp only [List.length_cons]
    have hstep : 1+t ≤ 250*(B+1) := by omega
    nlinarith

/-- Binary division starts with numerator in 0 and denominator in 5.
The original denominator is retained; quotient is placed in 7, remainder in 0.
Every other register is cleared. -/
def divide : Program (Fin 10) :=
  .seq (reverse 0 6) (.seq divLoop (normalize 7 2 4))

lemma eval_divide (s : Store (Fin 10)) (hs : divScratch s) (h6 : s 6=[]) (h7 : s 7=[])
    (hb : 0<wordValue (s 5)) :
    ∃ t ≤ 300*((s 0).length+1)*((s 5).length+1)+30,
      Eval divide s (update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits) t := by
  let u := update (update s 0 []) 6 (s 0).reverse
  have hre : Eval (reverse 0 6) s u (2*(s 0).length+1) := by
    simpa [u,h6] using eval_reverse (a := (0 : Fin 10)) (b := 6) (by decide) s
  have hu : divScratch u := by simpa [divScratch,u] using hs
  obtain ⟨t,ht,he⟩ := eval_divLoop u hu (by simpa [u] using hb)
    (by simpa [u,wordValue] using hb) (s 5).length (by simp [u]) (by simp [u])
  let r := divideDigits (s 5) (s 0).reverse [] []
  let v := update (update (update u 6 []) 0 r.1) 7 r.2
  have he' : Eval divLoop u v t := by simpa [v,r,u,h7] using he
  obtain ⟨w,hw,hn⟩ := eval_normalize (a := (7 : Fin 10)) (tmp := 2) (flag := 4)
    (by decide) (by decide) (by decide) v
  have h := Eval.seq hre (Eval.seq he' hn)
  obtain ⟨hr,hq⟩ := divideDigits_quotient_remainder (s 0) (s 5) hb
  have hrnorm : normalizeWord r.1 = r.1 := by
    -- Each nonempty digit loop ends in a normalized one-step remainder.
    have aux (b l a q : List Bool) (ha : normalizeWord a=a) :
        normalizeWord (divideDigits b l a q).1=(divideDigits b l a q).1 := by
      induction l generalizing a q with
      | nil => exact ha
      | cons x l ih =>
        apply ih
        cases hh : (subtractWord (x::a) b false).2 <;>
          simp [reduceWord,hh,normalizeWord_eq_bits]
    exact aux _ _ _ _ (by rfl)
  have hrbits : r.1=(wordValue (s 0)%wordValue (s 5)).bits := by
    rw [←hrnorm,normalizeWord_eq_bits]
    exact congrArg Nat.bits hr
  have h2 := hs.2.1
  have h4 := hs.2.2.2.1
  have heq : update (update (update v 7 (normalizeWord (v 7))) 2 []) 4 [] =
      update (update s 0 (wordValue (s 0)%wordValue (s 5)).bits)
        7 (wordValue (s 0)/wordValue (s 5)).bits := by
    funext k; by_cases hk0 : k=0 <;> by_cases hk7 : k=7 <;> by_cases hk2 : k=2 <;>
      by_cases hk4 : k=4 <;> by_cases hk6 : k=6 <;>
      simp_all [v,u,hrbits,normalizeWord_eq_bits,r]
  rw [heq] at h
  refine ⟨_,?_,h⟩
  obtain ⟨_,_,hlen,_⟩ := divideDigits_spec (s 5) (s 0).reverse [] [] hb (by simpa [wordValue] using hb)
  simp [v,u,h2,h4] at hw
  simp [u] at ht
  simp at hlen
  change r.2.length = (s 0).length at hlen
  rw [hlen] at hw
  nlinarith

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.BinaryBinomial
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Clean multiplication interface used by the finite rising-product loop. -/
def multiplyClean : Program (Fin 8) :=
  .seq multiply (.seq (clear 0) (.seq (copy 2 0 7) (clear 2)))

lemma eval_multiplyClean (s : Store (Fin 8)) (hf : ∀ k : Fin 8, 2≤k.val → s k=[])
    (B : ℕ) (ha : (s 0).length≤B) (hb : (s 1).length≤B) :
    ∃ t≤200*(B+1)^4, Eval multiplyClean s
      (update (update s 0 (wordValue (s 0)*wordValue (s 1)).bits) 1 []) t := by
  obtain ⟨t,ht,hm⟩ := eval_multiply s (hf 2 (by decide)) (fun k hk => hf k (by omega))
  let A := wordValue (s 0)
  let D := wordValue (s 1)
  let u := update (update (update s 0 (List.replicate (s 1).length false++s 0)) 1 []) 2 (A*D).bits
  let v := update u 0 []
  let z := update v 0 (A*D).bits
  have h1 : Eval (clear 0) u v (2*((s 1).length+(s 0).length)+1) := by
    simpa [u,v] using eval_clear (0 : Fin 8) u
  have h2 : Eval (copy 2 0 7) v z (7*(A*D).bits.length+7) := by
    have hh := eval_copy (a:=(2 : Fin 8)) (b:=0) (tmp:=7) (by decide) (by decide) (by decide) v
    have he : update (update v 0 (v 2)) 7 []=z := by
      funext k; fin_cases k <;> simp [u,v,z,hf 7 (by decide)]
    rw [he] at hh
    simpa [u,v,hf 7 (by decide)] using hh
  have h3 := eval_clear (2 : Fin 8) z
  have he : update z 2 []=update (update s 0 (A*D).bits) 1 [] := by
    funext k; fin_cases k <;> simp [z,v,u,hf 2 (by decide)]
  rw [he] at h3
  have hm' : Eval multiply s u t := hm
  have h := Eval.seq hm' (Eval.seq h1 (Eval.seq h2 h3))
  refine ⟨_,?_,h⟩
  have hp : (A*D).bits.length≤2*B := (product_bits_length (s 0) (s 1)).trans (by omega)
  simp [z,v,u] at *
  have h₀ : (s 0).length+(s 1).length≤2*B := by omega
  have h₁ : (s 1).length*((s 0).length+(s 1).length)≤2*B^2 := by nlinarith
  have h₂ : ((s 0).length+(s 1).length)*(7*((s 1).length*((s 0).length+(s 1).length))+34)≤
      2*B*(14*B^2+34) := Nat.mul_le_mul h₀ (by omega)
  have h₃ := Nat.mul_le_mul hb (Nat.add_le_add_right h₂ 23)
  nlinarith only [ht,hp,h₀,h₁,h₃,Nat.zero_le (B^2),Nat.zero_le (B^3)]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma factorial_wordValue_bits (n : ℕ) : wordValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b <;> simp [wordValue,ih,Nat.bit] ; omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage.Binomial
open Function

end RationalHitting.StackLanguage.Binomial

namespace RationalHitting.StackLanguage.Binomial
open Function

end RationalHitting.StackLanguage.Binomial

end OAI

end

-- OAI.Computability.VPVNP.RAMSortLayers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCorrect
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.DenseRecords
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Self-delimiting word records (distinct from the final output encoding). -/
def codeWord : List Bool → List Bool
  | [] => [true]
  | b::w => false::b::codeWord w

@[simp] theorem codeWord_length (w : List Bool) : (codeWord w).length = 2*w.length+1 := by
  induction w <;> simp_all [codeWord] ; omega

def pairWord (w : List Bool) : List Bool := w.flatMap (fun b => [false,b])
@[simp] lemma pairWord_nil : pairWord [] = [] := rfl
@[simp] lemma pairWord_cons (b : Bool) (w : List Bool) :
    pairWord (b::w) = false::b::pairWord w := rfl
@[simp] lemma pairWord_append (u v : List Bool) : pairWord (u++v) = pairWord u++pairWord v := by
  simp [pairWord]
lemma codeWord_pair (w : List Bool) : codeWord w = pairWord w++[true] := by
  induction w <;> simp_all [codeWord]

def packLoop (a b : Fin 3) : Program (Fin 3) :=
  .loop a (.seq (.transfer a b) (.push b false))

lemma eval_packLoop (a b : Fin 3) (hab : a ≠ b) (s : Store (Fin 3)) :
    Eval (packLoop a b) s (update (update s a []) b (pairWord (s a).reverse++s b))
      (4*(s a).length+1) := by
  generalize he : s a = w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b) = s := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;> simp_all
    simpa [packLoop,he,hh] using
      (Eval.whileNil (p := Program.seq (.transfer a b) (.push b false)) he)
  | cons x w ih =>
    let u := update (update s a w) b (x::s b)
    let v := update u b (false::x::s b)
    have h1 : Eval (Program.transfer a b) s u 1 := by
      simpa [u,transfer_cons hab s x w he] using Eval.transfer a b s
    have h2 : Eval (Program.push b false) u v 1 := by simpa [u,v] using Eval.push b false u
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq h1 h2) h3
    have heq : update (update v a []) b (pairWord w.reverse++v b) =
        update (update s a []) b (pairWord (x::w).reverse++s b) := by
      funext k; by_cases hka : k=a <;> by_cases hkb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [packLoop] ; omega

/-- Consume a binary word, prepending one encoded reversed record. -/
def packRecord : Program (Fin 3) := .seq (.push 1 true) (packLoop 0 1)

lemma eval_packRecord (s : Store (Fin 3)) :
    Eval packRecord s (update (update s 0 []) 1 (codeWord (s 0).reverse++s 1))
      (4*(s 0).length+3) := by
  have h1 := Eval.push (1 : Fin 3) true s
  have h2 := eval_packLoop 0 1 (by decide) (update s 1 (true::s 1))
  have hh := Eval.seq h1 h2
  have heq : update (update (update s 1 (true::s 1)) 0 []) 1
      (pairWord (s 0).reverse++true::s 1) =
      update (update s 0 []) 1 (codeWord (s 0).reverse++s 1) := by
    funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;>
      simp_all [codeWord_pair,List.append_assoc]
  simp only [update_of_ne (by decide : (0 : Fin 3) ≠ 1),update_self,heq] at hh
  convert hh using 1 <;> simp [packRecord] ; omega

def unpackBody : Program (Fin 3) :=
  .branch 0 (.drop 2) (.seq (.drop 0) (.transfer 0 1)) (.seq (.drop 0) (.drop 2))

lemma eval_unpackLoop (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = [true]) :
    Eval (Program.loop 2 unpackBody) s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+6) := by
  induction w generalizing s with
  | nil =>
    let u := update s 0 tail
    let v := update u 2 []
    have h01 : s 0 = true::tail := by simpa [codeWord] using h0
    have hd0 : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have hd2 : Eval (Program.drop 2) u v 1 := by simpa [v,u,h2] using Eval.drop (2 : Fin 3) u
    have hb : Eval unpackBody s v 4 := Eval.branchTrue h01 (Eval.seq hd0 hd2)
    have hnil := Eval.whileNil (p:=unpackBody) (by simp [v] : v 2 = [])
    have hh := Eval.whileCons (by simp [h2]) hb hnil
    have heq : v = update (update (update s 0 tail) 1 (([] : List Bool).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u]
    simpa [heq] using hh
  | cons b w ih =>
    let u := update s 0 (b::codeWord w++tail)
    let v := update (update u 0 (codeWord w++tail)) 1 (b::s 1)
    have h01 : s 0 = false::b::codeWord w++tail := by simpa [codeWord] using h0
    have hd : Eval (Program.drop 0) s u 1 := by simpa [u,h01] using Eval.drop (0 : Fin 3) s
    have ht : Eval (Program.transfer 0 1) u v 1 := by
      have ht := Eval.transfer (0 : Fin 3) 1 u
      rw [transfer_cons (by decide : (0 : Fin 3) ≠ 1) u b (codeWord w++tail) (by simp [u])] at ht
      simpa [v,u] using ht
    have hb : Eval unpackBody s v 4 := Eval.branchFalse h01 (Eval.seq hd ht)
    have hi := ih v (by simp [v]) (by simp [v,u,h2])
    have hh := Eval.whileCons (by simp [h2]) hb hi
    have heq : update (update (update v 0 tail) 1 (w.reverse++v 1)) 2 [] =
        update (update (update s 0 tail) 1 ((b::w).reverse++s 1)) 2 [] := by
      funext k; fin_cases k <;> simp [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 ; simp ; omega

/-- Remove one self-delimiting record; produce its reversed binary word. -/
def unpackRecord : Program (Fin 3) := .seq (.push 2 true) (.loop 2 unpackBody)

lemma eval_unpackRecord (w tail : List Bool) (s : Store (Fin 3))
    (h0 : s 0 = codeWord w++tail) (h2 : s 2 = []) :
    Eval unpackRecord s
      (update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 []) (5*w.length+8) := by
  have h1 := Eval.push (2 : Fin 3) true s
  have h2' := eval_unpackLoop w tail (update s 2 [true]) (by simp [h0]) (by simp)
  have hh := Eval.seq h1 (by simpa [h2] using h2')
  have heq : update (update (update (update s 2 [true]) 0 tail) 1 (w.reverse++s 1)) 2 [] =
      update (update (update s 0 tail) 1 (w.reverse++s 1)) 2 [] := by
    funext k; fin_cases k <;> simp
  simp only [heq] at hh
  convert hh using 1 <;> simp [unpackRecord] ; omega

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Dense serialized arrays of variable-width binary records. -/
def codeArray (ws : List (List Bool)) : List Bool := ws.flatMap codeWord
@[simp] lemma codeArray_nil : codeArray [] = [] := rfl
@[simp] lemma codeArray_cons (w : List Bool) (ws : List (List Bool)) :
    codeArray (w::ws) = codeWord w++codeArray ws := rfl
@[simp] lemma codeArray_append (u v : List (List Bool)) :
    codeArray (u++v) = codeArray u++codeArray v := by simp [codeArray]

def arrayForward : Fin 4 ↪ Fin 8 := ⟨![0,1,2,3],by decide⟩

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma codeArray_reverse_length (ws : List (List Bool)) :
    (codeArray ws.reverse).length = (codeArray ws).length := by
  simp [codeArray,List.length_flatMap]

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.SignedBinary
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma wordValue_complement (w : List Bool) :
    wordValue (w.map Bool.not)+wordValue w+1=2^w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons b w ih => cases b <;> simp [wordValue,pow_succ] at * <;> omega

def flipReverse (a b : K) : Program K :=
  .loop a (readBit a (fun x => .seq (.drop a) (.push b (!x))))

lemma eval_flipReverse {a b : K} (hab : a≠b) (s : Store K) :
    Eval (flipReverse a b) s
      (update (update s a []) b (((s a).map Bool.not).reverse ++ s b))
      (5*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [flipReverse,he,hh] using (Eval.whileNil (p:=readBit a (fun x => .seq (.drop a) (.push b (!x)))) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b ((!x)::s b)
    have h1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have h2 : Eval (Program.push b (!x)) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b (!x) u
    have hr : Eval (readBit a (fun y => Program.seq (.drop a) (.push b (!y)))) s v 4 := by
      apply eval_readBit a _ s v 3
      simpa [he] using Eval.seq h1 h2
    have h3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) hr h3
    have heq : update (update v a []) b ((w.map Bool.not).reverse++v b)=
        update (update s a []) b (((x::w).map Bool.not).reverse++s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.reverse_cons,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [flipReverse] ; omega

def flipWord (a b : K) : Program K := .seq (flipReverse a b) (reverse b a)

lemma eval_flipWord {a b : K} (hab : a≠b) (s : Store K) (hb : s b=[]) :
    Eval (flipWord a b) s (update s a ((s a).map Bool.not)) (7*(s a).length+3) := by
  let u := update (update s a []) b ((s a).map Bool.not).reverse
  have e1 : Eval (flipReverse a b) s u (5*(s a).length+1) := by
    simpa [u,hb] using eval_flipReverse hab s
  have e2 := eval_reverse (a:=b) (b:=a) (Ne.symm hab) u
  have heq : update (update u b []) a ((u b).reverse++u a)=update s a ((s a).map Bool.not) := by
    funext k; by_cases ha : k=a <;> by_cases hc : k=b <;> simp_all [u]
  rw [heq] at e2
  have hh := Eval.seq e1 e2
  convert hh using 1 <;> simp [flipWord,u] ; omega

def absoluteWord (a b : List Bool) : List Bool :=
  let r := subtractWord a b false
  if r.2 then incrementWord (r.1.map Bool.not) else r.1

lemma absoluteWord_value (a b : List Bool) :
    wordValue (absoluteWord a b)=((wordValue a : ℤ)-(wordValue b : ℤ)).natAbs := by
  have hv := subtractWord_value a b false
  have hc := wordValue_complement (subtractWord a b false).1
  rw [subtractWord_length] at hc
  by_cases hlt : wordValue a<wordValue b
  · have hr := (subtractWord_borrow a b).mpr hlt
    simp only [absoluteWord,hr,ite_true,incrementWord_value]
    simp [hr,bitNat] at hv
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega
  · obtain ⟨hr,he⟩ := subtractWord_nonnegative (by omega : wordValue b≤wordValue a)
    simp [absoluteWord,hr,he,Int.natAbs_natCast_sub_natCast_of_ge (by omega : wordValue b≤wordValue a)]

/-- Convert the modular subtraction result to an absolute magnitude according
to its genuinely computed borrow bit. -/
def absolutize : Program (Fin 5) :=
  .seq (.branch 3 .skip .skip (.seq (flipWord 0 1) (increment 0 1 2))) (normalize 0 1 2)

lemma eval_absolutize (s : Store (Fin 5)) (c : Bool) (h3 : s 3=[c]) (h1 : s 1=[]) (h2 : s 2=[]) :
    ∃ t ≤ 30*(s 0).length+52, Eval absolutize s
      (update s 0 (wordValue (if c then incrementWord ((s 0).map Bool.not) else s 0)).bits) t := by
  let w := if c then incrementWord ((s 0).map Bool.not) else s 0
  have hw : w.length≤(s 0).length+1 := by
    cases c <;> simp only [w,Bool.false_eq_true,ite_true,ite_false]
    · omega
    · simpa using incrementWord_length ((s 0).map Bool.not)
  have hpre : ∃ t ≤ 14*(s 0).length+23,
      Eval (Program.branch (3 : Fin 5) .skip .skip (.seq (flipWord 0 1) (increment 0 1 2)))
        s (update s 0 w) t := by
    cases c with
    | false => exact ⟨2,by omega,by simpa [w] using Eval.branchFalse h3 (Eval.skip s)⟩
    | true =>
      let u := update s 0 ((s 0).map Bool.not)
      have e1 := eval_flipWord (a:=0) (b:=1) (by decide) s h1
      obtain ⟨t,ht,e2⟩ := eval_increment (a:=0) (tmp:=1) (flag:=2)
        (by decide) (by decide) (by decide) u
      have hh := Eval.branchTrue (p:=.skip) (q:=.skip) h3 (Eval.seq e1 e2)
      have heq : update (update (update u 0 (incrementWord (u 0))) 1 []) 2 []=update s 0 w := by
        funext k; fin_cases k <;> simp [u,w,h1,h2]
      rw [heq] at hh
      refine ⟨_,?_,hh⟩
      simp [u,h1,h2] at ht
      omega
  obtain ⟨t,ht,e1⟩ := hpre
  let v := update s 0 w
  obtain ⟨u,hu,e2⟩ := eval_normalize (a:=0) (tmp:=1) (flag:=2)
    (by decide) (by decide) (by decide) v
  have heq : update (update (update v 0 (normalizeWord (v 0))) 1 []) 2 []=
      update s 0 (wordValue w).bits := by
    funext k; fin_cases k <;> simp [v,h1,h2,normalizeWord_eq_bits]
  rw [heq] at e2
  refine ⟨1+t+u,?_,Eval.seq e1 e2⟩
  simp [v,h1,h2] at hu
  omega

/-- Signed difference of arbitrary naturals, in canonical signed magnitude. -/
def signedDifference : Program (Fin 5) := .seq subtract absolutize

lemma eval_signedDifference (s : Store (Fin 5)) (h2 : s 2=[]) (h3 : s 3=[]) (h4 : s 4=[]) :
    ∃ t ≤ 100*((s 0).length+(s 1).length+1), Eval signedDifference s
      (update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))]) t := by
  obtain ⟨t,ht,e1⟩ := eval_subtract s
  let r := subtractWord (s 0) (s 1) false
  let v := update (update s 0 r.1) 1 []
  let u := update v 3 [r.2]
  have ev1 : Eval subtract s u t := by
    have he : update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []=u := by
      funext k; fin_cases k <;> simp [u,v,h2,h4]
    change Eval subtract s (update (update (update (update (update s 0 r.1) 1 []) 2 []) 3 [r.2]) 4 []) t at e1
    simpa only [he] using e1
  obtain ⟨u',hu,e2⟩ := eval_absolutize u r.2 (by simp [u])
    (by simp [u,v]) (by simp [u,v,h2])
  have hh := Eval.seq ev1 e2
  have hr : r.2=decide (wordValue (s 0)<wordValue (s 1)) := by
    have he := subtractWord_borrow (s 0) (s 1)
    cases hc : r.2 <;> simp_all [r]
  have heq : update u 0 (wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)).bits=
      update (update (update s 0 (((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs).bits) 1 [])
        3 [decide (wordValue (s 0)<wordValue (s 1))] := by
    have hv : wordValue (if r.2 then incrementWord ((u 0).map Bool.not) else u 0)=
        ((wordValue (s 0):ℤ)-(wordValue (s 1):ℤ)).natAbs := by
      simpa [u,v,absoluteWord,r] using absoluteWord_value (s 0) (s 1)
    rw [hv]
    funext k; fin_cases k <;> simp [u,v,hr]
  rw [heq] at hh
  refine ⟨1+t+u',?_,hh⟩
  simp [u,v,r,subtractWord_length] at hu
  simp [h2,h3,h4] at ht
  omega

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Procedures
section

namespace OAI

namespace RationalHitting

/-- A concrete syntax for nonnegative polynomial bounds. This is only used to
bound actual stack transitions, never as an additional machine instruction. -/
inductive TimeBound where
  | const : ℕ → TimeBound
  | variable : TimeBound
  | add : TimeBound → TimeBound → TimeBound
  | mul : TimeBound → TimeBound → TimeBound
  deriving DecidableEq

namespace TimeBound
instance {n : ℕ} : OfNat TimeBound n := ⟨const n⟩
instance : Add TimeBound := ⟨add⟩
instance : Mul TimeBound := ⟨mul⟩

def eval : TimeBound → ℕ → ℕ
  | .const c, _ => c
  | .variable, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n

@[simp] lemma eval_const (a n : ℕ) : (const a).eval n = a := rfl
@[simp] lemma eval_variable (n : ℕ) : variable.eval n = n := rfl
@[simp] lemma eval_add (a b : TimeBound) (n : ℕ) : (a+b).eval n=a.eval n+b.eval n := rfl
@[simp] lemma eval_mul (a b : TimeBound) (n : ℕ) : (a*b).eval n=a.eval n*b.eval n := rfl
@[simp] lemma eval_numeral (a n : ℕ) : (ofNat(a) : TimeBound).eval n = a := rfl

lemma monotone (p : TimeBound) : Monotone p.eval := by
  induction p with
  | const c => exact monotone_const
  | «variable» => exact monotone_id
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact fun a b h => Nat.mul_le_mul (hp h) (hq h)

/-- Substitution is again a polynomial with nonnegative coefficients. -/
def comp : TimeBound → TimeBound → TimeBound
  | .const c, _ => .const c
  | .variable, q => q
  | .add a b, q => a.comp q + b.comp q
  | .mul a b, q => a.comp q * b.comp q

@[simp] lemma eval_comp (p q : TimeBound) (n : ℕ) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p <;> simp_all [comp,eval]

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

def single (k : K) (w : List Bool) : Store K := update (fun _ => []) k w

@[simp] lemma single_self (k : K) (w : List Bool) : single k w k = w := by
  simp [single]
@[simp] lemma single_other {k j : K} (w : List Bool) (h : j≠k) : single k w j = [] := by
  simp [single,h]
@[simp] lemma single_nil (k : K) : single k [] = fun _ => [] := by
  funext j; by_cases h : j=k <;> simp [single,h]

lemma extend_single (f : K → L) (hf : Injective f) (k : K) (w : List Bool) :
    extend f (single k w) (fun _ => []) = single (f k) w := by
  rw [single, extend_update_store f hf]
  congr 1
  funext l
  by_cases h : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := h; simp [hf.extend_apply]
  · simp [extend_apply' _ _ _ h]

lemma Eval.rename_single {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f) :
    Eval (p.rename f) (single (f i) x) (single (f o) y) t := by
  simpa only [extend_single f hf] using h.rename f hf (fun _ => [])

/-- A quantitative implementation, with completely clean stack input and
output. Both execution and result size are polynomially bounded. -/
structure Procedure {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) where
  Registers : Type
  finite : Fintype Registers
  decEq : DecidableEq Registers
  input : Registers
  output : Registers
  program : @Program Registers
  bound : TimeBound
  correct : ∀ a, ∃ t ≤ bound.eval ((ca a).length+1),
    @Eval Registers decEq program (@single Registers decEq input (ca a))
      (@single Registers decEq output (cb (f a))) t
  size : ∀ a, (cb (f a)).length ≤ bound.eval ((ca a).length+1)

attribute [instance] Procedure.finite Procedure.decEq

/-- A compositional polynomial-time feasibility predicate. -/
def Feasible {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (f : A → B) : Prop :=
  Nonempty (Procedure ca cb f)

/-- Order-preserving transfer, implemented using two stack reversals. -/
def move (a b tmp : K) : Program K := .seq (reverse a tmp) (reverse tmp b)

lemma eval_move {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (hb : s b=[]) (ht : s tmp=[]) :
    Eval (move a b tmp) s (update (update s a []) b (s a)) (4*(s a).length+3) := by
  have h₁ := eval_reverse hat s
  have h₂ := eval_reverse hbt.symm (update (update s a []) tmp ((s a).reverse++s tmp))
  have hh := Eval.seq h₁ h₂
  have he : update (update (update (update s a []) tmp ((s a).reverse++s tmp)) tmp []) b
      (((update (update s a []) tmp ((s a).reverse++s tmp)) tmp).reverse ++
        (update (update s a []) tmp ((s a).reverse++s tmp)) b) =
      update (update s a []) b (s a) := by
    funext j
    by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjt : j=tmp <;>
      simp_all
  rw [he] at hh
  convert hh using 1 <;> simp [move,ht]; omega

lemma Eval.move_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (w : List Bool) :
    Eval (move a b tmp) (single a w) (single b w) (4*w.length+3) := by
  have h := eval_move hab hat hbt (single a w) (by simp [hab.symm]) (by simp [hat.symm])
  have he : update (update (single a w) a []) b w=single b w := by
    simp [single,update_idem]
  simpa only [single_self,he] using h

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

/-- Identity has no operation of unbounded cost. -/
def identity (ca : A → List Bool) : Procedure ca ca id where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .skip
  bound := TimeBound.variable+1
  correct a := ⟨1,by simp,Eval.skip _⟩
  size a := by simp; omega

/-- Composition uses disjoint scratch banks and an actual order-preserving
stack transfer. -/
def comp (q : Procedure cb cc g) (p : Procedure ca cb f) : Procedure ca cc (g ∘ f) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.rename Sum.inl)
    (.seq (move (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.rename (Sum.inr ∘ Sum.inl)))
  bound := 5*p.bound + q.bound.comp (p.bound+1) + 5
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct (f a)
    refine ⟨1+t+(1+(4*(cb (f a)).length+3)+u),?_,?_⟩
    · have hsize := p.size a
      have hu' := hu.trans (q.bound.monotone (Nat.add_le_add_right hsize 1))
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp] at *
      omega
    · exact Eval.seq (he.rename_single Sum.inl Sum.inl_injective)
        (Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
          (hq.rename_single (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)))
  size a := by
    have hs := (q.size (f a)).trans (q.bound.monotone (Nat.add_le_add_right (p.size a) 1))
    simp only [comp_apply,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_comp]
    omega

/-- Reinterpret equal input/output words, with no additional computation. -/
def recode {A' B' : Type} (p : Procedure ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a, ca (e a)=ca' a) (ho : ∀ a, cb (f (e a))=cb' (f' a)) :
    Procedure ca' cb' f' where
  Registers := p.Registers
  finite := p.finite
  decEq := p.decEq
  input := p.input
  output := p.output
  program := p.program
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he⟩ := p.correct (e a)
    rw [hi,ho] at he
    rw [hi] at ht
    exact ⟨t,ht,he⟩
  size a := by simpa only [hi,ho] using p.size (e a)

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.ProcedurePairs
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Serialization of a typed pair. Only the first field needs a delimiter. -/
def pairCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) : List Bool :=
  codeWord (ca p.1) ++ cb p.2
@[simp] lemma pairCode_length {A B : Type} (ca : A → List Bool) (cb : B → List Bool) (p : A×B) :
    (pairCode ca cb p).length=2*(ca p.1).length+1+(cb p.2).length := by
  simp [pairCode]

def both (a b : K) (x y : List Bool) : Store K := update (single a x) b y
@[simp] lemma both_first {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y a=x := by
  simp [both,hab]
@[simp] lemma both_second (a b : K) (x y : List Bool) : both a b x y b=y := by simp [both]
lemma both_comm {a b : K} (hab : a≠b) (x y : List Bool) : both a b x y=both b a y x := by
  exact update_comm hab _ _ _
@[simp] lemma both_nil_left (a b : K) (y : List Bool) : both a b [] y=single b y := by
  simp [both,single]
@[simp] lemma both_nil_right {a b : K} (hab : a≠b) (x : List Bool) : both a b x []=single a x := by
  exact update_eq_self_iff.mpr (by simp [hab.symm])

lemma extend_single_both (f : K → L) (hf : Injective f) (i : K) (x : List Bool)
    (k : L) (y : List Bool) (hk : ∀ a, f a≠k) :
    extend f (single i x) (single k y)=both (f i) k x y := by
  funext l
  by_cases hl : ∃ a, f a=l
  · obtain ⟨a,rfl⟩ := hl
    by_cases ha : a=i
    · subst a; simp [hf.extend_apply,both,hk]
    · have hf' : f a≠f i := fun hh => ha (hf hh)
      simp [hf.extend_apply,single,both,ha,hf',hk]
  · have hli : l≠f i := fun hh => hl ⟨i,hh.symm⟩
    rw [extend_apply' _ _ _ hl]
    by_cases hlk : l=k <;> simp [both,single,hli,hlk]

lemma Eval.rename_both {p : Program K} {i o : K} {x y : List Bool} {t : ℕ}
    (h : Eval p (single i x) (single o y) t) (f : K → L) (hf : Injective f)
    (k : L) (z : List Bool) (hk : ∀ a, f a≠k) :
    Eval (p.rename f) (both (f i) k x z) (both (f o) k y z) t := by
  simpa only [extend_single_both f hf _ _ k z hk] using h.rename f hf (single k z)

lemma eval_copy_single {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (w : List Bool) :
    Eval (copy a b tmp) (single a w) (both a b w w) (7*w.length+7) := by
  have he : update (update (single a w) b w) tmp []=both a b w w := by
    apply update_eq_self_iff.mpr
    simp [single,hat.symm,hbt.symm]
  simpa only [single_self,single_other _ hab.symm,single_other _ hat.symm,List.length_nil,
    Nat.mul_zero,Nat.add_zero,he] using eval_copy hab hat hbt (single a w)

def threeRegs (a b c : K) : Fin 3 → K := ![a,b,c]
lemma threeRegs_inj {K : Type} [DecidableEq K] {a b c : K} (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective (RationalHitting.StackLanguage.threeRegs a b c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [threeRegs]

/-- Prefix a record in its original order, consuming the first stack. -/
def prependRecord (a b tmp : K) : Program K :=
  .seq (reverse a tmp) (packRecord.rename (threeRegs tmp b a))

lemma eval_prependRecord {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (s : Store K) (ht : s tmp=[]) :
    Eval (prependRecord a b tmp) s
      (update (update s a []) b (codeWord (s a)++s b)) (6*(s a).length+5) := by
  let f := threeRegs tmp b a
  have hf : Injective f := threeRegs_inj hbt.symm hat.symm hab.symm
  let u := update (update s a []) tmp (s a).reverse
  have h₁ : Eval (reverse a tmp) s u (2*(s a).length+1) := by
    simpa only [ht,List.append_nil] using eval_reverse hat s
  have h₂ := eval_rename_from f hf u (eval_packRecord (fun k => u (f k)))
  simp only [extend_update_store f hf,extend_pull_store f hf] at h₂
  have he : update (update u (f 0) []) (f 1) (codeWord (u (f 0)).reverse++u (f 1)) =
      update (update s a []) b (codeWord (s a)++s b) := by
    funext k
    by_cases hka : k=a <;> by_cases hkb : k=b <;> by_cases hkt : k=tmp <;>
      simp_all [u,f,threeRegs]
  rw [he] at h₂
  have hh := Eval.seq h₁ h₂
  convert hh using 1 <;> simp [prependRecord,u,f,threeRegs] ; omega

lemma eval_prependRecord_both {a b tmp : K} (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp)
    (x y : List Bool) :
    Eval (prependRecord a b tmp) (both a b x y) (single b (codeWord x++y)) (6*x.length+5) := by
  have ht : both a b x y tmp=[] := by simp [both,single,hat.symm,hbt.symm]
  have he : update (update (both a b x y) a []) b (codeWord x++y)=single b (codeWord x++y) := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_prependRecord hab hat hbt (both a b x y) ht

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : A → C}

def pair (p : Procedure ca cb f) (q : Procedure ca cc g) :
    Procedure ca (pairCode cb cc) (fun a => (f a,g a)) where
  Registers := p.Registers ⊕ (q.Registers ⊕ Unit)
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (copy (Sum.inl p.input) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
    (.seq (p.program.rename Sum.inl)
      (.seq (q.program.rename (Sum.inr ∘ Sum.inl))
        (prependRecord (Sum.inl p.output) (Sum.inr (Sum.inl q.output)) (Sum.inr (Sum.inr ())))))
  bound := 7*TimeBound.variable + 7*p.bound + q.bound + 16
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    obtain ⟨u,hu,hq⟩ := q.correct a
    refine ⟨1+(7*(ca a).length+7)+(1+t+(1+u+(6*(cb (f a)).length+5))),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · have hp' := hp.rename_both (Sum.inl : p.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) Sum.inl_injective (Sum.inr (Sum.inl q.input)) (ca a)
        (by intro k; simp)
      have hq' := hq.rename_both (Sum.inr ∘ Sum.inl : q.Registers → p.Registers ⊕ (q.Registers ⊕ Unit)) (Sum.inr_injective.comp Sum.inl_injective)
        (Sum.inl p.output) (cb (f a)) (by intro k; simp)
      simp only [comp_apply] at hq'
      rw [both_comm (by simp : (Sum.inr (Sum.inl q.input) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output),
        both_comm (by simp : (Sum.inr (Sum.inl q.output) : p.Registers ⊕ (q.Registers ⊕ Unit))≠Sum.inl p.output)] at hq'
      exact Eval.seq (eval_copy_single (by simp) (by simp) (by simp) _)
        (Eval.seq hp' (Eval.seq hq' (eval_prependRecord_both (by simp) (by simp) (by simp) _ _)))
  size a := by
    have hp := p.size a
    have hq := q.size a
    simp only [pairCode_length,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

lemma eval_clear_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (clear a) (both a b x y) (single b y) (2*x.length+1) := by
  have he : update (both a b x y) a []=single b y := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,he] using eval_clear a (both a b x y)

lemma eval_reverse_both {a b : K} (hab : a≠b) (x y : List Bool) :
    Eval (reverse a b) (both a b x y) (single b (x.reverse++y)) (2*x.length+1) := by
  have he : update (update (both a b x y) a []) b (x.reverse++y)=single b (x.reverse++y) := by
    funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all [both,single]
  simpa only [both_first hab,both_second,he] using eval_reverse hab (both a b x y)

lemma eval_reverse_single {a b : K} (hab : a≠b) (x : List Bool) :
    Eval (reverse a b) (single a x) (single b x.reverse) (2*x.length+1) := by
  simpa only [both_nil_right hab,List.append_nil] using eval_reverse_both hab x []

lemma eval_clear_single (a : K) (x : List Bool) :
    Eval (clear a) (single a x) (fun _ => []) (2*x.length+1) := by
  simpa [single,update_idem] using eval_clear a (single a x)

/-- A finite literal is written by a finite sequence; it is not a primitive
which can materialize a word of unbounded length in one step. -/
def pushWord (k : K) : List Bool → Program K
  | [] => .skip
  | b::w => .seq (pushWord k w) (.push k b)
lemma eval_pushWord (k : K) (w : List Bool) (s : Store K) :
    Eval (pushWord k w) s (update s k (w++s k)) (2*w.length+1) := by
  induction w with
  | nil => simpa [pushWord] using Eval.skip s
  | cons b w ih =>
    have hp := Eval.push k b (update s k (w++s k))
    have hh := Eval.seq ih hp
    convert hh using 1 <;> simp [pushWord]; omega

lemma eval_unpack_pair (x y : List Bool) :
    Eval unpackRecord (single (0 : Fin 3) (codeWord x++y))
      (both 0 1 y x.reverse) (5*x.length+8) := by
  have he := eval_unpackRecord x y (single (0 : Fin 3) (codeWord x++y)) (by simp) (by simp)
  have hs : update (update (update (single (0 : Fin 3) (codeWord x++y)) 0 y) 1 x.reverse) 2 [] =
      both 0 1 y x.reverse := by
    funext k; fin_cases k <;> simp [single,both]
  simpa only [single_other _ (by decide : (1 : Fin 3)≠0),List.append_nil,hs] using he

namespace Procedure
variable {A B : Type}

def const (ca : A → List Bool) (cb : B → List Bool) (b : B) : Procedure ca cb (fun _ => b) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .seq (clear ()) (pushWord () (cb b))
  bound := 2*TimeBound.variable + TimeBound.const (2*(cb b).length+3)
  correct a := by
    refine ⟨1+(2*(ca a).length+1)+(2*(cb b).length+1),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_clear_single () _) (by simpa [single] using eval_pushWord () (cb b) (fun _ => []))
  size a := by simp; omega

def fst (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) ca Prod.fst where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 2
  program := .seq unpackRecord (.seq (clear 0) (reverse 1 2))
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(1+(2*(cb a.2).length+1)+(2*(ca a.1).length+1)),?_,?_⟩
    · simp; omega
    · exact Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
        (Eval.seq (eval_clear_both (by decide) _ _)
          (by simpa only [List.reverse_reverse,List.length_reverse] using
            eval_reverse_single (by decide : (1 : Fin 3)≠2) (ca a.1).reverse))
  size a := by simp; omega

def snd (ca : A → List Bool) (cb : B → List Bool) : Procedure (pairCode ca cb) cb Prod.snd where
  Registers := Fin 3
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 0
  program := .seq unpackRecord (clear 1)
  bound := 12*TimeBound.variable+12
  correct a := by
    refine ⟨1+(5*(ca a.1).length+8)+(2*(ca a.1).length+1),?_,?_⟩
    · simp; omega
    · apply Eval.seq (eval_unpack_pair (ca a.1) (cb a.2))
      rw [both_comm (by decide : (0 : Fin 3)≠1)]
      simpa only [List.length_reverse] using eval_clear_both (by decide : (1 : Fin 3)≠0) (ca a.1).reverse (cb a.2)
  size a := by simp; omega

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.ProcedureControl
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Procedure
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}

end Procedure

def splitPair {K : Type} [DecidableEq K] (a b tmp : K) : Program K :=
  .seq (unpackRecord.rename (threeRegs b tmp a)) (reverse tmp a)

lemma eval_splitPair {K : Type} [DecidableEq K] {a b tmp : K}
    (hab : a≠b) (hat : a≠tmp) (hbt : b≠tmp) (x y : List Bool) :
    Eval (splitPair a b tmp) (single b (codeWord x++y)) (both a b x y) (7*x.length+10) := by
  let f := threeRegs b tmp a
  have hf : Injective f := threeRegs_inj hbt hab.symm hat.symm
  have he := (eval_unpack_pair x y).rename f hf (fun _ => [])
  have hx : extend f (both (0 : Fin 3) 1 y x.reverse) (fun _ => [])=both b tmp y x.reverse := by
    simp only [both,extend_update_store f hf,extend_single f hf]
    rfl
  rw [extend_single f hf,hx] at he
  have hrev := eval_reverse hat.symm (both b tmp y x.reverse)
  have heq : update (update (both b tmp y x.reverse) tmp []) a
      ((both b tmp y x.reverse tmp).reverse++both b tmp y x.reverse a)=both a b x y := by
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=tmp <;>
      simp_all [both,single]
  rw [heq] at hrev
  have hh := Eval.seq he hrev
  convert hh using 1 <;> simp [splitPair,f,threeRegs,both] ; omega

lemma extend_both {K L : Type} [DecidableEq K] [DecidableEq L] (f : K → L) (hf : Injective f)
    (i j : K) (x y : List Bool) :
    extend f (both i j x y) (fun _ => [])=both (f i) (f j) x y := by
  simp only [both,extend_update_store f hf,extend_single f hf]

namespace Procedure
variable {A B C K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool} {f : A×B → C}

/-- Package an independently proved two-input clean register routine as a
serialized procedure. Its polynomial bound is not an operation oracle: the
actual Eval proof is required. -/
def fromBinary (p : Program K) (i j o : K) (hij : i≠j) (bnd : TimeBound)
    (hp : ∀ a b, ∃ t ≤ bnd.eval ((ca a).length+(cb b).length+1),
      Eval p (both i j (ca a) (cb b)) (single o (cc (f (a,b)))) t)
    (hs : ∀ a b, (cc (f (a,b))).length ≤ bnd.eval ((ca a).length+(cb b).length+1)) :
    Procedure (pairCode ca cb) cc f where
  Registers := K ⊕ Unit
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inl j
  output := Sum.inl o
  program := .seq (splitPair (Sum.inl i) (Sum.inl j) (Sum.inr ())) (p.rename Sum.inl)
  bound := bnd + 7*TimeBound.variable+12
  correct a := by
    obtain ⟨t,ht,he⟩ := hp a.1 a.2
    refine ⟨1+(7*(ca a.1).length+10)+t,?_,?_⟩
    · have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
      have ht' := ht.trans (bnd.monotone hh)
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      simp only [pairCode_length] at *
      omega
    · exact Eval.seq (eval_splitPair (by simpa using hij) (by simp) (by simp) _ _)
        (by simpa only [extend_single Sum.inl Sum.inl_injective,extend_both Sum.inl Sum.inl_injective]
          using he.rename (Sum.inl : K → K ⊕ Unit) Sum.inl_injective (fun _ => []))
  size a := by
    have hh : (ca a.1).length+(cb a.2).length+1 ≤ (pairCode ca cb a).length+1 := by simp; omega
    have ht := (hs a.1 a.2).trans (bnd.monotone hh)
    simp only [Prod.mk.eta] at ht
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

def boolCode (b : Bool) : List Bool := [b]
@[simp] lemma boolCode_length (b : Bool) : (boolCode b).length=1 := rfl

namespace Procedure
variable {A B K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {f g : A → B}

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Unary loop count. These symbols are explicitly popped by the loop body. -/
def unaryCode (n : ℕ) : List Bool := List.replicate n true
@[simp] lemma unaryCode_length (n : ℕ) : (unaryCode n).length=n := by simp [unaryCode]
@[simp] lemma unaryCode_zero : unaryCode 0=[] := rfl
@[simp] lemma unaryCode_succ (n : ℕ) : unaryCode (n+1)=true::unaryCode n := rfl

namespace Procedure
variable {A : Type} {ca : A → List Bool} {f : A → A}

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Feasibility
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.TimeBound

def power (p : TimeBound) : ℕ → TimeBound
  | 0 => 1
  | n+1 => power p n*p
instance : Pow TimeBound ℕ := ⟨power⟩
@[simp] lemma eval_pow (p : TimeBound) (k n : ℕ) : (p^k).eval n=(p.eval n)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (p^k*p).eval n=(p.eval n)^(k+1)
    rw [eval_mul,ih,pow_succ]
end RationalHitting.TimeBound

namespace RationalHitting.StackLanguage
open Function

lemma add_bits_length (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length := by
  have hh := wordValue_lt (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at hh
  exact (by rw [Nat.size_eq_bits_len,Nat.size_le]; exact hh :
    (a+b).bits.length≤(addWord a.bits b.bits).length) |>.trans (addWord_length _ _)

lemma eval_normalize_single {K : Type} [DecidableEq K] {a tmp flag : K}
    (hat : a≠tmp) (haf : a≠flag) (htf : tmp≠flag) (w : List Bool) :
    ∃ t≤7*w.length+16, Eval (normalize a tmp flag) (single a w)
      (single a (wordValue w).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_normalize hat haf htf (single a w)
  have hx : update (update (update (single a w) a (normalizeWord w)) tmp []) flag []=
      single a (wordValue w).bits := by
    funext k
    by_cases ha : k=a <;> by_cases ht : k=tmp <;> by_cases hf : k=flag <;>
      simp_all [single]
  rw [single_self,hx] at he
  refine ⟨t,?_,he⟩
  simpa [hat.symm,haf.symm] using ht

def addClean : Program (Fin 5) := .seq (add 0 1 2 3 4) (normalize 0 3 4)
lemma eval_addClean (a b : ℕ) : ∃ t≤50*(a.bits.length+b.bits.length+1)^2,
    Eval addClean (both (0 : Fin 5) 1 a.bits b.bits) (single 0 (a+b).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_add (a:=(0 : Fin 5)) (b:=1) (out:=2) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (both 0 1 a.bits b.bits)
  have hx : update (update (update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
      0 (addWord a.bits b.bits)) 1 []) 2 []) 3 []) 4 []=single 0 (addWord a.bits b.bits) := by
    funext k; fin_cases k <;> simp [single,both]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,hx] at he
  obtain ⟨u,hu,he'⟩ := eval_normalize_single (a:=(0 : Fin 5)) (tmp:=3) (flag:=4)
    (by decide) (by decide) (by decide) (addWord a.bits b.bits)
  simp only [addWord_value,wordValue_bits] at he'
  refine ⟨1+t+u,?_,Eval.seq he he'⟩
  have hl := addWord_length a.bits b.bits
  simp [both,single] at ht
  nlinarith only [ht,hu,hl,Nat.zero_le (a.bits.length^2),Nat.zero_le (b.bits.length^2)]

namespace Procedure

def binaryAdd : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  fromBinary addClean 0 1 0 (by decide) (50*TimeBound.variable^2)
    (by intro a b; simpa using eval_addClean a b) (by
      intro a b
      have h := add_bits_length a b
      simp
      nlinarith only [h,Nat.zero_le ((a.bits.length+b.bits.length)^2)])

def binaryMul : Procedure (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  fromBinary multiplyClean 0 1 0 (by decide) (200*(TimeBound.variable+1)^4)
    (by
      intro a b
      obtain ⟨t,ht,he⟩ := eval_multiplyClean (both (0 : Fin 8) 1 a.bits b.bits)
        (by intro k hk; simp [both,single,show k≠0 by omega,show k≠1 by omega])
        (a.bits.length+b.bits.length+1) (by simp; omega) (by simp; omega)
      have hx : update (update (both (0 : Fin 8) 1 a.bits b.bits) 0 (a*b).bits) 1 []=
          single 0 (a*b).bits := by funext k; by_cases h0 : k=0 <;> by_cases h1 : k=1 <;> simp_all [both,single]
      simp only [both_first (by decide : (0 : Fin 8)≠1),both_second,wordValue_bits,hx] at he
      exact ⟨t,ht,he⟩)
    (by
      intro a b
      have hl : (a*b).bits.length≤a.bits.length+b.bits.length := by
        simpa only [wordValue_bits] using product_bits_length a.bits b.bits
      have hpow : a.bits.length+b.bits.length+2≤(a.bits.length+b.bits.length+2)^4 :=
        Nat.le_self_pow (by omega) _
      simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_pow,
        TimeBound.eval_add,TimeBound.eval_variable,]
      simp only [Nat.add_assoc, show (1:ℕ)+1=2 from rfl] at hpow ⊢
      omega)

end Procedure
namespace Feasible

end Feasible
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

/-- Reusable dense records. Individual word lengths need not be fixed. -/
def listCode {A : Type} (ca : A → List Bool) (l : List A) : List Bool :=
  l.flatMap (fun a => codeWord (ca a))
@[simp] lemma listCode_nil {A : Type} (ca : A → List Bool) : listCode ca []=[] := rfl
@[simp] lemma listCode_cons {A : Type} (ca : A → List Bool) (a : A) (l : List A) :
    listCode ca (a::l)=codeWord (ca a)++listCode ca l := rfl
@[simp] lemma listCode_append {A : Type} (ca : A → List Bool) (l m : List A) :
    listCode ca (l++m)=listCode ca l++listCode ca m := by simp [listCode]
@[simp] lemma listCode_singleton {A : Type} (ca : A → List Bool) (a : A) :
    listCode ca [a]=codeWord (ca a) := by simp

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

def tableStateCode {A B : Type} (ca : A → List Bool) (cb : B → List Bool) :=
  pairCode ca (pairCode unaryCode (listCode cb))

@[simp] lemma tableStateCode_length {A B : Type} (ca : A → List Bool)
    (cb : B → List Bool) (a : A × (ℕ × List B)) :
    (tableStateCode ca cb a).length = 2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+2 := by
  simp [tableStateCode]; omega

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

/-- Canonical storage format for the compositional finite-program proofs. -/
class Coding (A : Type) where
  code : A → List Bool
export Coding (code)

instance : Coding ℕ := ⟨Nat.bits⟩
instance : Coding Bool := ⟨boolCode⟩
instance {A B : Type} [Coding A] [Coding B] : Coding (A×B) := ⟨pairCode code code⟩
instance {A : Type} [Coding A] : Coding (List A) := ⟨listCode code⟩
instance {A : Type} [Coding A] (P : A → Prop) : Coding {a // P a} := ⟨fun a => code a.val⟩

structure Unary where
  val : ℕ
  deriving DecidableEq
instance : Coding Unary := ⟨fun n => unaryCode n.val⟩

structure BitWord where
  val : List Bool
  deriving DecidableEq
instance : Coding BitWord := ⟨BitWord.val⟩

/-- Polynomial time means a concrete finite clean stack program and actual
step bound, through Procedure. It is not machine advice or an oracle. -/
@[fun_prop] def Poly {A B : Type} [Coding A] [Coding B] (f : A → B) : Prop :=
  Feasible code code f

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G : Type*} [Group G]

/-- The space of right cosets, with the subgroup acting on the left. -/
abbrev Cosets (Γ : Subgroup G) := Quotient (QuotientGroup.rightRel Γ)

/-- The right coset containing a representative. -/
abbrev coset (Γ : Subgroup G) (x : G) : Cosets Γ := Quotient.mk _ x

/-- The subgroup of `Γ` consisting of the elements conjugated back into `Γ` by `z`. -/
def intersection (Γ : Subgroup G) (z : G) : Subgroup Γ :=
  Γ.comap ((MulAut.conj z).toMonoidHom.comp Γ.subtype)

/-- Right multiplication acts on the right cosets by permutations. -/
def rightMul (Γ : Subgroup G) (y : G) : Cosets Γ ≃ Cosets Γ where
  toFun := Quotient.map (· * y) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  invFun := Quotient.map (· * y⁻¹) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  left_inv := by rintro ⟨x⟩; change coset _ (x * y * y⁻¹) = coset Γ x; simp
  right_inv := by rintro ⟨x⟩; change coset _ (x * y⁻¹ * y) = coset Γ x; simp

/-- The individual branches are independent of the representatives of their *indices*. -/
def branch (Γ : Subgroup G) (z x : G) : Cosets (intersection Γ z) → Cosets Γ :=
  Quotient.lift (fun a : Γ => coset Γ (z * a * x)) fun a b h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hi := QuotientGroup.rightRel_apply.mp h
    change z * ((b : G) * (a : G)⁻¹) * z⁻¹ ∈ Γ at hi
    simpa [mul_assoc] using hi

/-- Changing the frame representative permutes the branches. -/
theorem branch_translate (Γ : Subgroup G) (z x : G) (a : Γ)
    (i : Cosets (intersection Γ z)) :
    branch Γ z (a * x) i = branch Γ z x (rightMul (intersection Γ z) a i) := by
  rcases i with ⟨b⟩
  change coset Γ (z * b * (a * x)) = coset Γ (z * ((b * a : Γ) : G) * x)
  simp [mul_assoc]

/-- Any symmetric sum of branch values is invariant under changing the frame representative. -/
theorem sum_branches_translate {M : Type*} [AddCommMonoid M] (Γ : Subgroup G)
    (z x : G) [Fintype (Cosets (intersection Γ z))] (a : Γ) (f : Cosets Γ → M) :
    ∑ i, f (branch Γ z (a * x) i) = ∑ i, f (branch Γ z x i) := by
  simp_rw [branch_translate Γ z x a]
  exact Equiv.sum_comp (rightMul (intersection Γ z) a) (fun i => f (branch Γ z x i))

/-- The finite Hecke average on the actual quotient, with normalized weights. -/
noncomputable def average (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) : Cosets Γ → ℝ :=
  Quotient.lift (fun x => (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
    ∑ i, f (branch Γ z x i)) fun a b h => by
      congr 1
      let γ : Γ := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
      have hγ : (γ : G) * a = b := by simp [γ]
      rw [← hγ]
      exact (sum_branches_translate Γ z a γ f).symm

/-- Evaluation of the descended average at a representative. -/
theorem average_coset (Γ : Subgroup G) (z x : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) :
    average Γ z f (coset Γ x) = (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
      ∑ i, f (branch Γ z x i) := rfl

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

/-- A word acts first by its first listed motion and last by its last listed motion. -/
def motion (step : I → G) : (n : ℕ) → (Fin n → I) → G
  | 0, _ => 1
  | n+1, w => motion step n (Fin.tail w) * step (w 0)

variable (Γ : Subgroup G) (z : G)

/-- A representative motion for each of the Hecke branches. -/
noncomputable def step (i : Cosets (intersection Γ z)) : G := z * (i.out : G)

variable [Fintype (Cosets (intersection Γ z))]

/-- The finite sample space for a Cesàro average of positive length. -/
abbrev Samples (I : Type*) (n : ℕ) := (j : Fin (n+1)) × (Fin j.val → I)

/-- Exact rational weight of one sample: choose the length uniformly and then each letter uniformly. -/
def weight (I : Type*) [Fintype I] (n : ℕ) (s : Samples I n) : ℚ :=
  ((n : ℚ) + 1)⁻¹ * ((Fintype.card I : ℚ)⁻¹)^s.1.val

/-- These rational weights are positive. -/
theorem weight_pos [Fintype I] [Nonempty I] (n : ℕ) (s : Samples I n) :
    0 < weight I n s := by unfold weight; positivity

/-- The rational sample weights sum to one. -/
theorem sum_weight [Fintype I] [Nonempty I] (n : ℕ) :
    ∑ s : Samples I n, weight I n s = 1 := by
  rw [Fintype.sum_sigma]
  have hc : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp [weight, mul_comm, inv_pow, hc, ne_of_gt (by positivity : 0 < (n : ℚ) + 1)]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceDomain
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- Boundary ties are resolved so that every orbit meets the chosen domain exactly once. -/
def ExactTile (D : Set G) : Prop := ∀ x : G, ∃! a : Γ, (a : G) * x ∈ D

/-- The domain for a subgroup is assembled from translates indexed by its right cosets. -/
noncomputable def expandedTile (S : Subgroup Γ) (D : Set G) : Set G :=
  ⋃ i : Cosets S, (i.out : G) • D

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- Conjugation identifies the two intersection subgroups. -/
def conjugateIndex (z : G) : intersection Γ z ≃* intersection Γ z⁻¹ where
  toFun h := ⟨⟨z * ((h : Γ) : G) * z⁻¹, h.property⟩, by
    change z⁻¹ * (z * ((h : Γ) : G) * z⁻¹) * z⁻¹⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  invFun h := ⟨⟨z⁻¹ * ((h : Γ) : G) * z, by
    have hp := h.property
    change z⁻¹ * ((h : Γ) : G) * z⁻¹⁻¹ ∈ Γ at hp
    rwa [inv_inv] at hp⟩, by
    change z * (z⁻¹ * ((h : Γ) : G) * z) * z⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  left_inv h := by ext; change z⁻¹ * (z * _ * z⁻¹) * z = _; simp [mul_assoc]
  right_inv h := by ext; change z * (z⁻¹ * _ * z) * z⁻¹ = _; simp [mul_assoc]
  map_mul' a b := by ext; change z * (_ * _) * z⁻¹ = (z * _ * z⁻¹) * (z * _ * z⁻¹); simp [mul_assoc]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceHaar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

/-- The Haar measure on the frame quotient obtained from a fundamental tile. -/
noncomputable def tileHaar (D : Set G) : Measure (Cosets Γ) :=
  (μ.restrict D).map (coset Γ)

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The addresses with specified residue. -/
def fiber (π : G → H) (c : H) : Finset G :=
  univ.filter (fun x => π x = c)

/-- Sum of the entries whose addresses reduce to the given residue. -/
def histogram {R : Type*} [AddCommMonoid R] (π : G → H) (A : G → R) (c : H) : R :=
  ∑ x ∈ fiber π c, A x

/-- Uniform rational expectation conditional on one residue. -/
def residueMean (π : G → H) (f : G → ℚ) (c : H) : ℚ :=
  histogram π f c / (fiber π c).card

section Group

variable [Group G] [Group H]

omit [Fintype H] in
theorem sum_translate (π : G →* H) (A : G → ℚ) (c : H) (x : G) :
    (∑ h ∈ fiber π c, A (h * x)) = histogram π A (c * π x) := by
  apply sum_bij' (fun h _ => h * x) (fun y _ => y * x⁻¹)
  · intro h hh
    simp [fiber, map_mul, (mem_filter.mp hh).2]
  · intro y hy
    simp [fiber, map_mul, (mem_filter.mp hy).2]
  · intros; simp
  · intros; simp
  · intros; rfl

omit [Fintype H] in
/-- Each nonempty deck residue contains as many elements as the kernel. -/
theorem fiber_card_eq_kernel (π : G →* H) (hπ : Function.Surjective π) (c : H) :
    (fiber π c).card = (fiber π 1).card := by
  obtain ⟨x, rfl⟩ := hπ c
  have hc := sum_translate π (fun _ => 1) 1 x
  simpa [histogram, eq_comm] using hc

end Group

variable [DecidableEq J]

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

/-- The increment of the squared deviation when the next pack is moved by
translation `h`. Its mean at a relative bin `b` is uniform in the tile. -/
def increment (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) : ℚ :=
  ∑ b, ∑ x,
    ((candidate b (h * x) - mean b)^2 +
      2 * prior b x * (candidate b (h * x) - mean b))

/-- The part of the increment invariant under the deck translation. -/
def offset (prior candidate : B → G → ℚ) (mean : B → ℚ) : ℚ :=
  ∑ b, ∑ x, ((candidate b x - mean b)^2 - 2 * prior b x * mean b)

/-- The rational score evaluated for a residue, using two histograms for each
relative bin and a common kernel denominator. -/
def conditionalScore (π : G →* H) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : H) : ℚ :=
  offset prior candidate mean + 2 *
    ∑ b, (∑ v, histogram π (candidate b) (c * v) * histogram π (prior b) v) /
      (fiber π 1).card

/-- Choose the first minimum from an ordered list of children. -/
def chooseResidue (score : H → ℚ) (children : List H) : Option H :=
  children.argmin score

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckTower
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The deck group is finite by its faithful four-coordinate representation. -/
noncomputable instance deckFintype (l : ℕ) : Fintype (Deck l) := by
  let e := QuaternionAlgebra.equivProd (2 : ZMod (7^l)) 0 3
  let f (x : Deck l) := e (deckAddress l x).val
  have hi : Function.Injective f :=
    e.injective.comp (Units.val_injective.comp (deckAddress_injective l))
  let := Finite.of_injective f hi
  exact Fintype.ofFinite _

/-- Equality of product residue labels is decidable. -/
noncomputable instance deckDecidableEq (l : ℕ) : DecidableEq (Deck l) := Classical.decEq _

theorem gamma_antitone_local {d l : ℕ} (h : d ≤ l) : gamma l ≤ gamma d := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (gamma_next l).trans ih

/-- Reduction of a tile address to a shallower congruence cover. -/
def deckReduction {d l : ℕ} (h : d ≤ l) : Deck l →* Deck d :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hx => gamma_antitone_local h hx)

/-- Every shallower tile has a lift to the deeper cover. -/
theorem deckReduction_surjective {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (deckReduction h) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _

/-- Simultaneous reduction in all surface factors of the product host. -/
def productReduction (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    (Fin q → Deck l) →* (Fin q → Deck d) :=
  MonoidHom.piMap (fun _ => deckReduction h)

/-- All product-tile residues lift independently in every factor. -/
theorem productReduction_surjective (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (productReduction q h) :=
  Function.Surjective.piMap (fun _ => deckReduction_surjective h)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- The natural numerator formed from raw physical count arrays. -/
def numerator (π : G →* H) (A C : B → G → ℕ) (c : H) : ℕ :=
  ∑ b, ∑ v, histogram π (C b) (c*v) * histogram π (A b) v

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

/-- The positive terms in the cleared-denominator score for one finite candidate. -/
def positive (D : ℕ) (A C : B → G → ℕ) : ℕ :=
  ∑ t, (D * Fintype.card G * (∑ g, C t g * C t g) +
    2*D*(∑ g, A t g)*(∑ g, C t g))

/-- Cleared-denominator contribution of the previously centered mean plus the current mean. -/
def negative (T : B → ℕ) (C : B → G → ℕ) : ℕ :=
  ∑ t, 2*Fintype.card G * T t * ∑ g, C t g

/-- The exact score of a candidate before its deck digits are exposed. -/
def uniformScore (A C : B → G → ℕ) (base mean : B → ℚ) : ℚ :=
  (∑ h, increment (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean h) / Fintype.card G

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeRotation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- The real frame group before dividing out its central sign. -/
abbrev SL := SpecialLinearGroup (Fin 2) ℝ

/-- Rotations in the coordinates of the real splitting of the quaternion order. -/
noncomputable def rotation (t : ℝ) : SL :=
  ⟨!![cos t, √3 * sin t; -sin t / √3, cos t], by
    have h : √(3:ℝ) ≠ 0 := by positivity
    simp [det_fin_two]; field_simp; nlinarith [sin_sq_add_cos_sq t]⟩

/-- The elliptic generator of §5.2, given by its angle in the rotation group. -/
noncomputable def elliptic : SL := rotation (arccos (-5/7))

theorem sqrt_three_sq : (√(3:ℝ))^2 = 3 := sq_sqrt (by norm_num)
theorem sqrt_two_sq : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)

theorem sin_angle : sin (arccos (-5/7)) = (2*√2) * √3 / 7 := by
  rw [sin_arccos]
  have h : 0 ≤ ((2*√(2:ℝ)) * √3 / 7) := by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) h).mp
  rw [sq_sqrt (by norm_num)]
  ring_nf; rw [sqrt_two_sq, sqrt_three_sq]; norm_num

/-- Seven times the elliptic generator is exactly the integral matrix of `-5+2k`. -/
theorem elliptic_numerator : (7 : ℝ) • (elliptic : Mat) = split ⟨-5,0,0,2⟩ := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elliptic, rotation, split, cos_arccos (by norm_num : (-1:ℝ) ≤ -5/7)
      (by norm_num : (-5:ℝ)/7 ≤ 1), sin_angle] <;>
    field_simp
  ring_nf
  exact sqrt_three_sq

/-- Angle addition is matrix multiplication. -/
theorem rotation_add (s t : ℝ) : rotation (s+t) = rotation s * rotation t := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  change (rotation (s+t) : Mat) = (rotation s : Mat) * (rotation t : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, cos_add, sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Rotation through zero is the identity. -/
theorem rotation_zero : rotation 0 = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Reversing the angle inverts the rotation. -/
theorem rotation_neg (t : ℝ) : rotation (-t) = (rotation t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotation_add, neg_add_cancel, rotation_zero]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeDenominators
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix BorderVNP.Hecke
open scoped Matrix

/-- Multiplying a motion and its inverse by `7^a` gives integral quaternions. -/
def Clears (g : SL) (a : ℕ) : Prop :=
  (∃ x : Order, (7:ℝ)^a • (g : Mat) = split x) ∧
    (∃ y : Order, (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split y)

/-- Inversion preserves the same denominator exponent. -/
theorem Clears.inv {g : SL} {a : ℕ} (h : Clears g a) : Clears g⁻¹ a :=
  ⟨h.2, by simpa using h.1⟩

/-- Multiplying motions adds the two denominator exponents. -/
theorem Clears.mul {g h : SL} {a b : ℕ} (hg : Clears g a) (hh : Clears h b) :
    Clears (g*h) (a+b) := by
  rcases hg with ⟨⟨s,hs⟩,⟨s',hs'⟩⟩
  rcases hh with ⟨⟨t,ht⟩,⟨t',ht'⟩⟩
  refine ⟨⟨s*t, ?_⟩, ⟨t'*s', ?_⟩⟩
  · change (7:ℝ)^(a+b) • ((g : Mat)*(h : Mat)) = _
    rw [map_mul,← hs,← ht,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [_root_.mul_inv_rev]
    change (7:ℝ)^(a+b) • (((h⁻¹:SL):Mat)*((g⁻¹:SL):Mat)) = _
    rw [map_mul,← ht',← hs',pow_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm ((7:ℝ)^a)]

/-- The lattice elements and their inverses are integral. -/
theorem clears_lattice (d : ℕ) {g : SL} (hg : g ∈ (gammaSL d).range) : Clears g 0 := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨⟨u.val.val, by simp; rfl⟩, ⟨u⁻¹.val.val, ?_⟩⟩
  rw [pow_zero,one_smul,← map_inv]
  rfl

/-- The denominator of the elliptic quaternion and its conjugate is at most seven. -/
theorem clears_elliptic : Clears elliptic 1 := by
  refine ⟨⟨_, by simpa using elliptic_numerator⟩, ⟨⟨-5,0,0,-2⟩, ?_⟩⟩
  rw [pow_one]
  change (7:ℝ) • (((rotation _)⁻¹ : SL) : Mat) = _
  rw [← rotation_neg]
  have h := elliptic_numerator
  ext i j
  have he := congrArg (fun M : Mat => M i j) h
  fin_cases i <;> fin_cases j <;> simp [elliptic,rotation,split, neg_div] at he ⊢ <;> linarith

/-- The level represented in the frame group. -/
noncomputable abbrev lattice (d : ℕ) : Subgroup SL := (gammaSL d).range

theorem split_depth (d : ℕ) (b : Order) :
    split (atDepth d b) = 1 + (7:ℝ)^d • split b := by
  simp only [atDepth,map_add,map_one,map_zsmul]
  ext i j
  simp [← Int.cast_smul_eq_zsmul ℝ]

/-- Two occurrences of the denominator suffice for conjugation of every element of
the deeper congruence subgroup. -/
theorem conjugate_lattice {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    {u : SL} (hu : u ∈ lattice (d+2*a)) : g*u*g⁻¹ ∈ lattice d := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hg
  obtain ⟨_, b, hb⟩ := v.property
  let x := atDepth d (s*b*t)
  have hm : split x = ((g * gammaSL (d+2*a) v * g⁻¹ : SL) : Mat) := by
    change split (atDepth d (s*b*t)) = (g : Mat) * split v.val.val * ((g⁻¹ : SL) : Mat)
    rw [hb,split_depth,split_depth,map_mul,map_mul,← hs,← ht]
    have h1 : (g : Mat) * ((g⁻¹ : SL) : Mat) = 1 := congrArg (fun a : SL => (a : Mat)) (mul_inv_cancel g)
    simp only [mul_add, add_mul, mul_one, h1, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [pow_add, two_mul, pow_add]
  have hn : norm x = 1 := by
    have hd := det_split x
    rw [hm,(g * gammaSL (d+2*a) v * g⁻¹).property] at hd
    exact_mod_cast hd.symm
  exact ⟨⟨normUnit x hn,hn,s*b*t,rfl⟩,Subtype.ext hm⟩

/-- A chosen Hecke step uses just one denominator seven. -/
theorem clears_step (i : Cosets (intersection (lattice 1) elliptic)) :
    Clears (step (lattice 1) elliptic i) 1 := by
  exact clears_elliptic.mul (clears_lattice 1 i.out.property)

/-- A motion sampled from the j-fold operator uses denominator at most `7^j`. -/
theorem clears_motion (j : ℕ) (w : Fin j → Cosets (intersection (lattice 1) elliptic)) :
    Clears (motion (step (lattice 1) elliptic) j w) j := by
  induction j with
  | zero => exact clears_lattice 1 (Subgroup.one_mem _)
  | succ j ih => exact (ih _).mul (clears_step _)

/-- The subgroup indexing the Hecke branches has finite index for a motion with denominator seven. -/
theorem finite_intersection_of_clears {g : SL} (hg : Clears g 1) :
    Finite (Cosets (intersection (lattice 1) g)) := by
  let e : gamma 1 ≃* lattice 1 := MonoidHom.ofInjective (gammaSL_injective 1)
  let S := (gamma 3).subgroupOf (gamma 1)
  have hs : S.FiniteIndex := by
    constructor
    change tileCount 3 ≠ 0
    rw [tileCount_eq 1]
    exact mul_ne_zero (by norm_num) tileCount_two_bounds.1.ne'
  have hm : (S.map e.toMonoidHom).FiniteIndex :=
    ⟨fun hz => hs.index_ne_zero (zero_dvd_iff.mp (hz ▸ S.index_map_dvd (f := e.toMonoidHom) e.surjective))⟩
  have hle : S.map e.toMonoidHom ≤ intersection (lattice 1) g := by
    rintro _ ⟨a, ha, rfl⟩
    change g * gammaSL 1 a * g⁻¹ ∈ lattice 1
    apply conjugate_lattice hg 1
    exact ⟨⟨a.val,ha⟩, rfl⟩
  let : (intersection (lattice 1) g).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Both correspondence indices for the specific quaternion are finite. -/
theorem finite_elliptic_indices :
    Finite (Cosets (intersection (lattice 1) elliptic)) ∧
      Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) :=
  ⟨finite_intersection_of_clears clears_elliptic, finite_intersection_of_clears clears_elliptic.inv⟩

/-- Any larger common denominator exponent also clears the motion. -/
theorem Clears.mono {g : SL} {a b : ℕ} (h : Clears g a) (hle : a ≤ b) : Clears g b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hc {M : Mat} {s : Order} (hs : (7:ℝ)^a • M = split s) :
      ∃ x : Order, (7:ℝ)^(a+c) • M = split x := by
    refine ⟨(7:ℤ)^c • s, ?_⟩
    rw [map_zsmul, ← hs, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, pow_add]
    push_cast
    rw [mul_comm]
  exact ⟨h.1.elim fun _ hs => hc hs, h.2.elim fun _ hs => hc hs⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCoverDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- The image of the lattice for a motion whose input cover is at depth `l+2a`. -/
noncomputable def movedLattice (g : SL) (d : ℕ) : Subgroup SL :=
  (lattice d).map (MulAut.conj g).toMonoidHom

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeDensity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- A determinant-one diagonal matrix. -/
noncomputable def dilation (a : ℝ) (ha : a ≠ 0) : SL :=
  ⟨!![a,0;0,a⁻¹], by simp [det_fin_two, ha]⟩

/-- The upper shear with off-diagonal coefficient `a`. -/
noncomputable def upper (a : ℝ) : SL := ⟨!![1,a;0,1], by simp [det_fin_two]⟩

/-- The lower shear with off-diagonal coefficient `a`. -/
noncomputable def lower (a : ℝ) : SL := ⟨!![1,0;a,1], by simp [det_fin_two]⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set
open scoped Matrix

theorem norm_bounded {x : Order} {g : Mat} (hg : g.det = 1)
    (h : ∀ i j, |(split x*g) i j| ≤ 3) : |norm x| ≤ 18 := by
  have hmul (a b c d : Fin 2) : |(split x*g) a b * (split x*g) c d| ≤ 9 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (h a b) (h c d) (abs_nonneg _) (by norm_num)) (by norm_num)
  have habs : |(norm x : ℝ)| ≤ 18 := calc
    _ = |(split x*g).det| := by rw [Matrix.det_mul, hg, mul_one, det_split]
    _ ≤ _ := by
      rw [Matrix.det_fin_two]
      exact (abs_sub _ _).trans (by linarith [hmul 0 0 1 1,hmul 0 1 1 0])
  exact_mod_cast habs

theorem norm_unit_factor {x₀ x z : Order} (l : ℕ) (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hz : x = x₀ + ((7:ℤ)^l * norm x₀) • z) :
    ∃ u : gamma l, x₀ * (u.val : Order) = x := by
  let a := atDepth l (star x₀*z)
  have hstar : x₀*star x₀ = QuaternionAlgebra.coe (norm x₀) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]
    congr 1
    rcases x₀ with ⟨r,i,j,k⟩
    simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm]
    ring
  have hmul : x₀ * a = x := by
    rw [hz]
    simp only [a,atDepth,mul_add,mul_one,mul_smul_comm,← mul_assoc x₀ (star x₀),
      hstar, QuaternionAlgebra.coe_mul_eq_smul, smul_smul]
  have ha : norm a = 1 := by
    have h := congrArg norm hmul
    rw [norm_mul,he] at h
    exact (mul_eq_left₀ h0).1 h
  exact ⟨⟨normUnit a ha, ha, _,rfl⟩,hmul⟩

def modCoords (m : ℕ) (x : Order) : Fin 4 → ZMod m :=
  fun i => (↑(![x.re, x.imI, x.imJ, x.imK] i) : ZMod m)

theorem common_factor {l m : ℕ} {x₀ x : Order} (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hm : (7:ℤ)^l * norm x₀ ∣ (m:ℤ))
    (hr : modCoords m x₀ = modCoords m x) : ∃ u : gamma l, x₀*(u.val : Order) = x := by
  have h (i : Fin 4) : (m:ℤ) ∣
      (![x.re, x.imI, x.imJ, x.imK] i - ![x₀.re, x₀.imI, x₀.imJ, x₀.imK] i) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    exact congrFun hr i
  obtain ⟨r,hr⟩ := hm.trans (h 0)
  obtain ⟨i,hi⟩ := hm.trans (h 1)
  obtain ⟨j,hj⟩ := hm.trans (h 2)
  obtain ⟨k,hk⟩ := hm.trans (h 3)
  exact norm_unit_factor l h0 he (z := ⟨r,i,j,k⟩) (QuaternionAlgebra.ext
    (by change x.re = x₀.re + (7^l * norm x₀)*r; linarith only [show x.re - x₀.re = _ from hr])
    (by change x.imI = x₀.imI + (7^l * norm x₀)*i; linarith only [show x.imI - x₀.imI = _ from hi])
    (by change x.imJ = x₀.imJ + (7^l * norm x₀)*j; linarith only [show x.imJ - x₀.imJ = _ from hj])
    (by change x.imK = x₀.imK + (7^l * norm x₀)*k; linarith only [show x.imK - x₀.imK = _ from hk]))

/-- A single compact set meets every left orbit of the represented level group in `SL₂(ℝ)`. -/
theorem exists_compact_representatives (l : ℕ) :
    ∃ K : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ), IsCompact K ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ u : gamma l, gammaSL l u * g ∈ K := by
  classical
  let m := 7^l * Nat.factorial 18
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _))
  have : NeZero m := ⟨hm⟩
  let Good := {x : Order // x ≠ 0 ∧ |norm x| ≤ 18}
  let key (x : Good) : Icc (-18:ℤ) 18 × (Fin 4 → ZMod m) :=
    (⟨norm x.val, abs_le.mp x.2.2⟩, modCoords m x.val)
  let rep (t : range key) := t.2.choose
  have hrep (t : range key) : key (rep t) = t.val := t.2.choose_spec
  let box : Set Mat := Set.pi univ (fun _ => Set.pi univ (fun _ => Icc (-3:ℝ) 3))
  have hc : IsCompact box := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let S : Set Mat := ⋃ t : range key, (fun y : Mat => (split (rep t).val)⁻¹ * y) '' box
  have hS : IsCompact S := isCompact_iUnion (fun t => hc.image (by fun_prop :
    Continuous fun y : Mat => (split (rep t).val)⁻¹ * y))
  refine ⟨Subtype.val ⁻¹' S, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hS,?_⟩
  intro g
  obtain ⟨x,hx,hb⟩ := exists_bounded_translate g.val g.property
  let w : Good := ⟨x,hx,norm_bounded g.property hb⟩
  let t : range key := ⟨key w,w,rfl⟩
  let x₀ := (rep t).val
  have hnorm : norm x₀ = norm x := congrArg (fun t => t.1.val) (hrep t)
  have hr : modCoords m x₀ = modCoords m x := congrArg Prod.snd (hrep t)
  have hn : norm x₀ ≠ 0 := fun h => (rep t).2.1 (eq_zero_of_norm_eq_zero _ h)
  have hdvd : norm x₀ ∣ (Nat.factorial 18 : ℤ) := by
    apply Int.dvd_natCast.mpr
    have ha : (norm x₀).natAbs ≤ 18 := by
      have hh : ((norm x₀).natAbs : ℤ) ≤ 18 := by simpa only [Int.natCast_natAbs] using (rep t).2.2
      exact_mod_cast hh
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hn) ha
  obtain ⟨u,hu⟩ := common_factor hn hnorm.symm (m := m) (l := l)
    (by simpa only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      mul_dvd_mul_left ((7:ℤ)^l) hdvd) hr
  refine ⟨u, mem_iUnion.mpr ⟨t, split x * g.val, ?_, ?_⟩⟩
  · exact fun i _ j _ => abs_le.mp (hb i j)
  · have hu' := congrArg split hu
    rw [map_mul] at hu'
    change (split x₀)⁻¹ * (split x * g.val) = split u.val.val * g.val
    rw [← hu',← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul,one_mul]
    rw [det_split,isUnit_iff_ne_zero]
    exact_mod_cast hn

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzTorsion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Monotonicity of the principal norm-one subgroups in the level. -/
theorem gamma_antitone : Antitone gamma := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step h ih => exact (gamma_next _).trans ih

theorem zero_of_divisible_at_all_depths (a : ℤ)
    (h : ∀ d : ℕ, (7:ℤ)^(d+1) ∣ a) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
  have hs := Nat.lt_pow_self (n := a.natAbs+1) (by decide : 1 < 7)
  simpa [Int.natAbs_pow] using (Nat.lt_succ_self a.natAbs).trans hs

/-- Only the identity belongs to every positive congruence level. -/
theorem eq_one_of_mem_all {u : Orderˣ} (h : ∀ d, u ∈ gamma (d+1)) : u = 1 := by
  have hdiv (π : Order →ₗ[ℤ] ℤ) (d : ℕ) : (7:ℤ)^(d+1) ∣ π ((u:Order)-1) := by
    obtain ⟨_,x,hx⟩ := h d
    exact ⟨π x,by rw [hx,atDepth,add_sub_cancel_left,map_smul]; rfl⟩
  have hzero : (u:Order) - 1 = 0 := by
    ext
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.reₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imIₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imJₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imKₗ 2 0 3))
  exact Units.ext (sub_eq_zero.mp hzero)

/-- Membership in level `d+1` with nonzero coefficient in its quotient by level `d+2`. -/
def ExactDepth (d : ℕ) (u : Orderˣ) : Prop := u ∈ gamma (d+1) ∧ u ∉ gamma (d+2)

/-- Every nonidentity unit of the base group has a unique first nonzero coefficient. -/
theorem exists_exactDepth {u : Orderˣ} (hu : u ∈ gamma 1) (hne : u ≠ 1) :
    ∃ d, ExactDepth d u := by
  classical
  have some : ∃ k, u ∉ gamma (k+1) := by
    by_contra! h
    exact hne (eq_one_of_mem_all h)
  have hs := Nat.find_spec some
  have hpos : Nat.find some ≠ 0 := fun e => by rw [e] at hs; exact hs hu
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨d, ?_, by rwa [hd] at hs⟩
  by_contra h
  exact Nat.find_min some (by omega : d < Nat.find some) h

/-- Seventh powers raise the exact congruence depth by one. -/
theorem ExactDepth.seventh {u : Orderˣ} {d : ℕ} (h : ExactDepth d u) :
    ExactDepth (d+1) (u^7) := by
  let g : gamma (d+1) := ⟨u,h.1⟩
  let x := coefficient (d+1) g
  have hx : (u:Order) = atDepth (d+1) x := coefficient_spec _ g
  have hn : norm (u:Order) = 1 := g.2.1
  have hr : residues x ≠ 0 := by
    intro he
    have hm : g ∈ (leading d).ker := he
    rw [leading_kernel] at hm
    exact h.2 hm
  obtain ⟨y,hy,he⟩ := depth_seventh d x
  have hz : ((u^7 : Orderˣ) : Order) = atDepth (d+2) y := by
    rw [Units.val_pow_eq_pow_val,hx,hy]
  have hg : u^7 ∈ gamma (d+2) := ⟨by rw [Units.val_pow_eq_pow_val,norm_pow,hn,one_pow],y,hz⟩
  refine ⟨hg,?_⟩
  intro deeper
  let v : gamma (d+2) := ⟨u^7,hg⟩
  have hv : v ∈ (leading (d+1)).ker := (leading_kernel _).symm ▸ deeper
  change residues (coefficient (d+2) v) = 0 at hv
  have hcoeff : coefficient (d+2) v = y := atDepth_inj _ ((coefficient_spec _ v).symm.trans hz)
  rw [hcoeff,residues_congr he] at hv
  exact hr hv

theorem exactDepth_unique {u : Orderˣ} {d e : ℕ}
    (hd : ExactDepth d u) (he : ExactDepth e u) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact (hd.2 (gamma_antitone (show d+2 ≤ e+1 by omega) he.1)).elim
  · exact h
  · exact (he.2 (gamma_antitone (show e+2 ≤ d+1 by omega) hd.1)).elim

/-- The base group of the cover is torsion-free. -/
theorem eq_one_of_finite_order {u : Orderˣ} (hu : u ∈ gamma 1) (h : IsOfFinOrder u) :
    u = 1 := by
  by_contra hne
  obtain ⟨d,hd⟩ := exists_exactDepth hu hne
  have hp (k : ℕ) : ExactDepth (d+k) (u^(7^k)) := by
    induction k with
    | zero => simpa only [pow_zero,pow_one,Nat.add_zero] using hd
    | succ k ih => simpa only [pow_succ (7 : ℕ), pow_mul, Nat.add_assoc] using ih.seventh
  let f (k : ℕ) : Subgroup.zpowers u := ⟨u^(7^k),Subgroup.npow_mem_zpowers _ _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : u^(7^i) = u^(7^j) := congrArg Subtype.val hij
    have hdep := exactDepth_unique ((he ▸ hp i) : ExactDepth (d+i) (u^(7^j))) (hp j)
    omega
  have : Finite (Subgroup.zpowers u) := h.finite_zpowers.to_subtype
  exact not_injective_infinite_finite f hf

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- The level group, as a subgroup of the real determinant-one matrices. -/
noncomputable abbrev frameGroup (l : ℕ) := (gammaSL l).range

/-- Compactness of the frame quotient, with the congruence group acting on the left. -/
instance compactFrameQuotient (l : ℕ) : CompactSpace (BorderVNP.Hecke.Cosets (frameGroup l)) := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let q := BorderVNP.Hecke.coset (frameGroup l)
  have himg : q '' K = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    induction z using Quotient.inductionOn with
    | _ g =>
      obtain ⟨u,hu⟩ := hmeet g
      refine ⟨gammaSL l u * g,hu,Quotient.sound ?_⟩
      apply QuotientGroup.rightRel_apply.mpr
      simp
  exact ⟨himg ▸ hK.image (show Continuous q from continuous_quot_mk)⟩

/-- Linear reconstruction of the four quaternion coordinates from a real matrix. -/
noncomputable def extract (A : Mat) : Fin 4 → ℝ :=
  ![(A 0 0 + A 1 1)/2, (A 0 0 - A 1 1)/(2*Real.sqrt 2),
    (A 0 1 / 3 + A 1 0)/2, (A 0 1 / 3 - A 1 0)/(2*Real.sqrt 2)]

theorem extract_continuous : Continuous extract := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [extract] <;> fun_prop

theorem extract_split (x : Order) :
    extract (split x) = fun i => (↑(QuaternionAlgebra.equivTuple 2 0 3 x i) : ℝ) := by
  funext i
  have ht : Real.sqrt 2 ≠ 0 := by positivity
  fin_cases i <;> simp [split,extract,QuaternionAlgebra.equivTuple_apply] <;>
    field_simp <;> ring

/-- Only finitely many integral quaternions are represented in a compact set of matrices. -/
theorem split_preimage_compact_finite {K : Set Mat} (hK : IsCompact K) :
    (split ⁻¹' K).Finite := by
  let c (a : Fin 4 → ℤ) := fun i => (a i : ℝ)
  have hce : Topology.IsClosedEmbedding c :=
    Topology.IsClosedEmbedding.piMap (fun _ : Fin 4 => Int.isClosedEmbedding_coe_real)
  have hc := (hce.isCompact_preimage (hK.image extract_continuous)).finite_of_discrete
  apply (hc.preimage (QuaternionAlgebra.equivTuple 2 0 3).injective.injOn).subset
  intro x hx
  exact ⟨split x,hx,extract_split x⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Right cosets of a congruence subgroup within the base lattice. -/
abbrev Tile (d : ℕ) := Cosets ((lattice d).subgroupOf (lattice 1))

/-- Tile address of a member of the base lattice. -/
noncomputable abbrev tile (d : ℕ) (x : lattice 1) : Tile d := coset _ x

/-- The right-coset address criterion, evaluated in the real matrix group. -/
theorem tile_eq_iff (d : ℕ) (x y : lattice 1) :
    tile d x = tile d y ↔ (y:SL) * (x:SL)⁻¹ ∈ lattice d := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

/-- The representative from the fixed low-level table. -/
noncomputable def lowRepresentative (a : ℕ) (x : lattice 1) : lattice 1 :=
  (tile (1+2*a) x).out

/-- A finite-residue correction before passage to its output address. -/
noncomputable def correction {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) : lattice 1 :=
  ⟨g * ((x:SL) * ((lowRepresentative a x : lattice 1):SL)⁻¹) * g⁻¹,
    conjugate_lattice hg 1 <| (tile_eq_iff _ _ _).mp
      (show tile (1+2*a) (lowRepresentative a x) = tile (1+2*a) x from Quotient.out_eq _)⟩

/-- The low-level motion and the deck correction implement the same motion as the full matrix. -/
theorem correction_formula {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) :
    (correction hg x : SL) * (g * (lowRepresentative a x : SL)) = g * (x:SL) := by
  change g * ((x:SL) * (lowRepresentative a x : SL)⁻¹) * g⁻¹ * (g * (lowRepresentative a x : SL)) = _
  group

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The faithful matrix parametrization of the base lattice. -/
noncomputable def baseFrame : gamma 1 ≃* lattice 1 :=
  MonoidHom.ofInjective (gammaSL_injective 1)

theorem mem_frame_iff (d : ℕ) (x : gamma 1) :
    gammaSL 1 x ∈ lattice d ↔ x.val ∈ gamma d := by
  constructor
  · rintro ⟨y,hy⟩
    have he : y.val = x.val := Units.ext (split_injective (congrArg Subtype.val hy))
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

/-- The deck group and the geometric frame tile addresses are in bijection
using the image of each integral quaternion representative. -/
noncomputable def deckTileEquiv (d : ℕ) : Deck d ≃ Tile d :=
  Quotient.congr baseFrame.toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.rightRel_apply]
    change x.val⁻¹*y.val ∈ gamma d ↔ gammaSL 1 y * (gammaSL 1 x)⁻¹ ∈ lattice d
    rw [← map_inv, ← map_mul, mem_frame_iff]
    exact ⟨(gammaNormal d).mem_comm, (gammaNormal d).mem_comm⟩)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzPlane
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped MatrixGroups Pointwise

/-- The integral units at a level taking some point of `A` into `B`. -/
def movers (l : ℕ) (A B : Set ℍ) : Set (gamma l) :=
  {u | ((gammaSL l u) • A ∩ B).Nonempty}

/-- Properness of the real special-linear action and discreteness of the quaternion order give
finitely many possible translates intersecting any two fixed compact regions. -/
theorem finite_movers (l : ℕ) {A B : Set ℍ} (hA : IsCompact A) (hB : IsCompact B) :
    (movers l A B).Finite := by
  let S := {g : SL(2,ℝ) | (g • A ∩ B).Nonempty}
  have hc : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty hA hB
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite (hc.image continuous_subtype_val)).preimage hi.injOn).subset
  intro u hu
  exact ⟨gammaSL l u,hu,rfl⟩

/-- Freeness of the action of each positive congruence level. -/
theorem eq_one_of_fix {l : ℕ} (u : gamma (l+1)) (z : ℍ) (hf : gammaSL (l+1) u • z = z) :
    u = 1 := by
  classical
  have hpow (k : ℕ) : gammaSL (l+1) (u^k) • z = z := by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ,map_mul,mul_smul,hf,h]
  have hfins := finite_movers (l+1) (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
  let := hfins.fintype
  let f (k : ℕ) : movers (l+1) {z} {z} :=
    ⟨u^k, z, ⟨z,rfl,hpow k⟩,rfl⟩
  have hfin : IsOfFinOrder u := by
    by_contra hn
    apply not_injective_infinite_finite f
    intro i j hij
    exact (injective_pow_iff_not_isOfFinOrder.mpr hn) (congrArg Subtype.val hij)
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  apply Subtype.ext
  exact eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,congrArg Subtype.val he⟩)

/-- Every point lies within one uniform radius of some translate of the base site. -/
theorem orbit_covers_balls (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℍ,
    ∃ u : gamma l, dist z (gammaSL l u • I) ≤ R := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  have hi : IsCompact ((fun g : SL(2,ℝ) => g • I) '' K) := hK.image (by fun_prop)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall I).mp hi.isBounded
  refine ⟨max r 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨u,hu⟩ := hmeet z.toSL2R
  have hm := hr ⟨gammaSL l u * z.toSL2R,hu,rfl⟩
  change dist ((gammaSL l u * z.toSL2R) • I) I ≤ r at hm
  rw [mul_smul,toSL2R_smul_I] at hm
  refine ⟨u⁻¹,?_⟩
  rw [← dist_smul (gammaSL l u) z, map_inv,smul_inv_smul]
  exact hm.trans (le_max_left _ _)

/-- A compact set of plane points has only finitely many orbit-site addresses. -/
theorem finite_sites (l : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {u : gamma l | gammaSL l u • I ∈ K}.Finite :=
  (finite_movers l (isCompact_singleton (x := I)) hK).subset
    (fun u hu => ⟨gammaSL l u • I,⟨I,rfl,rfl⟩,hu⟩)

/-- The closed Dirichlet tile about the base site. Boundary ties are included. -/
def dirichlet (l : ℕ) : Set ℍ := {z | ∀ u : gamma l, dist z I ≤ dist z (gammaSL l u • I)}

/-- The closed tile is contained in a uniform ball. -/
theorem dirichlet_bounded (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ dirichlet l ⊆ Metric.closedBall I R := by
  obtain ⟨R,hR,hc⟩ := orbit_covers_balls l
  refine ⟨R,hR,?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := hc z
  exact (hz u).trans hu

/-- Compactness of each closed Dirichlet tile in the hyperbolic metric. -/
theorem dirichlet_compact (l : ℕ) : IsCompact (dirichlet l) := by
  obtain ⟨R,_,h⟩ := dirichlet_bounded l
  apply (ProperSpace.isCompact_closedBall I R).of_isClosed_subset _ h
  rw [show dirichlet l = ⋂ u : gamma l, {z : ℍ | dist z I ≤ dist z (gammaSL l u • I)} by
    ext z; simp [dirichlet]]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

/-- Every orbit meets the compact tile, by minimizing over finitely many possible nearest sites. -/
theorem exists_mem_dirichlet (l : ℕ) (z : ℍ) : ∃ u : gamma l, gammaSL l u • z ∈ dirichlet l := by
  classical
  let K := Metric.closedBall z (dist z I)
  have hfin := finite_sites l (ProperSpace.isCompact_closedBall z (dist z I))
  let s := hfin.toFinset
  have hone : (1 : gamma l) ∈ s := by
    apply hfin.mem_toFinset.mpr
    simp [Metric.mem_closedBall,dist_comm]
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => dist z (gammaSL l v • I)) ⟨1,hone⟩
  have best (v : gamma l) : dist z (gammaSL l u • I) ≤ dist z (gammaSL l v • I) := by
    by_cases hv : v ∈ s
    · exact hmin v hv
    · have hv' : ¬ dist z (gammaSL l v • I) ≤ dist z I := by
        intro he
        apply hv
        exact hfin.mem_toFinset.mpr (by simpa [Metric.mem_closedBall,dist_comm] using he)
      have he := hmin 1 hone
      simp only [map_one,one_smul] at he
      exact he.trans (le_of_not_ge hv')
  refine ⟨u⁻¹,?_⟩
  intro v
  rw [← dist_smul (gammaSL l u) (gammaSL l u⁻¹ • z),map_inv,smul_inv_smul]
  rw [← dist_smul (gammaSL l u) ((gammaSL l u)⁻¹ • z),smul_inv_smul,← mul_smul,← map_mul]
  exact best (u*v)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckEnumeration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The finite table of first-layer representatives, fixed for every instance. -/
noncomputable def firstTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftFirst r).val)

/-- The 343 fixed depth-two lifts used to form higher congruence digits. -/
noncomputable def digitTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftBase 0 r).val)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckEnumerationCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Every modular quaternion coordinate fits into `3*l` bits at level `l`. -/
theorem residue_lt_bit_bound (l : ℕ) (r : ZMod (7^l)) : r.val < 2^(3*l) := by
  have h : (7:ℕ)^l ≤ (2^3)^l := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at h
  exact (ZMod.val_lt r).trans_le h

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameMixing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cesàro average of the first positive number of iterates, starting with the identity. -/
noncomputable def mean (P : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), P^[j] f

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameCompactness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

/-- Right translation of a bounded continuous function by a motion of the host. -/
noncomputable def translate (move : X → G → X) (hmove : Continuous (Function.uncurry move))
    (g : G) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => f (move x g), f.continuous.comp (hmove.comp (continuous_id.prodMk
    continuous_const))⟩

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameOperator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

theorem coset_open : IsOpenMap (coset Γ) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have heq : coset Γ ⁻¹' (coset Γ '' U) = ⋃ a : Γ, (fun g : G => (a:G) * g) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have ha := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
      exact ⟨⟨x*y⁻¹, ha⟩, y, hy, by simp⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))⟩
  change IsOpen (coset Γ ⁻¹' (coset Γ '' U))
  rw [heq]
  exact isOpen_iUnion fun a => isOpenMap_mul_left _ _ hU

/-- The quotient map to the right cosets is continuous, open and surjective. -/
theorem coset_openQuotient : IsOpenQuotientMap (coset Γ) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (coset_open Γ) isQuotientMap_quotient_mk'

variable [Fintype (Cosets (intersection Γ z))]

theorem continuous_average (f : Cosets Γ →ᵇ ℝ) : Continuous (average Γ z f) := by
  apply (coset_openQuotient Γ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : G => _ * ∑ i, f (branch Γ z x i))
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨a⟩ _
  exact f.continuous.comp ((coset_openQuotient Γ).continuous.comp
    (continuous_const.mul continuous_id))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem card_pos : (0:ℝ) < Fintype.card (Cosets (intersection Γ z)) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact_mod_cast Fintype.card_pos

omit [IsTopologicalGroup G] in
theorem sum_estimate (f : Cosets Γ →ᵇ ℝ) (x : G) :
    ‖average Γ z f (coset Γ x)‖ ≤ ‖f‖ := by
  have h := card_pos Γ z
  rw [average_coset, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  calc
    _ ≤ _ * (∑ _i : Cosets (intersection Γ z), ‖f‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => f.norm_coe_le_norm _))
        (by positivity)
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

/-- The finite Hecke average as a linear contraction on bounded continuous functions. -/
noncomputable def operator [CompactSpace (Cosets Γ)] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] (Cosets Γ →ᵇ ℝ) :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] (Cosets Γ →ᵇ ℝ) := {
    toFun := fun f => mkOfCompact ⟨average Γ z f, continuous_average Γ z f⟩
    map_add' := by
      intro f g
      ext ⟨x⟩
      change _ * (∑ i, (f + g) (branch Γ z x i)) = _ * (∑ i, f (branch Γ z x i)) +
        _ * (∑ i, g (branch Γ z x i))
      simp only [BoundedContinuousFunction.add_apply, sum_add_distrib, mul_add]
    map_smul' := by
      intro c f
      ext ⟨x⟩
      change _ * (∑ i, (c • f) (branch Γ z x i)) = c * (_ * ∑ i, f (branch Γ z x i))
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← mul_sum]
      ring }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    rintro ⟨x⟩
    exact sum_estimate Γ z f x)

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameQuotientTopology
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Hecke MeasureTheory TopologicalSpace

/-- The real frame group has the topology induced by its closed matrix embedding. -/
instance : LocallyCompactSpace SL := by
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- The real frame group is second countable. -/
instance : SecondCountableTopology SL := by
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- The closed matrix embedding supplies a Polish topology. -/
instance : PolishSpace SL := by
  let : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.polishSpace

/-- Frame events are measured in the Borel sigma-algebra. -/
noncomputable instance : MeasurableSpace SL := borel SL

instance : BorelSpace SL := ⟨rfl⟩

/-- Each congruence lattice is countable. -/
instance frameGroup_countable (l : ℕ) : Countable (frameGroup l) := by
  let : Countable Order := (QuaternionAlgebra.equivTuple 2 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  apply Function.Surjective.countable (f := (gammaSL l).rangeRestrict)
  rintro ⟨a, u, rfl⟩
  exact ⟨u, rfl⟩

/-- The frame lattice has finite intersection with every compact subset of the frame group. -/
theorem finite_inter_compact (l : ℕ) {K : Set SL} (hK : IsCompact K) :
    ((frameGroup l : Set SL) ∩ K).Finite := by
  let F : Set Mat := Subtype.val '' K
  have hF : IsCompact F := hK.image SpecialLinearGroup.isClosedEmbedding_val.continuous
  apply (((split_preimage_compact_finite hF).image split).preimage Subtype.val_injective.injOn).subset
  rintro A ⟨⟨u,rfl⟩, hu⟩
  exact ⟨u.val.val, ⟨gammaSL l u, hu, rfl⟩, rfl⟩

/-- The represented level group is closed in the real frame group. -/
theorem frameGroup_closed (l : ℕ) : IsClosed (frameGroup l : Set SL) :=
  (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).mpr fun _ hK => (finite_inter_compact l hK).isClosed

/-- Two frame cosets are separated because the difference map detects the closed subgroup. -/
instance frameQuotient_t2 (l : ℕ) : T2Space (Cosets (frameGroup l)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (coset_openQuotient (frameGroup l))).mpr
  have he : {v : SL × SL | coset (frameGroup l) v.1 = coset (frameGroup l) v.2} =
      (fun v : SL × SL => v.2 * v.1⁻¹) ⁻¹' (frameGroup l : Set SL) := by
    ext v
    exact Quotient.eq.trans QuotientGroup.rightRel_apply
  rw [he]
  exact (frameGroup_closed l).preimage (continuous_snd.mul continuous_fst.inv)

/-- The orbit quotient is second countable, since the frame projection is open. -/
instance frameQuotient_secondCountable (l : ℕ) : SecondCountableTopology (Cosets (frameGroup l)) :=
  (coset_openQuotient (frameGroup l)).isQuotientMap.secondCountableTopology (coset_openQuotient (frameGroup l)).isOpenMap

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameCoordinates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix UpperHalfPlane

/-- Standard orthogonal matrices fixing `I` in the upper half plane. -/
noncomputable def spin (w : Circle) : SL :=
  ⟨!![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using w.normSq_coe⟩

/-- Multiplication on the rotation circle agrees with multiplication of its frame matrices. -/
theorem spin_mul (a b : Circle) : spin (a*b) = spin a * spin b := by
  apply Subtype.ext
  change (spin (a*b) : Mat) = (spin a : Mat) * (spin b : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- A point in the rotation fiber fixes `I`. -/
theorem spin_fixes_I (w : Circle) : spin w • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero (spin w) I)]
  simp [spin]
  ring_nf
  simp

/-- The stabilizer equation over the complex numbers determines both diagonal and
both off-diagonal entries of the matrix. -/
theorem stabilizer_entries (g : SL) (h : g • I = I) :
    g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
  have he := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero g I)] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Recover the unit complex number from a matrix in the stabilizer. -/
noncomputable def spinOf (g : SL) (hg : g • I = I) : Circle :=
  ⟨⟨g 0 0, g 0 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := g.property
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd,hc⟩ := stabilizer_entries g hg
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
    rw [hd,hc] at h
    have hs : Complex.normSq (⟨g 0 0, g 0 1⟩ : ℂ) = 1 := by simpa [Complex.normSq_apply] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨g 0 0, g 0 1⟩ : ℂ)]⟩

/-- Extracting the circle coordinate and forming its matrix recovers the stabilizer element. -/
theorem spin_spinOf (g : SL) (hg : g • I = I) : spin (spinOf g hg) = g := by
  obtain ⟨hd,hc⟩ := stabilizer_entries g hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, spinOf, hc, hd]

/-- Removing the section from a frame leaves an element of the rotation stabilizer. -/
theorem section_residual_fixes (g : SL) : ((g • I).toSL2R⁻¹ * g) • I = I := by
  rw [mul_smul, inv_smul_eq_iff, toSL2R_smul_I]

/-- Fiber parameter of a real frame, relative to the canonical positive-diagonal section. -/
noncomputable def spinCoordinate (g : SL) : Circle :=
  spinOf ((g • I).toSL2R⁻¹ * g) (section_residual_fixes g)

/-- Reconstruction of a frame from its position and fiber parameter. -/
theorem section_mul_spinCoordinate (g : SL) : (g • I).toSL2R * spin (spinCoordinate g) = g := by
  rw [spinCoordinate, spin_spinOf, mul_inv_cancel_left]

/-- Recovering the fiber parameter is continuous. -/
theorem continuous_spinCoordinate : Continuous spinCoordinate := by
  have h : Continuous fun g : SL => (g • I).toSL2R⁻¹ * g :=
    (continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul continuous_id
  apply Continuous.subtype_mk
  have hm : Continuous fun g : SL => (⟨g 0 0, g 0 1⟩ : ℂ) := by
    have he (g : SL) : (⟨g 0 0, g 0 1⟩ : ℂ) = ↑(g 0 0) + ↑(g 0 1) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  exact hm.comp h

/-- Continuity of the frame matrix of a unit complex rotation. -/
theorem continuous_spin : Continuous spin := by
  apply Continuous.subtype_mk
  change Continuous fun z : Circle => !![(z : ℂ).re,(z : ℂ).im;-(z : ℂ).im,(z : ℂ).re]
  fun_prop

/-- The real frame group splits as position and a circular fiber. -/
noncomputable def frameCoordinates : SL ≃ₜ ℍ × Circle where
  toFun g := (g • I, spinCoordinate g)
  invFun p := p.1.toSL2R * spin p.2
  left_inv := section_mul_spinCoordinate
  right_inv p := by
    have h : (p.1.toSL2R * spin p.2) • I = p.1 := by rw [mul_smul, spin_fixes_I, toSL2R_smul_I]
    apply Prod.ext h
    apply Circle.coe_injective
    change (spinCoordinate (p.1.toSL2R * spin p.2) : ℂ) = _
    change (⟨(((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 0,
      (((_ • I).toSL2R)⁻¹ * (p.1.toSL2R * spin p.2)) 0 1⟩ : ℂ) = _
    rw [h, inv_mul_cancel_left]
    rfl
  continuous_toFun := (continuous_id.smul continuous_const).prodMk continuous_spinCoordinate
  continuous_invFun := (continuous_toSL2R.comp continuous_fst).mul (continuous_spin.comp continuous_snd)

/-- Left translation in frame coordinates changes the base point by the Möbius action
and rotates its circle fiber by a factor depending only on the old base point. -/
theorem translate_frameCoordinates (g : SL) (p : ℍ × Circle) :
    frameCoordinates (g * frameCoordinates.symm p) =
      (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2) := by
  apply frameCoordinates.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change g * (p.1.toSL2R * spin p.2) = (g • p.1).toSL2R * spin (_ * _)
  rw [spin_mul, ← mul_assoc, ← mul_assoc]
  have h := section_mul_spinCoordinate (g*p.1.toSL2R)
  rw [mul_smul, toSL2R_smul_I] at h
  rw [h]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameConvergence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

def leftInvariants (f : Cosets Γ → ℝ) : Subgroup G where
  carrier := {a | ∀ x, f (coset Γ (a*x)) = f (coset Γ x)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; rw [mul_assoc, ha, hb]
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹*x)).symm

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Integration as a bounded linear observable on the compact quotient. -/
noncomputable def observable (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] ℝ :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := by
      intro f g
      exact integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; exact integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f.norm_coe_le_norm)))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

/-- Expectation over the actual finite rational word distribution. -/
noncomputable def wordMean (n : ℕ) (x : G) (f : Cosets Γ → ℝ) : ℝ :=
  ∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ) *
    f (coset Γ (motion (step Γ z) s.1 s.2 * x))

variable [CompactSpace (Cosets Γ)]

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameProducts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

/-- The finite atomic measure of rational motions of one specified frame. -/
noncomputable def wordLaw (n : ℕ) (x : G) : ProbabilityMeasure (Cosets Γ) :=
  ⟨∑ s : Samples (Cosets (intersection Γ z)) n,
      ENNReal.ofReal (weight _ n s) • Measure.dirac (coset Γ (motion (step Γ z) s.1 s.2 * x)),
    ⟨by
      have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
      simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Rat.cast_nonneg.mpr (weight_pos n s).le)]
      have hs : (∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ)) = 1 := by
        exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n
      rw [hs, ENNReal.ofReal_one]⟩⟩

variable [OpensMeasurableSpace (Cosets Γ)]

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Independent samples in all the factors of a product host. -/
noncomputable def productLaw {I : Type*} [Fintype I] (n : ℕ) (x : I → G) :
    ProbabilityMeasure (I → Cosets Γ) :=
  ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun i : I => wordLaw Γ z n (x i))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset
open scoped ENNReal Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Words for a simultaneous motion, one independent word for each factor. -/
abbrev ProductSample (I : Type*) (n : ℕ) := I → Samples (Cosets (intersection Γ z)) n

/-- Exact rational probability of a tuple of motion words. -/
noncomputable def productWeight (n : ℕ) (w : ProductSample Γ z I n) : ℚ :=
  ∏ i, weight _ n (w i)

/-- Images of the starting frames under the actual tuple of words. -/
noncomputable def productPoint (n : ℕ) (x : I → G) (w : ProductSample Γ z I n) : I → Cosets Γ :=
  fun i => coset Γ (motion (step Γ z) (w i).1 (w i).2 * x i)

variable [MeasurableSpace (Cosets Γ)]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamplesDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- A finite sample for the whole pack, with the speed permutation and all deck translations. -/
abbrev PackSample (I : Type*) (d n : ℕ) := Equiv.Perm I × ProductSample Γ z I n × (I → Deck d)

/-- Exact weight of one pack sample. Deck labels are independent and uniform on the product. -/
noncomputable def packWeight {d n : ℕ} (s : PackSample Γ z I d n) : ℚ :=
  ((Fintype.card (Equiv.Perm I) : ℚ) * Fintype.card (I → Deck d))⁻¹ * productWeight Γ z n s.2.1

/-- A left post-translation, coordinate by coordinate, of any pre-existing deck address. -/
def shiftedAddress {d : ℕ} (h a : I → Deck d) : I → Deck d := h * a

variable [MeasurableSpace (Cosets Γ)]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzTile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set MeasureTheory
open scoped MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance frameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance frameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- Countability of the integral quaternion group follows from its four integer coordinates. -/
instance countableGamma (l : ℕ) : Countable (gamma l) := by
  apply Function.Injective.countable (f := fun u : gamma l => QuaternionAlgebra.equivTuple 2 0 3 u.val.val)
  exact (QuaternionAlgebra.equivTuple 2 0 3).injective.comp
    (Units.val_injective.comp Subtype.val_injective)

def rankMatrix (g : SL(2,ℝ)) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (g 0 0,toLex (g 0 1,toLex (g 1 0,g 1 1)))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzPlaneTile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped Pointwise MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance positionFrameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance positionFrameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

def pointRank (z : ℍ) : ℝ ×ₗ ℝ := toLex (z.re,z.im)

theorem pointRank_injective : Function.Injective pointRank := by
  intro z w h
  have e : (z.re,z.im) = (w.re,w.im) := h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- The canonical position tile at positive depth, using a fixed choice on boundary ties. -/
noncomputable def planeTile (l : ℕ) : Set ℍ :=
  {z | z ∈ dirichlet (l+1) ∧ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
    pointRank z ≤ pointRank (gammaSL (l+1) u • z)}

/-- Borel measurability of the position tile with all ties resolved. -/
theorem planeTile_measurable (l : ℕ) : MeasurableSet (planeTile l) := by
  have hD := (dirichlet_compact (l+1)).isClosed.measurableSet
  change MeasurableSet (dirichlet (l+1) ∩ {z : ℍ | ∀ u : gamma (l+1),
    gammaSL (l+1) u • z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (gammaSL (l+1) u • z)})
  apply hD.inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  let f : ℍ → ℍ := fun z => gammaSL (l+1) u • z
  have hf : Continuous f := continuous_const_smul _
  change MeasurableSet {z : ℍ | f z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (f z)}
  simp only [imp_iff_not_or,pointRank,Prod.Lex.toLex_le_toLex]
  exact ((hf.measurable hD).compl).union ((isOpen_lt continuous_re (continuous_re.comp hf)).measurableSet.union
    ((isClosed_eq continuous_re (continuous_re.comp hf)).measurableSet.inter
    (isClosed_le continuous_im (continuous_im.comp hf)).measurableSet))

/-- Every point has exactly one group element taking it into the chosen position tile. -/
theorem existsUnique_mem_planeTile (l : ℕ) (z : ℍ) :
    ∃! u : gamma (l+1), gammaSL (l+1) u • z ∈ planeTile l := by
  classical
  have hs := finite_movers (l+1) (isCompact_singleton (x := z)) (dirichlet_compact (l+1))
  let s := hs.toFinset
  have hmem (u : gamma (l+1)) : u ∈ s ↔ gammaSL (l+1) u • z ∈ dirichlet (l+1) := by
    rw [hs.mem_toFinset]
    simp [movers]
  obtain ⟨j,hj⟩ := exists_mem_dirichlet (l+1) z
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => pointRank (gammaSL (l+1) v • z)) ⟨j,(hmem _).2 hj⟩
  have htile : gammaSL (l+1) u • z ∈ planeTile l := by
    refine ⟨(hmem _).1 hu,?_⟩
    intro v hv
    rw [← mul_smul,← map_mul] at hv ⊢
    exact hmin (v*u) ((hmem _).2 hv)
  refine ⟨u,htile,?_⟩
  intro v hv
  have huv := htile.2 (v*u⁻¹)
  have hvu := hv.2 (u*v⁻¹)
  simp only [map_mul,map_inv,mul_smul,inv_smul_smul] at huv hvu
  have hpos := pointRank_injective (le_antisymm (hvu htile.1) (huv hv.1))
  have he := eq_one_of_fix (u⁻¹*v) z (by rw [map_mul,map_inv,mul_smul,hpos,inv_smul_smul])
  exact eq_of_inv_mul_eq_one he |>.symm

/-- The exact frame tile over the Borel position tile, with every angle included. -/
theorem exact_position_frame_tile (l : ℕ) :
    MeasurableSet ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) ∧
    BorderVNP.Hecke.ExactTile (frameGroup (l+1)) ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) := by
  refine ⟨(show Continuous (fun g : SL(2,ℝ) => g • I) by fun_prop).measurable (planeTile_measurable l),?_⟩
  intro g
  obtain ⟨u,hu,huniq⟩ := existsUnique_mem_planeTile l (g • I)
  refine ⟨⟨gammaSL (l+1) u,u,rfl⟩,?_,?_⟩
  · change ((gammaSL (l+1) u)*g) • I ∈ planeTile l
    rwa [mul_smul]
  · rintro ⟨_,v,rfl⟩ hv
    change (gammaSL (l+1) v * g) • I ∈ planeTile l at hv
    rw [mul_smul] at hv
    exact Subtype.ext (congrArg (gammaSL (l+1)) (huniq v hv))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameNormalizedHaar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set Hecke
open scoped ENNReal Pointwise

/-- The normalized measure of a tile induces a probability measure on frame cosets. -/
theorem tileHaar_probability (l : ℕ) (μ : Measure SL) {D : Set SL} (hmass : μ D = 1) :
    IsProbabilityMeasure (tileHaar (frameGroup l) μ D) := by
  constructor
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  simp [tileHaar, Measure.map_apply hq, hmass]

theorem preimage_invariant (l : ℕ) (U : Set (Cosets (frameGroup l)))
    (a : frameGroup l) : a • (coset (frameGroup l) ⁻¹' U) = coset (frameGroup l) ⁻¹' U := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change coset (frameGroup l) ((a : SL)⁻¹ * x) ∈ U ↔ coset (frameGroup l) x ∈ U
  have e : coset (frameGroup l) ((a : SL)⁻¹ * x) = coset (frameGroup l) x := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  rw [e]

/-- Every nonempty open set of frames has positive measure, for any Borel exact tile and
any nonzero Haar normalization on the ambient group. -/
theorem tileHaar_openPos (l : ℕ) (μ : Measure SL) [μ.IsHaarMeasure] {D : Set SL}
    (hD : MeasurableSet D) (hd : ExactTile (frameGroup l) D) :
    (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  constructor
  intro U hU hne hz
  let A := coset (frameGroup l) ⁻¹' U
  have hA : IsOpen A := hU.preimage (coset_openQuotient _).continuous
  have hn : A.Nonempty := hne.preimage (coset_openQuotient _).surjective
  apply hA.measure_ne_zero μ hn
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  apply hfund.measure_zero_of_invariant A (preimage_invariant l U)
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  change (μ.restrict D).map (coset (frameGroup l)) U = 0 at hz
  rw [Measure.map_apply hq hU.measurableSet] at hz
  change (μ.restrict D) A = 0 at hz
  rwa [Measure.restrict_apply hA.measurableSet] at hz

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFramePositionLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set UpperHalfPlane
open scoped ENNReal NNReal

/-- The real special linear group preserves the hyperbolic area density `dx dy / y²`. -/
theorem measurePreserving_plane_action (g : SL) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) volume

/-- Hyperbolic area is strictly positive on nonempty open subsets of the half plane. -/
instance planeVolume_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  constructor
  intro U hU hn hzero
  rw [UpperHalfPlane.volume_def] at hzero
  let w (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hp (z : ℍ) : w z ≠ 0 := by
    have h : (NNReal.mk z.im z.im_pos.le) ≠ 0 := fun e => z.im_ne_zero (congrArg NNReal.toReal e)
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero h))
  have hc := (withDensity_absolutelyContinuous' hw.aemeasurable (Filter.Eventually.of_forall hp)) hzero
  rw [Measure.comap_apply _ UpperHalfPlane.measurableEmbedding_coe.injective
    (fun _ => UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr) _ hU.measurableSet] at hc
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).measure_ne_zero volume (hn.image _) hc

/-- The canonical position tile has finite hyperbolic area. -/
theorem planeTile_volume_ne_top (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ ∞ :=
  ((measure_mono (show planeTile l ⊆ dirichlet (l+1) from fun _ h => h.1)).trans_lt
    (dirichlet_compact (l+1)).measure_lt_top).ne

/-- The countably many translates of the position tile cover the upper half plane, hence
its hyperbolic area is positive. -/
theorem planeTile_volume_ne_zero (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ 0 := by
  intro hzero
  let A (u : gamma (l+1)) := (fun z : ℍ => gammaSL (l+1) u • z) ⁻¹' planeTile l
  have h : ⋃ u, A u = Set.univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨u,hu,_⟩ := existsUnique_mem_planeTile l z
    exact mem_iUnion.mpr ⟨u,hu⟩
  apply isOpen_univ.measure_ne_zero (volume : Measure ℍ) univ_nonempty
  rw [← h]
  apply measure_iUnion_null
  intro u
  exact ((measurePreserving_plane_action (gammaSL (l+1) u)).measure_preimage
    (planeTile_measurable l).nullMeasurableSet).trans hzero

/-- The position coordinate of a uniformly sampled frame in the chosen base tile. -/
noncomputable def positionLaw (l : ℕ) : Measure ℍ :=
  ((volume : Measure ℍ) (planeTile l))⁻¹ • volume.restrict (planeTile l)

instance positionLaw_probability (l : ℕ) : IsProbabilityMeasure (positionLaw l) := by
  constructor
  simp only [positionLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (planeTile_volume_ne_zero l) (planeTile_volume_ne_top l)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSurface
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Points of the hyperbolic plane identified by the congruence group. -/
def planeRel (l : ℕ) : Setoid ℍ where
  r x y := ∃ u : gamma l, gammaSL l u • x = y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u⁻¹,by rw [map_inv,inv_smul_smul]⟩,by
    rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v*u,by rw [map_mul,mul_smul]⟩⟩

/-- The quotient surface at the given level. -/
def Surface (l : ℕ) := Quotient (planeRel l)

/-- The covering projection from the upper half-plane to its congruence quotient. -/
def projectPoint (l : ℕ) (z : ℍ) : Surface l := Quotient.mk (planeRel l) z

theorem closest_exists (l : ℕ) (x y : ℍ) : ∃ g : gamma l, ∀ u : gamma l,
    dist x (gammaSL l g • y) ≤ dist x (gammaSL l u • y) := by
  classical
  have hf := finite_movers l (isCompact_singleton (x := y)) (ProperSpace.isCompact_closedBall x (dist x y))
  let s := hf.toFinset
  have hm (u : gamma l) : u ∈ s ↔ dist x (gammaSL l u • y) ≤ dist x y := by
    rw [hf.mem_toFinset]
    simp [movers,Metric.mem_closedBall,dist_comm x]
  have h1 := (hm 1).mpr (by simp)
  obtain ⟨g,hg,hmin⟩ := s.exists_min_image (fun u => dist x (gammaSL l u • y)) ⟨1,h1⟩
  refine ⟨g,fun u => ?_⟩
  by_cases hu : u ∈ s
  · exact hmin _ hu
  · exact ((hm _).mp hg).trans (le_of_not_ge (fun he => hu ((hm _).mpr he)))

/-- Minimum hyperbolic distance between two congruence orbits. -/
noncomputable def orbitDistance (l : ℕ) (x y : ℍ) :=
  dist x (gammaSL l (closest_exists l x y).choose • y)

/-- A translate attains the orbit distance. -/
theorem orbitDistance_attained (l : ℕ) (x y : ℍ) :
    ∃ u : gamma l, orbitDistance l x y = dist x (gammaSL l u • y) :=
  ⟨(closest_exists l x y).choose,rfl⟩

/-- Every representative distance bounds the quotient distance from above. -/
theorem orbitDistance_le (l : ℕ) (x y : ℍ) (u : gamma l) :
    orbitDistance l x y ≤ dist x (gammaSL l u • y) := (closest_exists l x y).choose_spec u

theorem orbitDistance_le_reindex (l : ℕ) (x y : ℍ) (a b : gamma l) :
    orbitDistance l x y ≤ orbitDistance l (gammaSL l a • x) (gammaSL l b • y) := by
  obtain ⟨c,hc⟩ := orbitDistance_attained l (gammaSL l a • x) (gammaSL l b • y)
  rw [hc]
  have h := orbitDistance_le l x y (a⁻¹*c*b)
  simpa only [map_mul,map_inv,mul_smul, ← dist_smul (gammaSL l a) x
    ((gammaSL l a)⁻¹ • (gammaSL l c • (gammaSL l b • y))),smul_inv_smul] using h

theorem orbitDistance_invariant {l : ℕ} {x x' y y' : ℍ}
    (hx : (planeRel l).r x x') (hy : (planeRel l).r y y') : orbitDistance l x y = orbitDistance l x' y' := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply le_antisymm (orbitDistance_le_reindex _ _ _ a b)
  simpa only [map_inv,inv_smul_smul] using
    orbitDistance_le_reindex l (gammaSL l a • x) (gammaSL l b • y) a⁻¹ b⁻¹

theorem orbitDistance_comm_le (l : ℕ) (x y : ℍ) : orbitDistance l x y ≤ orbitDistance l y x := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l y x
  rw [ha,dist_comm,← dist_smul ((gammaSL l a)⁻¹),inv_smul_smul]
  simpa only [map_inv] using orbitDistance_le l x y a⁻¹

theorem orbitDistance_triangle (l : ℕ) (x y z : ℍ) :
    orbitDistance l x z ≤ orbitDistance l x y + orbitDistance l y z := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l x y
  obtain ⟨b,hb⟩ := orbitDistance_attained l y z
  rw [ha,hb,← dist_smul (gammaSL l a) y (gammaSL l b • z)]
  calc
    _ ≤ dist x (gammaSL l (a*b) • z) := orbitDistance_le _ _ _ _
    _ ≤ _ := by rw [map_mul,mul_smul]; exact dist_triangle _ _ _

/-- The genuine quotient metric, using minimization over integral congruence translates. -/
noncomputable instance surfaceMetric (l : ℕ) : MetricSpace (Surface l) where
  dist x y := Quotient.liftOn₂ (s₁ := planeRel l) (s₂ := planeRel l) x y (orbitDistance l)
    (fun _ _ _ _ hx hy => orbitDistance_invariant hx hy)
  dist_self x := Quotient.inductionOn x fun z => by
    change orbitDistance l z z = 0
    exact le_antisymm (by simpa only [map_one,one_smul,dist_self] using orbitDistance_le l z z 1) dist_nonneg
  dist_comm x y := Quotient.inductionOn₂ x y fun a b =>
    le_antisymm (orbitDistance_comm_le l a b) (orbitDistance_comm_le l b a)
  dist_triangle x y z := Quotient.inductionOn₃ x y z (orbitDistance_triangle l)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨a,ha⟩ := orbitDistance_attained l x y
    have he : x = gammaSL l a • y := dist_eq_zero.mp (ha.symm.trans h)
    exact Quotient.sound ((planeRel l).symm ⟨a,he.symm⟩)

/-- The orbit projection contracts distances. -/
theorem dist_projectPoint_le (l : ℕ) (x y : ℍ) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change orbitDistance l x y ≤ dist x y
  simpa only [map_one,one_smul] using orbitDistance_le l x y 1

/-- The projection of the universal cover is continuous for the quotient metric. -/
theorem continuous_projectPoint (l : ℕ) : Continuous (projectPoint l) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_projectPoint_le l x y

/-- Each quotient surface is compact for its hyperbolic quotient metric. -/
noncomputable instance surfaceCompact (l : ℕ) : CompactSpace (Surface l) := by
  have he : projectPoint l '' dirichlet l = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨z⟩
    obtain ⟨u,hu⟩ := exists_mem_dirichlet l z
    exact ⟨gammaSL l u • z,hu,Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)⟩
  exact ⟨he ▸ (dirichlet_compact l).image (continuous_projectPoint l)⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMotion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- The surface map induced by a motion with denominator cleared by `7^a`. -/
noncomputable def surfaceMotion {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Surface (d+2*a) → Surface d :=
  Quotient.map (g • ·) (by
    intro x y h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    exact ⟨v,by rw [hv,mul_smul,mul_smul,inv_smul_smul]⟩)

/-- Motion of a represented point is the projected isometric translate of its lift. -/
theorem surfaceMotion_project {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (x : ℍ) :
    surfaceMotion hg d (projectPoint (d+2*a) x) = projectPoint d (g • x) := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.SignedArithmetic
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def intCode (z : ℤ) : List Bool := pairCode boolCode Nat.bits (decide (z<0),z.natAbs)
instance : Coding ℤ := ⟨intCode⟩
@[simp] lemma intCode_length (z : ℤ) : (intCode z).length=z.natAbs.bits.length+3 := by
  simp [intCode];omega

lemma nat_bits_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length :=
  by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

lemma difference_bits_length (a b : ℕ) :
    ((a:ℤ)-(b:ℤ)).natAbs.bits.length≤a.bits.length+b.bits.length := by
  have h := Int.natAbs_sub_le (a:ℤ) (b:ℤ)
  simp only [Int.natAbs_natCast] at h
  exact (nat_bits_mono h).trans (add_bits_length a b)

def differenceAbs : Program (Fin 5) := .seq signedDifference (clear 3)

lemma eval_difference_base (a b : ℕ) : ∃ t≤100*(a.bits.length+b.bits.length+1),
    Eval signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_signedDifference (both (0 : Fin 5) 1 a.bits b.bits)
    (by simp [both,single]) (by simp [both,single]) (by simp [both,single])
  have hx : update (update (update (both (0 : Fin 5) 1 a.bits b.bits)
       0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 1 []) 3 [decide (a<b)]=
       both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)] := by
    funext k; fin_cases k <;> simp [both,single]
  simp only [both_first (by decide : (0 : Fin 5)≠1),both_second,wordValue_bits,hx] at ht he
  exact ⟨t,ht,he⟩

lemma eval_differenceAbs (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceAbs (both (0 : Fin 5) 1 a.bits b.bits)
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc : Eval (clear (3 : Fin 5))
      (both 0 3 (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)])
      (single 0 (((a:ℤ)-(b:ℤ)).natAbs).bits) 3 := by
    rw [both_comm (by decide : (0 : Fin 5)≠3)]
    exact eval_clear_both (by decide) _ _
  exact ⟨1+t+3,by omega,Eval.seq he hc⟩

namespace Procedure

def differenceAbs : Procedure (pairCode Nat.bits Nat.bits) Nat.bits
    (fun a => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  fromBinary StackLanguage.differenceAbs 0 1 0 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa using eval_differenceAbs a b)
    (by intro a b; have h := difference_bits_length a b; simp;omega)

end Procedure
namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma unary_code_length (n : Unary) : (code n).length=n.val := by
  change (unaryCode n.val).length=n.val
  simp
@[simp] lemma nat_code_length (n : ℕ) : (code n).length=n.bits.length := rfl
@[simp] lemma prod_code_length {A B : Type} [Coding A] [Coding B] (a : A×B) :
    (code a).length=2*(code a.1).length+1+(code a.2).length := pairCode_length ..

namespace Procedure

end Procedure

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

@[simp] lemma int_code_length (a : ℤ) : (code a).length=a.natAbs.bits.length+3 := intCode_length a

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckBitArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

def remainderRoutine : Program (Fin 10) :=
  .seq divide (.seq (clear 7) (clear 5))

theorem eval_remainder (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval remainderRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 0 (a%m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 7 []
  have hc := Eval.seq he (Eval.seq (eval_clear 7 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 0 (a%m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.div_le_self a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division on the existing stack machine computes the canonical
remainder with a quadratic bit-step bound. -/
theorem modularRemainder_poly : Poly (fun p : ℕ × {n : ℕ // 0 < n} => p.1 % p.2.val) := by
  refine ⟨Procedure.fromBinary remainderRoutine 0 5 0 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval remainderRoutine (both 0 5 a.bits b.val.bits) (single 0 (a%b.val).bits) t
    exact eval_remainder a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.mod_le a b.val)
    change (a%b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

attribute [local fun_prop] modularRemainder_poly

/-- Four natural coordinates in the binary residue representation. -/
abbrev BinaryCoords := ℕ × ℕ × ℕ × ℕ

/-- Inputs to one uniform modular quaternion product. -/
abbrev ProductInput := {n : ℕ // 0 < n} × BinaryCoords × BinaryCoords

def negDigit (m b : ℕ) := ((m : ℤ) - (b : ℤ)).natAbs

/-- Multiply modular quaternion coordinates by natural additions and
multiplications, using the additive inverse of a reduced second-operand
coordinate for each negative term. -/
def binaryProduct (p : ProductInput) : BinaryCoords :=
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let nz := negDigit m.val
  ((x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*nz y.2.2.2) % m.val,
   (x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*nz y.2.2.2 + 3*x.2.2.2*y.2.2.1) % m.val,
   (x.1*y.2.2.1 + 2*x.2.1*y.2.2.2 + x.2.2.1*y.1 + 2*x.2.2.2*nz y.2.1) % m.val,
   (x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*nz y.2.1 + x.2.2.2*y.1) % m.val)

/-- Extract the four natural representatives of a modular address. -/
def binaryCoords (l : ℕ) (x : Address l) : BinaryCoords :=
  (x.re.val,x.imI.val,x.imJ.val,x.imK.val)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverRelativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Unique quaternion moving a position into the tie-resolved base tile. -/
noncomputable def toBaseTile (z : UpperHalfPlane) : gamma 1 :=
  (existsUnique_mem_planeTile 0 z).exists.choose

/-- The chosen quaternion puts the position in the exact tile. -/
theorem toBaseTile_mem (z : UpperHalfPlane) : gammaSL 1 (toBaseTile z) • z ∈ planeTile 0 :=
  (existsUnique_mem_planeTile 0 z).exists.choose_spec

/-- Multiplying a position by a lattice element changes its normalization by the inverse element. -/
theorem toBaseTile_smul (b : gamma 1) (z : UpperHalfPlane) :
    toBaseTile (gammaSL 1 b • z) = toBaseTile z * b⁻¹ := by
  apply (existsUnique_mem_planeTile 0 (gammaSL 1 b • z)).unique (toBaseTile_mem _)
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]
  exact toBaseTile_mem z

/-- Representative retaining the actual direction after translating the position into the base tile. -/
noncomputable def relativeFrame (x : SL) : SL := gammaSL 1 (toBaseTile (x • I)) * x

/-- Integral tile carry of a frame. -/
noncomputable def frameCarry (x : SL) : gamma 1 := (toBaseTile (x • I))⁻¹

/-- The relative frame lies over the position tile. -/
theorem relativeFrame_mem (x : SL) : relativeFrame x • I ∈ planeTile 0 := by
  rw [relativeFrame,mul_smul]
  exact toBaseTile_mem _

/-- An integral deck translation changes only the tile address. -/
theorem relativeFrame_translate (b : gamma 1) (x : SL) :
    relativeFrame (gammaSL 1 b * x) = relativeFrame x := by
  simp [relativeFrame, mul_smul, toBaseTile_smul, mul_assoc]

/-- Low-key table for a fixed relative type. Its frame data are independent of the depth. -/
noncomputable def movedLowFrame (g : SL) {a : ℕ} (low : Deck (1+2*a)) (frame : SL) : SL :=
  g * ((deckTileEquiv (1+2*a) low).out : SL) * frame

theorem moved_low_factor {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) : g * (gammaSL 1 b * frame) = gammaSL 1 (baseFrame.symm (correction hg (baseFrame b))) *
      movedLowFrame g (b : Deck (1+2*a)) frame := by
    change g * (gammaSL 1 b * frame) = (baseFrame (baseFrame.symm (correction hg (baseFrame b))) : SL) *
      (g * (lowRepresentative a (baseFrame b) : SL) * frame)
    rw [baseFrame.apply_symm_apply, ← mul_assoc (correction hg (baseFrame b) : SL), correction_formula, mul_assoc]
    rfl

/-- The relative frame after motion is exactly the low-table representative. -/
theorem moved_relative_eq {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) :
    relativeFrame (g * (gammaSL 1 b * frame)) =
      relativeFrame (movedLowFrame g (b : Deck (1+2*a)) frame) := by
  rw [moved_low_factor hg b frame, relativeFrame_translate]

/-- Finite relative-type catalogs are closed under a fixed finite motion list,
uniformly over all deep levels and all tile addresses. -/
theorem finite_relative_catalog {a : ℕ} {M T : Type*} [Finite M] [Finite T]
    (motion : M → SL) (hg : ∀ i, Clears (motion i) a) (typeFrame : T → SL) :
    ∃ S : Set SL, S.Finite ∧ ∀ i t (b : gamma 1),
      relativeFrame (motion i * (gammaSL 1 b * typeFrame t)) ∈ S := by
  let f (v : M × Deck (1+2*a) × T) := relativeFrame (movedLowFrame (motion v.1) v.2.1 (typeFrame v.2.2))
  refine ⟨range f,finite_range f,?_⟩
  intro i t b
  exact ⟨(i,(b : Deck (1+2*a)),t),(moved_relative_eq (hg i) b (typeFrame t)).symm⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Metric MeasureTheory Set
open scoped ENNReal NNReal

/-- Points within distance `r` of some point on a parametrized side. -/
def sideStrip (γ : ℝ → UpperHalfPlane) (L r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ t ∈ Icc (0 : ℝ) L, dist z (γ t) ≤ r}

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTangent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped UpperHalfPlane Topology
open Real Filter

/-- The time coordinate over a point in the spatial plane of the hyperboloid. -/
noncomputable def timeCoord (v : ℂ) : ℝ := Real.sqrt (1 + v.re ^ 2 + v.im ^ 2)

theorem timeCoord_sq (v : ℂ) : timeCoord v ^ 2 = 1 + v.re ^ 2 + v.im ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem timeCoord_sub_im_pos (v : ℂ) : 0 < timeCoord v - v.im := by
  have h := timeCoord_sq v
  have ht : 0 ≤ timeCoord v := Real.sqrt_nonneg _
  by_contra! hle
  have hsq := pow_le_pow_left₀ ht (show timeCoord v ≤ v.im by linarith) 2
  nlinarith only [h, hsq, sq_nonneg v.re]

/-- Spatial hyperboloid coordinates, expressed in Mathlib's upper half-plane. -/
noncomputable def tangentChart (v : ℂ) : UpperHalfPlane :=
  ⟨⟨v.re / (timeCoord v - v.im), 1 / (timeCoord v - v.im)⟩,
    one_div_pos.mpr (timeCoord_sub_im_pos v)⟩

/-- Hyperbolic cosine distance in spatial hyperboloid coordinates. -/
theorem cosh_dist_tangentChart (v w : ℂ) :
    cosh (dist (tangentChart v) (tangentChart w)) =
      timeCoord v * timeCoord w - v.re * w.re - v.im * w.im := by
  let p := timeCoord v - v.im
  let q := timeCoord w - w.im
  have hp : p ≠ 0 := (timeCoord_sub_im_pos v).ne'
  have hq : q ≠ 0 := (timeCoord_sub_im_pos w).ne'
  have h1 : v.re ^ 2 + 1 = p * (timeCoord v + v.im) := by
    dsimp [p]; nlinarith only [timeCoord_sq v]
  have h2 : w.re ^ 2 + 1 = q * (timeCoord w + w.im) := by
    dsimp [q]; nlinarith only [timeCoord_sq w]
  rw [UpperHalfPlane.cosh_dist']
  change ((v.re / p - w.re / q)^2 + (1/p)^2 + (1/q)^2) /
      (2 * (1/p) * (1/q)) = _
  field_simp
  calc
    _ = (v.re^2 + 1) * q^2 + (w.re^2 + 1) * p^2 - 2 * v.re * w.re * p * q := by ring
    _ = _ := by rw [h1, h2]; dsimp [p, q]; ring

/-- The geodesic through the center in the spatial direction `u`. -/
noncomputable def tangentLine (u : ℂ) (s : ℝ) : UpperHalfPlane :=
  tangentChart (Real.sinh s • u)

theorem timeCoord_smul (u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    timeCoord (Real.sinh s • u) = Real.cosh s := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have h := timeCoord_sq (Real.sinh s • u)
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  have hr : (u.re)^2 + (u.im)^2 = 1 := by nlinarith only [hnorm]
  rw [mul_pow, mul_pow, add_assoc 1, ← mul_add, hr, mul_one] at h
  have hpos : 0 ≤ timeCoord (Real.sinh s • u) := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hpos (Real.cosh_pos _).le).mp (h.trans (Real.cosh_sq' s).symm)

/-- The whole signed radial line is a unit-speed geodesic for the upper
half-plane metric. Both orientations of a crossing use this same line. -/
theorem dist_tangentLine (u : ℂ) (hu : ‖u‖ = 1) (r s : ℝ) :
    dist (tangentLine u r) (tangentLine u s) = |r - s| := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have hr : u.re^2 + u.im^2 = 1 := by nlinarith only [hnorm]
  have hc : cosh (dist (tangentLine u r) (tangentLine u s)) = cosh (r - s) := by
    rw [tangentLine, tangentLine, cosh_dist_tangentChart, timeCoord_smul u hu,
      timeCoord_smul u hu, Real.cosh_sub]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination -Real.sinh r * Real.sinh s * hr
  apply le_antisymm
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.le
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.ge

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product of upper half-planes in the paper's Riemannian product metric. -/
abbrev HyperbolicHost (I : Type*) := PiLp 2 fun _ : I => UpperHalfPlane

/-- Spatial tangent coordinates in the product host. -/
noncomputable def productChart (v : PiLp 2 fun _ : I => ℂ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentChart (v i)

/-- Squared product distance is the sum of the squared hyperbolic factor distances. -/
theorem host_dist_sq (v w : HyperbolicHost I) :
    dist v w ^ 2 = ∑ i, dist (v i) (w i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The angular direction of a complex vector, with a fixed unit representative at zero. -/
noncomputable def unitDirection (z : ℂ) : ℂ :=
  if z = 0 then 1 else ‖z‖⁻¹ • z

/-- Every angular representative is a unit vector. -/
theorem unitDirection_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp [unitDirection, hz]

/-- Restoring the component speed recovers the original tangent vector. -/
theorem norm_smul_unitDirection (z : ℂ) : ‖z‖ • unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [unitDirection, hz]

/-- Follow a straight geodesic in each factor at its component speed. -/
noncomputable def productLine (v : PiLp 2 fun _ : I => ℂ) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentLine (unitDirection (v i)) (t * ‖v i‖)

/-- Product geodesic distance is exactly elapsed parameter times tangent speed. -/
theorem dist_productLine (v : PiLp 2 fun _ : I => ℂ) (r s : ℝ) :
    dist (productLine v r) (productLine v s) = |r - s| * ‖v‖ := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [host_dist_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dist (productLine v r i) (productLine v s i) =
      |r * ‖v i‖ - s * ‖v i‖| from dist_tangentLine _ (unitDirection_norm _) _ _,
    ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _), mul_pow]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochDirichlet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open UpperHalfPlane Real Set Metric MeasureTheory

/-- The radius-`r` strip around the frontier of a set of lifted positions. -/
def tileStrip (tile : Set UpperHalfPlane) (r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ w ∈ frontier tile, dist z w ≤ r}

open Filter
open scoped Topology

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochDirections
section

namespace OAI
namespace Computability
namespace BorderVNP

noncomputable section

namespace Epoch

/-- Addresses of the `2^D` factors. -/
abbrev Cube (D : ℕ) := Fin D → Bool

/-- Flip one bit of a factor address. -/
def flip {D : ℕ} (i : Fin D) (x : Cube D) : Cube D :=
  fun k => if k = i then !(x k) else x k

@[simp] theorem flip_twice {D : ℕ} (i : Fin D) (x : Cube D) :
    flip i (flip i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

theorem flip_comm {D : ℕ} (i j : Fin D) (x : Cube D) :
    flip j (flip i x) = flip i (flip j x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

def flipEquiv {D : ℕ} (i : Fin D) : Equiv.Perm (Cube D) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_twice i
  right_inv := flip_twice i

def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The sign is negative precisely when an odd number of earlier bits are set. -/
def prefixSign {D : ℕ} (j : Fin D) (x : Cube D) : ℝ :=
  ∏ k ∈ Finset.Iio j, bitSign (x k)

/-- The accumulated sign squares to one in every component. -/
theorem prefixSign_sq {D : ℕ} (j : Fin D) (x : Cube D) :
    prefixSign j x * prefixSign j x = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases x k <;> simp [bitSign]

theorem prefixSign_flip {D : ℕ} (i j : Fin D) (x : Cube D) :
    prefixSign j (flip i x) = (if i < j then -1 else 1) * prefixSign j x := by
  unfold prefixSign
  calc
    _ = ∏ k ∈ Finset.Iio j, ((if k = i then -1 else 1) * bitSign (x k)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        cases hb : x i <;> simp [flip, bitSign, hb]
      · simp [flip, h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

/-- The Euclidean product of all factor spaces. Each factor is a tangent plane in Lemma 6.1. -/
abbrev Direction (D : ℕ) (E : Type*) := PiLp 2 fun _ : Cube D => E

variable {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed permutation `Aᵢ` flips factor bit `i` and multiplies the entire component
by the parity sign of the preceding bits. -/
def signedFlip (i : Fin D) : Direction D E →ₗ[ℝ] Direction D E where
  toFun u := WithLp.toLp 2 fun x => prefixSign i x • u (flip i x)
  map_add' u v := by ext x; simp [smul_add]
  map_smul' r u := by
    ext x
    change prefixSign i x • (r • u (flip i x)) = r • (prefixSign i x • u (flip i x))
    exact smul_comm _ _ _

theorem signedFlip_apply (i : Fin D) (u : Direction D E) (x : Cube D) :
    signedFlip i u x = prefixSign i x • u (flip i x) := rfl

/-- Each signed coordinate permutation is an involution. -/
theorem signedFlip_involutive (i : Fin D) :
    Function.Involutive (signedFlip i (E := E)) := by
  intro u
  ext x
  simp [signedFlip_apply, prefixSign_flip, smul_smul, prefixSign_sq]

/-- Flipping a bit is self-adjoint for the real product inner product. -/
theorem signedFlip_symmetric (i : Fin D) (u v : Direction D E) :
    inner ℝ (signedFlip i u) v = inner ℝ u (signedFlip i v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [signedFlip_apply, real_inner_smul_left, real_inner_smul_right]
  let f := fun x : Cube D => prefixSign i x * inner ℝ (u x) (v (flip i x))
  calc
    _ = ∑ x, f (flipEquiv i x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [f, flipEquiv, prefixSign_flip]
    _ = _ := Equiv.sum_comp (flipEquiv i) f

/-- Distinct signed flips anticommute. The minus sign arises exactly once,
from the smaller index occurring in the larger index's sign prefix. -/
theorem signedFlip_anticommute {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    signedFlip i (signedFlip j u) = -signedFlip j (signedFlip i u) := by
  ext x
  simp only [signedFlip_apply, PiLp.neg_apply, prefixSign_flip, smul_smul, flip_comm i j x]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt, mul_comm]
  · simp [hgt, not_lt_of_gt hgt, mul_comm]

/-- The images of every direction under distinct signed flips are perpendicular. -/
theorem signedFlip_orthogonal {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    inner ℝ (signedFlip i u) (signedFlip j u) = 0 := by
  have hneg : inner ℝ (signedFlip i u) (signedFlip j u) =
      -inner ℝ (signedFlip i u) (signedFlip j u) := by
    calc
      _ = inner ℝ u (signedFlip i (signedFlip j u)) := signedFlip_symmetric i _ _
      _ = -inner ℝ u (signedFlip j (signedFlip i u)) := by
        rw [signedFlip_anticommute h, inner_neg_right]
      _ = -inner ℝ (signedFlip j u) (signedFlip i u) := by rw [signedFlip_symmetric]
      _ = _ := congrArg Neg.neg (real_inner_comm _ _)
  linarith

/-- A single unit direction supplies all `D` orthonormal directions for the crossing. -/
theorem signedFlip_orthonormal (u : Direction D E) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (fun i : Fin D => signedFlip i u) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, signedFlip_symmetric, signedFlip_involutive i u, real_inner_self_eq_norm_sq, hu]
    norm_num
  · simpa [h] using signedFlip_orthogonal h u

end Epoch

end

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSignedGroup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped Classical

variable {I : Type*} [Fintype I]

def signed (b : Bool) (z : ℂ) : ℂ := if b then -z else z

theorem signed_xor (b c : Bool) (z : ℂ) :
    signed b (signed c z) = signed (b ^^ c) z := by cases b <;> cases c <;> simp [signed]

theorem signed_twice (b : Bool) (z : ℂ) : signed b (signed b z) = z := by
  cases b <;> simp [signed]

/-- Apply a signed permutation to all tangent components. -/
def factorPerm (e : Equiv.Perm I) (s : I → Bool) : Equiv.Perm (PiLp 2 fun _ : I => ℂ) where
  toFun v := WithLp.toLp 2 fun i => signed (s i) (v (e i))
  invFun v := WithLp.toLp 2 fun i => signed (s (e.symm i)) (v (e.symm i))
  left_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]
  right_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]

/-- Permuting factors and negating selected components preserves the product distance. -/
theorem factorPerm_isometry (e : Equiv.Perm I) (s : I → Bool) :
    Isometry (factorPerm e s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr 1
  trans ∑ i, dist (x (e i)) (y (e i)) ^ 2
  · apply Finset.sum_congr rfl
    intro i _
    change dist (signed (s i) _) (signed (s i) _) ^ 2 = _
    cases hs : s i <;> simp [signed]
  · exact Equiv.sum_comp e (fun i => dist (x i) (y i)^2)

/-- The subgroup of all signed factor permutations acting on actual tangent
vectors. Identical permutations of the tangent space are identified. -/
def signedFactorGroup (I : Type*) : Subgroup (Equiv.Perm (PiLp 2 fun _ : I => ℂ)) where
  carrier := {f | ∃ e : Equiv.Perm I, ∃ s : I → Bool, f = factorPerm e s}
  one_mem' := ⟨Equiv.refl I, fun _ => false, by ext v i; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,s,rfl⟩ ⟨f,t,rfl⟩
    refine ⟨e.trans f, fun i => s i ^^ t (e i), ?_⟩
    ext v i
    exact congrArg (fun z : ℂ => z) (signed_xor (s i) (t (e i)) (v (f (e i))))
  inv_mem' := by
    rintro _ ⟨e,s,rfl⟩
    exact ⟨e.symm, fun i => s (e.symm i), Equiv.ext (fun _ => rfl)⟩

/-- The factor group is a finite image of the permutations and Boolean sign lists. -/
instance : Finite (signedFactorGroup I) := by
  let make (es : Equiv.Perm I × (I → Bool)) : signedFactorGroup I :=
    ⟨factorPerm es.1 es.2, ⟨es.1, es.2, rfl⟩⟩
  apply Finite.of_surjective make
  intro g
  obtain ⟨e,s,hs⟩ := g.property
  exact ⟨(e,s), Subtype.ext hs.symm⟩

/-- Every element of the finite factor group acts isometrically. -/
theorem signedFactorGroup_isometry (g : signedFactorGroup I) :
    Isometry (fun x : PiLp 2 (fun _ : I => ℂ) => g • x) := by
  obtain ⟨e,s,hs⟩ := g.property
  change Isometry g.val
  rw [hs]
  exact factorPerm_isometry _ _

instance : ContinuousConstSMul (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ) :=
  ⟨fun g => (signedFactorGroup_isometry g).continuous⟩

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochMatching
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β]

/-- The smallest count among the directions of one seed bin. -/
noncomputable def leastCount {R : Type*} [LinearOrder R] (f : ι → R) : R :=
  (univ.image f).min' (univ_nonempty.image f)

/-- The matched length before rounding. Dividing every bin into pools cancels
the number of matched directions at each seed. -/
noncomputable def matchedLength (A : ι → Equiv.Perm β) (length x : β → ℝ) : ℝ :=
  ∑ b, length b * leastCount (fun j => x (A j b))

/-- Matched bits at a seed after forming the direction pools and rounding the
common pool down to a whole number of width-`m` blocks. -/
noncomputable def pooledBits (m : ℕ) (x : ι → ℕ) : ℕ :=
  Fintype.card ι * (m * (leastCount (fun j => x j / Fintype.card ι) / m))

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochMixingError
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {W B J : Type*} [Fintype W] [Fintype B] [Fintype J] [Nonempty J]

/-- Expected bin counts for a finite set of weighted segments. -/
noncomputable def binCounts (width : W → ℝ) (law : W → B → ℝ) (b : B) : ℝ :=
  ∑ w, width w * law w b

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsPools
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open scoped Classical

variable {D : ℕ}

/-- Prefix and residue labels in the direction pools, with a final unpooled tail. -/
abbrev Band (D : ℕ) := Option (Fin D × Bool)

def start (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then 0 else take z.1

def stop (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then take z.1 else p

def inside (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) (k : ℕ) : Prop :=
  start p take z ≤ k ∧ k < stop p take z

/-- Label the global ordinal by its pool and whether it lies in that pool's matched prefix. -/
noncomputable def poolLabel (p : ℕ) (take : Fin D → ℕ) (k : ℕ) : Band D :=
  if h : ∃ z, inside p take z k then some h.choose else none

theorem bounds {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) : z.1.val * p ≤ k ∧ k < (z.1.val + 1) * p := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [inside, start, stop, Nat.add_mul] at hz ⊢ <;> grind

theorem unique {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z y : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) (hy : inside p take y k) : z = y := by
  have ha := bounds h hz
  have hb := bounds h hy
  have hj : z.1 = y.1 := by
    apply Fin.ext
    rcases lt_trichotomy z.1.val y.1.val with hlt | he | hlt
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans hb.1)) ha.2)
    · exact he
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans ha.1)) hb.2)
  rcases z with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  change i = j at hj
  subst j
  cases b <;> cases c <;> simp_all [inside, start, stop] <;> omega

theorem label_iff {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (z : Fin D × Bool)
    (k : ℕ) : poolLabel p take k = some z ↔ inside p take z k := by
  unfold poolLabel
  split
  next he =>
    simp only [Option.some.injEq]
    constructor
    · intro hz; rw [← hz]; exact he.choose_spec
    · exact fun hz => unique h he.choose_spec hz
  next he =>
    exact iff_of_false (by simp) (fun hz => he ⟨z,hz⟩)

/-- The prefix of direction `i` consists of precisely its first `take i` pooled bits. -/
theorem poolLabel_prefix {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,true) ↔ i.val * p ≤ k ∧ k < i.val * p + take i := by
  simpa [inside, start, stop] using label_iff h (i,true) k

/-- A prefix's ordinal starts at zero and covers its common width exactly once. -/
noncomputable def prefixOrder {p n : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p)
    (hn : D * p ≤ n) (i : Fin D) :
    {k : Fin n // poolLabel p take k.val = some (i,true)} ≃ Fin (take i) where
  toFun k := ⟨k.val.val - i.val * p, by
    have := (poolLabel_prefix h i k.val.val).mp k.property
    omega⟩
  invFun u := ⟨⟨i.val * p + u.val, by
    have he := (Nat.mul_le_mul_right p i.isLt).trans hn
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (u.isLt.trans_le (h i)) _).trans_le he⟩, (poolLabel_prefix h i _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((poolLabel_prefix h i _).mp k.property).1
  right_inv u := by apply Fin.ext; exact Nat.add_sub_cancel_left _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

/-- The mean count in one bin of one pack. -/
noncomputable def motionMean (p : I → M → ℝ) (x : I → M → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m, p i m * x i m b

/-- The squared Euclidean norm of a bin array. -/
noncomputable def binEnergy (x : B → ℝ) : ℝ := ∑ b, (x b) ^ 2

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite bin code carrying the action on the addresses of directions. -/
structure DirectionBins (G X : Type*) [Group G] [MulAction G X] where
  /-- Type of addresses, including empty bins. -/
  Address : Type
  finiteAddress : Fintype Address
  /-- Public address of a point, with a single outcome even on seams. -/
  code : X → Address
  /-- Action of a signed factor permutation on bin addresses. -/
  perm : G → Equiv.Perm Address
  equivariant : ∀ g x, code (g • x) = perm g (code x)

attribute [instance] DirectionBins.finiteAddress

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochIdeal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

noncomputable section

instance circleSpace433 : MeasurableSpace Circle :=
  inferInstanceAs (MeasurableSpace (Subtype (· ∈ Submonoid.unitSphere ℂ)))
instance circleBorel433 : BorelSpace Circle :=
  inferInstanceAs (BorelSpace (Subtype (· ∈ Submonoid.unitSphere ℂ)))
theorem _root_.Circle.measurable_coe : Measurable (fun x : Circle => (x : ℂ)) :=
  measurable_subtype_coe

/-- Haar probability for the component angle. -/
noncomputable def angularHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure angularHaar :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant angularHaar := by unfold angularHaar; infer_instance

variable {I : Type*} [Fintype I]

noncomputable def angles (I : Type*) [Fintype I] := Measure.pi (fun _ : I => angularHaar)

def rotateAngles (e : Equiv.Perm I) (s : I → Bool) (a : I → Circle) (i : I) : Circle :=
  (if s i then -1 else 1) * a (e i)

theorem preserving_rotateAngles (e : Equiv.Perm I) (s : I → Bool) :
    MeasurePreserving (rotateAngles e s) (angles I) (angles I) := by
  have hperm : MeasurePreserving (fun (a : I → Circle) i => a (e i)) (angles I) (angles I) := by
    convert measurePreserving_piCongrLeft (α := fun _ : I => Circle)
      (fun _ : I => angularHaar) e.symm using 1
    · funext a i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    all_goals rfl
  have hrot : MeasurePreserving (fun (a : I → Circle) i => (if s i then -1 else 1) * a i)
      (angles I) (angles I) :=
    measurePreserving_pi (fun _ : I => angularHaar) (fun _ : I => angularHaar)
      (fun i => measurePreserving_mul_left angularHaar (if s i then -1 else 1))
  exact hrot.comp hperm

/-- Tangent vector in a chosen permutation of the speeds and component angles. -/
def fromAngles (speed : I → ℝ) (f : Equiv.Perm I) (a : I → Circle) :
    PiLp 2 fun _ : I => ℂ := WithLp.toLp 2 fun i => speed (f i) • (a i : ℂ)

omit [Fintype I] in
theorem measurable_fromAngles (speed : I → ℝ) (f : Equiv.Perm I) :
    Measurable (fromAngles speed f) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => by
    exact (measurable_const_smul (speed (f i))).comp
      (Circle.measurable_coe.comp (measurable_pi_apply (X := fun _ : I => Circle) i)))

omit [Fintype I] in
theorem factorPerm_fromAngles (speed : I → ℝ) (e f : Equiv.Perm I) (s : I → Bool)
    (a : I → Circle) :
    factorPerm e s (fromAngles speed f a) =
      fromAngles speed (e.trans f) (rotateAngles e s a) := by
  ext1 i
  cases hs : s i
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]

/-- The mixture over all speed orderings of independent Haar component angles. -/
noncomputable def idealDirectionLaw (speed : I → ℝ) : Measure (PiLp 2 fun _ : I => ℂ) :=
  (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ •
    ∑ f : Equiv.Perm I, (angles I).map (fromAngles speed f)

instance (speed : I → ℝ) : IsProbabilityMeasure (idealDirectionLaw speed) := by
  classical
  constructor
  have hun (f : Equiv.Perm I) : ((angles I).map (fromAngles speed f)) univ = 1 := by
    rw [Measure.map_apply (measurable_fromAngles _ _) MeasurableSet.univ, preimage_univ]
    dsimp [angles]; simp
  simp [idealDirectionLaw, Measure.finsetSum_apply, hun]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

/-- The signed factor group preserves the manuscript's actual ideal law. -/
instance (speed : I → ℝ) : SMulInvariantMeasure (signedFactorGroup I) _
    (idealDirectionLaw speed) := by
  classical
  constructor
  intro g S hS
  obtain ⟨e, sign, hg⟩ := g.property
  change idealDirectionLaw speed (g.val ⁻¹' S) = _
  rw [hg]
  have hp := (factorPerm_isometry e sign).continuous.measurable
  have hterm (f : Equiv.Perm I) :
      ((angles I).map (fromAngles speed f)) ((factorPerm e sign) ⁻¹' S) =
        ((angles I).map (fromAngles speed (e.trans f))) S := by
    rw [Measure.map_apply (measurable_fromAngles _ _) (hS.preimage hp),
      Measure.map_apply (measurable_fromAngles _ _) hS]
    have he : (fromAngles speed f) ⁻¹' ((factorPerm e sign) ⁻¹' S) =
        (rotateAngles e sign) ⁻¹' (fromAngles speed (e.trans f) ⁻¹' S) := by
      ext a
      change (factorPerm e sign (fromAngles speed f a) ∈ S) ↔ _
      rw [factorPerm_fromAngles]
      rfl
    rw [he]
    exact (preserving_rotateAngles e sign).measure_preimage (hS.preimage (measurable_fromAngles _ _)).nullMeasurableSet
  simp only [idealDirectionLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    hterm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun f => (angles I).map (fromAngles speed f) S)

end

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCubeEnumeration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Cube

/-- Use the equality test of the abstract finite-factor motion theorems when
constructing their product and permutation types over the Boolean cube. -/
@[reducible] noncomputable scoped instance (priority := 2000) classicalDecEq (D : ℕ) : DecidableEq (Cube D) :=
  fun a b => Classical.propDecidable (a = b)

end Epoch.Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRecurrence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- The packs and charged quantities in a sequence of combining rounds. -/
structure Batch (K : ℕ) where
  /-- Packs in a round, including any alternative summands that occur there. -/
  Packs : ℕ → Type*
  /-- The `K` input packs combined at a node. -/
  child : ∀ {j}, Packs (j + 1) → Fin K → Packs j
  /-- Total charged length with bit multiplicity. -/
  length : ∀ {j}, Packs j → ℝ
  /-- Tile concentration of positive-length bits. -/
  concentration : ∀ {j}, Packs j → ℝ

/-- Equation (6.3) through round `b`, with `V` a common upper bound on the tile counts. -/
def Batch.Estimates {K : ℕ} (T : Batch K) (hK : 0 < K) (b : ℕ) (r C V : ℝ) : Prop :=
  ∀ j < b, ∀ p : T.Packs (j + 1),
    let average := (∑ i, T.length (T.child p i)) / K
    let maximum := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun i => T.concentration (T.child p i))
    T.length p / K ≤ r * average + C * (Real.sqrt K)⁻¹ * maximum + C * V ∧
    T.concentration p / K ≤ C * (average + (Real.sqrt K)⁻¹ * maximum)

/-- Componentwise majorant for per-original-input length and concentration. -/
def envelope (r C t V w x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, x)
  | n + 1 =>
    let y := envelope r C t V w x n
    (r * y.1 + C * t * y.2 + C * V, C * (y.1 + t * y.2))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Equation (6.3) on each node, with a separate coefficient for each of
the finitely many prepared relative catalogs. -/
def Batch.StageBounds {k b : ℕ} (T : Batch k) (hk : 0 < k) (r V : ℝ)
    (C : Fin b → ℝ) : Prop :=
  ∀ i : Fin b, ∀ p : T.Packs (i.val + 1),
    let W := (∑ j, T.length (T.child p j)) / k
    let X := univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ fun j => T.concentration (T.child p j)
    T.length p / k ≤ r * W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
    T.concentration p / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The tiled product surface with the ℓ² metric of §6. -/
abbrev SurfaceHost (I : Type*) (l : ℕ) := PiLp 2 (fun _ : I => Surface l)

/-- Coordinatewise projection of the product universal cover. -/
def productProjection (l : ℕ) (x : HyperbolicHost I) : SurfaceHost I l :=
  WithLp.toLp 2 (fun i => projectPoint l (x i))

/-- Squared distances in the tiled host sum across the surface factors. -/
theorem surfaceHost_dist_sq {l : ℕ} (x y : SurfaceHost I l) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i)^2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Projection to the tiled product host cannot increase any wire length. -/
theorem productProjection_dist_le (l : ℕ) (x y : HyperbolicHost I) :
    dist (productProjection l x) (productProjection l y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (dist_projectPoint_le l (x i) (y i)) 2)

/-- Each quotient point admits a lift realizing exactly its distance to a fixed lifted center. -/
theorem productProjection_closest_lift {l : ℕ} (o : HyperbolicHost I) (x : SurfaceHost I l) :
    ∃ y : HyperbolicHost I, productProjection l y = x ∧ dist o y = dist (productProjection l o) x := by
  have hc (i : I) : ∃ p : ℍ, projectPoint l p = x i ∧ dist (o i) p = dist (projectPoint l (o i)) (x i) := by
    obtain ⟨q,hq⟩ : ∃ q : ℍ, projectPoint l q = x i := Quotient.exists_rep (x i)
    obtain ⟨u,hu⟩ := orbitDistance_attained l (o i) q
    refine ⟨gammaSL l u • q,(Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)).trans hq,?_⟩
    rw [← hq]
    exact hu.symm
  choose p hp he using hc
  let y : HyperbolicHost I := WithLp.toLp 2 p
  refine ⟨y,PiLp.ext hp,?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,host_dist_sq,surfaceHost_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (he i))

/-- Product motion with a prescribed permutation of the surface factors. -/
noncomputable def productMotion {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (x : SurfaceHost I (d+2*a)) : SurfaceHost I d :=
  WithLp.toLp 2 (fun i => surfaceMotion (hg i) d (x (e i)))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRounding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

def includeLevel (d : ℕ) : gamma (d+1) →* gamma 1 :=
  Subgroup.inclusion (gamma_le_one d)

theorem project_includeLevel (d : ℕ) (a : gamma (d+1)) :
    ((includeLevel d a : gamma 1) : Deck (d+1)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr a.property

/-- The deck address of the tile containing the point of the level-`d+1` surface. -/
noncomputable def surfaceAddress (d : ℕ) : Surface (d+1) → Deck (d+1) :=
  Quotient.lift (fun z => ((Frame.toBaseTile z)⁻¹ : gamma 1)) (by
    rintro x _ ⟨a,rfl⟩
    change ((Frame.toBaseTile x)⁻¹ : Deck (d+1)) =
      (((Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x))⁻¹ : gamma 1) : Deck (d+1))
    rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv]
    simp only [QuotientGroup.mk_mul, project_includeLevel, one_mul, QuotientGroup.mk_inv])

/-- The position in the base tile relative to the deck address. -/
noncomputable def relativePosition (d : ℕ) : Surface (d+1) → ℍ :=
  Quotient.lift (fun z => gammaSL 1 (Frame.toBaseTile z) • z) (by
    rintro x _ ⟨a,rfl⟩
    change _ = gammaSL 1 (Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x)) •
      (gammaSL 1 (includeLevel d a) • x)
    rw [Frame.toBaseTile_smul,map_mul,map_inv,mul_smul,inv_smul_smul])

/-- The site belonging to a given deck address. -/
noncomputable def deckSite (d : ℕ) : Deck (d+1) → Surface (d+1) :=
  Quotient.lift (fun a : gamma 1 => projectPoint (d+1) (gammaSL 1 a • I)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have h'' : b.val * a.val⁻¹ ∈ gamma (d+1) := (gammaNormal _).mem_comm h'
    let c : gamma (d+1) := ⟨_, h''⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • I) = _
    simp [mul_smul])

/-- Round a surface endpoint to its tile's distinguished site. -/
noncomputable def roundedSite (d : ℕ) (x : Surface (d+1)) : Surface (d+1) :=
  deckSite d (surfaceAddress d x)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMoves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The base site in the product universal cover. -/
def productOrigin (I : Type*) : HyperbolicHost I := WithLp.toLp 2 (fun _ => UpperHalfPlane.I)

/-- An integral site translation moves every coordinate by its own quaternion. -/
noncomputable def translatePoint (s : I → gamma 1) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 (fun i => gammaSL 1 (s i) • x i)

/-- Displacement of a site move upstairs, before passing to any particular quotient. -/
noncomputable def moveLength (s : I → gamma 1) : ℝ :=
  dist (productOrigin I) (translatePoint s (productOrigin I))

/-- Freeness identifies exactly the moves of positive length. -/
theorem moveLength_pos {s : I → gamma 1} : 0 < moveLength s ↔ s ≠ 1 := by
  rw [moveLength,dist_pos]
  constructor
  · intro h he
    apply h
    subst s
    apply PiLp.ext
    intro i
    change UpperHalfPlane.I = gammaSL 1 1 • UpperHalfPlane.I
    simp
  · intro h he
    apply h
    funext i
    exact eq_one_of_fix (s i) UpperHalfPlane.I (congrArg (fun x : HyperbolicHost I => x i) he.symm)

theorem finite_choices {G : Type*} {s : Set G} (h : s.Finite) :
    (Set.pi univ (fun _ : I => s)).Finite := by
  classical
  have := h.fintype
  apply (finite_range (fun a : I → s => fun i => (a i).val)).subset
  intro a ha
  exact ⟨fun i => ⟨a i,ha i (mem_univ i)⟩,rfl⟩

/-- All bounded-displacement integral product moves form a finite catalog. -/
theorem finite_bounded_moves (L : ℝ) : {s : I → gamma 1 | moveLength s ≤ L}.Finite := by
  have h := finite_sites 1 (ProperSpace.isCompact_closedBall UpperHalfPlane.I L)
  apply (finite_choices (I := I) h).subset
  intro s hs i _
  change dist (gammaSL 1 (s i) • UpperHalfPlane.I) UpperHalfPlane.I ≤ L
  rw [dist_comm]
  exact (PiLp.dist_apply_le (productOrigin I) (translatePoint s (productOrigin I)) i).trans hs

/-- Positive-length allowed moves at a prescribed displacement budget. -/
noncomputable def allowedMoves (I : Type*) [Fintype I] (L : ℝ) : Finset (I → gamma 1) := by
  classical
  exact (finite_bounded_moves (I := I) L).toFinset.erase 1

/-- The catalog admits every nontrivial displacement up to and including its budget. -/
theorem mem_allowedMoves {L : ℝ} {s : I → gamma 1} :
    s ∈ allowedMoves I L ↔ s ≠ 1 ∧ moveLength s ≤ L := by
  classical
  rw [allowedMoves,Finset.mem_erase,(finite_bounded_moves _).mem_toFinset]; rfl

/-- Rounding each factor produces the product tile address of an endpoint. -/
noncomputable def productAddress (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- Reduction of an integral product move to any cover level. -/
def reduceMove (d : ℕ) (s : I → gamma 1) : I → Deck (d+1) := fun i => (s i : Deck (d+1))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Disjoint union of the sites, cables and external slots of the factors. -/
def parallel (N : I → Network D P bits) : Network D (I × P) (fun ip => bits ip.2) where
  Site := Σ i, (N i).Site
  Edge := Σ i, (N i).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (N e.1).src e.2⟩
  dst e := ⟨e.1, (N e.1).dst e.2⟩
  width e := (N e.1).width e.2
  attach ip := ⟨ip.1, (N ip.1).attach ip.2⟩
  position v := (N v.1).position v.2
  in_ball v := (N v.1).in_ball v.2

/-- Each constituent reads its own tagged cables and ports in the union. -/
def parallelTables (N : I → Network D P bits) (T : ∀ i, (N i).Tables K) :
    (parallel N).Tables K := fun v a x =>
  T v.1 v.2 (fun e => a ⟨⟨v.1, e.val⟩, e.property.imp
    (congrArg (Sigma.mk v.1)) (congrArg (Sigma.mk v.1))⟩)
    (fun p => x ⟨(v.1, p.val), congrArg (Sigma.mk v.1) p.property⟩)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

/-- Attach a network with ports `I` to the corresponding ports in an exterior
network. Every join gets its own shared cable, retaining both attachment sites. -/
def sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    Network D P free where
  Site := O.Site ⊕ G.Site
  Edge := I ⊕ (O.Edge ⊕ G.Edge)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun i => .inl (O.attach (.inr i))) <|
    Sum.elim (fun e => .inl (O.src e)) (fun e => .inr (G.src e))
  dst := Sum.elim (fun i => .inr (G.attach i)) <|
    Sum.elim (fun e => .inl (O.dst e)) (fun e => .inr (G.dst e))
  width := Sum.elim join (Sum.elim O.width G.width)
  attach p := .inl (O.attach (.inl p))
  position := Sum.elim O.position G.position
  in_ball := by rintro (v | v); exact O.in_ball v; exact G.in_ball v

/-- Combine the free indices of the exterior with the common joined indices. -/
def joinedPorts (x : Ports free) (s : Ports join) : Ports (Sum.elim free join)
  | .inl p => x p
  | .inr i => s i

variable {R : Type*} [CommSemiring R]

/-- Transport each local table to the sewn network by reading a joined port
from the shared cable at the appropriate endpoint. -/
def sewTables (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) : (O.sew G).Tables R := by
  intro v a x
  cases v with
  | inl v =>
    apply outer v
    · intro e
      exact a ⟨.inr (.inl e.val), e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · rintro ⟨p | i, hp⟩
      · exact x ⟨p, congrArg Sum.inl hp⟩
      · exact a ⟨.inl i, Or.inl (congrArg Sum.inl hp)⟩
  | inr v =>
    apply inner v
    · intro e
      exact a ⟨.inr (.inr e.val), e.property.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · intro i
      exact a ⟨.inl i.val, Or.inr (congrArg Sum.inr i.property)⟩

def assignSplit (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).Assignment ≃ Ports join × (O.Assignment × G.Assignment) :=
  (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkCut
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Each selected cable has one exposed source slot and one exposed destination slot. -/
abbrev CutPorts (S : Finset N.Edge) := ↥S ⊕ ↥S

/-- Both exposed slots have the original cable's full bit width. -/
abbrev cutWidths (S : Finset N.Edge) : N.CutPorts S → ℕ :=
  Sum.elim (fun e => N.width e.val) (fun e => N.width e.val)

/-- The exterior of the selected cables. It keeps every old site, other
cable, external port, and location. -/
noncomputable def cut (S : Finset N.Edge) :
    Network D (P ⊕ N.CutPorts S) (Sum.elim bits (N.cutWidths S)) where
  Site := N.Site
  Edge := {e : N.Edge // e ∉ S}
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.val
  dst e := N.dst e.val
  width e := N.width e.val
  attach := Sum.elim N.attach (Sum.elim (fun e => N.src e.val) (fun e => N.dst e.val))
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

/-- The local tables in the exterior. At a loop, the old table reads one
index; the equality of the two new slots enforces their common value. -/
noncomputable def cutTables (S : Finset N.Edge) (table : N.Tables R) : (N.cut S).Tables R :=
  fun v a x => table v (fun e =>
    if h : e.val ∈ S then
      if hs : N.src e.val = v then x ⟨.inr (.inl ⟨e.val, h⟩), hs⟩
      else x ⟨.inr (.inr ⟨e.val, h⟩), e.property.resolve_left hs⟩
    else a ⟨⟨e.val, h⟩, e.property⟩) (fun p => x ⟨.inl p.val, p.property⟩)

/-- The joint equality tensor on the cut ends, including the empty cut. -/
noncomputable def cutEquality (S : Finset N.Edge) (s : Ports (N.cutWidths S)) : R :=
  if (fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e)) then 1 else 0

def doubled (S : Finset N.Edge) (a : ∀ e : ↥S, Fin (N.width e.val) → Bool) :
    Ports (N.cutWidths S) := joinedPorts a a

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfileValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingRebundle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators

variable {D t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Network D (Fin t × P) (fun ip => bits ip.2))

/-- The input to each of the old ports is its contiguous slice of the terminal word. -/
def portSlices (x : Ports (fun p => t * bits p)) : Ports (fun ip : Fin t × P => bits ip.2) :=
  fun ip k => x ip.2 (finProdFinEquiv (ip.1, k))

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Ordered interior positions on every chosen route, including routes with no interior site. -/
structure WireRoutes (N : Network D P bits) where
  /-- Number of inserted equality sites on each internal edge. -/
  interior : N.Edge → ℕ
  /-- Location of each equality site in the specified unit ball. -/
  place : (e : N.Edge) → Fin (interior e) → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- Distinct hops of the same original wire have distinct shared indices. -/
def subdivide : Network D P bits where
  Site := N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e))
  Edge := (e : N.Edge) × Fin (routes.interior e + 1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src j := Fin.cases (.inl (N.src j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  dst j := Fin.lastCases (.inl (N.dst j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  width j := N.width j.1
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun j ↦ (routes.place j.1 j.2).val)
  in_ball := by rintro (v | j); exact N.in_ball v; exact (routes.place j.1 j.2).property

/-- Extend an ordinary wire assignment by copying its word to every hop. -/
def hopLift (a : N.Assignment) : (N.subdivide routes).Assignment := fun j ↦ a j.1

/-- The first hop recovers the original wire's word. -/
def firstHop (z : (N.subdivide routes).Assignment) : N.Assignment := fun e ↦ z ⟨e, 0⟩

/-- Adjacent hop words agree at every inserted equality site. -/
def HopsAgree (z : (N.subdivide routes).Assignment) : Prop :=
  ∀ j : (e : N.Edge) × Fin (routes.interior e), z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩

/-- Old sites read from their incident endpoint hop. Each inserted site is a binary equality
factor on consecutive hop words. A loop can read its source hop. -/
noncomputable def subdivideTables {K : Type*} [Zero K] [One K] (table : N.Tables K) :
    (N.subdivide routes).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    apply table v
    · intro e
      if h : N.src e.val = v then
        exact a ⟨⟨e.val, 0⟩, Or.inl (congrArg Sum.inl h)⟩
      else
        have hd := e.property.resolve_left h
        exact a ⟨⟨e.val, Fin.last _⟩, Or.inr (by simp [subdivide, hd])⟩
    · exact fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩
  | inr j =>
    exact if a ⟨⟨j.1, j.2.castSucc⟩, Or.inr (by simp [subdivide])⟩ =
      a ⟨⟨j.1, j.2.succ⟩, Or.inl (by simp [subdivide])⟩ then 1 else 0

variable {K : Type*} [CommSemiring K]

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Moving the standard point to the chosen center by a translation and
positive scaling in each upper half-plane. -/
noncomputable def shiftTo (center x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => (center i).re +ᵥ
    ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) • (x i))

/-- Center shifts preserve the product metric exactly. -/
theorem shiftTo_isometry (center : HyperbolicHost I) : Isometry (shiftTo center) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show dist (shiftTo center x i) (shiftTo center y i) = dist (x i) (y i) from
    ((UpperHalfPlane.isometry_real_vadd (center i).re).comp
      (UpperHalfPlane.isometry_pos_mul ⟨(center i).im, (center i).im_pos⟩)).dist_eq _ _]

/-- The Euclidean gadget axes embed as the orthonormal signed factor permutations
of the representative tangent direction. -/
noncomputable def crossingAxes (u : Direction D ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] Direction D ℂ := by
  let basis := EuclideanSpace.basisFun (Fin D) ℝ
  let f := basis.toBasis.constr ℝ (fun j => signedFlip j u)
  apply f.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal
  have h : f ∘ basis.toBasis = fun j => signedFlip j u :=
    funext fun j => basis.toBasis.constr_basis ℝ _ j
  rw [h]
  exact signedFlip_orthonormal u hu

/-- Actual weighted wire cost after placing all sites of one profile in the host. -/
noncomputable def placedCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) :
    ℝ := ∑ e : N.Edge, (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e))

/-- Actual hook cost, including a separate hook of the whole port width for
each displaced external terminal. -/
noncomputable def hookCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) (actual : P → H) : ℝ :=
  ∑ p, (bits p : ℝ) * dist (actual p) (place (N.attach p))

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScanSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- Inclusive width of the current contiguous run of equal keys. -/
def segmentTotal (key width : ℕ → ℕ) : ℕ → ℕ
  | 0 => width 0
  | j+1 => width (j+1) + if key (j+1) = key j then segmentTotal key width j else 0

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Sum of every input record at one dynamic address. -/
def bucket {N : ℕ} (key weight : Fin N → ℕ) (address : ℕ) : ℕ :=
  ∑ u : Fin N, if key u = address then weight u else 0

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMeanMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

variable [Fintype G]

/-- The integer weighted bin total over all candidate motions and deck tiles. -/
def weighted (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) : ℕ :=
  ∑ c, pnum c * ∑ g, counts c b g

variable [Group G]

/-- Expectation at tile `x` of an independently uniform deck translation of
the candidate chosen with rational probability `prob`. -/
def mean (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) : ℚ :=
  ∑ c, prob c * ((∑ h, (counts c b (h*x) : ℚ)) / Fintype.card G)

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

/-- A placed pack with its local coefficient tables and specified free ports. -/
structure Pack (D : ℕ) (P : Type*) (bits : P → ℕ) (R : Type*) where
  /-- The sites, cables and attachments in this pack. -/
  layout : Network D P bits
  /-- Local factors read their incident indices. -/
  table : layout.Tables R

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R : Type*} [CommSemiring R]

/-- Tensor on the surviving external connections. -/
noncomputable def Pack.tensor (p : Pack D P bits R) := p.layout.value p.table

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

/-- The actual free ports of a pack, retaining the copy number within each bottom bundle. -/
def PackPorts (P : Type) (b K : ℕ) : ℕ → Type
  | 0 => Fin b × P
  | t + 1 => Fin K × PackPorts P b K t

/-- Each copy retains the width of each of its original ports. -/
def packWidth {P : Type} (bits : P → ℕ) (b K : ℕ) : (t : ℕ) → PackPorts P b K t → ℕ
  | 0, p => bits p.2
  | t + 1, p => packWidth bits b K t p.2

instance {P : Type} [Fintype P] (b K : ℕ) (t : ℕ) : Fintype (PackPorts P b K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin b × P))
  | succ t ih => exact inferInstanceAs (Fintype (Fin K × PackPorts P b K t))

/-- A network together with its actual local entries. -/
abbrev ValuedPack (R : Type*) (D : ℕ) {P : Type} (bits : P → ℕ) :=
  Shortening.Pack D P bits R

/-- Parallel composition of the networks, also combining their local tables. -/
def parallelPacks {R : Type*} {D K : ℕ} {P : Type} {bits : P → ℕ}
    (input : Fin K → ValuedPack R D bits) : ValuedPack R D (fun p : Fin K × P => bits p.2) :=
  ⟨Network.parallel (fun i => (input i).1), Network.parallelTables _ (fun i => (input i).2)⟩

/-- Finite summands of a tensor identity, with separate indices retained for equal summands. -/
structure ProfileSum (A : Type*) where
  /-- A valid choice of all profiles producing this summand. -/
  Index : Type
  /-- Enumeration of the valid choices. -/
  finite : Fintype Index
  /-- Publicly selected network, including the boxes it retains. -/
  term : Index → A

attribute [instance] ProfileSum.finite

/-- Choose the children independently, then select a parent profile from the finite set for
those exact child packs. -/
def combineProfiles {A B : Type*} {K : ℕ} (input : Fin K → ProfileSum A)
    (epoch : (Fin K → A) → ProfileSum B) : ProfileSum B where
  Index := Σ c : ∀ i, (input i).Index, (epoch (fun i => (input i).term (c i))).Index
  finite := inferInstance
  term h := (epoch (fun i => (input i).term (h.1 i))).term h.2

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

end Contraction

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width-weighted length of the designated charged wires at their host sites. -/
noncomputable def chargedLength (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) : ℝ :=
  ∑ e, if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0

/-- Cost of the selected old segments before a joint replacement. -/
noncomputable def selectedLength (N : Network D P bits) (place : N.Site → H)
    (S : Finset N.Edge) : ℝ :=
  ∑ e : ↥S, (N.width e.val : ℝ) * dist (place (N.src e.val)) (place (N.dst e.val))

/-- The actual retained endpoint of a hook. -/
noncomputable def oldEndpoint (N : Network D P bits) (S : Finset N.Edge) (place : N.Site → H)
    (i : N.CutPorts S) := place ((N.cut S).attach (.inr i))

/-- Charge every new hook and profile cable, and inherit the old mask on the exterior. -/
def profileCharges (N : Network D P bits) (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (charged : N.Edge → Bool) :
    ((N.cut S).sew G).Edge → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun e => charged e.val) (fun _ => true))

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

/-- The ordered original leaves of a single depth-n node. -/
def Leaves (k : ℕ) (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Fin k → Leaves k A n

/-- Public free ports after n stages, with each child's indices kept distinct. -/
def Port (k : ℕ) (P : Type) : ℕ → Type
  | 0 => P
  | n+1 => Fin k × Port k P n

/-- The bit width of a free port is inherited from its original leaf. -/
def width {P : Type} (bits : P → ℕ) (k : ℕ) : (n : ℕ) → Port k P n → ℕ
  | 0 => bits
  | n+1 => fun p => width bits k n p.2

/-- The independent tensor product of the given K^n input packs. -/
def parallelLeaves {D k : ℕ} {P : Type} {bits : P → ℕ} {R A : Type*}
    (leaf : A → Pack D P bits R) : (n : ℕ) → Leaves k A n → Pack D (Port k P n) (width bits k n) R
  | 0, x => leaf x
  | n+1, x => parallelPacks (fun i => parallelLeaves leaf n (x i))

/-- One bounded-height family of adaptive profile choices on the actual
child states. No stage is requested beyond the final round. -/
structure System (k b : ℕ) (A : ℕ → Type u) where
  /-- Profile enumeration and output state of a step after its inputs are known. -/
  choose : ∀ n, n < b → (Fin k → A n) → ProfileSum (A (n+1))

/-- A node history names a physical state at its stage. The set of all
possible starting states may be infinite; each fixed input tuple has
only finitely many attainable histories. -/
structure Layer (A : Type u) where
  /-- History and its initial leaf names. -/
  Name : Type u
  /-- The chosen output state. -/
  state : Name → A

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Nodes store predecessor names and the attained profile of their actual child states. -/
def layer : (j : ℕ) → Layer (A j)
  | 0 => ⟨A 0,id⟩
  | n+1 =>
    let old := layer n
    { Name := Σ c : Fin k → old.Name, Σ h : PLift (n < b), (S.choose n h.down (fun i => old.state (c i))).Index
      state := fun z => (S.choose n z.2.1.down (fun i => old.state (z.1 i))).term z.2.2 }

/-- The true predecessor projections and measured state quantities give
the numerical Batch for the finite-stage recurrence. -/
def batch (W X : ∀ n, A n → ℝ) : Batch k where
  Packs := fun n => (S.layer n).Name
  child := fun p => p.1
  length := fun {n} p => W n ((S.layer n).state p)
  concentration := fun {n} p => X n ((S.layer n).state p)

/-- Lift a fixed parent profile into the global node history above the
specified child histories, retaining all those histories. -/
def nextNames (j : ℕ) (hj : j < b) (c : Fin k → (S.layer j).Name) : ProfileSum (S.layer (j+1)).Name :=
  let p := S.choose j hj (fun i => (S.layer j).state (c i))
  ⟨p.Index,p.finite,fun q => ⟨c,⟨⟨hj⟩,q⟩⟩⟩

/-- All attainable histories above an arbitrary fixed tuple of original
leaf states. Distinct profile choices retain separate summands. -/
def histories : (n : ℕ) → n ≤ b → Leaves k (A 0) n → ProfileSum (S.layer n).Name
  | 0, _, a => ⟨PUnit,inferInstance,fun _ => a⟩
  | n+1, hn, a => combineProfiles (fun i => histories n (by omega) (a i)) (S.nextNames n (by omega))

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

/-- A pointwise tensor identity on the concrete K child packs for each
attained next-stage profile. -/
def Exact : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j) (x : Ports (width bits k (j+1))),
    (parallelPacks (fun i => pack j (c i))).tensor x =
      ∑ q, (pack (j+1) ((S.choose j hj c).term q)).tensor x

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckEnergy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

/-- Squared norm on the tile and relative-bin arrays, in exact rational arithmetic. -/
def energy (f : B → G → ℚ) : ℚ := ∑ b, ∑ g, (f b g)^2

/-- Squared norm of the current centered counts in the physical bank. -/
def bankEnergy (A : B → G → ℕ) (base : B → ℚ) := energy (fun b g => (A b g : ℚ) - base b)

/-- One pack's raw second-moment budget, using only the finite candidates. Deck translation
preserves each candidate's raw squared norm. -/
def rawBudget (prob : J → ℚ) (C : J → B → G → ℕ) : ℚ :=
  ∑ j, prob j * energy (fun b g => (C j b g : ℚ))

def sampleWeight (prob : J → ℚ) (s : J × G) : ℚ := prob s.1 / Fintype.card G

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochCrossingBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory Set

variable {D : ℕ}

/-- The product of the ideal center law and the speed/angle law in one class. -/
noncomputable def configurationLaw (position : Measure (HyperbolicHost (Cube D)))
    (speed : Cube D → ℝ) := position.prod (idealDirectionLaw speed)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochGeodesic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real UpperHalfPlane

/-- Affine orientation-preserving isometry sending the standard point to `c`. -/
noncomputable def shiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  c.re +ᵥ ((⟨c.im, c.im_pos⟩ : {y : ℝ // 0 < y}) • z)

/-- Inverse affine isometry from the local frame at `c` to the standard frame. -/
noncomputable def unshiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨⟨(z.re - c.re) / c.im, z.im / c.im⟩, div_pos z.im_pos c.im_pos⟩

/-- Translation to the representative center is an isometry in one factor. -/
theorem shiftFactor_isometry (c : UpperHalfPlane) : Isometry (shiftFactor c) :=
  (isometry_real_vadd c.re).comp (isometry_pos_mul ⟨c.im,c.im_pos⟩)

/-- The inverse affine placement recovers every upper-half-plane point. -/
theorem shiftFactor_unshift (c z : UpperHalfPlane) : shiftFactor c (unshiftFactor c z) = z := by
  apply ext_re_im
  · rw [shiftFactor, vadd_re, pos_real_re]
    change c.re + c.im * ((z.re-c.re) / c.im) = z.re
    field_simp; ring
  · rw [shiftFactor, vadd_im, pos_real_im]
    change c.im * (z.im / c.im) = z.im
    field_simp

/-- The shifted hyperboloid origin is the specified center. -/
theorem shiftFactor_chart_origin (c : UpperHalfPlane) : shiftFactor c (tangentChart 0) = c := by
  apply ext_re_im <;> simp [shiftFactor, tangentChart, timeCoord, vadd_re, pos_real_re, vadd_im, pos_real_im]

/-- Recover the spatial coordinates of an arbitrary upper-half-plane point. -/
noncomputable def spatialCoords (z : UpperHalfPlane) : ℂ :=
  ⟨z.re / z.im, (z.re^2 + z.im^2 - 1) / (2*z.im)⟩

/-- The spatial chart covers the full upper half-plane. -/
theorem tangentChart_spatialCoords (z : UpperHalfPlane) : tangentChart (spatialCoords z) = z := by
  let x := z.re
  let y := z.im
  have hy : 0 < y := z.im_pos
  have htime : timeCoord (spatialCoords z) = (x^2+y^2+1)/(2*y) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change √(1 + (x / y)^2 + ((x^2+y^2-1)/(2*y))^2)^2 = _
    rw [sq_sqrt (by positivity)]
    field_simp; ring
  have hd : timeCoord (spatialCoords z) - (spatialCoords z).im = 1/y := by
    rw [htime]; change _ - (x^2+y^2-1)/(2*y) = _; field_simp; ring
  apply ext_re_im
  · change (x/y) / (timeCoord (spatialCoords z) - (spatialCoords z).im) = x
    rw [hd]; field_simp
  · change 1 / (timeCoord (spatialCoords z) - (spatialCoords z).im) = y
    rw [hd, one_div_one_div]

theorem tangentChart_radial (v : ℂ) :
    tangentLine (unitDirection v) (arsinh ‖v‖) = tangentChart v := by
  rw [tangentLine, sinh_arsinh, norm_smul_unitDirection]

theorem factor_dist_radius (v : ℂ) :
    dist (tangentChart 0) (tangentChart v) = arsinh ‖v‖ := by
  have h := dist_tangentLine (unitDirection v) (unitDirection_norm _) 0 (arsinh ‖v‖)
  rw [tangentChart_radial, show tangentLine (unitDirection v) 0 = tangentChart 0 by simp [tangentLine]] at h
  simpa [abs_of_nonneg (arsinh_nonneg_iff.mpr (norm_nonneg v))] using h

theorem factor_midpoint (a b : UpperHalfPlane) :
    ∃ c, dist c a = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let v := spatialCoords (unshiftFactor a b)
  let u := unitDirection v
  let r := arsinh ‖v‖
  have hr : 0 ≤ r := arsinh_nonneg_iff.mpr (norm_nonneg _)
  have ha : shiftFactor a (tangentLine u 0) = a := by simpa [tangentLine] using shiftFactor_chart_origin a
  have hb : shiftFactor a (tangentLine u r) = b := by
    rw [show tangentLine u r = tangentChart v from tangentChart_radial v]
    rw [show tangentChart v = unshiftFactor a b from tangentChart_spatialCoords _, shiftFactor_unshift]
  have hi : Isometry (fun t => shiftFactor a (tangentLine u t)) :=
    (shiftFactor_isometry a).comp (Isometry.of_dist_eq (fun x y => dist_tangentLine u (unitDirection_norm v) x y))
  have hd : dist a b = r := by rw [← ha, ← hb, hi.dist_eq 0 r, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]
  refine ⟨shiftFactor a (tangentLine u (r/2)), ?_, ?_⟩
  · rw [hd]
    calc
      _ = dist (shiftFactor a (tangentLine u (r/2))) (shiftFactor a (tangentLine u 0)) := by rw [ha]
      _ = _ := by rw [hi.dist_eq (r/2) 0,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  · rw [hd,← hb,hi.dist_eq (r/2) r,Real.dist_eq,abs_of_nonpos (by linarith)]; ring

theorem antipodal_of_radial_dist {v w : ℂ} {s : ℝ}
    (hv : dist (tangentChart 0) (tangentChart v) = s)
    (hw : dist (tangentChart 0) (tangentChart w) = s)
    (hvw : dist (tangentChart v) (tangentChart w) = 2*s) : v = -w := by
  have ht (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) : timeCoord x = cosh s := by
    rw [← h, cosh_dist_tangentChart]
    simp [timeCoord]
  have hdot := cosh_dist_tangentChart v w
  rw [hvw, ht v hv, ht w hw, cosh_two_mul, cosh_sq'] at hdot
  have hs (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) :
      x.re ^ 2 + x.im ^ 2 = sinh s ^ 2 := by
    rw [factor_dist_radius] at h
    rw [← h, sinh_arsinh, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (v.re+w.re)^2 + (v.im+w.im)^2 = 0 := by
    nlinarith only [hs v hv, hs w hw, hdot, cosh_sq' s]
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im]
  · nlinarith only [hsum, sq_nonneg (v.im+w.im)]
  · nlinarith only [hsum, sq_nonneg (v.re+w.re)]

/-- Any oriented factor segment has opposite endpoints on one unit-speed
geodesic through a common midpoint. This includes the zero-length case. -/
theorem exists_factor_midpoint_line (a b : UpperHalfPlane) :
    ∃ (c : UpperHalfPlane) (u : ℂ), ‖u‖ = 1 ∧
      shiftFactor c (tangentLine u (-(dist a b / 2))) = a ∧
      shiftFactor c (tangentLine u (dist a b / 2)) = b := by
  obtain ⟨c,ha,hb⟩ := factor_midpoint a b
  let v := spatialCoords (unshiftFactor c a)
  let w := spatialCoords (unshiftFactor c b)
  have hva : shiftFactor c (tangentChart v) = a := by dsimp only [v]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hwb : shiftFactor c (tangentChart w) = b := by dsimp only [w]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hv : dist (tangentChart 0) (tangentChart v) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hva,ha]
  have hw : dist (tangentChart 0) (tangentChart w) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hwb,hb]
  have hvw : dist (tangentChart v) (tangentChart w) = 2*(dist a b / 2) := by
    rw [← (shiftFactor_isometry c).dist_eq, hva, hwb]; ring
  have hanti := antipodal_of_radial_dist hv hw hvw
  rw [factor_dist_radius] at hw
  refine ⟨c, unitDirection w,unitDirection_norm _,?_,?_⟩
  · rw [← hw, tangentLine, sinh_neg, sinh_arsinh, _root_.neg_smul, norm_smul_unitDirection, ← hanti, hva]
  · rw [← hw, tangentChart_radial, hwb]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSegments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {I : Type*} [Fintype I]

/-- A factor with scalar speed follows its unit direction at exactly that speed,
including when the speed is zero. -/
theorem factor_speed (u : ℂ) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    tangentLine (unitDirection (m • u)) (t * ‖m • u‖) = tangentLine u (t*m) := by
  have hn : ‖m • u‖ = m := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one]
  rw [hn]
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h, tangentLine]
  · have hne : m • u ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact h)
    rw [unitDirection, ite_eq_right hne, hn, smul_smul, inv_mul_cancel₀ h.ne',one_smul]

/-- Every positive-length product segment admits exactly the oriented
midpoint presentation used by the motion and matching steps. -/
theorem exists_product_midpoint_line (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (c : HyperbolicHost I) (v : PiLp 2 fun _ : I => ℂ), ‖v‖ = 1 ∧
      shiftTo c (productLine v (-(dist a b / 2))) = a ∧
      shiftTo c (productLine v (dist a b / 2)) = b := by
  let R := dist a b
  have hR : 0 < R := dist_pos.mpr hab
  let d (i : I) := dist (a i) (b i)
  have hd (i : I) : 0 ≤ d i := dist_nonneg
  let speed (i : I) := d i / R
  have hs (i : I) : 0 ≤ speed i := div_nonneg (hd _) hR.le
  choose c u hu ha hb using (fun i => exists_factor_midpoint_line (a i) (b i))
  let v : PiLp 2 (fun _ : I => ℂ) := WithLp.toLp 2 fun i => speed i • u i
  have hnorm (i : I) : ‖v i‖ = speed i := by
    change ‖speed i • u i‖ = speed i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hu,mul_one]
  have hscaled (i : I) : R/2 * speed i = d i/2 := by dsimp [speed]; field_simp
  refine ⟨WithLp.toLp 2 c, v, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hnorm, speed, div_pow]
    rw [← Finset.sum_div, ← host_dist_sq a b, div_self (pow_ne_zero _ hR.ne'), one_pow]
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      (-(R/2) * ‖speed i • u i‖)) = a i
    rw [factor_speed _ (hu i) (hs i), neg_mul, hscaled]
    exact ha i
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      ((R/2) * ‖speed i • u i‖)) = b i
    rw [factor_speed _ (hu i) (hs i), hscaled]
    exact hb i

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.FiniteCompiler.Machines
section

namespace OAI

namespace FiniteAlgebraicEnvelopes.MachineRealization.StackLift
open Turing Relation
open Turing.PartrecToTM2

 def swap : K' → K'
  | .main => .rev | .rev => .main | .aux => .aux | .stack => .stack

 variable {S Λ : Type*}
 abbrev Symbol (S : Type*) := Γ' ⊕ S
 abbrev Store (S : Type*) := Option (Symbol S)
 inductive Label (S Λ : Type*)
  | pre | emit : S → Label S Λ
  | run : Λ → Label S Λ
  | post | reject
  deriving DecidableEq, Fintype

 def proj : Store S → Option Γ'
  | some (.inl a) => some a | _ => none
 def store (v : Option Γ') : Store S := v.map Sum.inl

 def embedStacks (t : K' → List Γ') : K' → List (Symbol S) := fun k => (t (swap k)).map Sum.inl

 def stmt : TM2.Stmt (fun _ : K' => Γ') Λ (Option Γ') →
    TM2.Stmt (fun _ : K' => Symbol S) (Label S Λ) (Store S)
  | .push k f q => .push (swap k) (fun v => .inl (f (proj v))) (stmt q)
  | .peek k f q => .peek (swap k) (fun v a => store (f (proj v) (proj a))) (stmt q)
  | .pop k f q => .pop (swap k) (fun v a => store (f (proj v) (proj a))) (stmt q)
  | .load f q => .load (fun v => store (f (proj v))) (stmt q)
  | .branch f p q => .branch (fun v => f (proj v)) (stmt p) (stmt q)
  | .goto f => .goto (fun v => .run (f (proj v)))
  | .halt => .goto (fun _ => .post)

 def cfg (c : TM2.Cfg (fun _ : K' => Γ') Λ (Option Γ')) :
    TM2.Cfg (fun _ : K' => Symbol S) (Label S Λ) (Store S) :=
  ⟨some (c.l.elim .post .run),store c.var,embedStacks c.stk⟩

 variable (M : Λ → TM2.Stmt (fun _ : K' => Γ') Λ (Option Γ'))
  (W : Label S Λ → TM2.Stmt (fun _ : K' => Symbol S) (Label S Λ) (Store S))
  (hW : ∀ l, W (.run l) = stmt (M l))

 include hW

end FiniteAlgebraicEnvelopes.MachineRealization.StackLift

namespace FiniteAlgebraicEnvelopes.MachineRealization.BinaryCode
open Turing Turing.PartrecToTM2

def value : List Γ' → ℕ
  | [] => 0
  | .bit0 :: l => 2 * value l
  | .bit1 :: l => 2 * value l + 1
  | _ :: l => value l

@[simp] theorem value_pos (n : PosNum) : value (trPosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih => simpa [trPosNum,value,ih] using (show 2 * (n : ℕ) = (n : ℕ) + (n : ℕ) by omega)
  | bit1 n ih => simpa [trPosNum,value,ih] using (show 2 * (n : ℕ) + 1 = (n : ℕ) + (n : ℕ) + 1 by omega)

@[simp] theorem value_num (n : Num) : value (trNum n) = (n : ℕ) := by cases n <;> simp [trNum,value]
@[simp] theorem value_nat (n : ℕ) : value (trNat n) = n := by simp [trNat]
 theorem trNat_injective : Function.Injective trNat := by
  intro a b h
  simpa using congrArg value h

end FiniteAlgebraicEnvelopes.MachineRealization.BinaryCode

namespace FiniteAlgebraicEnvelopes.MachineRealization.RawTM
open Turing Turing.PartrecToTM2 Relation
open StackLift BinaryCode
variable {S Λ : Type*} [DecidableEq S] [Encodable S]

abbrev Config (S Λ : Type*) := TM2.Cfg (fun _ : K' => Symbol S) (Label S Λ) (Store S)

def tracks (out : List S) (binary : List Γ') : K' → List (Symbol S)
  | .main => out.map Sum.inr
  | .rev => binary.map Sum.inl
  | .aux | .stack => []

omit [DecidableEq S] [Encodable S] in
@[simp] theorem tracks_main (out : List S) (binary : List Γ') : tracks out binary .main = out.map Sum.inr := rfl
omit [DecidableEq S] [Encodable S] in
@[simp] theorem tracks_rev (out : List S) (binary : List Γ') : tracks out binary .rev = binary.map Sum.inl := rfl

def postCfg (out : List S) (binary : List Γ') : Config S Λ := ⟨some .post,none,tracks out binary⟩

def runCfg (start : Λ) (binary : List Γ') : Config S Λ := ⟨some (.run start),none,tracks [] binary⟩

variable (B : ℕ) (M : Λ → TM2.Stmt (fun _ : K' => Γ') Λ (Option Γ')) (start : Λ)

omit [DecidableEq S] [Encodable S] in
@[simp] theorem trList_append (u v : List ℕ) : trList (u ++ v) = trList u ++ trList v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [trList,ih,List.append_assoc]

def baseCfg (l : Option Λ) (binary : List Γ') : TM2.Cfg (fun _ : K' => Γ') Λ (Option Γ') :=
  ⟨l,none,K'.elim binary [] [] []⟩

omit [DecidableEq S] [Encodable S] in
@[simp] theorem lift_base_some (l : Λ) (binary : List Γ') :
    StackLift.cfg (S := S) (baseCfg (some l) binary) = runCfg l binary := by
  simp only [StackLift.cfg,baseCfg,runCfg,Option.elim_some]
  congr 1
  funext k; cases k <;> rfl
omit [DecidableEq S] [Encodable S] in
@[simp] theorem lift_base_none (binary : List Γ') :
    StackLift.cfg (S := S) (baseCfg (Λ := Λ) none binary) = postCfg [] binary := by
  simp only [StackLift.cfg,baseCfg,postCfg,Option.elim_none]
  congr 1
  funext k; cases k <;> rfl

end FiniteAlgebraicEnvelopes.MachineRealization.RawTM

/- Actual finite-state extraction from the Mathlib evaluator.  This is a
   dependency of the compiler realization, not a realization assumption. -/
namespace FiniteAlgebraicEnvelopes.MachineRealization
open Turing Relation

namespace FiniteTM2
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]

 def restrictStmt (S : Finset Λ) (q : TM2.Stmt Γ Λ σ) (h : TM2.SupportsStmt S q) :
    TM2.Stmt Γ {l // l ∈ S} σ :=
  match q with
  | .push k f q => .push k f (restrictStmt S q h)
  | .peek k f q => .peek k f (restrictStmt S q h)
  | .pop k f q => .pop k f (restrictStmt S q h)
  | .load f q => .load f (restrictStmt S q h)
  | .branch f p q => .branch f (restrictStmt S p h.1) (restrictStmt S q h.2)
  | .goto f => .goto (fun v => ⟨f v,h v⟩)
  | .halt => .halt

 def embedCfg (S : Finset Λ) (c : TM2.Cfg Γ {l // l ∈ S} σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l.map Subtype.val,c.var,c.stk⟩

 variable [DecidableEq K]
omit [DecidableEq Λ] in
 theorem embed_stepAux (S : Finset Λ) (q : TM2.Stmt Γ Λ σ) (h : TM2.SupportsStmt S q)
    (v : σ) (t : ∀ k, List (Γ k)) :
    embedCfg S (TM2.stepAux (restrictStmt S q h) v t) = TM2.stepAux q v t := by
  induction q generalizing v t with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih =>
      exact ih h _ _
  | branch f p q ihp ihq =>
      cases hv : f v <;> simp only [restrictStmt,TM2.stepAux,hv,Bool.cond_false,Bool.cond_true]
      · exact ihq h.2 _ _
      · exact ihp h.1 _ _
  | goto f => rfl
  | halt => rfl

 variable [Inhabited Λ] (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (h : TM2.Supports M S)
 def machine (l : {l // l ∈ S}) : TM2.Stmt Γ {l // l ∈ S} σ :=
  restrictStmt S (M l.val) (h.2 _ l.property)

omit [DecidableEq Λ] in
 theorem embed_step (c : TM2.Cfg Γ {l // l ∈ S} σ) :
    (TM2.step (machine M S h) c).map (embedCfg S) = TM2.step M (embedCfg S c) := by
  rcases c with ⟨l,v,t⟩
  cases l with
  | none => rfl
  | some l => simpa only [TM2.step,embedCfg,Option.map_some,machine] using
      congrArg some (embed_stepAux S (M l.val) (h.2 _ l.property) v t)

 variable [Inhabited σ]

end FiniteTM2

namespace Numerical
open Turing.ToPartrec Turing.PartrecToTM2

end Numerical
end FiniteAlgebraicEnvelopes.MachineRealization

namespace FiniteAlgebraicEnvelopes.MachineRealization.ListCode
open Turing.ToPartrec Encodable

theorem eval_comp (f g : Code) (v : List ℕ) :
    (Code.comp f g).eval v = (g.eval v).bind (fun w => f.eval w) := rfl

attribute [local simp] eval_comp

end FiniteAlgebraicEnvelopes.MachineRealization.ListCode

namespace FiniteAlgebraicEnvelopes.MachineRealization

section
open Turing Turing.ToPartrec Turing.PartrecToTM2
open RawTM

namespace FiniteTM2
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*} [DecidableEq Λ]
omit [DecidableEq Λ] in
 theorem embedCfg_injective (A : Finset Λ) : Function.Injective (embedCfg (Γ := Γ) (σ := σ) A) := by
  rintro ⟨l,v,t⟩ ⟨l',v',t'⟩ h
  have hl := congrArg TM2.Cfg.l h
  have hv := congrArg TM2.Cfg.var h
  have ht := congrArg TM2.Cfg.stk h
  dsimp only [embedCfg] at hl hv ht
  have he := Option.map_injective Subtype.val_injective hl
  cases he
  cases hv
  cases ht
  rfl
end FiniteTM2

namespace WordEvaluator
variable {S : Type} [Primcodable S]

variable [Fintype S]

end WordEvaluator
end

open Turing Relation
namespace FiniteTM0
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]
variable (M : TM0.Machine Γ Λ) (A : Finset Λ) (h : TM0.Supports M (A : Set Λ))
variable [Inhabited {l // l ∈ A}]

end FiniteTM0

namespace StackTape
open Turing.PartrecToTM2 StackLift RawTM
variable {S Λ : Type} [Fintype S] [Fintype Λ] [Inhabited Λ]

 variable (M : Λ → TM2.Stmt (fun _ : K' => Symbol S) Λ (Store S))

end StackTape

namespace WordEvaluator
open Turing.PartrecToTM2 StackLift RawTM StackTape
variable {S : Type} [Fintype S] [Primcodable S]

end WordEvaluator
end FiniteAlgebraicEnvelopes.MachineRealization

end OAI

end

-- OAI.Computability.BinPacking.Computation.PoweringMachineRow
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

def maxLabelPushes {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) : List Λ → Nat
  | [] => 0
  | label :: rest => max (statementPushBound (program label)) (maxLabelPushes program rest)

noncomputable def programPushBound (tm : Turing.FinTM2) : Nat :=
  maxLabelPushes tm.m tm.ΛFin.elems.toList

end BinPackingGames.Foundations.Complexity.Runtime

namespace BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

open Turing

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

namespace BinPackingGames.Foundations.Complexity.PoweringMachineRow

open Turing
open MachineFixedBlockMap
open BinPackingGames.Foundations.PCP

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.PoweringMachineRow

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.BoundedExecution
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

section Transition
variable {C : Type*}

def absorbingNext (step : C → Option C) (c : C) : C := (step c).getD c

@[simp] theorem absorbingNext_of_none (step : C → Option C) {c : C}
    (h : step c = none) : absorbingNext step c = c := by simp [absorbingNext, h]

@[simp] theorem absorbingNext_of_some (step : C → Option C) {c d : C}
    (h : step c = some d) : absorbingNext step c = d := by simp [absorbingNext, h]

def executionToAbsorbing (step : C → Option C) (a : C) (T : Nat) :
    StateTransition.EvalsToInTime step a (some ((absorbingNext step)^[T] a)) T := by
  induction T generalizing a with
  | zero => exact StateTransition.EvalsToInTime.refl step a
  | succ n ih =>
    cases hs : step a with
    | none =>
      have fixed : (absorbingNext step)^[n + 1] a = a :=
        Function.iterate_fixed (absorbingNext_of_none step hs) _
      exact {
        steps := 0
        evals_in_steps := by rw [fixed]; rfl
        steps_le_m := Nat.zero_le _ }
    | some b =>
      let first : StateTransition.EvalsToInTime step a (some b) 1 := {
        steps := 1
        evals_in_steps := by change step a = some b; exact hs
        steps_le_m := le_rfl }
      have full := StateTransition.EvalsToInTime.trans step 1 n a b
        (some ((absorbingNext step)^[n] b)) first (ih b)
      simpa only [Function.iterate_succ_apply, absorbingNext_of_some step hs] using full

end Transition

abbrev stickyNext (tm : Turing.FinTM2) : tm.Cfg → tm.Cfg := absorbingNext tm.step

def run (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (n : Nat) : tm.Cfg :=
  (stickyNext tm)^[n] (Turing.initList tm input)

@[simp] theorem run_zero (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) :
    run tm input 0 = Turing.initList tm input := rfl

noncomputable def stackCapacity (tm : Turing.FinTM2)
    (input : List (tm.Γ tm.k₀)) (T : Nat) : Nat :=
  input.length + T * Runtime.programPushBound tm

section Statement
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

def StackBound (S : Nat) (tapes : ∀ k, List (Γ k)) : Prop :=
  ∀ k, (tapes k).length ≤ S

def StatementSafe (S : Nat) : Turing.TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → Prop
  | .push k f q, v, tapes => StackBound S tapes ∧ (tapes k).length < S ∧
      StatementSafe S q v (Function.update tapes k (f v :: tapes k))
  | .peek k f q, v, tapes => StackBound S tapes ∧
      StatementSafe S q (f v (tapes k).head?) tapes
  | .pop k f q, v, tapes => StackBound S tapes ∧
      StatementSafe S q (f v (tapes k).head?) (Function.update tapes k (tapes k).tail)
  | .load f q, v, tapes => StackBound S tapes ∧ StatementSafe S q (f v) tapes
  | .branch f yes no, v, tapes => StackBound S tapes ∧
      (if f v then StatementSafe S yes v tapes else StatementSafe S no v tapes)
  | .goto _, _, tapes => StackBound S tapes
  | .halt, _, tapes => StackBound S tapes

end Statement

end BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.ConfigIndex
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

def pushShift {S : Nat} (a : Γ) (cells : Cells Γ S) : Cells Γ S :=
  fun i => if h : i.val = 0 then some a else cells ⟨i.val - 1, by omega⟩

variable {K : Type} {Alphabet : K → Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding BoundedExecution

namespace Expr

variable {ι : Type*}

end Expr

section Statements

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

structure DataBits (ι : Type) (Γ : K → Type) (σ : Type) (S : Nat) where
  state : σ → Expr ι
  cells : ∀ k, Fin S → Option (Γ k) → Expr ι

structure ResultBits (ι : Type) (Γ : K → Type) (Λ σ : Type) (S : Nat)
    extends DataBits ι Γ σ S where
  label : Option Λ → Expr ι

def DataBits.Realizes {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (state : σ) (tapes : ∀ k, List (Γ k)) : Prop :=
  (∀ v, (bits.state v).eval input = decide (state = v)) ∧
  ∀ k i a, (bits.cells k i a).eval input = decide (encode S (tapes k) i = a)

def ResultBits.Realizes {S : Nat} (bits : ResultBits ι Γ Λ σ S) (input : ι → Bool)
    (cfg : TM2.Cfg Γ Λ σ) : Prop :=
  bits.toDataBits.Realizes input cfg.var cfg.stk ∧
  ∀ label, (bits.label label).eval input = decide (cfg.l = label)

def readBits {A : Type} [DecidableEq A] {S : Nat}
    (cells : Fin S → Option A → Expr ι) (n : Nat) (a : Option A) : Expr ι :=
  if h : n < S then cells ⟨n, h⟩ a else .const (decide ((none : Option A) = a))

noncomputable def pushBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Γ k) : DataBits ι Γ σ S where
  state := bits.state
  cells := Function.update bits.cells k (fun i a =>
    if h : i.val = 0 then table (fun v => some (f v)) bits.state a
    else bits.cells k ⟨i.val - 1, by omega⟩ a)

noncomputable def peekBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Option (Γ k) → σ) : DataBits ι Γ σ S where
  state := table₂ f bits.state (readBits (bits.cells k) 0)
  cells := bits.cells

noncomputable def popBits {S : Nat} (bits : DataBits ι Γ σ S) (k : K)
    (f : σ → Option (Γ k) → σ) : DataBits ι Γ σ S where
  state := table₂ f bits.state (readBits (bits.cells k) 0)
  cells := Function.update bits.cells k (fun i a => readBits (bits.cells k) (i.val + 1) a)

noncomputable def loadBits {S : Nat} (bits : DataBits ι Γ σ S)
    (f : σ → σ) : DataBits ι Γ σ S where
  state := table f bits.state
  cells := bits.cells

def muxResult {S : Nat} (condition : Expr ι) (yes no : ResultBits ι Γ Λ σ S) :
    ResultBits ι Γ Λ σ S where
  state := fun v => .mux condition (yes.state v) (no.state v)
  cells := fun k i a => .mux condition (yes.cells k i a) (no.cells k i a)
  label := fun l => .mux condition (yes.label l) (no.label l)

noncomputable def compileAux {S : Nat} :
    TM2.Stmt Γ Λ σ → DataBits ι Γ σ S → ResultBits ι Γ Λ σ S
  | .push k f next, bits => compileAux next (pushBits bits k f)
  | .peek k f next, bits => compileAux next (peekBits bits k f)
  | .pop k f next, bits => compileAux next (popBits bits k f)
  | .load f next, bits => compileAux next (loadBits bits f)
  | .branch guard yes no, bits =>
      muxResult (table guard bits.state true) (compileAux yes bits) (compileAux no bits)
  | .goto label, bits =>
      { toDataBits := bits, label := table (fun v => some (label v)) bits.state }
  | .halt, bits =>
      { toDataBits := bits, label := fun l => .const (decide ((none : Option Λ) = l)) }

end Statements

section Encoding

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

def inputBits (S : Nat) : DataBits (InputBit Γ σ S) Γ σ S where
  state := fun v => .input (.inl v)
  cells := fun k i a => .input (.inr ⟨k, i, a⟩)

def inputEncoding (S : Nat) (v : σ) (tapes : ∀ k, List (Γ k)) : InputBit Γ σ S → Bool
  | .inl w => decide (v = w)
  | .inr ⟨k, i, a⟩ => decide (encode S (tapes k) i = a)

def configEncoding (S : Nat) (cfg : TM2.Cfg Γ Λ σ) : ConfigBit Γ Λ σ S → Bool
  | .inl label => decide (cfg.l = label)
  | .inr i => inputEncoding S cfg.var cfg.stk i

def resultExpr {ι : Type} {S : Nat} (bits : ResultBits ι Γ Λ σ S) :
    ConfigBit Γ Λ σ S → Expr ι
  | .inl label => bits.label label
  | .inr (.inl v) => bits.state v
  | .inr (.inr ⟨k, i, a⟩) => bits.cells k i a

noncomputable def transitionExpr (S : Nat) (stmt : TM2.Stmt Γ Λ σ) :
    ConfigBit Γ Λ σ S → Expr (InputBit Γ σ S) :=
  resultExpr (compileAux stmt (inputBits S))

end Encoding

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

def DataBits.Bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) : Prop :=
  (∀ v, (bits.state v).size ≤ C) ∧ ∀ k i a, (bits.cells k i a).size ≤ C

def ResultBits.Bounded {S : Nat} (bits : ResultBits ι Γ Λ σ S) (C : Nat) : Prop :=
  bits.toDataBits.Bounded C ∧ ∀ l, (bits.label l).size ≤ C

noncomputable def unaryCost (σ : Type) [Fintype σ] (C : Nat) : Nat :=
  Fintype.card σ * (C + 3) + 1

noncomputable def headCost (σ A : Type) [Fintype σ] [Fintype A] (C : Nat) : Nat :=
  (Fintype.card σ * Fintype.card (Option A)) * (2 * C + 4) + 1

noncomputable def statementCost : TM2.Stmt Γ Λ σ → Nat → Nat
  | .push _ _ next, C => statementCost next (max C (unaryCost σ C))
  | .peek k _ next, C => statementCost next (max C (headCost σ (Γ k) C))
  | .pop k _ next, C => statementCost next (max C (headCost σ (Γ k) C))
  | .load _ next, C => statementCost next (max C (unaryCost σ C))
  | .branch _ yes no, C =>
      2 * unaryCost σ C + statementCost yes C + statementCost no C + 4
  | .goto _, C => max C (unaryCost σ C)
  | .halt, C => max C 1

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

namespace BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

open StatementCircuit

variable {K : Type} (Γ : K → Type) (Λ σ : Type)

variable {Γ Λ σ}

end BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkBundle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- A matched group, with a common public order for the bits on both ends of each axis. -/
structure Bundle (N : Network D P bits) (S : Finset N.Edge) (w : ℕ) where
  /-- The canonical crossing direction of a matched interval. -/
  axis : ↥S → Fin D
  /-- Whether the source endpoint hooks to the positive terminal. -/
  positive : ↥S → Bool
  /-- Public concatenation order on all matched interval bits of a direction. -/
  order : ∀ d, (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) ≃ Fin w

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Canonical terminal to which each old slot is connected. -/
def terminal : N.CutPorts S → Fin D × Bool :=
  Sum.elim (fun e => (b.axis e, b.positive e)) (fun e => (b.axis e, !b.positive e))

def locatePart (p : Fin D × Bool) (t : Σ e : {e : ↥S // b.axis e = p.1}, Fin (N.width e.val.val)) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) := by
  let e := t.1.val
  have hd : b.axis e = p.1 := t.1.property
  by_cases h : b.positive e = p.2
  · exact ⟨⟨.inl e, Prod.ext hd h⟩, t.2⟩
  · have hn : (!b.positive e) = p.2 := by
      cases he : b.positive e <;> cases hp : p.2 <;> simp_all
    exact ⟨⟨.inr e, Prod.ext hd hn⟩, t.2⟩

/-- Locate a particular bit at a canonical terminal among its incident old slots. -/
def locate (p : Fin D × Bool) (k : Fin w) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) :=
  b.locatePart p ((b.order p.1).symm k)

/-- Gather old interval words into the ordered words read by the histogram network. -/
def gather (s : Ports (N.cutWidths S)) (p : Fin D × Bool) (k : Fin w) : Bool :=
  let loc := b.locate p k
  s loc.1.val loc.2

/-- Give every selected old slot its own port at the corresponding physical
terminal of the profile network. All its internal edges and tables stay local. -/
def expose (G : Network D (Fin D × Bool) (fun _ => w)) : Network D (N.CutPorts S) (N.cutWidths S) where
  Site := G.Site
  Edge := G.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := G.src
  dst := G.dst
  width := G.width
  attach := G.attach ∘ b.terminal
  position := G.position
  in_ball := G.in_ball

/-- The terminal table concatenates the words at its attached slots. -/
def exposeTables {K : Type*} (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) : (b.expose G).Tables K := fun v a x =>
  table v a (fun p k =>
    let z := b.locate p.val k
    x ⟨z.1.val, (congrArg G.attach z.1.property).trans p.property⟩ z.2)

end Bundle

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

/-- A predicate on every original input in a finite leaf tuple. -/
def allLeaves {k : ℕ} {A : Type u} (test : A → Prop) : (n : ℕ) → Leaves k A n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, allLeaves test n (a i)

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- A history passes the input bound precisely when each of its original
leaf states passes. -/
def fromInputs (test : A 0 → Prop) : (n : ℕ) → (S.layer n).Name → Prop
  | 0, a => test a
  | n+1, z => ∀ i, fromInputs test n (z.1 i)

/-- The actual K-ary batch restricted to nodes satisfying the chosen initial predicate. -/
def batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop) : Batch k where
  Packs := fun n => {a : (S.layer n).Name // S.fromInputs test n a}
  child := fun z i => ⟨z.val.1 i,z.property i⟩
  length := fun {n} p => W n ((S.layer n).state p.val)
  concentration := fun {n} p => X n ((S.layer n).state p.val)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- Row-major numbering of the children and their depth-`b` leaves. -/
def copyIndex (k b : ℕ) : Fin k × Fin (k^b) ≃ Fin (k^(b+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))

def singletonPort (P : Type) : P ≃ Fin 1 × P where
  toFun p := (0,p)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Relabel the free ports by their flat leaf number and their original port. -/
def portEquiv (k : ℕ) (P : Type) : (b : ℕ) → Port k P b ≃ Fin (k^b) × P
  | 0 => singletonPort P
  | b+1 => ((Equiv.refl (Fin k)).prodCongr (portEquiv k P b)).trans
      ((Equiv.prodAssoc (Fin k) (Fin (k^b)) P).symm.trans ((copyIndex k b).prodCongr (Equiv.refl P)))

/-- The relabelling keeps the original bit width of every external slot. -/
theorem width_portEquiv {P : Type} (bits : P → ℕ) (k : ℕ) (b : ℕ) (p : Port k P b) :
    width bits k b p = bits (portEquiv k P b p).2 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih p.2

/-- A complete tree of arbitrary leaf values is bijective to an arbitrary flat array. -/
def leavesEquiv (k : ℕ) (A : Type*) : (b : ℕ) → (Fin (k^b) → A) ≃ Leaves k A b
  | 0 => Equiv.funUnique (Fin 1) A
  | b+1 => ((copyIndex k b).symm.arrowCongr (Equiv.refl A)).trans
      ((Equiv.curry (Fin k) (Fin (k^b)) A).trans (Equiv.piCongrRight fun _ => leavesEquiv k A b))

/-- Pull a flat external assignment onto the nested free ports. -/
def nestedPorts {P : Type} (bits : P → ℕ) (k b : ℕ)
    (x : Ports (fun p : Fin (k^b) × P => bits p.2)) : Ports (width bits k b) :=
  fun p t => x (portEquiv k P b p) (Fin.cast (width_portEquiv bits k b p) t)

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

/-- A physical output pack presented with one flat leaf number on each free port.
Its internal sites, cables and local tensors are retained. -/
def flattenPack (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R) :
    Pack D (Fin (k^b) × P) (fun q => bits q.2) R where
  layout := { p.layout with attach := fun q => p.layout.attach ((portEquiv k P b).symm q) }
  table v a x := p.table v a (fun q t =>
    x ⟨portEquiv k P b q.val, by
      change p.layout.attach ((portEquiv k P b).symm (portEquiv k P b q.val)) = v
      rw [Equiv.symm_apply_apply]; exact q.property⟩ (Fin.cast (width_portEquiv bits k b q.val) t))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckEnergyArrays
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Physical moved counts on the tile-by-bin grid for one candidate and deck posttranslation. -/
def moved (C : Fin K → J → B → G → ℕ) (i : Fin K) (s : J × G) (a : G × B) : ℝ :=
  C i s.1 a.2 (s.2*a.1)

/-- Candidate probability times the uniform probability of its deck translation. -/
noncomputable def motionWeight (prob : Fin K → J → ℚ) (i : Fin K) (s : J × G) : ℝ :=
  (prob i s.1 : ℝ) / Fintype.card G

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- Old bit ordinals carried by a particular piece. -/
abbrev BandBits (e : N.Edge) (j : J) := {k : Fin (N.width e) // label e k = j}

/-- Split every old cable into its labelled pieces, retaining its sites. -/
noncomputable def bands : Network D P bits where
  Site := N.Site
  Edge := N.Edge × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.1
  dst e := N.dst e.1
  width e := Fintype.card (N.BandBits label e.1 e.2)
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- Increasing numbering of the bits on one new cable. -/
noncomputable def bandOrder (e : N.Edge) (j : J) :
    Fin ((N.bands label).width (e,j)) ≃o N.BandBits label e j :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- A band's name and its local ordinal identify an old bit uniquely. -/
noncomputable def bandIndex (e : N.Edge) :
    (Σ j, Fin ((N.bands label).width (e,j))) ≃ Fin (N.width e) :=
  (Equiv.sigmaCongrRight fun j => (N.bandOrder label e j).toEquiv).trans
    (Equiv.sigmaFiberEquiv (label e))

/-- Bijective reassembly of the parallel bands, with both ends using the same bit map. -/
noncomputable def bandAssignments : (N.bands label).Assignment ≃ N.Assignment where
  toFun a e k := let q := (N.bandIndex label e).symm k; a (e,q.1) q.2
  invFun a := fun ⟨e,j⟩ k => a e (N.bandIndex label e ⟨j,k⟩)
  left_inv a := by
    funext ⟨e,j⟩ k
    exact congrArg (fun q : Σ i, Fin ((N.bands label).width (e,i)) => a (e,q.1) q.2)
      ((N.bandIndex label e).symm_apply_apply ⟨j,k⟩)
  right_inv a := by
    funext e k
    exact congrArg (a e) ((N.bandIndex label e).apply_symm_apply k)

/-- An old tensor reads the original bits at its own incident cables. -/
noncomputable def bandTables {R : Type*} (table : N.Tables R) : (N.bands label).Tables R :=
  fun v a x => table v (fun e k => let q := (N.bandIndex label e.val).symm k
    a ⟨(e.val,q.1), e.property⟩ q.2) x

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamplesCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Count wires of a pack arriving in the given tile and the indicated frame event. -/
noncomputable def packBinCount (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) : ℕ :=
  (wire.filter fun e => shiftedAddress s.2.2 (a e s.1 s.2.1) = tile ∧
    productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1).card

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressPartition
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

/-- Selected cables grouped by seed address. -/
structure AddressPartition (N : Network D P bits) (A : Type) where
  /-- Matched intervals for each seed. -/
  part : A → Finset N.Edge
  /-- A matched interval belongs to just one seed. -/
  unique : ∀ {a b c}, c ∈ part a → c ∈ part b → a = b

namespace AddressPartition

variable (t : AddressPartition N A)

/-- All matched intervals in a combining step. -/
noncomputable def selected : Finset N.Edge := Finset.univ.biUnion t.part

/-- Regard one seed's selected interval as a globally selected interval. -/
def includeEdge (a : A) (e : ↥(t.part a)) : ↥t.selected :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e.property⟩⟩

/-- Including all tagged interval names gives a bijection onto the global names. -/
noncomputable def edgeIndex : (Σ a, ↥(t.part a)) ≃ ↥t.selected :=
  Equiv.ofBijective (fun e => t.includeEdge e.1 e.2) <| by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ h
      have hval : e.val = f.val := congrArg Subtype.val h
      obtain rfl := t.unique e.property (hval ▸ f.property)
      congr 1; exact Subtype.ext hval
    · rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact ⟨⟨a, e, ha⟩, rfl⟩

/-- A port at one seed retains its old source/destination slot. -/
def includePort (a : A) : N.CutPorts (t.part a) → N.CutPorts t.selected :=
  Sum.map (t.includeEdge a) (t.includeEdge a)

/-- The union of local slot names gives a bijection onto all the cut ends. -/
noncomputable def portIndex : (Σ a, N.CutPorts (t.part a)) ≃ N.CutPorts t.selected :=
  Equiv.ofBijective (fun q => t.includePort q.1 q.2) <| by
    constructor
    · rintro ⟨a, u | u⟩ ⟨b, v | v⟩ h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inl.inj h)
        cases he
        rfl
      · cases h
      · cases h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inr.inj h)
        cases he
        rfl
    · rintro (e | e) <;> obtain ⟨⟨a,u⟩, he⟩ := t.edgeIndex.surjective e
      · exact ⟨⟨a,.inl u⟩, congrArg Sum.inl he⟩
      · exact ⟨⟨a,.inr u⟩, congrArg Sum.inr he⟩

/-- Read a seed's interval words from the joint vector of cut slots. -/
def inputs (s : Ports (N.cutWidths t.selected)) (a : A) : Ports (N.cutWidths (t.part a))
  | .inl e => s (.inl (t.includeEdge a e))
  | .inr e => s (.inr (t.includeEdge a e))

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

/-- Disjoint union of the seed gadgets, exposing ports indexed by the global cut. -/
noncomputable def parallel : Network D (N.CutPorts t.selected) (N.cutWidths t.selected) where
  Site := Σ a, (G a).Site
  Edge := Σ a, (G a).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩
  width e := (G e.1).width e.2
  attach q := let z := t.portIndex.symm q; ⟨z.1, (G z.1).attach z.2⟩
  position v := (G v.1).position v.2
  in_ball v := (G v.1).in_ball v.2

/-- The global port for a local endpoint still attaches at that endpoint's chosen site. -/
theorem attach_include (a : A) (q : N.CutPorts (t.part a)) :
    (t.parallel G).attach (t.includePort a q) = ⟨a, (G a).attach q⟩ := by
  let attach := fun z : Σ a, N.CutPorts (t.part a) => (⟨z.1, (G z.1).attach z.2⟩ : Σ a, (G a).Site)
  exact congrArg attach (t.portIndex.symm_apply_apply ⟨a,q⟩)

variable {R : Type*} [CommSemiring R]

/-- Tables on the disjoint union read only the tagged local cables and old endpoint slots. -/
noncomputable def parallelTables (table : ∀ a, (G a).Tables R) : (t.parallel G).Tables R := by
  intro v z x
  rcases v with ⟨a,v⟩
  apply table a v
  · intro e; exact z ⟨⟨a,e.val⟩, e.property.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a))⟩
  · rintro ⟨q | q, h⟩
    · exact x ⟨t.includePort a (.inl q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩
    · exact x ⟨t.includePort a (.inr q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressReplacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

/-- Public counts at each seed: the histogram must be attained by a word of
the matched block length, including the unique empty word at an empty match. -/
abbrev ProfileCounts := ∀ a : A, ↥(Finset.univ.image (@Profile.histogram e.count (j a)))

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Concrete local histogram network on the slots exposed by this seed. -/
noncomputable def seedNetwork (q : ProfileCounts e j) (a : A) :=
  (b a).expose (e.profile (j a) (q a).val)

/-- Local tables that enforce the histogram and the order of the selected old slots. -/
noncomputable def seedTables (first : Fin D × Bool) (q : ProfileCounts e j) (a : A) :
    (seedNetwork e j t b q a).Tables K :=
  (b a).exposeTables _ (e.profileTables (j a) (q a).val first)

/-- The concrete output pack indexed directly by its public histogram tuple. -/
noncomputable def seedOutput (first : Fin D × Bool) (q : ProfileCounts e j) : Pack D P bits K :=
  let G := t.parallel (seedNetwork e j t b q)
  let T := t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)
  ⟨(p.layout.cut t.selected).sew G, (p.layout.cut t.selected).sewTables G
    (p.layout.cutTables t.selected p.table) T⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- Independent seed networks keep their own site placements. -/
def AddressPartition.parallelSites : (t.parallel G).Site → H :=
  fun v => sites v.1 v.2

/-- Geometric data selected by the motion and bin at a single seed. -/
structure SeedChart (I : Type*) [Fintype I] (D : ℕ) where
  /-- Half the common length of matched segments. -/
  radius : ℝ
  /-- Directions of the representative orthogonal crossing. -/
  axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ)
  /-- Representative center in the lifted host. -/
  center : HyperbolicHost I

variable {I : Type*} [Fintype I]

/-- Actual host position of an inserted site. -/
noncomputable def SeedChart.atSite (c : SeedChart I D) (z : EuclideanSpace ℝ (Fin D)) :=
  shiftTo c.center (productChart (c.radius • c.axes z))

/-- Canonical endpoint toward which an old slot is hooked. -/
noncomputable def SeedChart.atTerminal (c : SeedChart I D) (q : Fin D × Bool) :=
  shiftTo c.center (productLine (c.axes (antipodalPosition q)) c.radius)

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The charged bits in a bin, tagged by their public old cable name. -/
abbrev BinBits (a : A) := Σ e : {c : N.Edge // bin c = some a}, Fin (N.width e.val)

/-- Integral bin population before any pool cuts. -/
noncomputable def count (a : A) := Fintype.card (BinBits N bin a)

noncomputable abbrev cableOrder : LinearOrder N.Edge :=
  LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective

attribute [local instance] cableOrder

/-- Enumerate all the bin's bits, with each cable consecutive and its bits increasing. -/
noncomputable def rank (a : A) : BinBits N bin a ≃ Fin (count N bin a) :=
  (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.toEquiv

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Number of whole width-`m` blocks available on every direction of a seed. -/
noncomputable def blocks (a : A) : ℕ :=
  Epoch.leastCount (fun i : Fin D => count N bin (perm i a) / D) / m

/-- Actual width selected by the seed in each of its bins. -/
noncomputable def common (a : A) : ℕ := blocks N bin perm m a * m

/-- Length of the prefix selected in pool `i` of actual bin `c`. -/
noncomputable def take (c : A) (i : Fin D) : ℕ := common N bin perm m ((perm i).symm c)

/-- Every matched prefix fits inside its own direction pool. -/
theorem take_le (c : A) (i : Fin D) : take N bin perm m c i ≤ count N bin c / D := by
  let a := (perm i).symm c
  let f := fun j : Fin D => count N bin (perm j a) / D
  have hmin : Epoch.leastCount f ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Nat.div_mul_le_self (Epoch.leastCount f) m).trans (by simpa [f, a] using hmin)

/-- Physical band containing one bit of one old cable. -/
noncomputable def label (e : N.Edge) (k : Fin (N.width e)) : Band D :=
  match h : bin e with
  | none => none
  | some c => poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨⟨e,h⟩, k⟩).val

/-- On a charged cable the bit's pool is read from its sorted bin ordinal. -/
theorem label_at {c : A} (e : {e : N.Edge // bin e = some c}) (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨e,k⟩).val := by
  unfold label
  split
  · rename_i he
    cases he.symm.trans e.property
  · rename_i b he
    obtain rfl := Option.some.inj (he.symm.trans e.property)
    rfl

/-- The split layout has a matched and residual band per direction and one tail per cable. -/
noncomputable abbrev layout := N.bands (label N bin perm m)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Direction field in a physical band name, used only on selected prefixes. -/
def direction (b : Band D) : Fin D := b.elim 0 Prod.fst

/-- Select exactly the matched prefixes in the seed's `D` permuted bins. -/
noncomputable def partition : AddressPartition (layout N bin perm m) A where
  part a := Finset.univ.filter fun c =>
    c.2 = some (direction c.2, true) ∧ bin c.1 = some (perm (direction c.2) a)
  unique := by
    intro a b c h₁ h₂
    have h := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
    exact (perm (direction c.2)).injective (Option.some.inj h)

/-- Every selected old cable belongs to the correct permuted bin. -/
theorem bin_selected {a : A} (e : ↥((partition N bin perm m).part a)) :
    bin e.val.1 = some (perm (direction e.val.2) a) := (Finset.mem_filter.mp e.property).2.2

abbrev AxisEdges (a : A) (d : Fin D) :=
  {e : ↥((partition N bin perm m).part a) // direction e.val.2 = d}

noncomputable def selectedEquiv (a : A) (d : Fin D) :
    {e : N.Edge // bin e = some (perm d a)} ≃ AxisEdges N bin perm m a d where
  toFun e := ⟨⟨(e.val, some (d,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, e.property⟩⟩, rfl⟩
  invFun e := ⟨e.val.val.1, (bin_selected N bin perm m e.val).trans (by rw [e.property])⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.val.val.1, some (d,true)) = e.val.val
    refine Prod.ext (by rfl) ?_
    have h := (Finset.mem_filter.mp e.val.property).2.1
    rw [e.property] at h
    exact h.symm

noncomputable def oldPrefix (a : A) (d : Fin D) :
    (Σ e : {c : N.Edge // bin c = some (perm d a)},
      N.BandBits (label N bin perm m) e.val (some (d,true))) ≃
    {t : BinBits N bin (perm d a) // label N bin perm m t.1.val t.2 = some (d,true)} where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def orderedPrefix (a : A) (d : Fin D) :
    (Σ e : {e : N.Edge // bin e = some (perm d a)},
      Fin ((layout N bin perm m).width (e.val, some (d,true)))) ≃ Fin (blocks N bin perm m a * m) := by
  let c := perm d a
  let toBits := Equiv.sigmaCongrRight fun (e : {c' : N.Edge // bin c' = some c}) =>
    (N.bandOrder (label N bin perm m) e.val (some (d,true))).toEquiv
  let toRank := (rank N bin c).subtypeEquiv (p := fun t =>
      label N bin perm m t.1.val t.2 = some (d,true))
    (q := fun k => poolLabel (count N bin c / D) (take N bin perm m c) k.val = some (d,true))
    fun t => by rw [label_at N bin perm m t.1 t.2]
  let toPrefix := prefixOrder (take_le N bin perm m c)
    (Nat.mul_div_le (count N bin c) D) d
  exact toBits.trans ((oldPrefix N bin perm m a d).trans (toRank.trans
    (toPrefix.trans (finCongr (by simp [take, c, common])))))

/-- One seed's bundle, with the common integer prefix ordinal used at both ends. -/
noncomputable def bundle (positive : N.Edge → Bool) (a : A) :
    Bundle (layout N bin perm m) ((partition N bin perm m).part a) (blocks N bin perm m a * m) where
  axis e := direction e.val.2
  positive e := positive e.val.1
  order d :=
    let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
    (Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)).symm.trans
      (orderedPrefix N bin perm m a d)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.MachineCircuit
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

open Turing StatementCircuit BoundedExecution
open scoped BigOperators

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
variable [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

def StepSafe (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ) : Prop :=
  ∀ label, cfg.l = some label → StatementSafe S (program label) cfg.var cfg.stk

noncomputable def liveCase (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) (label : Λ) : Expr (ConfigBit Γ Λ σ S) :=
  .and (.input (.inl (some label)))
    ((transitionExpr S (program label) bit).rename Sum.inr)

noncomputable def stickyExpr (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) : Expr (ConfigBit Γ Λ σ S) :=
  .or (.and (.input (.inl none)) (.input bit))
    (Expr.disjoin (Finset.univ.toList.map (liveCase S program bit)))

noncomputable def programCost (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  ∑ label, statementCost (program label) 1

noncomputable def expressionCost (program : Λ → TM2.Stmt Γ Λ σ) : Nat :=
  5 + Fintype.card Λ * (programCost program + 3)

end BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochFrameTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameDisintegration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory UpperHalfPlane Hecke Set
open scoped ENNReal Pointwise

local instance angular_isHaar : Epoch.angularHaar.IsHaarMeasure := by
  unfold Epoch.angularHaar
  infer_instance

/-- Haar measure in upper-half-plane position and rotation coordinates, with normalized
circle fiber. -/
noncomputable def frameVolume : Measure SL :=
  ((volume : Measure ℍ).prod Epoch.angularHaar).map frameCoordinates.symm

/-- Left matrix multiplication preserves the product expression for frame Haar. -/
instance frameVolume_leftInvariant : frameVolume.IsMulLeftInvariant := by
  constructor
  intro g
  let T (p : ℍ × Circle) := (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2)
  have hp : MeasurePreserving T ((volume : Measure ℍ).prod Epoch.angularHaar)
      ((volume : Measure ℍ).prod Epoch.angularHaar) := by
    apply (measurePreserving_plane_action g).skew_product (g := fun (z : ℍ) (w : Circle) =>
      spinCoordinate (g * z.toSL2R) * w)
    · apply Continuous.measurable
      exact (continuous_spinCoordinate.comp (continuous_const.mul
        (continuous_toSL2R.comp continuous_fst))).mul continuous_snd
    · exact Filter.Eventually.of_forall fun x =>
        (measurePreserving_mul_left Epoch.angularHaar (spinCoordinate (g*x.toSL2R))).map_eq
  have hcomm : (g * ·) ∘ frameCoordinates.symm = frameCoordinates.symm ∘ T := by
    funext p
    apply frameCoordinates.injective
    exact (translate_frameCoordinates g p).trans (frameCoordinates.apply_symm_apply _).symm
  rw [frameVolume, Measure.map_map (measurable_const_mul _) frameCoordinates.symm.continuous.measurable,
    hcomm, ← Measure.map_map frameCoordinates.symm.continuous.measurable hp.measurable, hp.map_eq]

/-- The explicit product-coordinate measure is Haar on the real frame group. -/
instance frameVolume_isHaar : frameVolume.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [frameVolume, Measure.map_apply frameCoordinates.symm.continuous.measurable hK.isClosed.measurableSet]
    exact (frameCoordinates.symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  toIsOpenPosMeasure := frameCoordinates.symm.continuous.isOpenPosMeasure_map frameCoordinates.symm.surjective

/-- The full frame tile with every angle at each of the selected positions. -/
def positionFrameTile (l : ℕ) : Set SL := (fun g : SL => g • I) ⁻¹' planeTile l

/-- Restriction and normalization of frame Haar on this tile gives precisely the product
of normalized hyperbolic area with the uniform angular coordinate. -/
theorem frameVolume_disintegration (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume).restrict (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map frameCoordinates.symm := by
  have htile : frameCoordinates.symm ⁻¹' positionFrameTile l = planeTile l ×ˢ univ := by
    ext p
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile l ↔ p.1 ∈ planeTile l ∧ p.2 ∈ (univ : Set Circle)
    simp [mul_smul, spin_fixes_I]
  have hm : MeasurableSet (positionFrameTile l) := (exact_position_frame_tile l).1
  rw [Measure.restrict_smul, frameVolume, Measure.restrict_map frameCoordinates.symm.continuous.measurable
    hm, htile, ← Measure.prod_restrict, Measure.restrict_univ,
    positionLaw, Measure.prod_smul_left, Measure.map_smul]

/-- The normalized ambient Haar measure assigns mass one to the exact position frame tile. -/
theorem positionFrameTile_mass (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume) (positionFrameTile l) = 1 := by
  have h := congrArg (fun μ : Measure SL => μ univ) (frameVolume_disintegration l)
  simpa [Measure.map_apply frameCoordinates.symm.continuous.measurable] using h

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProfileWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

/-- Total hook and internal-profile width created per matched block, uniformly
over every attainable histogram of every size. -/
noncomputable def profileWidthBound (e : PaidIdentity K D m) : ℕ :=
  2*D*m + Fintype.card (Fin D × Bool) * Nat.clog 2 e.count +
    (∑ _ : Fin D × Bool, m) + ∑ a, ∑ x, (e.net a).width x

/-- Width of edges selected by a test, such as positive-length charged
midpoint incidences in one output tile. -/
noncomputable def testedWidth {E : Type*} [Fintype E] (width : E → ℕ) (test : E → Prop) : ℕ :=
  ∑ e, if test e then width e else 0

/-- Width of active old intervals at each actual address. -/
noncomputable def addressWidth {E : Type*} [Fintype E] (width : E → ℕ)
    (active : E → Prop) (addr : E → A) (a : A) : ℕ :=
  testedWidth width (fun x => active x ∧ addr x = a)

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- The concrete sewn output layout of a joint histogram choice. -/
noncomputable abbrev sewnProfile := (p.layout.cut t.selected).sew (t.parallel (seedNetwork e j t b q))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochLocalRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

/-- Charge of a descriptor carrying the given number of extra words or bits.
The public mode ignores all payloads. -/
def recordCost (expanded : Bool) (width : ℕ) := 1 + if expanded then width else 0

/-- A box contains any previous local histories and data attributed to this
site, in addition to its own mandatory public descriptor. -/
def boxCost (expanded : Bool) (prior payload : ℕ) := prior + recordCost expanded payload

/-- Total cost of all the physical records whose incident site passes the
tile test. Separate tests on the two ends support nonlocal uncharged wires. -/
noncomputable def localRecords (N : Network D P bits) (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.src e)) +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.dst e)) +
  testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))

/-- All public box and cable-end records introduced by one fixed profile. -/
noncomputable def profileDescriptorBound {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) :=
  Fintype.card ((e.profile 0 (fun _ => 0)).Site) +
    2 * Fintype.card ((e.profile 0 (fun _ => 0)).Edge)

/-- Local factor uses implicit at the banks. The same profile table is used
once per occurrence in its term subsequence. -/
def bankUses {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => p i

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressQuotient
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- Actual charged length after projecting each seed's inserted sites into the quotient. -/
noncomputable def combinedQuotientLength (e : PaidIdentity K D m) (j : A → ℕ)
    (p : Pack D P bits K) (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a * m))
    (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
    (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j t b q
  let atSeed := fun a v => π a ((charts a).atSite ((nets a).position v))
  chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets atSeed)) (profileCharges p.layout t.selected _ charged)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCombiningStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- The exact refinement into consecutive intervals, before inserting profiles. -/
noncomputable def pieces : Pack D P bits K :=
  ⟨layout p.layout bin perm m, p.layout.bandTables (label p.layout bin perm m) p.table⟩

/-- Public count tuple for the actual matched multiplicities. -/
abbrev Counts := ProfileCounts e (blocks p.layout bin perm m)

/-- Physical output of the combining step indexed by the profile tuple. -/
noncomputable def output (first : Fin D × Bool) (q : Counts e p bin perm) : Pack D P bits K :=
  seedOutput e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first q

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

/-- Public placements of the moved inputs and of the canonical seed crossings.
Only the selected slots of a single seed have to be lifted together. -/
structure Placement where
  /-- Actual quotient sites of all input vertices. -/
  old : p.layout.Site → Q
  /-- A tangent chart for each matched crossing. -/
  chart : A → SeedChart I D
  /-- Projection of each lifted neighborhood back into the quotient host. -/
  project : A → HyperbolicHost I → Q
  /-- Endpoint lifts in this seed's neighborhood. -/
  lift : ∀ a, (layout p.layout bin perm m).CutPorts ((partition p.layout bin perm m).part a) →
    HyperbolicHost I
  /-- Projecting a cable never increases its length. -/
  nonexpanding : ∀ a u v, dist (project a u) (project a v) ≤ dist u v
  /-- Each local lift projects to its own old slot at its actual site. -/
  projects : ∀ a u, project a (lift a u) =
    oldEndpoint (layout p.layout bin perm m) ((partition p.layout bin perm m).part a) old u
  /-- Input bin addresses record the actual common segment length. -/
  bin_length : ∀ c a, bin c = some a → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*(chart a).radius
  /-- Direction permutations do not change the length coordinate. -/
  invariant : ∀ i a, (chart (perm i a)).radius = (chart a).radius

variable {I Q}

/-- The quotient charged length of the combined pack before shortening. -/
noncomputable def Placement.input (g : Placement (m := m) p bin perm I Q) : ℝ :=
  chargedLength p.layout g.old (fun c => (bin c).isSome)

/-- The actual quotient charged length of the output associated with the specified counts. -/
noncomputable def Placement.result (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) : ℝ :=
  combinedQuotientLength e _ (pieces (m := m) p bin perm) (partition p.layout bin perm m)
    (bundle p.layout bin perm m positive) g.old (fun c => (bin c.1).isSome) g.project g.chart q

/-- Radius and endpoint tolerance in the common tangent charts. -/
def Placement.fits (g : Placement (m := m) p bin perm I Q) (h ν : ℝ) : Prop :=
  (∀ a, (g.chart a).radius ∈ Set.Icc (0 : ℝ) h) ∧
  ∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((bundle p.layout bin perm m positive a).terminal u)) ≤
    ν/4 * (g.chart a).radius

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

noncomputable def namePerm (M : ℕ) : Fin M ≃ Fin M :=
  (Fintype.equivFin (Fin M)).trans (finCongr (Fintype.card_fin M))

/-- Translate a public row number to the edge of the padded layout carrying that name. -/
noncomputable def rowSlot {M : ℕ} (r : Fin M) : Fin M := (namePerm M).symm r

/-- Physical edge in the padded layout whose allocator name is the assigned public row. -/
noncomputable def slot (e : N.Edge) : Fin M := rowSlot (rows e)

/-- Reindexing by a bijective row map uses every actual slot exactly once. -/
noncomputable def slotEquiv (number : N.Edge ≃ Fin M) : N.Edge ≃ Fin M :=
  number.trans (namePerm M).symm

noncomputable def decode (i : Fin M) : Option N.Edge :=
  if h : ∃ e, slot N rows e = i then some h.choose else none

theorem decode_slot (e : N.Edge) : decode N rows (slot N rows e) = some e := by
  unfold decode
  rw [dite_eq_left ⟨e,rfl⟩]
  congr 1
  exact rows.injective ((namePerm M).symm.injective (Exists.choose_spec (show ∃ i, slot N rows i = slot N rows e from ⟨e,rfl⟩)))

/-- A public array with one row per candidate cable. Unoccupied rows are harmless loops of
width zero, placed at the caller's own reserved site for that row. -/
noncomputable abbrev layout : Network D P bits where
  Site := N.Site
  Edge := Fin M
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src i := ((decode N rows i).map N.src).getD (dummy i)
  dst i := ((decode N rows i).map N.dst).getD (dummy i)
  width i := ((decode N rows i).map N.width).getD 0
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- An occupied public row retains the original cable width. -/
theorem width_slot (e : N.Edge) :
    (layout N rows dummy).width (slot N rows e) = N.width e := by simp [decode_slot]

/-- An occupied public row retains the original source site. -/
theorem src_slot (e : N.Edge) :
    (layout N rows dummy).src (slot N rows e) = N.src e := by simp [layout,decode_slot]

/-- An occupied public row retains the original destination site. -/
theorem dst_slot (e : N.Edge) :
    (layout N rows dummy).dst (slot N rows e) = N.dst e := by simp [layout,decode_slot]

/-- The original local tensors read only occupied row slots, at their own endpoints. -/
noncomputable def tables {R : Type*} (T : N.Tables R) : (layout N rows dummy).Tables R :=
  fun v a x => T v (fun e j => a ⟨slot N rows e.val, e.property.imp
    (fun h => (src_slot N rows dummy e.val).trans h) (fun h => (dst_slot N rows dummy e.val).trans h)⟩
    (Fin.cast (width_slot N rows dummy e.val).symm j)) x

theorem same_bit {E : Type*} (width : E → ℕ) (a : ∀ e, Fin (width e) → Bool)
    {e e' : E} (he : e = e') (i : Fin (width e)) (j : Fin (width e')) (hi : i.val = j.val) :
    a e i = a e' j := by subst e'; exact congrArg (a e) (Fin.ext hi)

/-- Assigning all words on the public grid is equivalent to assigning the real wires. -/
noncomputable def assignmentEquiv : (layout N rows dummy).Assignment ≃ N.Assignment where
  toFun a e j := a (slot N rows e) (Fin.cast (width_slot N rows dummy e).symm j)
  invFun a i j := if h : ∃ e, slot N rows e = i then
      a h.choose ⟨j.val, by
        exact j.isLt.trans_eq ((congrArg (layout N rows dummy).width h.choose_spec).symm.trans (width_slot N rows dummy h.choose))⟩
    else false
  left_inv a := by
    funext i j
    by_cases h : ∃ e, slot N rows e = i
    · dsimp only
      rw [dite_eq_left h]
      exact same_bit (layout N rows dummy).width a h.choose_spec _ _ rfl
    · have hd : decode N rows i = none := by simp [decode,h]
      have : (layout N rows dummy).width i = 0 := by simp [hd]
      exact False.elim (Nat.not_lt_zero j.val (this ▸ j.isLt))
  right_inv a := by
    funext e j
    have h : ∃ i, slot N rows i = slot N rows e := ⟨e,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc : h.choose = e := rows.injective ((namePerm M).symm.injective h.choose_spec)
    exact same_bit N.width a hc _ _ rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Increasing rank among the occupied sparse cable slots. -/
noncomputable def denseRank : N.Edge ≃ Fin (Fintype.card N.Edge) :=
  letI := LinearOrder.lift' rows rows.injective
  (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.toEquiv

/-- Physical presentation containing one edge per occupied descriptor row. -/
noncomputable abbrev denseLayout : Network D P bits :=
  layout N (denseRank N rows).toEmbedding (fun i => N.src ((denseRank N rows).symm i))

/-- Maps a real cable to its unique edge in the reordered physical presentation. -/
noncomputable def denseSlot : N.Edge ≃ (denseLayout N rows).Edge := slotEquiv N (denseRank N rows)

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCombiningConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

/-- The actual sewn layout independently of its local coefficient entries. -/
noncomputable abbrev physical (q : Counts e p bin perm) :=
  sewnProfile e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q

/-- Quotient placement of retained old sites and inserted profile sites. -/
noncomputable def Placement.postSites (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) : (physical p bin perm e positive q).Site → Q :=
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  Sum.elim g.old (t.parallelSites G (fun a v => g.project a ((g.chart a).atSite ((G a).position v))))

/-- Designated output cables, including the hooks and selectors. -/
noncomputable def postMask (q : Counts e p bin perm) : (physical p bin perm e positive q).Edge → Bool :=
  profileCharges (layout p.layout bin perm m) (partition p.layout bin perm m).selected _
    (fun c => (bin c.1).isSome)

/-- Only positive-length charged segments contribute to an output midpoint tile. -/
def Placement.inTile {T : Type*} (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (o : T) (c : (physical p bin perm e positive q).Edge) : Prop :=
  let N := physical p bin perm e positive q
  let place := g.postSites p bin perm e positive q
  postMask p bin perm e positive q c = true ∧
    place (N.src c) ≠ place (N.dst c) ∧ tile c = o

variable {T B : Type} [Fintype T] [Fintype B]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCanonicalChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- A public seed's actual signed endpoint, with the negative port denoted by `true`. -/
noncomputable def endpoint (c : HyperbolicHost (Cube D)) (v : Direction D ℂ) (s : ℝ) (neg : Bool) :=
  shiftTo c (productLine (if neg then -v else v) s)

/-- Finite relative tests and canonical seed sites at one scale and speed class. -/
structure BinChart (D : ℕ) (window : Set (HyperbolicHost (Cube D))) (s η : ℝ) where
  /-- Number of relative bin names. -/
  bins : ℕ
  /-- Actual bin test, evaluated on a center and its whole product direction. -/
  code : HyperbolicHost (Cube D) × Direction D ℂ → Fin bins
  /-- Direction action on the finite names. -/
  perm : Fin D → Equiv.Perm (Fin bins)
  /-- This code transforms under the actual signed axis maps. -/
  equivariant : ∀ j c v, code (c,signedFlip j v) = perm j (code (c,v))
  /-- Chosen center for every seed. -/
  center : Fin bins → HyperbolicHost (Cube D)
  /-- Chosen unit direction giving all the perpendicular axes at once. -/
  vector : Fin bins → Direction D ℂ
  /-- Each chosen direction has unit norm. -/
  unit : ∀ b, ‖vector b‖ = 1
  /-- Each slot in a matched direction has the correct signed terminal tolerance. -/
  close : ∀ b j, ∀ c ∈ window, ∀ v : Direction D ℂ, ‖v‖ = 1 → code (c,v) = perm j b →
    ∀ sign, dist (endpoint c v s sign) (endpoint (center b) (signedFlip j (vector b)) s sign) ≤ η*s

/-- The physical Euclidean gadget is embedded along the perpendicular signed-flip axes. -/
noncomputable def BinChart.seed {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) : SeedChart (Cube D) D :=
  ⟨s,crossingAxes (C.vector b) (C.unit b),C.center b⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCanonicalPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CanonicalPlacement

open Epoch Crossing SeedIntervals CombiningStep Set
open scoped Classical

variable {D : ℕ} {T S : Type} {window : Set (HyperbolicHost (Cube D))} {η : ℝ}

/-- A single oriented segment in the tile coordinates that are actually tested. -/
structure Segment (T S : Type) (window : Set (HyperbolicHost (Cube D))) where
  /-- Actual midpoint tile, after any post-translation. -/
  tile : T
  /-- Relative length/speed class of this segment. -/
  kind : S
  /-- The midpoint represented in the tie-resolved base tile. -/
  center : HyperbolicHost (Cube D)
  /-- Product unit tangent at the represented midpoint. -/
  direction : Direction D ℂ
  /-- The center lies in the compact window used to construct the relative bins. -/
  mem : center ∈ window
  /-- The oriented tangent has unit product norm. -/
  norm : ‖direction‖ = 1

variable (r : S → ℝ) (C : ∀ s, BinChart D window (r s) η)

/-- The product-tile address followed by the relative class and its bin. -/
abbrev Address (T : Type) := T × (Σ s, Fin (C s).bins)

/-- Determine the public bin of an oriented cable. -/
def address (y : Segment T S window) : Address r C T :=
  (y.tile,⟨y.kind,(C y.kind).code (y.center,y.direction)⟩)

/-- The direction permutations act solely on the relative bin. -/
def perm (j : Fin D) : Equiv.Perm (Address r C T) :=
  (Equiv.refl T).prodCongr (Equiv.sigmaCongrRight (fun s => (C s).perm j))

/-- Every seed in a tile uses the corresponding canonical representative. -/
noncomputable def chart (a : Address r C T) : SeedChart (Cube D) D :=
  (C a.2.1).seed a.2.2

variable {P : Type*} {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {m : ℕ} [NeZero D]
    (p : Pack D P bits K) (data : p.layout.Edge → Option (Segment T S window))

/-- Inactive cables have no bin and travel intact with their pack. -/
def bin (e : p.layout.Edge) : Option (Address r C T) := (data e).map (address r C)

variable [Fintype T] [Fintype S] (old : p.layout.Site → Q)
    (π : T → HyperbolicHost (Cube D) → Q) (nonexpanding : ∀ t u v, dist (π t u) (π t v) ≤ dist u v)

/-- A lifted description realizes both signed slots at their actual quotient sites. -/
structure Realizes : Prop where
  /-- The negative endpoint is the old source slot. -/
  src : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) true) = old (p.layout.src c)
  /-- The positive endpoint is the old destination slot. -/
  dst : ∀ c y, data c = some y → π y.tile (endpoint y.center y.direction (r y.kind) false) = old (p.layout.dst c)
  /-- The short segment projects isometrically in its ball. -/
  length : ∀ c y, data c = some y → dist (old (p.layout.src c)) (old (p.layout.dst c)) = 2*r y.kind

variable (realized : Realizes r p data old π)

end Shortening.CanonicalPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProfileRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

/-- Per-block bound for internal widths and individual table uses, including
the selector word and its histogram checks. -/
noncomputable def profilePayloadBound (e : PaidIdentity K D m) : ℕ :=
  2 * profileWidthBound e + ∑ i, Fintype.card (e.net i).Site

/-- The retained old end of an inserted hook. -/
noncomputable def oldHookSite {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (k : N.CutPorts S) : N.Site := (N.cut S).attach (.inr k)

/-- Cost of all retained or exposed old ends at the given site test. -/
noncomputable def endRecords {P : Type*} {bits : P → ℕ} (N : Network D P bits) (exp : Bool)
    (test : N.Site → Prop) : ℕ :=
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.src c)) +
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.dst c))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSurfaceMotionDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

theorem lattice_orbit_injective (d : ℕ) (y : ℍ) :
    Function.Injective (fun a : lattice (d+1) => (a : SL) • y) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
  have hb : b⁻¹*a = 1 := eq_one_of_fix _ y (by
    rw [map_mul,map_inv,mul_smul]; change (gammaSL (d+1) b)⁻¹ • (gammaSL (d+1) a • y) = y
    rw [show gammaSL (d+1) a • y = gammaSL (d+1) b • y from he,inv_smul_smul])
  exact congrArg (fun v : gamma (d+1) => (gammaSL (d+1)).rangeRestrict v) ((eq_of_inv_mul_eq_one hb).symm)

/-- For positive base depth, each fiber of the surface map is parametrized by the
cosets of the conjugated lattice. -/
noncomputable def surfaceMotionFiber {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : ℍ) :
    Cosets ((movedLattice g (d+1+2*a)).subgroupOf (lattice (d+1))) ≃
      {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} := by
  let k := d+1+2*a
  let Γ := lattice (d+1)
  let T := (movedLattice g k).subgroupOf Γ
  let f (b : Γ) : {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} :=
    ⟨projectPoint k ((g⁻¹*(b : SL)) • y), by
      rw [surfaceMotion_project, mul_smul,smul_inv_smul]
      obtain ⟨v,hv⟩ := b.property
      exact Quotient.sound ((planeRel (d+1)).symm ⟨v,by rw [hv]⟩)⟩
  have he (b c : Γ) : f b = f c ↔ QuotientGroup.rightRel T b c := by
    rw [Subtype.ext_iff,QuotientGroup.rightRel_apply]
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k ((g⁻¹*(c : SL)) • y) ↔
      (c : SL)*(b : SL)⁻¹ ∈ movedLattice g k
    constructor
    · intro hbc
      obtain ⟨u,hu⟩ := Quotient.exact hbc
      let v : Γ := ⟨g*gammaSL k u*g⁻¹,conjugate_lattice hg (d+1) ⟨u,rfl⟩⟩
      have eq : v*b = c := lattice_orbit_injective d y (by
        have e := congrArg (fun z : ℍ => g • z) hu
        change ((g*gammaSL k u*g⁻¹)*(b : SL)) • y = (c : SL) • y
        simpa [mul_smul] using e)
      refine ⟨gammaSL k u,⟨u,rfl⟩,?_⟩
      change (v : SL) = (c : SL)*(b : SL)⁻¹
      rw [← eq,Subgroup.coe_mul,mul_inv_cancel_right]
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      change g * gammaSL k u * g⁻¹ = (c : SL)*(b : SL)⁻¹ at hu
      apply Quotient.sound
      refine ⟨u,?_⟩
      have eq : gammaSL k u * (g⁻¹*(b : SL)) = g⁻¹*(c : SL) := by
        calc
          _ = g⁻¹ * (g * gammaSL k u * g⁻¹) * (b : SL) := by group
          _ = _ := by rw [hu]; group
      exact (mul_smul _ _ _).symm.trans (congrArg (fun m : SL => m • y) eq)
  let F : Cosets T → _ := Quotient.lift f fun b c h => (he b c).mpr h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨b⟩ ⟨c⟩ e
    exact Quotient.sound ((he b c).mp e)
  · rintro ⟨⟨w⟩, hw⟩
    obtain ⟨u,hu⟩ := Quotient.exact hw.symm
    let b : Γ := (gammaSL (d+1)).rangeRestrict u
    refine ⟨coset T b,Subtype.ext ?_⟩
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k w
    rw [mul_smul,show (b : SL) • y = g • w from hu,inv_smul_smul]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameTangentAngle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix UpperHalfPlane
open scoped ComplexConjugate

/-- Squaring the circle parameter is onto, including the negative real direction. -/
theorem circle_square_surjective : Function.Surjective (fun w : Circle => w^2) := by
  intro w
  refine ⟨Circle.exp ((w : ℂ).arg / 2), ?_⟩
  change Circle.exp ((w : ℂ).arg / 2) ^ 2 = w
  rw [pow_two, ← Circle.exp_add, add_halves]
  apply Circle.coe_injective
  simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochFramedSegments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

/-- Product segment formed by moving the reference horizontal geodesic
with an actual spin frame in each factor. -/
noncomputable def framePoint (speed : I → ℝ) (f : I → SL) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => f i • tangentLine 1 (t * speed i)

/-- The physical tangent coordinate of a framed product segment, including speeds. -/
noncomputable def frameVelocity (speed : I → ℝ) (f : I → SL) : PiLp 2 fun _ : I => ℂ :=
  WithLp.toLp 2 fun i => speed i • (((spinCoordinate (f i) : Circle) : ℂ)^2)

/-- The chosen spin frame of a specified center and tangent direction. Its square
recovers the physical angle, including the fixed angle used at zero speed. -/
noncomputable def frameOfTangent (c : UpperHalfPlane) (v : ℂ) : SL :=
  c.toSL2R * spin ((circle_square_surjective
    (⟨unitDirection v, mem_sphere_zero_iff_norm.mpr (unitDirection_norm v)⟩ : Circle)).choose)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochQuotientMidpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Every product-surface endpoint pair admits a genuine distance midpoint,
including zero-length feeders and pairs separated by a nontrivial deck move. -/
theorem exists_surface_midpoint {d : ℕ} (x y : SurfaceHost I d) :
    ∃ u : SurfaceHost I d, dist u x = dist x y / 2 ∧ dist u y = dist x y / 2 := by
  by_cases h : x = y
  · subst y; exact ⟨x,by simp,by simp⟩
  obtain ⟨a,ha,_⟩ := productProjection_closest_lift (productChart (0 : PiLp 2 (fun _ : I => ℂ))) x
  obtain ⟨b,hb,hd⟩ := productProjection_closest_lift a y
  rw [ha] at hd
  have hab : a ≠ b := fun he => h (ha.symm.trans ((congrArg _ he).trans hb))
  obtain ⟨c,v,hv,hl,hr⟩ := exists_product_midpoint_line a b hab
  let z := shiftTo c (productLine v 0)
  have hz (t : ℝ) : dist z (shiftTo c (productLine v t)) = |t| := by
    rw [shiftTo_isometry c |>.dist_eq,dist_productLine,zero_sub,abs_neg,hv,mul_one]
  have da : dist (productProjection d z) x ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d a) := by rw [ha]
      _ ≤ dist z a := productProjection_dist_le d z a
      _ = dist x y / 2 := by rw [← hl,hz,abs_neg,abs_of_nonneg (by positivity),hd]
  have db : dist (productProjection d z) y ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d b) := by rw [hb]
      _ ≤ dist z b := productProjection_dist_le d z b
      _ = dist x y / 2 := by rw [← hr,hz,abs_of_nonneg (by positivity),hd]
  have tri := dist_triangle x (productProjection d z) y
  rw [dist_comm x (productProjection d z)] at tri
  exact ⟨productProjection d z,by linarith only [da,db,tri],by linarith only [da,db,tri]⟩

/-- A fixed midpoint for each quotient endpoint pair. -/
noncomputable def surfaceMidpoint {d : ℕ} (x y : SurfaceHost I d) :=
  (exists_surface_midpoint x y).choose

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSewnRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)

/-- The public history at each original site remains accessible there. A new
box has its own record and no previous local history. -/
def sewnPrior (prior : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim prior (fun _ => 0)

/-- In a new bank site, one use is charged for each copy of the represented
term. Private data at retained sites are carried to the actual output layout. -/
def sewnPayload (payload : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim payload (fun z => bankUses e (j z.1) (q z.1).val z.2)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

/-- The bin of a cable in the moved disjoint union; its copy tag determines
which of the selected whole-pack motions acts on it. -/
def jointBin (ω : Fin copies → M) : (parallelPacks input).layout.Edge → Option A :=
  fun c => movedBin c.1 (ω c.1) c.2

/-- The bin mean in (6.2), as the average of the expected actual cable counts. -/
noncomputable def binMean (prob : Fin copies → M → ℝ) (a : A) : ℝ :=
  (∑ i, motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a) / copies

variable {Q : Type*} [PseudoMetricSpace Q]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotionMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

/-- Charged input cables, tagged by the pack which moves them together. -/
abbrev Active := Σ i : Fin copies, {e : (input i).layout.Edge // charged i e = true}

/-- An active cable's actual bit width divided by the number of packs. -/
noncomputable def normalizedWidth (w : Active input charged) : ℝ :=
  ((input w.1).layout.width w.2.val : ℝ) / copies

/-- Marginal probability of one actual moved cable arriving in an address. -/
noncomputable def finiteWireLaw (w : Active input charged) (a : A) : ℝ :=
  ∑ m, if movedBin w.1 m w.2.val = some a then prob w.1 m else 0

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- Ideal probability of a destination tile and a relative bin under the continuous
configuration measure and the independent uniform final deck translation. -/
noncomputable def tileBinLaw (μ : Measure X) (code : X → B) (a : T × B) : ℝ :=
  μ.real (code ⁻¹' {a.2}) / Fintype.card T

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedChoiceMux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- A value selected by one common one-hot flag per candidate. -/
def read {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : Expr σ :=
  StatementCircuit.Expr.disjoin ((List.finRange m).map fun j => .and (.input (flag j)) (.input (value j)))

end PackedChoiceMux

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The live bits decode to the indicated integer array on the padded block. -/
def Represents (f : Frame σ (Pins b w)) (x : σ → Bool) (a : ℕ → ℕ) : Prop :=
  ∀ i : Fin (2 ^ b), value (fun k => f.eval x (i, k)) = a i.val

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- An address, followed by its table/read tag and then an arbitrary payload, forms a
binary sort key. Low fields can also include a request number or fixed padding. -/
def bits {α : Type*} {a w : ℕ} (address : Fin a → α) (request : α) (tail : Fin w → α) :
    Fin ((w + 1) + a) → α := prepend address (Fin.cons request tail)

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

/-- Read one unsigned, most-significant-bit-first field in the raw table. -/
def read {σ : Type*} {w : ℕ} (x : σ → Bool) (pins : ℕ → Fin w → σ) (i : ℕ) : ℕ :=
  value (x ∘ pins i)

def equalKey {ι : Type*} (a b : Fin k → ι) : Expr ι := .and (leExpr a b) (leExpr b a)

abbrev Previous (σ : Type*) (rows w : ℕ) := σ ⊕ (Fin rows × Fin w)

def rowExpr (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (t : ℕ) → Fin w → Expr (Previous σ t w)
  | 0, b => .input (.inl (width 0 b))
  | t+1, b =>
    let flag := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
    let cur := fun i => StatementCircuit.Expr.input (.inl (width (t+1) i))
    let prev := fun i => StatementCircuit.Expr.input (.inr (Fin.last t, i))
    mux flag (addWord cur prev b) (cur b)

def retain (t w : ℕ) (row : Fin (t+1) × Fin w) : Previous σ t w ⊕ Fin w :=
  Fin.lastCases (.inr row.2) (fun i => .inl (.inr (i, row.2))) row.1

variable [Fintype σ]

noncomputable def advance (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) :
    Frame (Previous σ t w) (Fin (t+1) × Fin w) :=
  (((Frame.initial id).step (rowExpr key width t)).withInput).select (retain t w)

/-- Compile all inclusive per-key prefix totals. Each earlier row remains a live block of wires. -/
noncomputable def scan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (rows : ℕ) → Frame σ (Fin rows × Fin w)
  | 0 => Frame.initial (fun p => p.1.elim0)
  | t+1 => (advance key width t).subst (scan key width t).withInput

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

/-- Earlier candidates must be strictly more expensive. Later candidates may tie. -/
def wins (i : Fin m) : Expr (Fin m × Fin w) := every (fun j : Fin m =>
  if j < i then .not (leExpr (fun k => (j,k)) (fun k => (i,k)))
  else leExpr (fun k => (i,k)) (fun k => (j,k)))

/-- One-hot first-minimum selector with the original list order for ties. -/
noncomputable def firstMin (m w : ℕ) : Frame (Fin m × Fin w) (Fin m) :=
  (Frame.initial id).step wins

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookupFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Physical positions of the high field of a packed word. -/
def highPin (w : ℕ) : {a : ℕ} → Fin a → Fin (w+a)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (highPin w j).succ) i

/-- Physical positions of the low field after skipping the high field. -/
def lowPin {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, j => j
  | a+1, j => (lowPin a j).succ

variable {σ : Type*} [Fintype σ] {b a w p : ℕ}

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- Selecting a high-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_high (a : Fin k → α) (v : Fin w → α) (j : Fin k) :
    prepend a v (highPin w j) = a j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases rfl (fun l => ?_) j
    simpa [prepend, highPin] using ih (fun i => a i.succ) l

/-- Selecting a low-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_low (a : Fin k → α) (v : Fin w → α) (j : Fin w) :
    prepend a v (lowPin k j) = v j := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [prepend, lowPin] using ih (fun i => a i.succ)

/-- Sort key, query tag, original ordinal, and unsigned weight. -/
def record (address : Fin k → α) (query : α) (ordinal : Fin b → α) (weight : Fin w → α) :
    Fin (((w+b)+1)+k) → α := bits address query (prepend ordinal weight)

/-- Pin occupied by an address bit in a record. -/
def addressPin (b w : ℕ) (i : Fin k) : Fin (((w+b)+1)+k) := highPin ((w+b)+1) i

/-- Pin occupied by an ordinal bit in a record. -/
def ordinalPin (k w : ℕ) (i : Fin b) : Fin (((w+b)+1)+k) := lowPin k (highPin w i).succ

/-- Pin occupied by a weight bit in a record. -/
def weightPin (k b : ℕ) (i : Fin w) : Fin (((w+b)+1)+k) := lowPin k (lowPin b i).succ

@[simp] theorem record_address (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin k) :
    record a q o v (addressPin b w i) = a i := by simp [record, bits, addressPin]

@[simp] theorem record_ordinal (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin b) :
    record a q o v (ordinalPin k w i) = o i := by simp [record, bits, ordinalPin]

@[simp] theorem record_weight (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin w) :
    record a q o v (weightPin k b i) = v i := by simp [record, bits, weightPin]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An input row has an address, a query tag, and one weight word. -/
abbrev Raw (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ (Unit ⊕ Fin w))

/-- Expanded physical bit record, including the hardwired original ordinal. -/
abbrev Expanded (b k w : ℕ) := Pins b (((w+b)+1)+k)

variable {b k w : ℕ}

/-- Numerical value at the address pins of the raw input. -/
def keyValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inl j)

/-- Query bit distinguishes zero-weight requests from source rows. -/
def isQuery (x : Raw b k w → Bool) (i : Fin (2^b)) : Bool := x (i,.inr (.inl ()))

/-- Numerical payload of a source or query row. -/
def weightValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inr (.inr j))

/-- The fully expanded word for a physical row. -/
noncomputable def rawWord (x : Raw b k w → Bool) (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Bool :=
  record (fun j => x (i,.inl j)) (isQuery x i) ((numberWords b).symm i)
    (fun j => x (i,.inr (.inr j)))

noncomputable def prepare (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Expr (Raw b k w) :=
  record (fun j => .input (i,.inl j)) (.input (i,.inr (.inl ()))) (fun j => .const ((numberWords b).symm i j))
    (fun j => .input (i,.inr (.inr j)))

/-- Address sort input, with a hardwired ordinal accompanying each row. -/
noncomputable def expanded (b k w : ℕ) : Frame (Raw b k w) (Expanded b k w) :=
  (Frame.initial id).step fun ij => prepare ij.1 ij.2

/-- Totalized physical row address for the scan. All accessed rows are in range. -/
def lane (b i : ℕ) : Fin (2^b) := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem lane_val (i : Fin (2^b)) : lane b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Address pins fed into the segmented scan after sorting. -/
def addressWires (b k w : ℕ) (i : ℕ) (j : Fin k) : Expanded b k w := (lane b i, addressPin b w j)

/-- Weight pins fed into the segmented scan after sorting. -/
def weightWires (b k w : ℕ) (i : ℕ) (j : Fin w) : Expanded b k w := (lane b i, weightPin k b j)

/-- One shared scan on all sorted weights. -/
noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.scan (addressWires b k w) (weightWires b k w) (2^b)

/-- Combine ordinal and computed total by rewiring alone. -/
noncomputable def returnBlock (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (totals b k w).withInput.select fun ij =>
    prepend (fun j => Sum.inl (ij.1, ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2

/-- The inputs for the second sort are the ordinals of the first sort and the computed totals. -/
noncomputable def returnRows (b k w : ℕ) : Frame (Raw b k w) (Pins b (w+b)) :=
  (returnBlock b k w).subst (phases b le_rfl (expanded b k w))

/-- The output row at the original physical ordinal holds its total at the first sort. -/
noncomputable def frame (b k w : ℕ) : Frame (Raw b k w) (Pins b w) :=
  (phases b le_rfl (returnRows b k w)).select fun ij => (ij.1,lowPin b ij.2)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Physical lanes are source rows, query rows, and zero-weight padding. -/
abbrev Rows (U Q P : Type*) := U ⊕ (Q ⊕ P)

/-- Canonical padding to the first power of two accommodating both batches. -/
noncomputable def layout (U Q : Type*) [Fintype U] [Fintype Q] :
    let n := Fintype.card U + Fintype.card Q
    let b := Nat.clog 2 n
    Fin (2^b) ≃ Rows U Q (Fin (2^b-n)) := by
  dsimp only
  apply Fintype.equivOfCardEq
  simp only [Rows, Fintype.card_sum, Fintype.card_fin]
  have := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card U + Fintype.card Q)
  omega

/-- Raw row formulas for the two sorts. Source and query tags are hardwired. -/
def encode (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (p : Raw b k w) : Expr σ :=
  match e p.1, p.2 with
  | .inl u, .inl j => ks u j
  | .inl u, .inr (.inr j) => vs u j
  | .inr (.inl q), .inl j => qs q j
  | .inr (.inl _), .inr (.inl _) => .const true
  | _, _ => .const false

/-- The bits fed into the raw sort-and-scan network. -/
def assignment (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (x : σ → Bool) (p : Raw b k w) : Bool :=
  (encode e ks vs qs p).eval x

variable [Fintype U] [Fintype Q] [Fintype P]

variable [Fintype σ]

/-- Batch weighted bucket queries from arbitrary field formulas. Substitution can feed the pins
from an earlier shared circuit. -/
noncomputable def queries (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  ((frame b k w).subst ((Frame.initial id).step (encode e ks vs qs))).select
    fun qj => (e.symm (.inr (.inl qj.1)),qj.2)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Hardwired big-endian encoding of a legal address. -/
noncomputable def fixed {σ : Type*} {k : ℕ} (a : Fin (2^k)) : Fin k → Expr σ :=
  fun j => .const ((numberWords k).symm a j)

@[simp] theorem fixed_value {σ : Type*} {k : ℕ} (x : σ → Bool) (a : Fin (2^k)) :
    wordValue x (fixed a) = a.val := value_encode a

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

/-- Hardwire each table row's unique address and read an arbitrary sparse batch of query words. -/
noncomputable def lookup (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  queries e (fun u => fixed (index u)) table requests

end PackedLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Finite binary-stack machine obtained by restricting the control of a program
to its syntactic support. Input and output registers may coincide. -/
abbrev finiteMachine (p : Program K) (ki ko : K) : FinTM2 where
  K := K
  k₀ := ki
  k₁ := ko
  Γ := fun _ => Bool
  Λ := ↥(support p)
  main := ⟨none, (machine_supported p).1⟩
  σ := Option Bool
  initialState := none
  m := FiniteTM2.machine (machine p) (support p) (machine_supported p)

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackBooleanFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

/-- Three wires per slot distinguish an absent bit, false, and true. -/
abbrev Slots (W : ℕ) := Fin W × Option Bool

/-- The one-hot, zero-extended encoding of a variable-length stack word. -/
def padded (W : ℕ) (w : List Bool) (i : Slots W) : Bool := decide (w[i.1.val]? = i.2)

variable {K : Type} [DecidableEq K] [Fintype K]

abbrev Bits (p : Program K) (S : ℕ) :=
  ConfigBit (fun _ : K => Bool) ↥(support p) (Option Bool) S

def initialExpr (p : Program K) (ki ko : K) (W S : ℕ) : Bits p S → StatementCircuit.Expr (Slots W)
  | .inl l => .const (decide (some (finiteMachine p ki ko).main = l))
  | .inr (.inl v) => .const (decide ((none : Option Bool) = v))
  | .inr (.inr ⟨k,j,b⟩) =>
    if k = ki then
      if h : j.val < W then .input (⟨j.val,h⟩,b) else .const (decide ((none : Option Bool) = b))
    else .const (decide ((none : Option Bool) = b))

noncomputable def capacity (p : Program K) (ki ko : K) (W T : ℕ) : ℕ :=
  W+(T+2)*Runtime.programPushBound (finiteMachine p ki ko)

noncomputable def layers (p : Program K) (ki ko : K) (W S t : ℕ) :
    Frame (Slots W) (Bits p S) :=
  ((Frame.initial id).step (initialExpr p ki ko W S)).steps
    (fun _ => MachineCircuit.stickyExpr S (finiteMachine p ki ko).m) t

/-- The Boolean frame for a fixed stack program. It simulates two extra steps
for entry and halt, and outputs `W` positions of the designated stack. -/
noncomputable def programFrame (p : Program K) (ki ko : K) (W T : ℕ) : Frame (Slots W) (Slots W) :=
  let S := capacity p ki ko W T
  (layers p ki ko W S (T+2)).select fun ⟨j,b⟩ =>
    .inr (.inr ⟨ko, j.castLE (Nat.le_add_right _ _), b⟩)

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

def present {w : ℕ} (j : Fin w) : Expr (Fin w) :=
  Expr.disjoin (List.ofFn fun k : Fin w =>
    if j ≤ k then .input k.rev else .const false)

def natSlot {w : ℕ} : Slots w → Expr (Fin w)
  | (j, none) => .not (present j)
  | (j, some false) => .and (present j) (.not (.input j.rev))
  | (j, some true) => .and (present j) (.input j.rev)

/-- Serialize a fixed-width numerical word into its padded canonical binary
stack representation, including the absent slots above its highest one bit. -/
noncomputable def natEncodeFrame (w : ℕ) : Frame (Fin w) (Slots w) :=
  (Frame.initial id).step natSlot

/-- Reverse the slot order and read its true-bit wire. This supplies the
leading zeroes of the fixed-width numerical word for free. -/
noncomputable def natDecodeFrame (w : ℕ) : Frame (Slots w) (Fin w) :=
  Frame.initial fun j => (j.rev,some true)

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFramePairCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

def slotExpr {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ) (b : Option Bool) :
    Expr σ :=
  if h : i < W then .input (wire (⟨i, h⟩, b)) else .const (decide (none = b))

abbrev PairInput (W₁ W₂ : ℕ) := Slots W₁ ⊕ Slots W₂

def atLength {W₁ W₂ : ℕ} (k : ℕ) : Expr (PairInput W₁ W₂) :=
  .and (slotExpr Sum.inl k none)
    (if k = 0 then .const true else .not (slotExpr Sum.inl (k-1) none))

def pairSlot {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) : Expr (PairInput W₁ W₂) :=
  if j < 2*k then
    if j % 2 = 0 then .const (decide (some false = b)) else slotExpr Sum.inl (j/2) b
  else if j = 2*k then .const (decide (some true = b))
  else slotExpr Sum.inr (j-(2*k+1)) b

def pairOutput {W₁ W₂ Wout : ℕ} (o : Slots Wout) : Expr (PairInput W₁ W₂) :=
  Expr.disjoin (List.ofFn fun k : Fin (W₁+1) =>
    Expr.and (atLength k.val) (pairSlot k.val o.1.val o.2))

/-- Boolean frame for two separately padded fields in the stack language's pair format.
The output may be truncated to any desired width. -/
noncomputable def pairCodeFrame (W₁ W₂ Wout : ℕ) : Frame (Slots W₁ ⊕ Slots W₂) (Slots Wout) :=
  (Frame.initial id).step pairOutput

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting RationalHitting.StackLanguage
open VPVNP.VerifierNetwork (Frame)
open ParseBatchSort ParseBatchCounts

/-- Wire both operands from numerical inputs into one escaped binary pair. -/
noncomputable def numericPairFrame (w W : ℕ) : Frame (Fin w ⊕ Fin w) (Slots W) :=
  (pairCodeFrame w w W).subst (Crossing.parallelFrame
    ((natEncodeFrame w).subst (Frame.initial Sum.inl))
    ((natEncodeFrame w).subst (Frame.initial Sum.inr)))

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

/-- The explicit per-batch gate count for direct source and request pins. -/
def queryCost (b k w : ℕ) : ℕ := 2^b * ((k+1+w) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

/-- Binary address width for a padded batch with these two kinds of rows. -/
def batchBits (U Q : Type*) [Fintype U] [Fintype Q] := Nat.clog 2 (Fintype.card U + Fintype.card Q)

/-- Width sufficient to sum every full-width unsigned product. -/
def sumBits (I : Type*) [Fintype I] (s : ℕ) := s + Nat.clog 2 (Fintype.card I + 1)

def extended (s : ℕ) (i : I) : Fin (sumBits I s) → Expr (I × Fin s) :=
  prepend (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => .const false) (fun j : Fin s => .input (i,j))

/-- Sum all lanes in one circuit, with leading zero extension preventing overflow. -/
noncomputable def sumFrame (I : Type*) [Fintype I] (s : ℕ) :
    Frame (I × Fin s) (Fin (sumBits I s)) :=
  (queries (layout I Unit) (fun _ (j : Fin 0) => j.elim0) (extended s)
    (fun _ (j : Fin 0) => j.elim0)).select (fun j => ((),j))

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate.Word

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ I : Type*} [Fintype σ] [Fintype I] {w a : ℕ}

/-- Expose the low w bits of any sufficiently long word without adding a gate. -/
noncomputable def trim {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) : Frame σ (Fin w) :=
  f.select (Fin.cast (show w+(s-w)=s by omega) ∘ lowPin (s-w))

def addExpr (w : ℕ) : Fin w → Expr (Fin w ⊕ Fin w) :=
  addWord (fun j => .input (.inl j)) (fun j => .input (.inr j))

/-- A fixed arithmetic score expression over natural-valued fields. -/
inductive Formula (I : Type*) where
  | var (i : I) | num (n : ℕ) | add (a b : Formula I) | mul (a b : Formula I)

namespace Formula

/-- Unbounded natural semantics of the score expression. -/
def eval (x : I → ℕ) : Formula I → ℕ
  | .var i => x i | .num n => n | .add a b => a.eval x + b.eval x | .mul a b => a.eval x * b.eval x

/-- Number of nodes in the fixed scalar score formula. -/
def nodes : Formula I → ℕ
  | .var _ | .num _ => 1 | .add a b | .mul a b => a.nodes + b.nodes + 1

/-- Compile one arithmetic expression using a full-width local binary multiplier. -/
noncomputable def compile (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) : Formula I → Frame (I × Fin w) (Fin w)
  | .var i => Frame.initial (fun j => (i,j))
  | .num n => (Frame.initial id).step (fixed ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  | .add a b => (Crossing.parallelFrame (a.compile mul) (b.compile mul)).step (addExpr w)
  | .mul a b => (trim (by omega : w ≤ 2*w) mul).subst (Crossing.parallelFrame (a.compile mul) (b.compile mul))

end Formula
end PackedDeckCandidate.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateMoments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- The prior array, one raw tile array per candidate, and the cleared binwise rational means. -/
abbrev Input (B G : Type*) (m w : ℕ) :=
  (Option (Fin m) × B × G × Fin w) ⊕ (B × Fin w)

/-- Read a count in the prior array or in one finite candidate's array. -/
def inputCounts (x : Input B G m w → Bool) (p : Option (Fin m)) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (p,t,g,j))

/-- Cleared numerator of the previously centered mean plus the current mean. -/
def meanNumerator (x : Input B G m w → Bool) (t : B) : ℕ := value fun j => x (.inr (t,j))

/-- The four scalar inputs to the per-bin score formula. -/
def moment (x : Input B G m w → Bool) (i : Fin m) (t : B) : Fin 4 → ℕ :=
  ![meanNumerator x t, ∑ g, inputCounts x none t g, ∑ g, inputCounts x (some i) t g,
    ∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g]

/-- Explicit gates for the three wide aggregations in one bin. -/
def momentCost (G : Type*) [Fintype G] (w C e : ℕ) : ℕ :=
  2 + 2*queryCost (batchBits G Unit) 0 (sumBits G w) + Fintype.card G*(C*(w+1)^e) +
    queryCost (batchBits G Unit) 0 (sumBits G (2*w))

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CoverDeck
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H]
variable {m k w : ℕ}

/-- Nonnegative prior and candidate counts, plus all translated residue addresses. -/
abbrev Input (B G H : Type*) (m k w : ℕ) :=
  (Bool × B × G × Fin w) ⊕ (Fin m × H × Fin k)

/-- Physical count in a bin before the translation is applied. -/
def counts (x : Input B G H m k w → Bool) (side : Bool) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (side,t,g,j))

/-- Numerical label of a translated residue, supplied by the deck multiplier. -/
def translated (x : Input B G H m k w → Bool) (i : Fin m) (v : H) : ℕ :=
  value fun j => x (.inr (i,v,j))

/-- Sufficient accumulator width for all translated dot products in a score. -/
abbrev scoreBits (B H : Type*) [Fintype B] [Fintype H] (w : ℕ) := sumBits (B × H) (2*w)

noncomputable def queryWord (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (v : H) :
    Fin k → Expr (Input B G H m k w) :=
  if side then fun j => .input (.inr (i,v,j)) else fixed (index v)

/-- The source labels and all unshifted query labels are hardwired. Shifted query labels
are input wires, so a variable candidate does not require a quadratic translation table. -/
noncomputable def part (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    Frame (Input B G H m k w) (H × Fin w) :=
  queries (layout G H) (fun g => fixed (index (π g))) (fun g j => .input (.inl (side,t,g,j))) (queryWord index side i)

/-- Explicit cost of one child: two histogram batches per relative bin, one binary
multiplication per residue and bin, and one wide shared sum. -/
def childCost (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :=
  1 + (2*Fintype.card B)*queryCost (batchBits G H) k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost (batchBits (B × H) Unit) 0 (scoreBits B H w))

variable [Group G] [Group H]

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open ParseBatchSort ParseBatchVerifier VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m s : ℕ}

/-- The positive and negative score words at each original candidate ordinal. -/
abbrev ScorePin (m s : ℕ) := Fin m × Bool × Fin s

/-- Value of a score channel. The false tag is positive and the true tag is negative. -/
def channel (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) : ℕ := value fun j => x (i,neg,j)

def field (i : Fin m) (neg : Bool) : Fin (s+1) → Expr (ScorePin m s) :=
  Fin.cons (.const false) (fun j => .input (i,neg,j))

noncomputable def cross (m s : ℕ) : Frame (ScorePin m s) ((Fin m × Fin m) × Fin (s+1)) :=
  (Frame.initial id).step fun ijb => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2

def before (i : Fin m) : Expr ((Fin m × Fin m) × Fin (s+1)) :=
  every fun j : Fin m => if j < i then .not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
    else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k))

/-- One-hot first minimum with exact comparisons of signed channels, including ties. -/
noncomputable def compare (m s : ℕ) : Frame (ScorePin m s) (Fin m) := (cross m s).step before

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Logarithmic batch widths together with the numerical input width control all score words. -/
def workBits (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w : ℕ) :=
  batchBits G H + batchBits (B × H) Unit + k + w + 1

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Previous bin numerator plus this pack's exact contribution. -/
def nextNumerator (pnum : Fin m → ℕ) (x : Input B G m w → Bool) (b : B) : ℕ :=
  meanNumerator x b + weighted pnum (fun c => inputCounts x (some c)) b

/-- Per-bin cost, with a single lane for each pair of candidate and tile,
and one additional lane for the previous numerator. -/
def meanCost (G : Type*) [Fintype G] (m w C e : ℕ) : ℕ :=
  let I := Option (Fin m × G)
  Fintype.card I * (2*w) +
    (1 + Fintype.card I * (C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)))

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateScore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Scalar formula applied to the four computed moments in one bin. -/
def scalar (D n : ℕ) : Bool → Word.Formula (Fin 4)
  | false => .add (.mul (.num (D*n)) (.var 3)) (.mul (.mul (.num (2*D)) (.var 1)) (.var 2))
  | true => .mul (.mul (.num (2*n)) (.var 0)) (.var 2)

/-- Per-bin positive or negative score before reducing to the working width. -/
def charge (D : ℕ) (x : Input B G m w → Bool) (i : Fin m) (neg : Bool) (t : B) : ℕ :=
  (scalar D (Fintype.card G) neg).eval (moment x i t)

/-- Gates per bin and channel, including all moment computations. -/
def scalarCost (G : Type*) [Fintype G] (w C e M z : ℕ) :=
  momentCost G w C e + 9*(M*(w+1)^z+w*(16*w+22)+1)

/-- Cost of aggregating one signed score channel over all relative bins. -/
def channelCost (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :=
  1 + Fintype.card B*scalarCost G w C e M z + queryCost (batchBits B Unit) 0 (sumBits B w)

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

variable {B G : Type*} [Fintype G] {m w : ℕ}

/-- Working width sufficient for input counts, cleared mean numerators, and every scalar
charge before summation over relative bins. -/
def choiceBits (N D K L : ℕ) :=
  Nat.log2 (K + L + 3*D*N^2*K^2 + 2*N^2*L*K) + 1

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckWeightedChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- All gates in the mean update and finite-motion choice at one pack. -/
def candidateCost (B G : Type*) [Fintype B] [Fintype G] (m w U t C e M z : ℕ) :=
  (1 + Fintype.card B * meanCost G m w U t) + (1 + m*2*channelCost B G w C e M z +
    m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1))

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

/-- Combined word and address width for the per-candidate moment, bin, and final sum stages. -/
def workBits (B G : Type*) [Fintype B] [Fintype G] (w : ℕ) :=
  batchBits B Unit + batchBits G Unit + w + 1

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverAddressCoding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting.StackLanguage BorderVNP.StackFrame

/-- Number of padded bit positions reserved for a four-residue address. -/
abbrev width (l : ℕ) := 30 * (l+1)

/-- Serialized canonical quaternion coordinates. -/
def word (l : ℕ) (x : Address l) : List Bool := code (binaryCoords l x)

/-- One-hot address wires, with an explicit absent-bit symbol in padding. -/
def wires (l : ℕ) (x : Address l) : Slots (width l) → Bool := padded (width l) (word l x)

/-- The wire assignment of an element of the actual deck quotient. -/
def deckWires (l : ℕ) (x : Deck l) : Slots (width l) → Bool := wires l (deckAddress l x).val

/-- All four coordinate records and their delimiters fit in the reserved space. -/
theorem word_length (l : ℕ) (x : Address l) : (word l x).length ≤ width l := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ _
  simp only [word,binaryCoords,prod_code_length,nat_code_length,width]
  have h1 := bits x.re
  have h2 := bits x.imI
  have h3 := bits x.imJ
  have h4 := bits x.imK
  omega

theorem record_unique (x x' y y' : List Bool)
    (h : codeWord x ++ y = codeWord x' ++ y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil => cases x' <;> simp_all [codeWord]
  | cons b x ih =>
    cases x' with
    | nil => simp [codeWord] at h
    | cons b' x' =>
      simp only [codeWord,List.cons_append,List.cons.injEq, true_and] at h
      obtain ⟨e,r⟩ := ih x' h.2
      simp [h.1,e,r]

theorem pair_injective {A B : Type} [Coding A] [Coding B]
    (hA : Function.Injective (code : A → _)) (hB : Function.Injective (code : B → _)) :
    Function.Injective (code : A × B → _) := by
  intro x y h
  obtain ⟨u,v⟩ := record_unique _ _ _ _ h
  exact Prod.ext (hA u) (hB v)

/-- Serialized quaternion addresses are faithful. -/
theorem word_injective (l : ℕ) : Function.Injective (word l) := by
  have hn : Function.Injective (code : ℕ → _) := fun a b h => by
    simpa only [wordValue_bits] using congrArg wordValue (show a.bits = b.bits from h)
  intro x y h
  have he := (pair_injective hn (pair_injective hn (pair_injective hn hn))) h
  exact QuaternionAlgebra.ext
    (ZMod.val_injective _ (congrArg Prod.fst he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.2) he))

/-- Equality on all three one-hot wires recovers every bit of each address. -/
theorem wires_injective (l : ℕ) : Function.Injective (wires l) := by
  intro x y h
  apply word_injective l
  apply List.ext_getElem?'
  intro i hi
  have hlt : i < width l := hi.trans_le (max_le (word_length l x) (word_length l y))
  have he := congrFun h (⟨i,hlt⟩, (word l x)[i]?)
  change decide ((word l x)[i]? = (word l x)[i]?) = decide ((word l y)[i]? = (word l x)[i]?) at he
  simpa [eq_comm] using he

/-- The bit wires distinguish all tiles of the deck quotient. -/
theorem deckWires_injective (l : ℕ) : Function.Injective (deckWires l) :=
  (wires_injective l).comp (Units.val_injective.comp (deckAddress_injective l))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckProductKey
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame

/-- Width of the ordinary binary sort key for a product residue. -/
abbrev keyWidth (q d : ℕ) := q * (width d * 3)

/-- Fixed ordering of the product factor, quaternion position, and symbol. -/
def keySlots (q d : ℕ) : Fin q × Slots (width d) ≃ Fin (keyWidth q d) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let slot := (Equiv.prodCongr (Equiv.refl (Fin (width d))) symbol).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin q)) slot).trans finProdFinEquiv

/-- Flattened product-address wires in numerical sort order. -/
def keyWord (q d : ℕ) (x : Fin q → Deck d) (b : Fin (keyWidth q d)) : Bool :=
  let i := (keySlots q d).symm b
  deckWires d (x i.1) i.2

@[simp] theorem keyWord_slot (q d : ℕ) (x : Fin q → Deck d) (i : Fin q) (j : Slots (width d)) :
    keyWord q d x (keySlots q d (i,j)) = deckWires d (x i) j := by simp [keyWord]

/-- A sparse numerical key directly readable from the quaternion wires. -/
noncomputable def productKey (q d : ℕ) : (Fin q → Deck d) ↪ Fin (2^(keyWidth q d)) where
  toFun x := ParseBatchCounts.numberWords _ (keyWord q d x)
  inj' := by
    intro x y h
    have hword := (ParseBatchCounts.numberWords _).injective h
    funext i
    apply deckWires_injective
    funext j
    simpa using congrFun hword (keySlots q d (i,j))

@[simp] theorem encode_productKey (q d : ℕ) (x : Fin q → Deck d) :
    (ParseBatchCounts.numberWords _).symm (productKey q d x) = keyWord q d x := by
  exact (ParseBatchCounts.numberWords _).symm_apply_apply _

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckGreedy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Ascending canonical quaternion-address order breaks ties at every level. -/
noncomputable def digitChildren (q d : ℕ) (v : Fin q → Deck d) : List (Fin q → Deck (d+1)) :=
  letI := LinearOrder.lift' (AddressCircuit.productKey q (d+1)) (AddressCircuit.productKey q (d+1)).injective
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) v).sort

/-- Resolve `k` successive translation digits, retaining the selected
parent residue between steps. -/
noncomputable def refineDigits {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d) :
    (k : ℕ) → d+k ≤ l → Option (Fin q → Deck (d+k))
  | 0, _ => some start
  | k+1, hk => (refineDigits q d l prior candidate mean start k (by omega)).bind fun v =>
    CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hk) prior candidate mean)
      (digitChildren q (d+k) v)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckChildFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Number of children of any parent at the given level. -/
noncomputable def childCount (q d : ℕ) :=
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) 1).card

/-- The ordered child list has the same length at each parent. -/
theorem digitChildren_length (q d : ℕ) (u : Fin q → Deck d) :
    (digitChildren q d u).length = childCount q d := by
  simpa [digitChildren,childCount] using
    CoverDeck.fiber_card_eq_kernel _ (productReduction_surjective q (Nat.le_succ d)) u

/-- The child with a specified position in the ordered list. -/
noncomputable def childAt (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d)) :
    Fin q → Deck (d+1) := (digitChildren q d u)[j.val]'(by rw [digitChildren_length]; exact j.isLt)

def parentTest (q d : ℕ) (u : Fin q → Deck d) :=
  matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

noncomputable def parentFlags (q d : ℕ) : Frame (Fin (keyWidth q d)) (Fin q → Deck d) :=
  (Frame.initial id).step (parentTest q d)

/-- Shared parent equality tests followed by hardwired table reads. -/
noncomputable def childrenFrame (q d : ℕ) :
    Frame (Fin (keyWidth q d)) (Fin (childCount q d) × Fin (keyWidth q (d+1))) :=
  (parentFlags q d).step fun p =>
    StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
      StatementCircuit.Expr.input true

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

def prependExpr (I O : ℕ) (pre : List Bool) (j : Slots O) : Expr (Slots I) :=
  if j.1.val < pre.length then .const (decide (pre[j.1.val]? = j.2))
  else if h : j.1.val - pre.length < I then .input (⟨j.1.val-pre.length,h⟩, j.2)
  else .const (decide ((none : Option Bool) = j.2))

/-- Prefix literal bits to an incoming serialized word, padding or truncating
at the prescribed output width. -/
noncomputable def prependFrame (I O : ℕ) (pre : List Bool) : Frame (Slots I) (Slots O) :=
  (Frame.initial id).step (prependExpr I O pre)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverRelativeChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set MeasureTheory Filter Hecke
open scoped Topology

/-- The tie-resolved representative of a frame coset. -/
noncomputable def quotientRepresentative : Cosets (lattice 1) → SL :=
  Quotient.lift relativeFrame fun x y h => by
    obtain ⟨b,hb⟩ := QuotientGroup.rightRel_apply.mp h
    have he : y = gammaSL 1 b * x := by rw [hb]; group
    rw [he,relativeFrame_translate]

/-- The normalized quotient law over the base position tile. -/
noncomputable def baseHaar : Measure (Cosets (lattice 1)) :=
  tileHaar (lattice 1) (((volume : Measure UpperHalfPlane) (planeTile 0))⁻¹ • frameVolume)
    (positionFrameTile 0)

instance baseHaar_probability : IsProbabilityMeasure baseHaar :=
  tileHaar_probability 1 _ (positionFrameTile_mass 0)

instance baseHaar_openPos : baseHaar.IsOpenPosMeasure := by
  have hn := Measure.IsHaarMeasure.smul frameVolume
    (ENNReal.inv_ne_zero.mpr (planeTile_volume_ne_top 0))
    (ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0))
  exact tileHaar_openPos 1 _ (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverConfigurationLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Filter Hecke Epoch
open scoped Topology ENNReal Classical

variable {I : Type*} [Fintype I]

/-- Normalized law of centers in the product of the tie-resolved position tiles. -/
noncomputable def productPositions (I : Type*) [Fintype I] : Measure (HyperbolicHost I) :=
  (Measure.pi (fun _ : I => positionLaw 0)).map (WithLp.toLp 2)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (productPositions I) :=
  (Measure.isProbabilityMeasure_map_iff ((WithLp.measurable_toLp 2 _).aemeasurable)).mpr inferInstance

/-- The single factor contributes a base-tile position and the physical unit tangent angle. -/
noncomputable def positionAngle (q : Cosets (lattice 1)) : UpperHalfPlane × Circle :=
  let z := frameCoordinates (quotientRepresentative q)
  (z.1,z.2^2)

/-- Chart for a fixed ordered speed tuple in the full product host. -/
noncomputable def segmentChart (speed : I → ℝ) (p : Equiv.Perm I) (q : I → Cosets (lattice 1)) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  (WithLp.toLp 2 (fun i => (positionAngle (q i)).1), fromAngles speed p (fun i => (positionAngle (q i)).2))

/-- Ideal law for a specified permutation before averaging over permutations. -/
noncomputable def classLaw (speed : I → ℝ) (p : Equiv.Perm I) :=
  (productPositions I).prod ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p))

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteMotionNeighbors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- The surface address at any specified positive level, including noncanonical sums
of depths. -/
noncomputable def addressAt : (d : ℕ) → 0 < d → Surface d → Deck d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => surfaceAddress d

/-- The surface site of an address at any positive level. -/
noncomputable def siteAt : (d : ℕ) → 0 < d → Deck d → Surface d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => deckSite d

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochNeighbors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

/-- Donor addresses for an output tile: all relative bins of any tile that can
reach the output by one of the finite list of local moves. -/
noncomputable def donorNeighbors (moves : Finset T) (o : T) : Finset (T × B) :=
  (moves.image (fun m => o*m⁻¹)) ×ˢ Finset.univ

variable {d : ℕ}

/-- The tile name of a position in the product quotient. -/
noncomputable def productTileName (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

variable {D : ℕ}

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Read the ordinary child address whose flag is set. -/
noncomputable def readFlagged (m k : ℕ) : Frame ((Fin m × Fin k) ⊕ Fin m) (Fin k) :=
  (Frame.initial id).step fun b => PackedChoiceMux.read Sum.inr (fun j => .inl (j,b))

/-- Gate bound for one complete digit, including the translated lookup keys,
two batched histograms per bin, the score comparisons, and the child read. -/
noncomputable def digitCost (B : Type*) [Fintype B] (q d l w U t C e : ℕ) : ℕ :=
  (childrenFrame q d).size + 1 + (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
      (3 * width (d+1) + U * (d+1+1)^t) +
    (1 + childCount q d * PackedDeckScore.childCost B (Fin q → Deck l) (Fin q → Deck (d+1))
        (keyWidth q (d+1)) w C e +
      childCount q d * ((15*PackedDeckScore.scoreBits B (Fin q → Deck (d+1)) w+3)*childCount q d+1)) +
    keyWidth q (d+1)*(4*childCount q d+1)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Prior and candidate physical count arrays on the full cover. -/
abbrev CountBits (B : Type*) (q l w : ℕ) := Bool × B × (Fin q → Deck l) × Fin w

/-- A nonnegative bin count represented by ordinary most-significant-first wires. -/
def physicalCount {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (s : Bool) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun j => z (s,b,g,j)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

abbrev Tiles_C208 (q l : ℕ) := Fin q → Deck l

def widthFactor (b q : ℕ) := 270*q+b+5

def childFactor (b A C : ℕ) :=
  2 + 1800*b*A^3 + b*C + 2400*(b+2)*A^3

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckRefinementFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Center the prior histogram by its fixed mean and read the candidate
histogram from its second, uncentered bank. -/
def centeredPrior {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool) (base : B → ℚ)
    (b : B) (g : Fin q → Deck l) : ℚ := (physicalCount z false b g : ℚ) - base b

/-- The raw candidate bin counts as exact rationals. -/
def candidateCounts {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (b : B) (g : Fin q → Deck l) : ℚ := physicalCount z true b g

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting PackedDeckScore

def keyBound (q : ℕ) : TimeBound := .const (90*q) * TimeBound.variable

def channelBound (B : Type*) [Fintype B] (q C e M z : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let L := .const (batchBits B Unit) + (keyBound q+3) + X + 1
  let b := Fintype.card B
  1 + .const b * (2 + 7200*3*L^3 + .const C*X^e + 9*(.const M*X^z+X*(16*X+22)+1)) +
    2400 * .const (b+2) * L^3

def meanBound (m q U t : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let A := .const (m+2) + keyBound q + X + 1
  .const (m+1)*(2*X) + (1 + .const (m+1)*(.const U*X^t) + 2400*.const (m+2)*A^3)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckShiftBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedHistogram ParseBatchSort PackedDeckScore VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

abbrev Tiles_C209 (q l : ℕ) := Fin q → Deck l
abbrev Raw (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ Fin (keyWidth q l)
abbrev Mid (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ (Tiles_C209 q l × Fin (keyWidth q l))

def candidate {B : Type*} {q l w : ℕ} (b : B) (g : Tiles_C209 q l) (j : Fin w) :
    Expr (Mid B q l w) := .input (.inl (true,b,g,j))

def request {B : Type*} {q l w : ℕ} (g : Tiles_C209 q l) (j : Fin (keyWidth q l)) :
    Expr (Mid B q l w) := .input (.inr (g,j))

noncomputable def reader {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    Frame (Mid B q l w) (Tiles_C209 q l × Fin w) :=
  PackedLookup.lookup (layout (Tiles_C209 q l) (Tiles_C209 q l)) (productKey q l) (candidate b) request

noncomputable def rawCost (B : Type*) [Fintype B] (q l w C e : ℕ) :=
  let V := Fintype.card (Tiles_C209 q l)
  (1+(V*q)*(3*width l+C*(l+1)^e)) +
    (1+Fintype.card B * queryCost (batchBits (Tiles_C209 q l) (Tiles_C209 q l)) (keyWidth q l) w) +
    (Fintype.card B*(V*w))*(16*w+22)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochPhysicalMidpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m d : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type*} {bits : P → ℕ} {I B : Type} [Fintype I] [Fintype B]

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B)))
    (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B))) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)

/-- Genuine quotient midpoint of a physical sewn output cable. -/
noncomputable def Placement.outputMidpoint (x : (physical p bin perm e positive q).Edge) :=
  let N := physical p bin perm e positive q
  let s := g.postSites p bin perm e positive q
  surfaceMidpoint (s (N.src x)) (s (N.dst x))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Tile-normalized Euclidean norm of a finite population. -/
noncomputable def tileNorm {T : Type*} [Fintype T] (f : T → ℝ) :=
  Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f)

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

/-- The output coordinate X, using only positive-length charged cables,
counted in tiles of their physical quotient midpoints. -/
noncomputable def Placement.outputConcentration
    (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm) : ℝ :=
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  tileNorm fun o => testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o)

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- An oriented unit-speed realization of one integral site move. -/
structure MoveLine (s : I → gamma 1) where
  /-- Unit-speed geodesic starting at the product site. -/
  atTime : ℝ → HyperbolicHost I
  /-- Distance along the line is elapsed time. -/
  isometry : Isometry atTime
  /-- The first endpoint is the distinguished site. -/
  start : atTime 0 = productOrigin I
  /-- The final endpoint is the site reached by the given move. -/
  stop : atTime (moveLength s) = translatePoint s (productOrigin I)

/-- A fixed, level-independent geodesic for each positive allowed displacement. -/
noncomputable def moveLine {L : ℝ} (s : allowedMoves I L) : MoveLine s.val := by
  apply Classical.choice
  have hp := moveLength_pos.mpr (mem_allowedMoves.mp s.2).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line (productOrigin I)
    (translatePoint s.val (productOrigin I)) (dist_pos.mp hp)
  refine ⟨⟨fun t => shiftTo c (productLine v (t - moveLength s.val/2)),?_,?_,?_⟩⟩
  · apply Isometry.of_dist_eq
    intro t u
    rw [(shiftTo_isometry c).dist_eq,dist_productLine,hv,mul_one,Real.dist_eq]
    congr 1
    ring
  · simpa only [zero_sub,moveLength] using ha
  · rw [show moveLength s.val - moveLength s.val/2 = moveLength s.val/2 by ring]
    exact hb

/-- One fixed subdivision count suffices for the entire allowed-move catalog. -/
noncomputable def hopCount (L h : ℝ) : ℕ := ⌈L/h⌉₊ + 1

/-- A table index for one geometric segment in an allowed move. -/
abbrev Hop (I : Type*) [Fintype I] (L h : ℝ) := (allowedMoves I L) × Fin (hopCount L h)

/-- The common length of the pieces of a given integral move. -/
noncomputable def hopLength {L : ℝ} (h : ℝ) (s : allowedMoves I L) : ℝ :=
  moveLength s.val / hopCount L h

/-- Each catalogued subdivision piece has strictly positive length bounded by the cut scale. -/
theorem hopLength_bounds {L h : ℝ} (hh : 0 < h) (s : allowedMoves I L) : 0 < hopLength h s ∧ hopLength h s ≤ h := by
  have hn : 0 < (hopCount L h : ℝ) := by simp [hopCount]; positivity
  have hl := mem_allowedMoves.mp s.2
  refine ⟨div_pos (moveLength_pos.mpr hl.1) hn, (div_le_iff₀ hn).mpr ?_⟩
  have hb : L/h ≤ (hopCount L h : ℝ) := (Nat.le_ceil _).trans (by simp [hopCount])
  exact hl.2.trans ((div_le_iff₀ hh).mp hb |>.trans_eq (mul_comm _ _))

/-- Position at fraction `f` of a particular catalog hop: `f=0,1/2,1` select its start, midpoint,
and end. -/
noncomputable def hopPosition {L h : ℝ} (t : Hop I L h) (f : ℝ) : HyperbolicHost I :=
  (moveLine t.1).atTime (((t.2.val : ℝ)+f)*hopLength h t.1)

/-- Actual distance between the endpoints of each fixed subdivision pattern. -/
theorem dist_hopPosition {L h : ℝ} (hh : 0 < h) (t : Hop I L h) :
    dist (hopPosition t 0) (hopPosition t 1) = hopLength h t.1 := by
  rw [hopPosition,hopPosition,(moveLine t.1).isometry.dist_eq,Real.dist_eq]
  rw [show ((t.2.val:ℝ)+0)*hopLength h t.1 - ((t.2.val:ℝ)+1)*hopLength h t.1 = -hopLength h t.1 by ring,
    abs_neg,abs_of_nonneg (hopLength_bounds hh t.1).1.le]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Charge each wire at its initial tile and separate the charges by move type. -/
def sourceMass (rows : G → S → ℝ) (g : G) : ℝ := ∑ s, rows g s

/-- Reassign one copy of each record to each prescribed segment slot, preserving its mass. -/
def slotMass (rows : G → S → ℝ) (offset : S × J → G) (b : G) : ℝ :=
  ∑ t : S × J, rows (b * (offset t)⁻¹) t.1

variable {E : Type*} [Fintype E]

/-- Populate the public rows by grouping the actual wires by source tile and chosen move. -/
noncomputable def sourceRows (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) (s : S) : ℝ := by
  classical
  exact ∑ e, if atTile e = a ∧ move e = s then charge e else 0

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSitePack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Concrete site addresses and allowed moves for the designated charged edges. -/
structure SiteRoutes (p : Pack D P bits R) (I : Type*) [Fintype I] (d : ℕ) (L : ℝ) where
  /-- Integral representatives of the product site addresses. -/
  origin : p.layout.Site → I → gamma 1
  /-- Exactly the nonlocal charged cables to subdivide. -/
  active : p.layout.Edge → Bool
  /-- Each such wire is one of the fixed site moves. -/
  step : (e : p.layout.Edge) → active e → allowedMoves I L
  /-- Final and initial tile addresses agree with the registered move at this cover level. -/
  aligned : ∀ e (he : active e), reduceMove d (origin (p.layout.dst e)) =
    reduceMove d (origin (p.layout.src e)) * reduceMove d (step e he).val

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Equality sites for internal index subdivision. Placement in the hyperbolic host is
provided separately by `physical`, as in the general pack representation. -/
noncomputable def routes (h : ℝ) : Network.WireRoutes p.layout where
  interior e := if r.active e then ⌈L/h⌉₊ else 0
  place _ _ := ⟨0,by simp⟩

/-- The exact pack with the equality factors and all the split cable indices. -/
noncomputable def subdivided [CommSemiring R] (h : ℝ) : Pack D P bits R :=
  ⟨p.layout.subdivide (r.routes h),p.layout.subdivideTables (r.routes h) p.table⟩

/-- The product site corresponding to the address of an original pack vertex. -/
noncomputable def site (v : p.layout.Site) : SurfaceHost I (d+1) :=
  productProjection (d+1) (translatePoint (r.origin v) (productOrigin I))

/-- The actual quotient location of every old vertex and every inserted equality vertex. -/
noncomputable def physical (h : ℝ) :
    (p.layout.subdivide (r.routes h)).Site → SurfaceHost I (d+1) :=
  Sum.elim r.site (fun j => if he : r.active j.1 then
    productProjection (d+1) (translatePoint (r.origin (p.layout.src j.1))
      ((moveLine (r.step j.1 he)).atTime (((j.2.val:ℝ)+1)*hopLength h (r.step j.1 he))))
    else r.site (p.layout.src j.1))

/-- Every charged index in the subdivided tensor network belongs to the geometric catalog. -/
theorem hop_index {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) : j.val < hopCount L h := by
  simpa only [routes,he,ite_true,hopCount] using j.isLt

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRelativeEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Pointwise

variable {I : Type*}

/-- Integral translation from a lifted point's tile to the base tile. -/
noncomputable def toTile (x : HyperbolicHost I) : I → gamma 1 :=
  fun i => Frame.toBaseTile (x i)

/-- Product of the exact relative endpoint positions. -/
noncomputable def normalize (x : HyperbolicHost I) := translatePoint (toTile x) x

/-- Relative endpoint of a quotient point; this is independent of its lift. -/
noncomputable def relative (d : ℕ) (x : SurfaceHost I (d+1)) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => relativePosition d (x i)

/-- Projection commutes with taking the relative endpoint in every factor. -/
theorem relative_projection (d : ℕ) (x : HyperbolicHost I) :
    relative d (productProjection (d+1) x) = normalize x := rfl

/-- An integral tile translation changes only the address, even at a seam. -/
theorem normalize_translate (a : I → gamma 1) (x : HyperbolicHost I) :
    normalize (translatePoint a x) = normalize x := by
  ext1 i
  change gammaSL 1 (Frame.toBaseTile (gammaSL 1 (a i) • x i)) • (gammaSL 1 (a i) • x i) = _
  rw [Frame.toBaseTile_smul, map_mul, map_inv, mul_smul, inv_smul_smul]
  rfl

/-- Full product motion on the lifted positions, including the factor permutation. -/
noncomputable def motion (σ : Equiv.Perm I) (g : I → SL) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => g i • x (σ i)

variable [Fintype I]

/-- A finite catalog of relative sites survives every choice in a fixed finite
motion list, uniformly over input lifts, tile addresses, level and deck translation. -/
theorem finite_moved_points {M : Type*} [Finite M] {a : ℕ}
    (σ : M → Equiv.Perm I) (g : M → I → SL) (clear : ∀ m i, Clears (g m i) a)
    {S : Set (HyperbolicHost I)} (hS : S.Finite) :
    ∃ R : Set (HyperbolicHost I), R.Finite ∧ ∀ m x, normalize x ∈ S →
      ∀ deck : I → gamma 1, normalize (translatePoint deck (motion (σ m) (g m) x)) ∈ R := by
  classical
  let := hS.fintype
  obtain ⟨F,hF,hrel⟩ := finite_relative_catalog
    (fun z : M × I => g z.1 z.2) (fun z => clear z.1 z.2)
    (fun z : S × I => (z.1.val z.2).toSL2R)
  let := hF.fintype
  let coord := fun f : I → F => WithLp.toLp 2 (fun i => (f i).val • UpperHalfPlane.I)
  refine ⟨range coord, finite_range coord, ?_⟩
  intro m x hx deck
  rw [normalize_translate]
  let j := σ m
  let lift := fun i => (toTile x (j i))⁻¹
  let z := fun i => g m i * (gammaSL 1 (lift i) * ((normalize x) (j i)).toSL2R)
  have hf (i) : relativeFrame (z i) ∈ F := hrel (m,i) (⟨normalize x,hx⟩,j i) (lift i)
  refine ⟨fun i => ⟨_,hf i⟩, ?_⟩
  ext1 i
  change relativeFrame (z i) • UpperHalfPlane.I =
    gammaSL 1 (toBaseTile (g m i • x (j i))) • (g m i • x (j i))
  have hz : z i • UpperHalfPlane.I = g m i • x (j i) := by
    change (g m i * (gammaSL 1 ((toTile x (j i))⁻¹) * ((normalize x) (j i)).toSL2R)) •
      UpperHalfPlane.I = _
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,map_inv]
    exact congrArg (fun p : UpperHalfPlane => g m i • p)
      (inv_smul_smul (gammaSL 1 (toTile x (j i))) (x (j i)))
  rw [relativeFrame,mul_smul,hz]

/-- Both endpoints of a quotient wire are obtained from this one local
lifted type with one common tile translation, preserving their distance. -/
def Realizes {d : ℕ} (x y : SurfaceHost I (d+1)) (t : HyperbolicHost I × HyperbolicHost I) : Prop :=
  ∃ b : I → gamma 1, productProjection (d+1) (translatePoint b t.1) = x ∧
    productProjection (d+1) (translatePoint b t.2) = y ∧ dist t.1 t.2 = dist x y

/-- An oriented relative segment as used by the next round's frame motion. -/
structure SegmentType (I : Type*) [Fintype I] where
  /-- Lifted representative center. -/
  center : HyperbolicHost I
  /-- Product unit tangent, including the speeds of all factors. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Half-length of the segment. -/
  radius : ℝ
  unit : ‖direction‖ = 1
  positive : 0 < radius

/-- Both oriented endpoints of a relative segment type. -/
noncomputable def SegmentType.ends (s : SegmentType I) : HyperbolicHost I × HyperbolicHost I :=
  (shiftTo s.center (productLine s.direction (-s.radius)), shiftTo s.center (productLine s.direction s.radius))

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenProfileCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Sites of the common one-copy banks and control spokes, before any histogram is selected. -/
abbrev BankSite (e : PaidIdentity K D m) :=
  Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- The histogram-independent position of a bank or terminal site. -/
noncomputable def bankPosition (e : PaidIdentity K D m) :
    BankSite e → EuclideanSpace ℝ (Fin D)
  | .inl _ => 0
  | .inr (.inl u) => antipodalPosition u
  | .inr (.inr ⟨a,v⟩) => (e.net a).position v

/-- A round's finite choices, prepared from the previous catalog. Chart
representatives use lifted base-tile coordinates; their tile address is separate. -/
structure Pattern (I : Type*) [Fintype I] (D : ℕ) where
  /-- Number of whole-pack motions in the finite frame list. -/
  moves : ℕ
  /-- Common congruence depth needed to clear all motion denominators. -/
  depth : ℕ
  /-- Permutation of surface factors for each motion. -/
  perm : Fin moves → Equiv.Perm I
  /-- Frame motion on each factor. -/
  matrix : Fin moves → I → SL
  /-- Each motion uses this fixed low residue window. -/
  clears : ∀ n i, Clears (matrix n i) depth
  /-- Number of relative bin representatives. -/
  bins : ℕ
  /-- Placement of the canonical crossing at a relative representative. -/
  chart : Fin bins → SeedChart I D

/-- Relative sites in every moved copy, obtained from the finite low frame tables. -/
noncomputable def Pattern.movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  h.choose_spec.1.toFinset

/-- Relative positions of all retained and inserted sites after one step.
Its parameters contain neither fan-in nor histogram counts. -/
noncomputable def Pattern.nextSites (p : Pattern I D) (e : PaidIdentity K D m) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  p.movedSites S ∪ Finset.univ.image (fun t : Fin p.bins × BankSite e =>
    normalize ((p.chart t.1).atSite (bankPosition e t.2)))

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverPackBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Hecke Epoch Set Finset Filter
open scoped Classical Topology ENNReal BoundedContinuousFunction

/-- The finite Hecke alphabet used in an actual motion word. -/
abbrev Letters := Cosets (intersection (lattice 1) elliptic)

/-- Enumerate the finite branch alphabet of the actual quaternion correspondence. -/
noncomputable instance letterFintype : Fintype Letters := @Fintype.ofFinite _ finite_elliptic_indices.1

variable {I : Type*} [Fintype I]

/-- The probability of one relative bin and one tile under the actual finite motion choices. -/
noncomputable def actualBinMass {d n : ℕ} (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)))
    (x : Equiv.Perm I → I → SL) (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d)
    (h : I → Deck d) : ℝ :=
  ∑ s : PackSample (lattice 1) elliptic I d n, (packWeight (lattice 1) elliptic s : ℝ) *
    if shiftedAddress s.2.2 (carry s.1 s.2.1) = h then
      ((segmentChart speed s.1) ⁻¹' B).indicator 1 (productPoint (lattice 1) elliptic n (x s.1) s.2.1)
    else 0

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

/-- Real probability used for each whole-pack sample, identical for all input copies. -/
noncomputable def sampleProb (depth n : ℕ) (_i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n) : ℝ :=
  (packWeight (lattice 1) elliptic s : ℝ)

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

/-- The moved cable's actual destination deck address and relative configuration bin. -/
noncomputable def sampleAddress (w : Active input charged) (s : PackSample (lattice 1) elliptic I depth n) :
    (I → Deck depth) × B :=
  (shiftedAddress s.2.2 (carry w s.1 s.2.1),
    code w (segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)))

/-- The sample tags precisely the active old cables. -/
noncomputable def sampledBin (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : Option ((I → Deck depth) × B) :=
  if h : charged i e then some (sampleAddress input charged speed code frame carry ⟨i,e,h⟩ s) else none

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackCatalogMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Cover Cover.Frame Hecke MeasureTheory Set Filter Packing
open scoped Classical BigOperators Topology

universe u v

variable {D : ℕ} [NeZero D] {I T : Type} [Fintype I] [Fintype T]
variable {B : T → Type} [∀ t, Fintype (B t)]
variable (speed : T → I → ℝ) (radiusLength : T → ℝ)
variable (code : ∀ t, HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B t)
variable (perm : ∀ t, Fin D → Equiv.Perm (B t))

/-- Public relative address includes the old segment's geometric type. -/
def catalogCode (t : T) (x : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) : Σ t, B t :=
  ⟨t, code t x⟩

/-- The crossing-direction permutation retains both the destination tile and the length tag. -/
def catalogPerm (depth : ℕ) (j : Fin D) : Equiv.Perm ((I → Deck depth) × (Σ t, B t)) :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun t => perm t j)

/-- Length field in the tagged public address. -/
def catalogLength (depth : ℕ) (a : (I → Deck depth) × (Σ t, B t)) : ℝ := radiusLength a.2.1

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMeanSamples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open BorderVNP.Cover BorderVNP.Hecke
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
variable [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- The finite pack candidate before any deck translation is chosen. -/
abbrev MotionCandidate (I : Type*) (n : ℕ) := Equiv.Perm I × ProductSample Γ z I n

/-- Exact probability of the candidate's uniform permutation and independently
sampled Hecke words. -/
noncomputable def motionProbability {n : ℕ} (c : MotionCandidate Γ z I n) : ℚ :=
  productWeight Γ z n c.2 / Fintype.card (Equiv.Perm I)

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- Sum of the masses of records with a given address. -/
noncomputable def tileMass {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) (mass : E → ℝ) (t : T) : ℝ :=
  ∑ e, if loc e = t then mass e else 0

/-- Concentration norm in the paper, scaled by the square root of the number of tiles. -/
noncomputable def tileConcentration {T : Type*} [Fintype T] (mass : T → ℝ) : ℝ :=
  Real.sqrt (Fintype.card T) * Real.sqrt (Epoch.binEnergy mass)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteFiniteMotions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Cover.Frame Hecke MeasureTheory Finset Filter Set UpperHalfPlane
open scoped Topology ENNReal BoundedContinuousFunction

/-- Indicator for a wire remaining nonlocal after rounding. -/
noncomputable def roundingFailure (d : ℕ) (x y : Surface (d+1)) : ℝ := by
  classical
  exact if roundedSite d x = roundedSite d y then 0 else 1

noncomputable def chartPosition (q : Cosets (lattice 1)) : ℍ :=
  (frameCoordinates (quotientRepresentative q)).1

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- The failure of simultaneous site rounding on the product surface. -/
noncomputable def productRoundingFailure {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) : ℝ := by
  classical
  exact if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDescriptorInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- The bin labeling transported to the physical dense presentation. -/
noncomputable def denseBin : (Names.denseLayout N slot).Edge → Option A :=
  bin ∘ (Names.denseSlot N slot).symm

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOldDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Relabel only the actual cables before allocating their intervals in public row order. -/
noncomputable def densePack {D M : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
    (slot : p.layout.Edge ↪ Fin M) : Pack D P bits R :=
  ⟨Names.denseLayout p.layout slot, Names.tables p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun i => p.layout.src ((Names.denseRank p.layout slot).symm i)) p.2⟩

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPlacedStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

/-- A pack at a specified cover level with its actual quotient sites, public
charge mask, and midpoints for the tile population. -/
structure PlacedPack (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (I : Type) [Fintype I] (d : ℕ) where
  /-- The physical layout and its local coefficient tables. -/
  pack : Pack D P bits K
  /-- Quotient sites occupied by its vertices. -/
  site : pack.layout.Site → SurfaceHost I (d+1)
  /-- All designated charged edges, including coincident ones. -/
  charged : pack.layout.Edge → Bool
  /-- The chosen midpoint of each cable. -/
  midpoint : pack.layout.Edge → SurfaceHost I (d+1)

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Unnormalized total charged length W. -/
noncomputable def length : ℝ := chargedLength p.pack.layout p.site p.charged

/-- Only positive-length charged edges contribute to the population of
the tile of their chosen midpoint. -/
def occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) : Prop :=
  p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) ∧
    productTileName d (p.midpoint c) = t

/-- The unnormalized intermediate concentration X of this pack. -/
noncomputable def concentration : ℝ := tileNorm fun t => testedWidth p.pack.layout.width (p.occupies t)

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

/-- An actual combining operation on the disjoint union of the child packs.
Its data may depend on all the previously selected public histories. -/
structure PlacedStep (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Measured bin tag of each cable after moving the disjoint children. -/
  bin : (parallelPacks (fun i => (child i).pack)).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Signed direction permutations used by the pool allocation. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- The carried orientation of each cable in this union. -/
  positive : (parallelPacks (fun i => (child i).pack)).layout.Edge → Bool
  /-- Input placements after the chosen motions and the new seed charts. -/
  placed : Placement (m := m) (parallelPacks fun i => (child i).pack) bin perm I (SurfaceHost I (d'+1))

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

/-- This operation's attained joint histogram indices. -/
abbrev Index := Counts e (parallelPacks fun i => (child i).pack) s.bin s.perm

/-- The measured pack of a public output histogram. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := output e _ s.bin s.perm s.positive (0,false) q
  site := s.placed.postSites _ s.bin s.perm e s.positive q
  charged := postMask _ s.bin s.perm e s.positive q
  midpoint := s.placed.outputMidpoint _ s.bin s.perm e s.positive q

/-- Geometric conservation for each oriented child cable. Motion may discard
a charge tag on a coincident cable, whose contribution to length is zero. -/
def KeepsLength : Prop :=
  ∀ i (c : (child i).pack.layout.Edge),
    (if (s.bin ⟨i,c⟩).isSome then
      dist (s.placed.old ⟨i,(child i).pack.layout.src c⟩) (s.placed.old ⟨i,(child i).pack.layout.dst c⟩)
    else 0) = (if (child i).charged c then dist ((child i).site ((child i).pack.layout.src c))
      ((child i).site ((child i).pack.layout.dst c)) else 0)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPlacedMeasurements
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover CombiningStep Epoch SeedIntervals Packing Finset
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]
    {P B : Type} {bits : P → ℕ} [Fintype B] {child : Fin k → PlacedPack D P bits K I d}

/-- The largest midpoint concentration among the actual children. -/
noncomputable def childMaximum (child : Fin k → PlacedPack D P bits K I d) (hk : 0 < k) : ℝ :=
  univ.sup' ⟨⟨0,hk⟩,mem_univ _⟩ fun i => (child i).concentration

/-- Measurements and exact geometric identifications for the publicly
chosen motions, before sorting or inserting any profile. -/
structure Measurements (s : PlacedStep m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- Actual integer-count bin means, including the uniform deck shift. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Chosen midpoints of the moved input cables, used for address lookup. -/
  oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1)
  /-- Public address of each moved cable when it participates in the matching. -/
  addr : (parallelPacks fun i => (child i).pack).layout.Edge → ((I → Deck (d'+1)) × B)
  /-- The selected motions preserve all width-weighted distances cable by cable. -/
  keeps : s.KeepsLength
  /-- Endpoint lifts in the selected bins fit the canonical chart. -/
  fits : s.placed.fits _ s.bin s.perm s.positive h ν
  /-- The midpoint tag agrees with the actual address and is within half the cable length. -/
  midpoint : ∀ c a, s.bin c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
    dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
      (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2
  /-- A seed and its signed direction permutations retain the same center tile. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- The true motion mean covers at least half of the input's average length. -/
  half : (s.placed.input _ s.bin s.perm / k) / 2 ≤ matchedLength s.perm
    (fun a => 2*(s.placed.chart a).radius) mean
  /-- The exact tile marginal and minimum segment length bound the mean norm. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input _ s.bin s.perm / k)
  /-- Equation (6.2) for the publicly chosen motions of these children. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count (parallelPacks fun i => (child i).pack).layout s.bin a / k - mean a) ≤
      v * childMaximum child hk / Real.sqrt k

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Actual histogram type above an indexed tuple of child states. Specifying
the finite bin instance here also fixes the template used in all saved rows. -/
def StepIndex (i : Fin b) (c : Fin k → A i.val)
    (s : PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) :=
  PlacedStep.Index (B := B i) (P := Port k P i.val) (bits := width bits k i.val)
    (child := fun a => view i.val (c a)) s e

set_option maxHeartbeats 2000000 in
/-- The geometry and public state of an actual combining node. -/
structure Program where
  /-- The chosen physical step at each realized child tuple. -/
  step : ∀ (i : Fin b) (c : Fin k → A i.val), PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))
  /-- Save the new physical pack and its public relative information for the next step. -/
  advance : ∀ (i : Fin b) (c : Fin k → A i.val), StepIndex (B := B) e view i c (step i c) → A (i.val+1)
  /-- Storage, including any reindexing, preserves the actual tensor. -/
  tensor : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)) (x : Ports (width bits k (i.val+1))),
    (view (i.val+1) (advance i c q)).pack.tensor x = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).pack.tensor x
  /-- Storage preserves the charged length. -/
  length : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).length = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).length
  /-- Storage preserves the concentration of positive-length cable widths by tile. -/
  concentration : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).concentration =
    (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).concentration

namespace Program

variable {e view} (F : Program (B := B) e view)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

/-- The component speeds of an oriented segment type. -/
noncomputable def speed (s : Catalog.SegmentType I) (i : I) : ℝ := ‖s.direction i‖

/-- The actual pre-motion frame for the endpoint chart, including its input tile lift. -/
noncomputable def sourceFrame (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I) (i : I) : SL :=
  gammaSL 1 (b (p i)) * frameOfTangent (s.center (p i)) (s.direction (p i))

/-- The componentwise group elements of a single sampled Hecke word tuple. -/
noncomputable def wordMatrix (w : ProductSample (lattice 1) elliptic I n) (i : I) : SL :=
  Hecke.motion (step (lattice 1) elliptic) (w i).1.val (w i).2

omit [Fintype I] in
/-- All component words are cleared at the same depth, including the shorter words. -/
theorem wordMatrix_clears (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    Clears (wordMatrix w i) n := (clears_motion _ _).mono (Nat.le_of_lt_succ (w i).1.isLt)

/-- Center tile before post-translation, using exactly the carry of the moved frame. -/
noncomputable def movedCarry (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I)
    (w : ProductSample (lattice 1) elliptic I n) (i : I) : Deck d :=
  (frameCarry (wordMatrix w i * sourceFrame s b p i) : Deck d)

/-- The charted midpoint and direction used by the actual pack-sample bin test. -/
noncomputable def configuration (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  segmentChart (speed s) p (productPoint (lattice 1) elliptic n (sourceFrame s b p) w)

/-- All represented centers lie in the product of the closed base Dirichlet tiles. -/
def window (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ dirichlet 1}

/-- The tie-resolved position window for relative frames, with boundary representatives
assigned before classifying cables by tile. -/
def relativeWindow (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ planeTile 0}

/-- The actual center lies in the exact position tile in every factor. -/
theorem configuration_center (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    (configuration s b p w).1 i ∈ planeTile 0 :=
  relativeFrame_mem (wordMatrix w i * sourceFrame s b p i)

/-- The relative direction tested by the bins has exactly unit product norm. -/
theorem configuration_unit (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    ‖(configuration s b p w).2‖ = 1 := by
  have he (i : I) : ‖(configuration s b p w).2 i‖ = ‖s.direction (p i)‖ := by
    change ‖‖s.direction (p i)‖ • ((positionAngle _).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Circle.norm_coe,mul_one]
  have eq : ‖(configuration s b p w).2‖^2 = ‖s.direction‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [he]
    exact Equiv.sum_comp p (fun j => ‖s.direction j‖^2)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).trans s.unit

omit [Fintype I] in
/-- The product of a deck post-translation and a sampled word is a valid surface motion. -/
theorem sample_clears (s : PackSample (lattice 1) elliptic I d n) (i : I) :
    Clears (gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) n := by
  simpa using (clears_lattice 1 (g := gammaSL 1 (s.2.2 i).out) ⟨_,rfl⟩).mul (wordMatrix_clears s.2.1 i)

/-- Apply the full sample, including its factor permutation and left post-translation,
to one point. The same function acts on every site of a pack. -/
noncomputable def sampleMove (s : PackSample (lattice 1) elliptic I d n) :
    SurfaceHost I (d+2*n) → SurfaceHost I d := productMotion d s.1 (sample_clears s)

omit [Fintype I] in
/-- Direct image on lifts before relative normalization, for use on retained sites. -/
theorem sampleMove_projection (s : PackSample (lattice 1) elliptic I d n) (x : HyperbolicHost I) :
    sampleMove s (productProjection _ x) =
      productProjection d (translatePoint (fun i => (s.2.2 i).out) (Catalog.motion s.1 (wordMatrix s.2.1) x)) := by
  ext1 i
  change projectPoint d ((gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) • x (s.1 i)) = _
  rw [mul_smul]; rfl

/-- The integral representative used for installing a canonical site at a sampled
absolute tile. -/
noncomputable def deckRep (t : I → Deck d) (i : I) : gamma 1 := (t i).out

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- The catalog radius measures exactly half of the distance between its two lifted endpoints. -/
theorem Catalog.SegmentType.dist_ends {I : Type*} [Fintype I] (s : Catalog.SegmentType I) :
    dist s.ends.1 s.ends.2 = 2*s.radius := by
  change dist (shiftTo s.center _) (shiftTo s.center _) = _
  rw [(shiftTo_isometry s.center).dist_eq,dist_productLine,s.unit,mul_one,
    show -s.radius-s.radius = -(2*s.radius) by ring,abs_neg,abs_of_nonneg (by linarith [s.positive])]

/-- Finite public geometric data chosen for one combining round. No field
coefficients, packet width, fan-in, cover level or profile histogram enter this list. -/
structure PreparedBins (D : ℕ) (S : Finset (HyperbolicHost (Cube D))) (h η : ℝ) where
  /-- Finite ordered type list. -/
  types : Finset (Catalog.SegmentType (Cube D))
  /-- One reserved public type provides an address for inactive cable descriptors. -/
  nonempty : types.Nonempty
  /-- Every prepared type is short at the common scale. -/
  short : ∀ t ∈ types, t.radius ≤ h
  /-- Every actual nonconstant cable of length at most `2h` appears at every level. -/
  represents : ∀ d (x y : SurfaceHost (Cube D) (d+1)),
    Catalog.relative d x ∈ S → Catalog.relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
    ∃ t ∈ types, Catalog.Realizes x y t.ends
  /-- The canonical chart at each prepared segment type. -/
  chart : ∀ t : types, BinChart D (Framed.relativeWindow (Cube D)) t.val.radius η
  /-- Even boundary representatives use the tie-resolved base tile. -/
  relative : ∀ t b, (chart t).center b ∈ Framed.relativeWindow (Cube D)
  /-- Every actual test is measurable, with Haar-null frontier. -/
  regular : ∀ (t : types) b, MeasurableSet ((chart t).code ⁻¹' {b}) ∧
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val)
      (frontier ((chart t).code ⁻¹' {b})) = 0
  /-- Each signed direction action preserves the ideal bin masses. -/
  invariant : ∀ (t : types) j b,
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {(chart t).perm j b}) =
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {b})

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

/-- Projection at the specified absolute output tile. -/
noncomputable def tileProject (t : I → Deck d) (x : HyperbolicHost I) : SurfaceHost I d :=
  productProjection d (translatePoint (deckRep t) x)

/-- The data supplied to the canonical placement construction for a moved cable. -/
noncomputable def record {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) :
    CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D)) where
  tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
  kind := kind
  center := (configuration s b sample.1 sample.2.1).1
  direction := (configuration s b sample.1 sample.2.1).2
  mem := configuration_center s b sample.1 sample.2.1
  norm := configuration_unit s b sample.1 sample.2.1

/-- Public numbering of the finite Hecke candidate list, prepared independently of the seed charts. -/
noncomputable def sampleNames (I : Type*) [Fintype I] (n : ℕ) :
    (Equiv.Perm I × ProductSample (lattice 1) elliptic I n) ≃
      Fin (Fintype.card (Equiv.Perm I × ProductSample (lattice 1) elliptic I n)) :=
  Fintype.equivFin _

/-- A finite catalog of moves used by the iteration depends only on the word cutoff
and the seed table, independently of the level at which the moves are applied. -/
noncomputable def samplePattern (I : Type*) [Fintype I] (D n bins : ℕ) (chart : Fin bins → SeedChart I D) :
    Catalog.Pattern I D := by
  classical
  let M := Equiv.Perm I × ProductSample (lattice 1) elliptic I n
  let e := sampleNames I n
  exact
    { moves := Fintype.card M
      depth := n
      perm := fun m => (e.symm m).1
      matrix := fun m => wordMatrix (e.symm m).2
      clears := fun m => wordMatrix_clears (e.symm m).2
      bins := bins
      chart := chart }

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCatalogStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]
variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]

/-- Realization of the public finite motion and relative-bin table in a physical
combining step. Each old record and each new seed has its own tile address. -/
structure PublicPlacement (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (d : ℕ) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) where
  /-- Index of the chosen motion of the copy containing the site. -/
  copyMotion : p.layout.Site → Fin pat.moves
  /-- A lift of the old site in its own copy's tile. -/
  oldLift : p.layout.Site → HyperbolicHost I
  /-- Extra post-motion deck translation of that copy. -/
  oldDeck : p.layout.Site → I → gamma 1
  /-- Every old site's relative position is already catalogued. -/
  oldType : ∀ v, normalize (oldLift v) ∈ initial
  /-- The public motion takes the old lifted site to the displayed quotient position. -/
  moved : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
    (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v)))
  /-- Relative seed address, after stripping the absolute tile index. -/
  code : A → Fin pat.bins
  /-- The lifted chart is the chart of the prepared relative seed address. -/
  chartEq : ∀ a, g.chart a = pat.chart (code a)
  /-- Absolute tile containing the seed representative. -/
  deck : A → I → gamma 1
  /-- Inserting sites uses exactly the specified deck shift and quotient projection. -/
  projects : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzHopCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Epoch BorderVNP.Shortening
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The geometric midpoint and oriented unit tangent template of one catalog segment. -/
structure FramedHop (t : Hop I L h) where
  /-- Center in the lifted host. -/
  center : HyperbolicHost I
  /-- Unit product direction, including possible zero component speeds. -/
  direction : PiLp 2 (fun _ : I => ℂ)
  /-- Unit speed on the full product. -/
  unit : ‖direction‖ = 1
  /-- The catalog's first endpoint. -/
  first : shiftTo center (productLine direction (-(hopLength h t.1/2))) = hopPosition t 0
  /-- The catalog's second endpoint. -/
  last : shiftTo center (productLine direction (hopLength h t.1/2)) = hopPosition t 1

/-- Fix an oriented midpoint line for each of the finitely many strictly positive catalog hops. -/
noncomputable def framedHop (hh : 0 < h) (t : Hop I L h) : FramedHop t := by
  apply Classical.choice
  have hp : 0 < dist (hopPosition t 0) (hopPosition t 1) :=
    (dist_hopPosition hh t).symm ▸ (hopLength_bounds hh t.1).1
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line _ _ (dist_pos.mp hp)
  rw [dist_hopPosition hh t] at ha hb
  exact ⟨⟨c,v,hv,ha,hb⟩⟩

/-- The oriented template gives a fixed integral carry for the tile of its center. -/
noncomputable def centerCarry (hh : 0 < h) (t : Hop I L h) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((framedHop hh t).center i))⁻¹

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

/-- Source address of each old cable in the product deck group. -/
def sourceAddress (r : SiteRoutes p I d L) (e : p.layout.Edge) : I → Deck (d+1) :=
  reduceMove d (r.origin (p.layout.src e))

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

/-- Count arrays, updated mean numerators, and one-hot finite motion label. -/
abbrev ChoicePins (B : Type*) (q l m w : ℕ) := Input B (Fin q → Deck l) m w ⊕ Fin m

def bankExpr (B : Type*) (q l m w : ℕ) (p : CountBits B q l w) : Expr (ChoicePins B q l m w) :=
  if p.1 then PackedChoiceMux.read Sum.inr (fun j => .inl (.inl (some j,p.2))) else .input (.inl (.inl (none,p.2)))

/-- Realize the choice of a complete candidate array in parallel, one
short multiplexer per selected output bit. -/
noncomputable def packBanks (B : Type*) [Fintype B] (q l m w : ℕ) :
    Frame (ChoicePins B q l m w) (CountBits B q l w) := (Frame.initial id).step (bankExpr B q l m w)

/-- The two physical count words exposed by the selected motion. -/
def bankWord {B : Type*} {q l m w : ℕ} (x : Input B (Fin q → Deck l) m w → Bool)
    (j : Fin m) (p : CountBits B q l w) := x (.inl (if p.1 then some j else none,p.2))

@[simp] theorem physicalCount_bankWord {B : Type*} {q l m w : ℕ}
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m) (s : Bool) (b : B) (g : Fin q → Deck l) :
    physicalCount (bankWord x j) s b g = inputCounts x (if s then some j else none) b g := rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- The selected motion, its two count banks, and the pullback tile address. -/
abbrev SelectionPins (B : Type*) (q l m w : ℕ) :=
  (ChoicePins B q l m w ⊕ CountBits B q l w) ⊕ Fin (keyWidth q l)

/-- Natural range and mean-bank invariants of the physical input at one pack. -/
structure PackInputFits {B : Type*} (q l m w P K A : ℕ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ) : Prop where
  /-- The previous accumulator is the cleared numerator of the previous means. -/
  mean : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*base b = meanNumerator x b
  /-- Bound on the stored previous numerator. -/
  old : ∀ b, meanNumerator x b ≤ A
  /-- Bounds on physical counts, including the prior bank. -/
  counts : ∀ s b g, inputCounts x s b g ≤ K
  /-- A common bit width for counts and all scalar charge comparisons. -/
  width : let n := Fintype.card (Fin q → Deck l)
    choiceBits n (P*n) K (A+P*(n*K)) ≤ w

/-- Uniform source mean at one tile, independent of the tile by deck averaging. -/
noncomputable def packMean {B : Type*} {q l m w : ℕ} (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (b : B) : ℚ :=
  PackedDeckMean.mean prob (fun c => inputCounts x (some c)) b 1

/-- Meaning of every output port, and the conditional-expectation guarantee
of the combined finite-motion and deck choice. -/
structure PackSelected {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : SelectionPins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- The first minimizing finite motion is the unique flagged ordinal. -/
  flags : ∀ i, y (.inl (.inl (.inr i))) = true ↔ i = j
  /-- Every unselected count bank remains available to subsequent geometric reads. -/
  original : ∀ p, y (.inl (.inl (.inl (.inl p)))) = x (.inl p)
  /-- Both banks of the selected comparison, in the order expected by deck arithmetic. -/
  banks : ∀ p, y (.inl (.inr p)) = bankWord x j p
  /-- The pullback translation for counts; the physical posttranslation is its inverse. -/
  key : ∀ b, y (.inr b) = keyWord q l h b
  /-- The new accumulated bin means, with the same fixed probability denominator. -/
  updated : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ) * (base b + packMean prob x b) =
    meanNumerator (fun a => y (.inl (.inl (.inl a)))) b
  /-- The actual full choice costs no more than the average over both random choices. -/
  increment_le : CoverDeck.increment (centeredPrior (bankWord x j) base)
    (candidateCounts (bankWord x j)) (packMean prob x) h ≤
    ∑ i, prob i * uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- Stored physical counts and mean numerators between successive packs. -/
abbrev PriorPins (B : Type*) (q l w : ℕ) := (B × (Fin q → Deck l) × Fin w) ⊕ (B × Fin w)

/-- The motion-selection ports and the newly accumulated physical counts. -/
abbrev BankStatePins (B : Type*) (q l m w : ℕ) :=
  SelectionPins B q l m w ⊕ (B × (Fin q → Deck l) × Fin w)

/-- Direct wire to the new state bank for the next pack. -/
def nextPriorPin {B : Type*} {q l m w : ℕ} : PriorPins B q l w → BankStatePins B q l m w :=
  Sum.elim Sum.inr (fun p => .inl (.inl (.inl (.inl (.inr p)))))

/-- The selected physical motion and its exact accumulated histogram. -/
structure BankState {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : BankStatePins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- All candidate flags, mean numerators, and the selected pullback address. -/
  selected : PackSelected P prob x base (y ∘ Sum.inl) j h
  /-- The histogram after physically moving rows by the inverse translation. -/
  accumulated : ∀ b g, ParseBatchSort.value (fun i => y (.inr (b,g,i))) =
    inputCounts x none b g + inputCounts x (some j) b (h*g)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingFinite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame
open scoped Classical

/-- The bit recorded if the two endpoints round to distinct product sites. -/
noncomputable def coordinateRoundingFailure {I : Type*} (d : ℕ) (x y : I → Surface (d+1)) : ℝ :=
  if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedPacks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- Physical segment records for the disjoint union of all copies with their individually
chosen whole-pack motions. -/
noncomputable def parallelData (c : (parallelPacks input).layout.Edge) :
    Option (CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D))) :=
  if h : active c.1 c.2 then
    let w : Active input active := ⟨c.1,c.2,h⟩
    some (record (shape w) (kind w) (b w) (ω c.1))
  else none

/-- The selected pack samples applied to the original sites of the input copies. -/
noncomputable def movedOld (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (v : (parallelPacks input).layout.Site) : SurfaceHost (Cube D) d :=
  sampleMove (ω v.1) (sites v.1 v.2)

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The ordered relative segment and the integral tile lift of every actual active cable. -/
structure Labels where
  /-- The public index of the relative segment. -/
  kind : Active input active → B.types
  /-- One jointly chosen tile lift for both endpoints. -/
  lift : Active input active → Cube D → gamma 1
  src : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.1) =
    sites w.1 ((input w.1).layout.src w.2.val)
  dst : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.2) =
    sites w.1 ((input w.1).layout.dst w.2.val)
  length : ∀ w : Active input active,
    dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val)) =
      2*(kind w).val.radius

/-- The geometric catalog applies to every actual input pack in a combining step. -/
theorem exists_labels (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
    (hc : ∀ i v, Catalog.relative d (sites i v) ∈ S)
    (hn : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (hs : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) : Nonempty (Labels B input active sites) := by
  have H (w : Active input active) := B.represents d _ _ (hc w.1 _) (hc w.1 _) (hn w) (hs w)
  choose t ht b hb using H
  exact ⟨⟨fun w => ⟨t w,ht w⟩, b,fun w => (hb w).1,fun w => (hb w).2.1,
    fun w => (hb w).2.2.symm.trans (t w).dist_ends⟩⟩

/-- One test chart, indexed by the full relative type and its direction bin. -/
abbrev Bin := Σ t : B.types, Fin (B.chart t).bins

/-- Old segment length at each relative type. -/
def length (t : B.types) := 2*t.val.radius

/-- The tag function underlying the actual finite sample distribution. -/
noncomputable def tag (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1) :=
  sampledBin (depth := d) (n := n) input active
    (fun w => speed (kind w).val) (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedChildren
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Transport a product surface through an equality of integer level names. -/
def levelCast {d l : ℕ} (hd : d = l) (x : SurfaceHost I d) : SurfaceHost I l := hd ▸ x

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- Positive-length charged cables are the active wires for motion and direction bins. -/
noncomputable def PlacedPack.active (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) : Bool :=
  p.charged e && decide (p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e))

/-- An active cable is charged and has distinct endpoints. -/
theorem PlacedPack.active_iff (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) :
    p.active e = true ↔ p.charged e = true ∧ p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e) := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq]

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

/-- Sites of the child at the equal domain level of the whole-pack motion. -/
def childSites (i : Fin k) (v : (child i).pack.layout.Site) : SurfaceHost (Cube D) ((d+1)+2*n) :=
  levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)

/-- Transporting the chosen labels does not change their type or their integral carry. -/
noncomputable def Labels.transport {a l : ℕ} {input : Fin k → Pack D P bits K}
    {active : ∀ i, (input i).layout.Edge → Bool} {sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a}
    (L : Labels B input active sites) (hl : a = l) :
    Labels B input active (fun i v => levelCast hl (sites i v)) := by cases hl; exact L

/-- Every physically prepared child has actual integral lifts for its active cables. -/
theorem exists_childLabels
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (short : ∀ i e, (child i).charged e = true →
      dist ((child i).site ((child i).pack.layout.src e)) ((child i).site ((child i).pack.layout.dst e)) ≤ 2*h) :
    Nonempty (Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)) := by
  obtain ⟨L⟩ := B.exists_labels (fun i => (child i).pack) (fun i => (child i).active) (fun i => (child i).site)
    sitesMem (fun w => ((child w.1).active_iff _ |>.mp w.2.property).2)
    (fun w => short w.1 w.2.val (((child w.1).active_iff _).mp w.2.property).1)
  exact ⟨L.transport _ (Nat.add_right_comm d (2*n) 1)⟩

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical step built on the actual sorted sample tags. -/
noncomputable def placedStep
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))) :
    PlacedStep m B.Bin d child := ⟨_,_,fun _ => true,g⟩

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSampleVariance
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- The particular midpoint carried by a catalogued active wire, in its source
quotient. Translating the whole lifted geodesic by the wire's common tile lift
preserves its midpoint and both oriented endpoints. -/
noncomputable def labelMidpoint (w : Active input active) : SurfaceHost (Cube D) d :=
  productProjection _ (translatePoint (lift w) (kind w).val.center)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedPublicPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions CombiningStep
open scoped Classical

variable {D n : ℕ} {S : Type} [Fintype S] (r : S → ℝ) {η : ℝ}
    (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η)

/-- Finite public pattern for one round of actual frame and canonical-bin motions. -/
noncomputable def publicPattern (n : ℕ) : Catalog.Pattern (Cube D) D := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  exact samplePattern (Cube D) D n _ (fun k => (C (e.symm k).1).seed (e.symm k).2)

/-- The canonical public motion number of a permutation and its component words. -/
noncomputable def publicMoveCode (n : ℕ) :
    (Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) ≃ Fin (publicPattern r C n).moves :=
  sampleNames (Cube D) n

/-- The motion at this number acts by the selected sample’s permutation. -/
theorem publicMoveCode_perm (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).perm (publicMoveCode r C n u) = u.1 := by
  exact congrArg Prod.fst ((sampleNames (Cube D) n).symm_apply_apply u)

/-- Its component matrices are exactly the words used in the sampled histogram. -/
theorem publicMoveCode_matrix (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).matrix (publicMoveCode r C n u) = wordMatrix u.2 := by
  exact congrArg (fun v => wordMatrix v.2) ((sampleNames (Cube D) n).symm_apply_apply u)

/-- The relative public seed name, with the absolute deck name removed. -/
noncomputable def seedCode (n : ℕ) {T : Type} (a : CanonicalPlacement.Address r C T) :
    Fin (publicPattern r C n).bins := Fintype.equivFin _ a.2

/-- The enumerated chart table is the canonical seed at this actual bin. -/
theorem publicPattern_chart {T : Type} (a : CanonicalPlacement.Address r C T) :
    (publicPattern r C n).chart (seedCode r C n a) = CanonicalPlacement.chart r C a := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  change (C (e.symm (e a.2)).1).seed (e.symm (e a.2)).2 = (C a.2.1).seed a.2.2
  rw [e.symm_apply_apply]

variable {copies d m : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    (input : Fin copies → Pack D P bits K)
    (data : (parallelPacks input).layout.Edge → Option
      (CanonicalPlacement.Segment (Cube D → Deck (d+1)) S (relativeWindow (Cube D))))
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- An actual quotient site always has a lift. -/
theorem exists_site_lift {I : Type*} (d : ℕ) (x : SurfaceHost I d) :
    ∃ z : HyperbolicHost I, productProjection d z = x := by
  let z : HyperbolicHost I := WithLp.toLp 2 fun i => (x i).out
  refine ⟨z,?_⟩
  ext1 i
  exact Quotient.out_eq (x i)

/-- An input site's relative membership supplies the lifted membership used by
`publicPlacement`, for a single simultaneous choice on all retained sites. -/
theorem exists_catalog_site_lifts {I V : Type*} (d : ℕ)
    (initial : Finset (HyperbolicHost I)) (x : V → SurfaceHost I (d+1))
    (h : ∀ v, Catalog.relative d (x v) ∈ initial) :
    ∃ z : V → HyperbolicHost I, (∀ v, productProjection (d+1) (z v) = x v) ∧
      ∀ v, Catalog.normalize (z v) ∈ initial := by
  choose z hz using fun v => exists_site_lift (d+1) (x v)
  exact ⟨z,hz,fun v => by rw [← Catalog.relative_projection d,hz]; exact h v⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedDeckTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Crossing Epoch PackMotions Packing SeedIntervals PackedDeckMean PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D d n copies q m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

variable (enum : Fin q ≃ Cube D) (index : Fin m ≃ MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The finite array's actual candidate counts, before the deck pullback. -/
noncomputable def deckCounts (i : Fin copies) (j : Fin m) (b : B.Bin) (g : Fin q → Deck d) : ℕ :=
  count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (g ∘ enum.symm,b)

/-- Turn the array's pullback into the corresponding forward physical posttranslation. -/
def deckSample (s : Fin m × (Fin q → Deck d)) : PackSample (lattice 1) elliptic (Cube D) d n :=
  ((index s.1).1,(index s.1).2,(s.2 ∘ enum.symm)⁻¹)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalClosed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Subtype state of actual placed packs whose relative and resource
invariants have been established at this stage. -/
abbrev Prepared (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (n : ℕ) := {p // good n p}

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Save the placed pack in the same live row order used by the public
directory, retaining the host site, charge and midpoint of each real cable. -/
noncomputable def dense : PlacedPack D P bits K I d where
  pack := DirectoryCircuit.densePack p.pack number
  site := p.site
  charged := p.charged ∘ (Names.denseSlot p.pack.layout number).symm
  midpoint := p.midpoint ∘ (Names.denseSlot p.pack.layout number).symm

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackSequence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Candidate count rows for all input packs. -/
abbrev PackTables (B : Type*) (q l m w K : ℕ) :=
  Fin K × Fin m × B × (Fin q → Deck l) × Fin w

/-- The latest banks and the finite-motion flags and pullback keys of all
already processed packs. -/
abbrev PackTracePins (B : Type*) (q l m w t : ℕ) :=
  PriorPins B q l w ⊕ (Fin t × (Fin m ⊕ Fin (keyWidth q l)))

/-- A chosen motion's ordinal and key inside a completed pack's output. -/
def motionPin {B : Type*} {q l m w : ℕ} : Fin m ⊕ Fin (keyWidth q l) → BankStatePins B q l m w :=
  Sum.elim (fun i => .inl (.inl (.inl (.inr i)))) (fun b => .inl (.inr b))

/-- Pin of the current stage input in the retained original table and prior
banks. Only the indicated pack's candidate rows are read. -/
def stagePin {B : Type*} {q l m w K : ℕ} (i : Fin K) :
    Input B (Fin q → Deck l) m w → PackTables B q l m w K ⊕ PriorPins B q l w
  | .inl (none,p) => .inr (.inl p)
  | .inl (some c,p) => .inl (i,c,p)
  | .inr p => .inr (.inr p)

/-- Assemble the current stage's actual inputs from its finite candidates
and the running physical and mean banks. -/
def stageAssignment {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (prior : PriorPins B q l w → Bool) (i : Fin K) : Input B (Fin q → Deck l) m w → Bool :=
  Sum.elim z prior ∘ stagePin i

/-- Deterministic running banks, starting at zero. Out-of-range steps stop
reading candidate rows; the compiled run only uses the first K steps. -/
noncomputable def priorAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) : ℕ → PriorPins B q l w → Bool
  | 0 => fun _ => false
  | r+1 => if hr : r < K then step.eval (stageAssignment z (priorAt step z r) ⟨r,hr⟩) ∘ nextPriorPin
           else priorAt step z r

/-- Complete physical state computed at one of the valid pack indices. -/
noncomputable def stateAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) : BankStatePins B q l m w → Bool :=
  step.eval (stageAssignment z (priorAt step z i.val) i)

/-- Expected values of the trace ports after a specified prefix. -/
noncomputable def traceAssignment {B : Type*} [Fintype B] {q l m w K r : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hr : r ≤ K) : PackTracePins B q l m w r → Bool :=
  Sum.elim (priorAt step z r) fun p => stateAt step z (Fin.castLE hr p.1) (motionPin p.2)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackRunData
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open PackedDeckCandidate

/-- Actual input count for a candidate of one pack. -/
def tableCount {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (i : Fin K) (j : Fin m) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => z (i,j,b,g,s)

/-- Count at a physical tile after the indicated number of circuit steps. -/
noncomputable def bankAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inl (b,g,s))

/-- Cleared numerator of the running mean bank read from its actual circuit wires. -/
noncomputable def storedAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inr (b,s))

/-- Sum of unconditional means of all packs already processed. -/
noncomputable def baseAt {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) : ℕ → B → ℚ
  | 0, _ => 0
  | r+1, b => baseAt prob z r b + if hr : r < K then
      PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0

theorem value_false (w : ℕ) : ParseBatchSort.value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ParseBatchSort.value] using ih

@[simp] theorem bankAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) (g : Fin q → Deck l) :
    bankAt step z 0 b g = 0 := value_false w

@[simp] theorem storedAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) : storedAt step z 0 b = 0 := value_false w

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackRunBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

variable {B : Type*} [Fintype B] {q l m w K P H : ℕ}

/-- One working width covers the entire sequence of K packs when all individual
candidate cells are bounded by H. -/
def packRunWidth (n P K H : ℕ) : ℕ :=
  choiceBits n (P*n) (K*H+H) ((P*n)*(K*H)+P*(n*(K*H+H)))

/-- The physically read and written bank-state specification of the compiled
stage. -/
def VerifiedPackStep (P : ℕ) (prob : Fin m → ℚ)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) : Prop :=
  ∀ x base N A, PackInputFits q l m w P N A x base → ∃ j h, BankState P prob x base (step.eval x) j h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Successive relative catalogs and the fixed preparation selected at
each of the finitely many rounds. -/
structure PreparedPath (b : ℕ) {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S) where
  /-- The catalog at the input of each stage and at the final output. -/
  catalog : ℕ → S
  /-- The single fixed preparation for every attained branch at this stage. -/
  pattern : ∀ i : Fin b, Step (catalog i.val)
  /-- The successor catalog is exactly the one prepared by this step. -/
  next : ∀ i : Fin b, catalog (i.val+1) = advance (catalog i.val) (pattern i)

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- Remaining intermediate cover drop at the input of stage j. -/
def remaining (j : ℕ) : ℕ := ∑ i : Fin b, if j ≤ i.val then 2*word i else 0

/-- Passing one prepared stage removes exactly its chosen twice-word-length drop. -/
theorem remaining_step (i : Fin b) : remaining word i.val = remaining word (i.val+1) + 2*word i := by
  unfold remaining
  calc
    _ = ∑ j : Fin b, ((if i.val+1 ≤ j.val then 2*word j else 0) + (if i = j then 2*word i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val ≤ j.val
        · simp [h,hij,show i.val+1 ≤ j.val by omega]
        · simp [h,hij,show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

/-- Intermediate depth indexed by the final rounded depth and the last
motion's word length. Surface packs use the quotient at one plus this depth. -/
def level (terminal last j : ℕ) : ℕ := terminal + 2*last + remaining word j

/-- Exact depth difference in the index used by PlacedPack. -/
theorem step_depth (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val = level word terminal last (i.val+1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- After all intermediate stages, precisely the final rounding drop remains. -/
theorem finish (terminal last : ℕ) : level word terminal last b = terminal + 2*last := by
  simp [level,remaining,show ∀ i : Fin b, ¬ b ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

/-- Total drop, fixed by the preparation and including the final site motion. -/
def totalDrop (last : ℕ) : ℕ := 2*last + ∑ i, 2*word i

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteIncidence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The active wire indices, preserving distinct cables between the same two sites. -/
abbrev Active := {e : p.layout.Edge // r.active e}

/-- Width of the physical active wires incident at each site, counting both ends. -/
noncomputable def incidence (b : I → Deck (d+1)) : ℝ :=
  (∑ e : r.Active, if r.sourceAddress e.val = b then (p.layout.width e.val : ℝ) else 0) +
  ∑ e : r.Active, if reduceMove d (r.origin (p.layout.dst e.val)) = b then (p.layout.width e.val : ℝ) else 0

/-- The actual quotient tile of an oriented subsegment's midpoint. -/
noncomputable def segmentAddress (hh : 0 < h) (e : r.Active) (j : Fin (hopCount L h)) : I → Deck (d+1) :=
  productAddress d (productProjection (d+1) (translatePoint (r.origin (p.layout.src e.val))
    (framedHop hh (r.step e.val e.property,j)).center))

/-- Width of the subdivided segments binned by their actual geometric midpoint tiles. -/
noncomputable def midpointBits (hh : 0 < h) (b : I → Deck (d+1)) : ℝ :=
  ∑ e : r.Active, ∑ j : Fin (hopCount L h), if r.segmentAddress hh e j = b then (p.layout.width e.val : ℝ) else 0

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Total nonlocal charged width of the site pack. -/
noncomputable def nonlocalWidth : ℝ := ∑ e, if s.active e then (p.layout.width e : ℝ) else 0

/-- Incidence concentration at the start and end sites of every active wire. -/
noncomputable def incidenceConcentration : ℝ := tileConcentration s.incidence

/-- The quantity `I = B + λ Xsite` of Lemma 6.1, evaluated on an actual pack. -/
noncomputable def potential (weight : ℝ) : ℝ := s.nonlocalWidth + weight * s.incidenceConcentration

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundPlacedInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- The physical input pack, with its true retained sites and translated catalog midpoints. -/
noncomputable def initialPlacedPack (hh : 0 < h) : PlacedPack D P bits R I d where
  pack := s.subdivided h
  site := s.physical h
  charged e := s.active e.1
  midpoint e := if he : s.active e.1 then productProjection (d+1)
    (translatePoint (s.origin (p.layout.src e.1)) (framedHop hh
      (s.step e.1 he,⟨e.2.val,s.hop_index he e.2⟩)).center)
    else surfaceMidpoint (s.physical h ((s.subdivided h).layout.src e)) (s.physical h ((s.subdivided h).layout.dst e))

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCatalogProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch CombiningStep PlacedStep
open scoped Classical

variable {D m k d : ℕ} {I P : Type} [Fintype I] {K : Type*} {bits : P → ℕ}

/-- The three geometric properties needed as inputs to the prepared
motion, signed-bin matching and concentration selection. -/
structure Catalog.PlacedAt (S : Finset (HyperbolicHost I)) (h : ℝ)
    (p : PlacedPack D P bits K I d) : Prop where
  /-- Every retained or inserted vertex is in a listed relative site class. -/
  sites : ∀ v, Catalog.relative d (p.site v) ∈ S
  /-- All charged cables satisfy the same fixed short scale. -/
  short : ∀ c, p.charged c = true → dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) ≤ 2*h
  /-- The tracked center of every active cable lies within half its endpoint distance of its source. -/
  midpoint : ∀ c, p.active c = true → dist (p.midpoint c) (p.site (p.pack.layout.src c)) ≤
    dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) / 2

variable [NeZero D] [Field K] {B : Type} [Fintype B] {child : Fin k → PlacedPack D P bits K I d} {out : ℕ}

namespace Adaptive

/-- A single uniform geometric preparation at a given finite catalog. Its
exact pack operation, both measured inputs and the next preparation are
available at every sufficiently deep quotient and every positive fan-in. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Fixed relative addresses in one tile. -/
  Bin : Type
  /-- Enumeration of these addresses. -/
  [finite : Fintype Bin]
  /-- Relative-site catalog prepared for all possible joint output histograms. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Chosen Hecke word length. -/
  word : ℕ
  /-- Lowest admissible output depth. -/
  floor : ℕ
  /-- Multiplier from minimum positive segment length. -/
  meanFactor : ℝ
  /-- Multiplier for the chosen independent whole-pack motions. -/
  motionFactor : ℝ
  /-- Both multipliers can be used in the stage calibration. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize a geometric operation on these exact children, together with
  its measured motion data and closure on every attained histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)),
    (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m Bin d child, Nonempty (Measurements s hk hSaving ν meanFactor motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ} {e : PaidIdentity K D m} {S : Finset (HyperbolicHost I)}

/-- The finite chain of chosen stage preparations. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

variable {b : ℕ} (path : StagePath b e I hCap hSaving ν)

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Oriented segment type of one fixed catalog hop. -/
noncomputable def hopType (hh : 0 < h) (t : Hop I L h) : SegmentType I where
  center := (framedHop hh t).center
  direction := (framedHop hh t).direction
  unit := (framedHop hh t).unit
  radius := hopLength h t.1 / 2
  positive := half_pos (hopLength_bounds hh t.1).1

/-- The finite normalized site catalog, including all inserted equality sites. -/
noncomputable def startingSites (I : Type) [Fintype I] (L h : ℝ) : Finset (HyperbolicHost I) :=
  insert (normalize (productOrigin I)) (univ.image (fun t : Hop I L h => normalize (hopPosition t 1)))

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Epoch Framed Crossing PackMotions CombiningStep Packing
open scoped Classical

variable {D m d n k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The prepared bins determine the relative sites for the following round before
the level, fan-in, children or selector values are specified. -/
noncomputable def successorSites (n : ℕ) (e : PaidIdentity K D m) : Finset (HyperbolicHost (Cube D)) :=
  (publicPattern (fun t : B.types => t.val.radius) B.chart n).nextSites e S

variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

/-- All disjoint child cable names before stable sorting. -/
noncomputable abbrev raw (child : Fin k → PlacedPack D P bits K I d) :=
  parallelPacks fun i => (child i).pack

/-- Physical source for a shortening node after the input names are sorted.
The endpoint lifts belong to the slots actually selected in this order. -/
structure Stage (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Number of public input cable rows, including padding. -/
  rowCount : ℕ
  /-- Stable occupied row of each disjoint input cable. -/
  slot : (raw child).layout.Edge ↪ Fin rowCount
  /-- Measured bin name of an original cable after the chosen motions. -/
  bin : (raw child).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Direction permutation of the seed bins. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- Sign orientation of every old cable. -/
  positive : (raw child).layout.Edge → Bool
  /-- The canonical placement and lifts on the actual sorted interval decomposition. -/
  placed : Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
    (CutCircuit.denseBin (raw child).layout slot bin) perm I (SurfaceHost I (d'+1))

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

/-- Input actually presented to the interval allocator. -/
noncomputable abbrev input := DirectoryCircuit.densePack (raw child) s.slot

/-- The measured label read by each real cable in stable order. -/
noncomputable abbrev label := CutCircuit.denseBin (raw child).layout s.slot s.bin

/-- Source orientation at the sorted row. -/
noncomputable abbrev orient := s.positive ∘ (Names.denseSlot (raw child).layout s.slot).symm

/-- The count of full blocks at each seed in the true, sorted input layout. -/
noncomputable abbrev matched := SeedIntervals.blocks s.input.layout s.label s.perm m

/-- Actual attained histograms on the sorted physical network. -/
abbrev Index := Counts e s.input s.label s.perm

/-- This successor uses the real old-band, hook, bank and residual rows
produced by the public serializer. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := CombiningStep.output e s.input s.label s.perm s.orient (0,false) q
  site := s.placed.postSites s.input s.label s.perm e s.orient q
  charged := postMask s.input s.label s.perm e s.orient q
  midpoint := s.placed.outputMidpoint s.input s.label s.perm e s.orient q

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- The physical choice type at a node, before storage in the adaptive state. -/
def Choice (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) := s.Index e

/-- The attained physical output before it is saved in the next state. -/
noncomputable def physicalOutput (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (hist : Choice (B := B) e view i c s) :
    PlacedPack D (Port k P (i.val+1)) (width bits k (i.val+1)) K I (depth (i.val+1)) :=
  s.result e hist

/-- A finite-height state machine with dependent branch indices and a certified save. -/
structure StateProgram (A : ℕ → Type*) (k b : ℕ)
    (Action : ∀ (i : Fin b), (Fin k → A i.val) → Type*)
    (Index : ∀ i c, Action i c → Type*)
    (Saved : ∀ i c s, Index i c s → A (i.val+1) → Prop) where
  /-- The public operation for the given tuple of actual child states. -/
  stage : ∀ i c, Action i c
  /-- New state of each attained branch. -/
  advance : ∀ i c, Index i c (stage i c) → A (i.val+1)
  /-- Physical storage correctness on that branch. -/
  sound : ∀ i c q, Saved i c (stage i c) q (advance i c q)

/-- A stored pack has the tensor, charged length, and concentration of the actual output. -/
def Saved (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (q : Choice (B := B) e view i c s) (x : A (i.val+1)) : Prop :=
  let y := physicalOutput (B := B) e view i c s q
  (∀ a, (view (i.val+1) x).pack.tensor a = y.pack.tensor a) ∧
    (view (i.val+1) x).length = y.length ∧ (view (i.val+1) x).concentration = y.concentration

/-- The finite-height adaptive state machine for physical cuts after input normalization. -/
abbrev Program := StateProgram A k b
  (fun (i : Fin b) (c : Fin k → A i.val) => Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
  (Choice (B := B) e view) (Saved (B := B) e view)

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- Adaptive state transitions enumerate exactly the dense-input crossing choices. -/
noncomputable def system : System k b A where
  choose j hj c := ⟨(F.stage ⟨j,hj⟩ c).Index e,inferInstance,F.advance ⟨j,hj⟩ c⟩

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseMeasurements
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Packing Shortening CombiningStep Epoch SeedIntervals Finset
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- Input measurements on the physical union sorted by public cable rows. -/
structure Measurements (s : Stage m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- The same expected bin population as before reindexing. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Source midpoint attached to each sorted cable. -/
  oldMid : s.input.layout.Edge → SurfaceHost I (d'+1)
  /-- Address attached to each sorted cable. -/
  addr : s.input.layout.Edge → ((I → Deck (d'+1)) × B)
  /-- Total length of the measured, moved, reordered input. -/
  keeps : s.placed.input s.input s.label s.perm = ∑ i, (child i).length
  /-- Actual endpoint hooks in the stable-order allocation fit their own charts. -/
  fits : s.placed.fits s.input s.label s.perm s.orient h ν
  /-- Each sorted address and midpoint describe the actual moved input cable. -/
  midpoint : ∀ c a, s.label c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old (s.input.layout.src c)) ≤
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c))/2
  /-- Every seed retains its own midpoint tile under the direction permutations. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- Coverage by the actual sampled mean before matching. -/
  half : (s.placed.input s.input s.label s.perm / k) / 2 ≤
    matchedLength s.perm (fun a => 2*(s.placed.chart a).radius) mean
  /-- Tile-normalized Euclidean norm of that mean. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input s.input s.label s.perm / k)
  /-- Equation (6.2) for the very same samples on the sorted bin counts. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count s.input.layout s.label a / k - mean a) ≤
      v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (s : Stage m B d' child) (r : PlacedStep m B d' child)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Physical length and concentration on the exact normalized histories. -/
noncomputable def batch : Batch k :=
  F.system.batch (fun j p => (view j p).length) (fun j p => (view j p).concentration)

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Framed Packing PackMotions CombiningStep
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d k n : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (s : Stage m B.Bin d child)
    (ω : Fin k → Hecke.PackSample (lattice 1) elliptic (Cube D) (d+1) n)

theorem projection_levelCast {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

/-- The dense directory preserves the actual positions of old sites. Thus each
retained site uses its original word number, even when its incident cables
have different sorted ordinals in the merged pack. -/
noncomputable def densePublicPlacement (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern (fun t : B.types => t.val.radius) B.chart n) S
      s.input s.label s.perm d s.placed := by
  let r := fun t : B.types => t.val.radius
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) : productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [←hlifts i v,projection_levelCast]
  exact {
    copyMotion := fun v => publicMoveCode r B.chart n ((ω v.1).1,(ω v.1).2.1)
    oldLift := fun v => lifts v.1 v.2
    oldDeck := fun v => deckRep (ω v.1).2.2
    oldType := fun v => hmem v.1 v.2
    moved := fun v => by
      rw [hold]
      change sampleMove (ω v.1) (childSites child v.1 v.2) = _
      rw [←hl,publicMoveCode_perm,publicMoveCode_matrix]
      exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
    code := seedCode r B.chart n
    chartEq := fun a => hchart ▸ (publicPattern_chart r B.chart a).symm
    deck := fun a => deckRep a.1
    projects := fun a z => by rw [hproject]; rfl }

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

/-- The physical site at the indicated end of a cable. -/
def endAt (N : Network D P bits) (e : N.Edge) (b : Bool) : N.Site :=
  if b then N.dst e else N.src e

/-- Active physical cables in the last segment pack. -/
abbrev Wires (p : Pack D P bits R) (ch : p.layout.Edge → Bool) := {e // ch e = true}

variable {L : ℝ}

/-- Physical midpoint population on the last segment pack, including its actual depth. -/
noncomputable def midpointMass {l : ℕ} (hl : 0 < l) (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :=
  tileMass (fun e : Wires p ch => fun k => addressAt l hl
    (surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) k)) (fun e => (p.layout.width e.val : ℝ))

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundPlacedFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round CombiningStep Finset
open scoped Classical

variable {D d : ℕ} {I : Type} [Fintype I] {P : Type} {R : Type*} {bits : P → ℕ} (p : PlacedPack D P bits R I d)

/-- The output midpoints are the quotient midpoints used by the rounding estimate. -/
def canonical : Prop := ∀ e, p.midpoint e = surfaceMidpoint
  (p.site (p.pack.layout.src e)) (p.site (p.pack.layout.dst e))

end Shortening.PlacedPack

namespace Shortening.PlacedStep

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch
variable {D m k d d' : ℕ} {I : Type} [Fintype I] [NeZero D] {P B : Type} [Fintype B] {bits : P → ℕ} {K : Type*} [Field K]
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m)

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledSampleChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- The finite candidate probabilities of the actual uniform speed permutation
and independent Hecke words, in the order of the physical count banks. -/
noncomputable def indexedProbability (j : Fin m) : ℚ :=
  PackedDeckMean.motionProbability (lattice 1) elliptic (index j)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- A public working width depending only on numerical layout bounds. -/
def packWidth (n P k H : ℕ) := Nat.clog 2 ((n+P+k+H+2)^12)

theorem maxCharge_lt (n P k H : ℕ) :
    let N := k*H+H
    let D := P*n
    let L := D*(k*H)+P*(n*N)
    N + L + 3*D*n^2*N^2 + 2*n^2*L*N < (n+P+k+H+2)^12 := by
  let s := n+P+k+H+2
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hn : n ≤ s := by dsimp [s]; omega
  have hp : P ≤ s := by dsimp [s]; omega
  have hk : k+1 ≤ s := by dsimp [s]; omega
  have hh : H ≤ s := by dsimp [s]; omega
  have hN : N ≤ s^2 := by
    simpa [N,Nat.add_mul,pow_two] using Nat.mul_le_mul hk hh
  have hD : D ≤ s^2 := by simpa [D,pow_two] using Nat.mul_le_mul hp hn
  have hL : L ≤ 2*s^4 := by
    have h₁ := Nat.mul_le_mul hD ((Nat.le_add_right (k*H) H).trans hN)
    have h₂ := Nat.mul_le_mul hD hN
    calc
      L = D*(k*H)+D*N := by simp [L,D,Nat.mul_assoc]
      _ ≤ s^2*s^2+s^2*s^2 := Nat.add_le_add h₁ h₂
      _ = 2*s^4 := by rw [← pow_add,two_mul]
  have h₁ : 3*D*n^2*N^2 ≤ 3*s^8 := calc
    _ ≤ 3*s^2*s^2*(s^2)^2 := by gcongr
    _ = _ := by simp only [mul_assoc,← pow_mul,← pow_add]
  have h₂ : 2*n^2*L*N ≤ 4*s^8 := calc
    _ ≤ 2*s^2*(2*s^4)*s^2 := by gcongr
    _ = 4*(s^2*s^4*s^2) := by change _ = (2*2)*(s^2*s^4*s^2); ac_rfl
    _ = 4*s^8 := by rw [← pow_add,← pow_add]
  have h28 := Nat.pow_le_pow_right (show 0 < s by omega) (show 2 ≤ 8 by decide)
  have h48 := Nat.pow_le_pow_right (show 0 < s by omega) (show 4 ≤ 8 by decide)
  have hbase : 10 < s^4 := lt_of_lt_of_le (by decide : 10 < 2^4) (Nat.pow_le_pow_left hs 4)
  calc
    N+L+3*D*n^2*N^2+2*n^2*L*N ≤ 10*s^8 := by
      have hl := Nat.mul_le_mul_left 2 h48
      omega
    _ < s^4*s^8 := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _)
    _ = s^12 := (pow_add s 4 8).symm

/-- The denominator, raw counts, and every scalar in the compiled sequence
fit without truncation at the public width. -/
theorem packWidth_fits (n P k H : ℕ) :
    P < 2^packWidth n P k H ∧ H < 2^packWidth n P k H ∧ packRunWidth n P k H ≤ packWidth n P k H := by
  let s := n+P+k+H+2
  let w := packWidth n P k H
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hp : s^12 ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hbase : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  have hp' : P < 2^w := ((show P < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  have hh : H < 2^w := ((show H < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  refine ⟨hp',hh,?_⟩
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  let M := N+L+3*D*n^2*N^2+2*n^2*L*N
  have hM : M < 2^w := (maxCharge_lt n P k H).trans_le hp
  change M.log2+1 ≤ w
  by_cases hz : M = 0
  · have hw : 0 < w := by
      by_contra! he
      have : w = 0 := by omega
      rw [this,pow_zero] at hp
      omega
    simpa [hz] using (show 1 ≤ w from hw)
  · exact (Nat.log2_lt hz).mpr hM

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- The maximum over the individual input sites of a flat K^b leaf array. -/
noncomputable def maximumLeaf {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A)
    (cost : A → ℝ) := univ.sup' ⟨⟨0,pow_pos hk _⟩,mem_univ _⟩ (fun i => cost (flat i))

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Cover BorderVNP.Cover.Frame
open BorderVNP.Crossing Finset
open scoped Classical

/-- Every positive charged segment has its actual length in the fixed terminal catalog. -/
def FitsCatalog {I : Type} [Fintype I] {D l : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (V : Set (SegmentType I)) (h : ℝ) : Prop :=
  ∀ e : Wires p.pack p.active,
    dist (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) ≤ h ∧
    ∃ v ∈ V, Realizes (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) v.ends

/-- The result of moving one physical terminal pack and returning its vertices to sites.
The site data refer to the identical underlying algebraic pack. -/
structure SiteOutput {I : Type} [Fintype I] {D l : ℕ} {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (d : ℕ) (L A Cout : ℝ) (H : ℕ) where
  /-- Integral addresses and allowed nonlocal moves in the final site pack. -/
  routes : SiteRoutes p.pack I d L
  /-- Actual remaining site width. -/
  width_le : routes.nonlocalWidth ≤ A*p.length
  /-- Actual site incidence concentration. -/
  concentration_le : routes.incidenceConcentration ≤ Cout*p.concentration
  /-- Both modes of the record count under this very same realization. -/
  records_le : ∀ (ex : Bool) (prior payload : p.pack.layout.Site → ℕ) (M : ℕ),
    (∀ t, localRecords p.pack.layout ex prior payload (fun v => productAddress l (p.site v) = t) ≤ M) →
    ∀ t, localRecords p.pack.layout ex prior payload (fun v => reduceMove d (routes.origin v) = t) ≤ H*M

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

/-- Finiteness of the actual recursively nested port list. -/
@[instance_reducible] noncomputable def portFintype {k b : ℕ} {P : Type} [Fintype P] : Fintype (Port k P b) :=
  Fintype.ofEquiv (Fin (k^b) × P) (portEquiv k P b).symm

attribute [local instance] portFintype

/-- A physical starting state generated by exact subdivision of an input site pack. -/
structure InitialSites {I : Type} [Fintype I] {D d : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
    (p : PlacedPack D P bits R I d) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) where
  /-- Original input algebraic pack. -/
  pack : Pack D P bits R
  /-- Site names and allowed moves of every active cable. -/
  routes : SiteRoutes pack I d L
  /-- The stored initial state is exactly its tensor-preserving subdivision. -/
  realizes : p = routes.initialPlacedPack hδ

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

/-- Transporting the depth index retains the same site and move record. -/
def reindexRoutes {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) : SiteRoutes p I z L :=
  he ▸ routes

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSiteHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Histograms attained above this actual tuple of publicly ordered leaves. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- The terminal public state and its site placement, after the actual dense save. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (i : F.Hist flat) :=
  view b ((F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term i))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTerminalMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Nonlocal integer width, calculated from the two tile names of each old cable. -/
noncomputable def terminalScore (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) : ℕ :=
  ∑ e, if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseFitted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive Hecke Packing CombiningStep PackMotions
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

namespace CanonicalPlacement

variable {D : ℕ} [NeZero D] {S T P : Type} [Fintype S] [Fintype T]
    {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {window : Set (HyperbolicHost (Cube D))}
    {rows : ℕ} (r : S → ℝ) (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin rows)
    (data : p.layout.Edge → Option (Segment T S window)) (old : p.layout.Site → Q)
    (project : T → HyperbolicHost (Cube D) → Q)

end CanonicalPlacement

namespace PreparedBins

variable {D m d n k rows : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Carried tags from the actual sampled children, before stable row sorting. -/
noncomputable abbrev publicBin :=
  jointBin (fun i => (child i).pack)
    (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω

/-- Exact type of the installation on the publicly reordered merged pack. -/
abbrev DensePlacement (m : ℕ) := Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
  (CutCircuit.denseBin (raw child).layout slot (B.publicBin child L ω))
  (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))

/-- The physical stage selected by the public motion and the actual stable
input row injection. The permutation ranks the entire merged pack. -/
noncomputable def densePlacedStep (g : B.DensePlacement child L ω slot m) :
    Stage m B.Bin d child where
  rowCount := rows
  slot := slot
  bin := B.publicBin child L ω
  perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart
  positive := fun _ => true
  placed := g

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicStageTrace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
variable {k m d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical (6.2) test for the decoded endpoint labels and the selected
motions, in the exact true finite sample law used by the child count banks. -/
def SampleDeviation (hk : 0 < k) (v : ℝ) : Prop :=
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
    SeedIntervals.count (raw child).layout (B.publicBin child L ω) a / k -
    binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
    v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (slot : (raw child).layout.Edge ↪ Fin rows)

/-- The traced actual step for prescribed labels, samples and public cable
rows. Its bin function and all new slot attachments are those of the
canonical installation on the publicly sorted merged network. -/
structure DenseTrace (s : Stage m B.Bin d child) where
  /-- Canonical placement with endpoint lifts for this sorted interval allocation. -/
  geometry : B.DensePlacement child L ω slot m
  /-- The chosen physical network step is exactly the installation from these data. -/
  realizes : s = B.densePlacedStep child L ω slot geometry
  /-- The old sites are the actual selected whole-pack motions. -/
  moved : geometry.old = movedOld (fun i => (child i).pack) ω (childSites child)
  /-- The fixed chart lookup uses the selected relative bins. -/
  chart : geometry.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart
  /-- Every inserted site uses the canonical tile deck projection. -/
  project : geometry.project = fun a => tileProject a.1

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledAt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch PackMotions Packing Framed Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Canonical order of the sign-vector coordinates used by the selector's address wires. -/
noncomputable abbrev factorEnum (D : ℕ) := (Fintype.equivFin (Cube D)).symm

/-- Canonical order of all permutation and Hecke-word tuples at the given cutoff. -/
noncomputable abbrev candidateEnum (D n : ℕ) :=
  (Fintype.equivFin (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)).symm

/-- The selector's candidate-count input wires. -/
abbrev SelectionTables (n l w k : ℕ) :=
  PackTables B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- The final count bank and the selected flags and keys for all children. -/
abbrev SelectionPins (n l w k : ℕ) :=
  PackTracePins B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- A physical sample trace for one actual table and one literal selector circuit. -/
def PhysicalTrace {n d w k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k))
    (z : B.SelectionTables n (d+1) w k → Bool) (hk : 0 < k) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  let tags := B.tag (d := d+1) (n := n) input (fun i => (child i).active) L.kind L.lift
  ∃ (choice : Fin k → Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (deck : Fin k → Fin (Fintype.card (Cube D)) → Deck (d+1)),
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (choice i,deck i)
    (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
    (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord _ (d+1) (deck i) b) ∧
    (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
      SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ (factorEnum D).symm,b)) ∧
    B.SampleDeviation child L ω hk N

/-- The common positive denominator, gate-size constants and selector specification for
the deviation coefficient fixed at preparation time. -/
def CompiledAt (n N : ℕ) : Prop :=
  ∃ P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
    ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
      ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
        (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
        (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
        ∀ (z : B.SelectionTables n (d+1) w k → Bool) (H : ℕ),
          let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
            L.kind L.lift (factorEnum D) (candidateEnum D n)
          tableCount z = counts → (∀ i j b g, counts i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
          B.PhysicalTrace child L f z hk N

/-- Read the actual physical samples and count bank from a sufficiently wide encoded
table. The width is positive and the frame is the one supplied by the calibrated selector. -/
theorem physical_trace {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ w > 0, ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      ∃ z : B.SelectionTables n (d+1) w k → Bool,
        tableCount z = B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
          L.kind L.lift (factorEnum D) (candidateEnum D n) ∧ B.PhysicalTrace child L f z hk N := by
  obtain ⟨P,C,e,hP,make⟩ := compiled
  let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
    L.kind L.lift (factorEnum D) (candidateEnum D n)
  let cell := fun x : Fin k × _ × B.Bin × _ => counts x.1 x.2.1 x.2.2.1 x.2.2.2
  let H := Finset.univ.sup cell
  have cap i j b g : counts i j b g ≤ H := Finset.le_sup (f := cell) (Finset.mem_univ (i,j,b,g))
  let V := Fintype.card (Cube D → Deck (d+1))
  let w := Cover.AddressCircuit.packWidth V P k H
  obtain ⟨den,room,fits⟩ := packWidth_fits V P k H
  have wp : 0 < w := by
    by_contra! he
    have h0 : w = 0 := Nat.eq_zero_of_le_zero he
    change P < 2^w at den
    rw [h0,pow_zero] at den
    omega
  obtain ⟨f,_,run⟩ := make d k w hd hk den
  let word (i j b g) := (ParseBatchCounts.numberWords w).symm ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  let z : B.SelectionTables n (d+1) w k → Bool := fun x => word x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hz : tableCount z = counts := by
    funext i j b g
    exact ParseBatchCounts.value_encode (w := w) ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  exact ⟨w,wp,f,z,hz,run child L hm z H hz cap fits⟩

/-- Existence of physical samples at the calibrated coefficient, obtained by decoding
the literal selection circuit on the actual population table. -/
theorem physical_choice {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ ω, B.SampleDeviation child L ω hk N := by
  obtain ⟨_,_,_,_,_,j,g,_,_,_,dev⟩ := B.physical_trace compiled hd hk child L hm
  exact ⟨fun i => deckSample (factorEnum D) (candidateEnum D n) (j i,g i),dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Shortening.SeedIntervals
open BorderVNP.Shortening.CombiningStep BorderVNP.Packing
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior record counts installed on the dense histogram's retained and new boxes. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPrior e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => prior v.1 v.2)

/-- Retained private data and term-table uses for the actual selected dense histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPayload e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => payload v.1 v.2)

/-- The dense physical output's actual public or expanded records at a product tile. -/
noncomputable def resultLocalRecords [Fintype P] (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- The uniform record-factor contract for the public-order normalized physical step. -/
def RecordFactor (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1+s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

end PackedHistoryCircuit.Normalized.Stage

namespace Shortening.PreparedBins

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Hecke
open BorderVNP.Packing Framed PackMotions CombiningStep BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSourceReceipts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)
variable {k d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

/-- Evidence on one installed network for the exact source labels, Hecke
samples, and stable row names that produced it. -/
structure DenseReceipt (s : Stage m B.Bin d child) (hk : 0 < k) (H ν u v : ℝ) (C : ℕ) where
  /-- Public motion, old positions and canonical chart of this actual step. -/
  trace : B.DenseTrace child L ω slot s
  /-- Its physical row measurements at the common saving scale. -/
  measure : Stage.Measurements s hk H ν u v
  /-- One bound for all predecessor site payloads and all attained profiles. -/
  records : s.RecordFactor e C
  /-- Every actual output, including its midpoint positions, meets the successor catalog. -/
  closure : ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseTemplates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- Finite geometric constants and motion tables at one publicly sorted stage. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Relative bin names inside one tile. -/
  Bin : Type
  /-- All such names have a fixed finite enumeration. -/
  [finite : Fintype Bin]
  /-- The uniformly valid next list of relative sites. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Hecke word cutoff for this round. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- Bound for the normalized ideal bin mean. -/
  meanFactor : ℝ
  /-- Bound for the chosen whole-pack motion deviation. -/
  motionFactor : ℝ
  /-- Both quantitative coefficients are nonnegative. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize the stage on any actual ordered input, with closure on every histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)), (∀ i, PlacedAt S hCap (child i)) →
    ∀ (rows : ℕ) (slot : (raw child).layout.Edge ↪ Fin rows),
      ∃ s : Stage m Bin d child, s.rowCount = rows ∧ (∀ x, (s.slot x).val = (slot x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν meanFactor motionFactor) ∧
        ∀ q : s.Index e, PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

/-- Ordered sequence of preparations, fixed before the fan-in and absolute level. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  Adaptive.PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- Cover level at stage j, including the final site-rounding drop. -/
def depth (last high j : ℕ) :=
  let word := fun i => (path.pattern i).word
  Adaptive.Levels.level word (high - Adaptive.Levels.totalDrop word last) last j

/-- A sufficient uniform starting depth for all rounds. -/
def threshold (last lastFloor : ℕ) :=
  Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last + (lastFloor + ∑ i, (path.pattern i).floor)

/-- The physical states, each accompanied by its prepared geometric validity. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j) //
    PlacedAt (path.catalog j) hCap p}

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDensePath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

/-- A sparse public cable directory records the entire slot rectangle and the
stable occupied row of every real cable, including zero-width cables. -/
structure CableSlots {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) where
  /-- Total number of rows, including padding. -/
  rows : ℕ
  /-- The occupied row of each real cable. -/
  number : p.layout.Edge ↪ Fin rows

variable {S : Finset (HyperbolicHost I)}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A program on the prepared levels and relative states of this exact path. -/
abbrev ProgramAt (P : Type) (bits : P → ℕ) (k last high : ℕ) :=
  Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTerminalChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing Finset
open scoped Classical

variable {D d : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {L : ℝ} {p : Pack D P bits R}

/-- Candidate move indices that carry the source tile to the destination. -/
noncomputable def alignedIndices (L : ℝ) (d : ℕ) (x y : I → Deck (d+1)) :=
  univ.filter fun j : Fin (Fintype.card (allowedMoves I L)) =>
    y = x * reduceMove d ((Fintype.equivFin (allowedMoves I L)).symm j).val

/-- Canonical physical move names. Congruence levels with colliding candidates
resolve the tie by the fixed list order. -/
def FirstAligned (s : SiteRoutes p I d L) : Prop :=
  ∀ e he, ∀ j ∈ alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e))),
    Fintype.equivFin (allowedMoves I L) (s.step e he) ≤ j

/-- Reselect every active move by its public ordinal. Integral origins, active
flags and both tile histograms retain their original values. -/
noncomputable def firstRoutes (s : SiteRoutes p I d L) : SiteRoutes p I d L := by
  let candidates e := alignedIndices L d (reduceMove d (s.origin (p.layout.src e)))
    (reduceMove d (s.origin (p.layout.dst e)))
  have nonempty e (he : s.active e) : (candidates e).Nonempty := by
    refine ⟨Fintype.equivFin _ (s.step e he),?_⟩
    simpa only [candidates,alignedIndices,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
      using s.aligned e he
  exact { origin := s.origin, active := s.active
          step := fun e he => (Fintype.equivFin _).symm ((candidates e).min' (nonempty e he))
          aligned := fun e he => (mem_filter.mp ((candidates e).min'_mem (nonempty e he))).2 }

end Cover.SiteRoutes

namespace Epoch.Round

open Shortening Shortening.Catalog Cover Cover.Frame Crossing Finset
open scoped Classical

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledSourceTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

/-- A native source stage and its quantitative certificates. The compiled
motion coefficient used by the recurrence is the one actually certified
for the frame's returned samples. -/
structure SourceTemplate (e : PaidIdentity K D m) (h H ν : ℝ) (S : Finset (HyperbolicHost (Cube D))) where
  /-- Signed center and direction tolerance of this finite bin system. -/
  tolerance : ℝ
  /-- Actual finite relative bins and canonical lookup charts. -/
  bins : PreparedBins D S h tolerance
  /-- Prepared sample word length. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- The compiled deck trace is defined at positive output depths. -/
  floor_pos : 0 < floor
  /-- Constant controlling the true mean's Euclidean norm. -/
  mean : ℝ
  /-- Nonnegativity required in the quantitative recurrence. -/
  mean_nonneg : 0 ≤ mean
  /-- The exact radius constant supplied by the native sample circuit. -/
  motion : ℕ
  /-- The uniform per-step factor for both types of site record. -/
  record : ℕ
  /-- Quantified physical circuit guarantee for this very word length and radius. -/
  compiled : PreparedBins.CompiledAt.{u} bins word motion
  /-- Install on the actual decoded labels, selected samples and stable row embedding.
  The returned step determines both measured rows and all outgoing site records. -/
  run_selected : ∀ d ≥ floor, ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*word)), (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : PreparedBins.Labels bins (fun i => (child i).pack) (fun i => (child i).active)
        (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) word)
      (slot : (raw child).layout.Edge ↪ Fin rows), bins.SampleDeviation child L ω hk motion →
      ∃ s : Stage m bins.Bin d child, Nonempty (bins.DenseReceipt e child L ω slot s hk H ν mean motion record)

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- The public source stage supplies a concrete sorted crossing for each
child tuple and row injection. One may alternatively invoke its
`run_selected` with labels and samples read from a shared upstream frame. -/
theorem realize (d : ℕ) (hd : src.floor ≤ d) {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (slot : (raw child).layout.Edge ↪ Fin rows) :
    ∃ (L : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
      (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word)
      (s : Stage m src.bins.Bin d child),
        Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) := by
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hd) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨L,ω,src.run_selected d hd hk child prep L ω slot hdev⟩

/-- Geometric stage view used by the recurrence. Its bin and its successor
catalog are the actual native data of this source template. -/
noncomputable def asTemplate : StageTemplate e (Cube D) h H ν S where
  Bin := src.bins.Bin
  nextSites := src.bins.successorSites src.word e
  word := src.word
  floor := src.floor
  meanFactor := src.mean
  motionFactor := src.motion
  nonneg := ⟨src.mean_nonneg,Nat.cast_nonneg _⟩
  run := by
    intro d hd k hk P bits child prep rows slot
    obtain ⟨L,ω,s,⟨receipt⟩⟩ := src.realize d hd hk child prep slot
    refine ⟨s,?_,?_,⟨receipt.measure⟩,receipt.closure⟩
    · rw [receipt.trace.realizes]; rfl
    · intro c; rw [receipt.trace.realizes]; rfl

end SourceTemplate

/-- Source path retaining all true bin, motion frame and record interfaces. -/
abbrev SourcePath (b : ℕ) (e : PaidIdentity K D m) (h H ν : ℝ) :=
  Adaptive.PreparedPath b (SourceTemplate e h H ν) (fun _ src => src.bins.successorSites src.word e)

/-- Projecting the path into its geometric recurrence view retains exactly
the source bins and public samples at each index. -/
noncomputable def SourcePath.asPath {b : ℕ} (path : SourcePath b e h H ν) :
    StagePath b e (Cube D) h H ν :=
  ⟨path.catalog,fun i => (path.pattern i).asTemplate,path.next⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSourceSelectedPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- Publicly decoded endpoint labels and the selected sample for every
child, with the deviation certificate supplied by the sample frame. -/
structure Selection (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (hk : 0 < k) where
  /-- The common label bank determined from the actual old endpoints. -/
  labels : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
    (PreparedBins.childSites child)
  /-- Frame-selected word, factor permutation and posttranslation of each child. -/
  sample : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word
  /-- The true finite sample law gives this deviation for those exact labels. -/
  bound : src.bins.SampleDeviation child labels sample hk src.motion

/-- The very same public selection at an arithmetically equal scheduled
input level. Eliminating the level equality recovers the literal labels
and samples without any address permutation. -/
def SelectionAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) : Type := by
  subst old
  exact src.Selection child hk

/-- The physical receipt of a prescribed selection and row directory at
the scheduled input level. -/
def ReceiptAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child))
    (s : Stage m src.bins.Bin d child) : Prop := by
  subst old
  let selected : src.Selection child hk := sel
  exact Nonempty (src.bins.DenseReceipt e child selected.labels selected.sample dir.number s hk H ν
    src.mean src.motion src.record)

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ)

/-- Arithmetic depth agreement between the schedule and the source motion table. -/
theorem stepDepth (i : Fin b) :
    p.asPath.depth last high i.val = p.asPath.depth last high (i.val+1) + 2*(p.pattern i).word :=
  Adaptive.Levels.step_depth (fun j => (p.pattern j).word) _ _ i

variable (before : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
    CableSlots (raw fun j => (c j).val))
variable (after : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack)

end SourcePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual public destination row numbers and dense stored result at every histogram. -/
structure SaveNames where
  /-- Length of the actual public destination cable directory. -/
  capacity : ∀ (i : Fin b) (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Distinct actual physical cables have distinct directory rows. -/
  number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    ((F.stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q)
  /-- The saved physical state is precisely the sewn output reordered by these rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    view (i.val+1) (F.advance i c q) = ((F.stage i c).result e q).dense (number i c q)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed constants and finite public tables before any absolute level or input pack is chosen. -/
structure SiteSchedule where
  /-- Site move budget at both epoch boundaries. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- All of the fixed routing generators fit the public move budget. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Common short scale of geodesic subdivision. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  /-- Radius used to prove the crossing saving. -/
  saving : ℝ
  /-- Relative endpoint tolerance used to prove the crossing saving. -/
  tolerance : ℝ
  /-- Number of physical combining rounds in the epoch. -/
  rounds : ℕ
  rounds_pos : 0 < rounds
  /-- Number of input packs at each combining node. -/
  fanIn : ℕ
  fanIn_two : 2 ≤ fanIn
  /-- Each finite bin system with the actual native selector and its calibrated deviation. -/
  source : SourcePath rounds e radius saving tolerance
  initial_catalog : source.catalog 0 = SiteRoutes.startingSites (Cube D) budget radius
  /-- Fixed word length reserved for the last site motion. -/
  last : ℕ
  /-- Number of candidate one-factor final motions. -/
  motions : ℕ
  /-- The final one-factor motion table. -/
  matrix : Fin motions → SL
  clears : ∀ i, Clears (matrix i) last
  hasMotion : Nonempty (Cube D → Fin motions)
  /-- Final local record multiplier. -/
  finalCap : ℕ
  /-- Coefficient converting geodesic length to final site width. -/
  finalWidth : ℝ
  /-- Coefficient converting geodesic midpoint concentration to site incidence. -/
  finalConcentration : ℝ
  /-- Minimal output offset for all preparations. -/
  floor : ℕ
  /-- Site incidence weight. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- Additive coefficient per tile in the input cover. -/
  error : ℝ
  error_pos : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- Positive number of packs at each combining node. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.fanIn_two

/-- Complete congruence level drop, including the final motion. -/
def drop := Levels.totalDrop (fun i => (S.source.pattern i).word) S.last

/-- Starting level when the final stored site routes use offset d+1. -/
def high (d : ℕ) := d+1+S.drop

/-- Scheduled level of stage j in this actual epoch. -/
noncomputable def level (d j : ℕ) := S.source.asPath.depth S.last (S.high d) j

/-- The last site rounding operates at the exact required congruence level. -/
theorem finish_level (d : ℕ) : S.level d S.rounds+1 = d+2+2*S.last := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last S.rounds+1 = _
  rw [Levels.finish]
  unfold high; omega

/-- Publicly tracked admissible states on the chosen sequence of levels. -/
abbrev State (d : ℕ) (P : Type) (bits : P → ℕ) (j : ℕ) :=
  S.source.asPath.State P bits S.fanIn S.last (S.high d) j

/-- The input row request at each actual child tuple. -/
abbrev InputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), CableSlots (raw fun j => (c j).val)

/-- The requested public storage rows at each particular attained profile. -/
abbrev OutputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val)
    (s : Stage m (S.source.pattern i).bins.Bin (S.level d (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack

/-- The actual decoded integral labels and the selected compiled whole-pack samples. -/
abbrev Selections (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val),
    (S.source.pattern i).SelectionAt (S.source.stepDepth S.last (S.high d) i) (fun j => (c j).val) S.positiveFanIn

/-- Apply one particular product motion to each site of a terminal pack. -/
noncomputable def terminalMove {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) (v : p.pack.layout.Site) :=
  productMotion (d+2) (Equiv.refl _) (fun i => S.clears (σ i)) (levelCast (S.finish_level d) (p.site v))

/-- The final publicly scored choice has no larger rounded width than any candidate. -/
def Minimizes {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) : Prop :=
  ∀ τ, terminalScore p.pack (S.terminalMove p σ) p.active ≤ terminalScore p.pack (S.terminalMove p τ) p.active

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

/-- The installed normalized program on prescribed physical input rows, storage
rows and compiled sample selections. All measurements use this one program. -/
structure SiteMachine (d : ℕ) (P : Type) (bits : P → ℕ) where
  /-- Sparse input rows actually used by the sorted allocator. -/
  before : S.InputRows d P bits
  /-- Sparse rows used when each output is stored. -/
  after : S.OutputRows d P bits
  /-- Labels and samples actually requested by the public computation. -/
  select : S.Selections d P bits
  /-- Actual adaptive program on those specific inputs and output profiles. -/
  F : S.source.asPath.ProgramAt P bits S.fanIn S.last (S.high d)
  names : ∀ i c, (F.stage i c).rowCount = (before i c).rows ∧
    ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val
  measured : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
    (S.source.pattern i).mean (S.source.pattern i).motion)
  receipt : ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), (S.source.pattern i).ReceiptAt (S.source.stepDepth S.last (S.high d) i)
    (fun j => (c j).val) S.positiveFanIn (select i c) (before i c) (F.stage i c)
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  stored : ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number)

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

end SiteMachine

/-- One full normalized execution, including the particular minimizing terminal
motion, the true origin addresses, and the retained charged slots. -/
structure SiteExecution [Fintype P] (M : SiteMachine S d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) where
  /-- Actual subdivided leaf states, in row-major order. -/
  flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0
  /-- Original site pack and equality subdivision at every leaf. -/
  initialSites : ∀ i, InitialSites (flat i).val S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The public terminal selector in each true histogram. -/
  selected : M.F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ i, S.Minimizes (M.F.terminal flat i) (selected i)
  /-- Actual site routes and bounds on every attained terminal network. -/
  out : ∀ i : M.F.Hist flat, SiteOutput (M.F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (M.F.terminal flat i) (selected i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := M.F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (route j).potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : M.F.Hist flat, (flattenPack S.rounds (M.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedSiteExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (d : ℕ)

namespace SiteSchedule

/-- The absolute starting level and every source cutoff permit the actual
compiled preparation. -/
def FitsLevels : Prop :=
  S.level d 0 = S.high d ∧ ∀ i : Fin S.rounds, (S.source.pattern i).floor ≤ S.level d (i.val+1)

/-- The input subdivision, with its original routes, values and potentials,
is available for any choice of incoming public site networks. -/
def HasLeaves : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ f : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
    ∃ init : ∀ i, InitialSites (f i).val S.budget S.radius_pos,
      (∀ i, (init i).pack = input i) ∧ (∀ i, (init i).routes.potential S.weight = (route i).potential S.weight) ∧
      ∀ i, HEq (init i).routes (route i)

/-- The complete data of any public state are accessible to the program,
whose geometry is read through this projection. -/
abbrev GeometricView (P : Type) (bits : P → ℕ) (states : ℕ → Type u) :=
  ∀ j, states j → PlacedPack D (Port S.fanIn P j) (width bits S.fanIn j) K (Cube D) (S.level d j)

/-- The normalized program whose branching depends on the actual enriched
child data and saves its corresponding state on each individual branch. -/
abbrev EnrichedProgram {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    (view : S.GeometricView d P bits states) := Program (B := fun i => (S.source.pattern i).bins.Bin) e view

variable {S d} {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (σ : F.Hist flat → Cube D → Fin S.motions)

/-- The final sites at the prescribed motion, with exact retained addresses,
charged slots, integral moves, potential and free-label tensor. -/
structure EnrichedOutput [Fintype P] where
  /-- Routes assigned to each actual enriched terminal state. -/
  out : ∀ i, SiteOutput (F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (F.terminal flat i) (σ i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (initial j).routes.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks (fun j => (initial j).pack)).tensor x =
    ∑ i : F.Hist flat, (flattenPack S.rounds (F.terminal flat i).pack).tensor x

/-- The same fixed calibration works for every richer representation whose
actual stages satisfy the physical measurements and whose public saves
use their actual cable directories. -/
def RunsEnriched (S : SiteSchedule e) (d : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (view : S.GeometricView d P bits states)
    (F : S.EnrichedProgram d view),
    (∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a)) →
    (∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) →
    F.SaveNames →
    ∀ (flat : Fin (S.fanIn^S.rounds) → states 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
      (σ : F.Hist flat → Cube D → Fin S.motions), (∀ i, S.Minimizes (F.terminal flat i) (σ i)) →
      Nonempty (EnrichedOutput F flat initial σ)

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end


