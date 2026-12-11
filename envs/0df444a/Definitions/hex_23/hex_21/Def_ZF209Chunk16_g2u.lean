-- Prove2me | Definitions.hex_23.hex_21.Def_ZF209Chunk16_g2u
-- name    : ZF209Chunk16_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:10:00.578343+00:00
-- url     : https://prove2.me/theorems/2321b838-5fa0-5faf-8e8c-411dcffe6e92
-- title:
--   ZF209Chunk16_g2u
-- statement:
--   ZF209Chunk16_g2u is a chunk in the ZF209 development, following the published ZF209Chunk15_g2u chunk. It continues the ZF209 argument, importing only that published predecessor chunk.

module

public import Definitions.hex_2e.hex_f6.Def_ZF209Chunk15_g2u
public import Std

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: GraphPrimitiveRecursion (from ProofSources/GraphPrimitiveRecursion.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Unique-output totality for an explicit arithmetic graph in a model. -/
def GraphTotalIn {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) : Prop :=
 ∀ v : Fin n → M, ∃! z : M, φ.val.Evalb (z :> v)

noncomputable def graphValue {n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (h : GraphTotalIn (M := M) φ) (v : Fin n → M) : M := Classical.choose! (h v)

lemma graphValue_spec {n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (h : GraphTotalIn (M := M) φ) (z : M) (v : Fin n → M) :
 φ.val.Evalb (z :> v) ↔ z=graphValue φ h v := by
 simp only [graphValue,Classical.choose!_eq_iff_right]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: SourceSyntax (from ProofSources/SourceSyntax.lean) -/
section
namespace ZFR
inductive Formula where
 | bot : Formula
 | mem : Nat → Nat → Formula
 | eq : Nat → Nat → Formula
 | and : Formula → Formula → Formula
 | or : Formula → Formula → Formula
 | imp : Formula → Formula → Formula
 | all : Formula → Formula
 | ex : Formula → Formula
 deriving DecidableEq, Repr

def lift (σ : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => σ n + 1
@[simp] theorem lift_zero (σ : Nat → Nat) : lift σ 0 = 0 := rfl
@[simp] theorem lift_succ (σ : Nat → Nat) (n : Nat) : lift σ (n+1) = σ n+1 := rfl

def rename (σ : Nat → Nat) : Formula → Formula
 | .bot => .bot
 | .mem i j => .mem (σ i) (σ j)
 | .eq i j => .eq (σ i) (σ j)
 | .and a b => .and (rename σ a) (rename σ b)
 | .or a b => .or (rename σ a) (rename σ b)
 | .imp a b => .imp (rename σ a) (rename σ b)
 | .all a => .all (rename (lift σ) a)
 | .ex a => .ex (rename (lift σ) a)

theorem lift_comp (σ τ : Nat → Nat) : lift (σ ∘ τ) = lift σ ∘ lift τ := by
 funext n; cases n <;> rfl
@[simp] theorem lift_id : lift id = id := by funext n; cases n <;> rfl

theorem rename_comp (σ τ : Nat → Nat) (a : Formula) :
 rename σ (rename τ a) = rename (σ ∘ τ) a := by
 induction a generalizing σ τ with
 | bot => rfl
 | mem i j => rfl
 | eq i j => rfl
 | and a b ia ib => simp only [rename, ia, ib]
 | or a b ia ib => simp only [rename, ia, ib]
 | imp a b ia ib => simp only [rename, ia, ib]
 | all a ih => simp only [rename, ih, lift_comp]
 | ex a ih => simp only [rename, ih, lift_comp]
@[simp] theorem rename_id (a : Formula) : rename id a = a := by
 induction a with
 | bot => rfl
 | mem i j => rfl
 | eq i j => rfl
 | and a b ia ib => simp only [rename, ia, ib]
 | or a b ia ib => simp only [rename, ia, ib]
 | imp a b ia ib => simp only [rename, ia, ib]
 | all a ih => simp only [rename, lift_id, ih]
 | ex a ih => simp only [rename, lift_id, ih]

def shift (a : Formula) := rename Nat.succ a

def substMap (t : Nat) : Nat → Nat
 | 0 => t
 | n+1 => n

def subst (t : Nat) (a : Formula) := rename (substMap t) a

theorem rename_shift (σ : Nat → Nat) (a : Formula) :
 rename (lift σ) (shift a) = shift (rename σ a) := by
 simp only [shift, rename_comp]
 rfl

theorem rename_subst (σ : Nat → Nat) (t : Nat) (a : Formula) :
 rename σ (subst t a) = subst (σ t) (rename (lift σ) a) := by
 simp only [subst, rename_comp]
 congr 1
 funext n; cases n <;> rfl

end ZFR
end

section
/-! unit: SourceND (from ProofSources/SourceND.lean) -/
section
namespace ZFR
abbrev Context := List Formula

def ContextSub (Γ Δ : Context) : Prop := ∀ a, a ∈ Γ → a ∈ Δ
inductive Row where
 | seq : Context → Formula → Row
 | branches : Context → Formula → Formula → Formula → Row
 deriving DecidableEq, Repr

def renameContext (σ : Nat → Nat) (Γ : Context) := Γ.map (rename σ)
def shiftContext (Γ : Context) := Γ.map shift
def renameRow (σ : Nat → Nat) : Row → Row
 | .seq Γ a => .seq (renameContext σ Γ) (rename σ a)
 | .branches Γ a b c => .branches (renameContext σ Γ) (rename σ a) (rename σ b) (rename σ c)

theorem renameContext_shift (σ : Nat → Nat) (Γ : Context) :
 renameContext (lift σ) (shiftContext Γ) = shiftContext (renameContext σ Γ) := by
 simp only [renameContext, shiftContext, List.map_map]
 apply List.map_congr_left
 intro a _; exact rename_shift σ a

theorem contextSub_rename (σ : Nat → Nat) {Γ Δ : Context} (h : ContextSub Γ Δ) :
 ContextSub (renameContext σ Γ) (renameContext σ Δ) := by
 intro a ha
 obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
 exact List.mem_map.mpr ⟨b, h b hb, rfl⟩

inductive ND : Row → Prop where
 | ctx {Γ a} : a ∈ Γ → ND (.seq Γ a)
 | pc (Γ a b) : ND (.seq Γ (.imp (.imp (.imp a b) a) a))
 | ii {Γ a b} : ND (.seq (a :: Γ) b) → ND (.seq Γ (.imp a b))
 | ie {Γ a b} : ND (.seq Γ (.imp a b)) → ND (.seq Γ a) → ND (.seq Γ b)
 | exp {Γ a} : ND (.seq Γ .bot) → ND (.seq Γ a)
 | ci {Γ a b} : ND (.seq Γ a) → ND (.seq Γ b) → ND (.seq Γ (.and a b))
 | ce1 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ a)
 | ce2 {Γ a b} : ND (.seq Γ (.and a b)) → ND (.seq Γ b)
 | di1 {Γ a b} : ND (.seq Γ a) → ND (.seq Γ (.or a b))
 | di2 {Γ a b} : ND (.seq Γ b) → ND (.seq Γ (.or a b))
 | branchPair {Γ a b c} : ND (.seq (a :: Γ) c) → ND (.seq (b :: Γ) c) → ND (.branches Γ a b c)
 | de {Γ a b c} : ND (.seq Γ (.or a b)) → ND (.branches Γ a b c) → ND (.seq Γ c)
 | wk {Γ Δ a} : ContextSub Γ Δ → ND (.seq Γ a) → ND (.seq Δ a)
 | allI {Γ a} : ND (.seq (shiftContext Γ) a) → ND (.seq Γ (.all a))
 | allE {Γ a} (t : Nat) : ND (.seq Γ (.all a)) → ND (.seq Γ (subst t a))
 | exI {Γ a} (t : Nat) : ND (.seq Γ (subst t a)) → ND (.seq Γ (.ex a))
 | exE {Γ a c} : ND (.seq Γ (.ex a)) → ND (.seq (a :: shiftContext Γ) (shift c)) → ND (.seq Γ c)

theorem ND.rename {r : Row} (h : ND r) (σ : Nat → Nat) : ND (renameRow σ r) := by
 induction h generalizing σ with
 | ctx hm => exact ND.ctx (List.mem_map.mpr ⟨_, hm, rfl⟩)
 | pc Γ a b => exact ND.pc _ _ _
 | ii h ih => exact ND.ii (ih σ)
 | ie h1 h2 ih1 ih2 => exact ND.ie (ih1 σ) (ih2 σ)
 | exp h ih => exact ND.exp (ih σ)
 | ci h1 h2 ih1 ih2 => exact ND.ci (ih1 σ) (ih2 σ)
 | ce1 h ih => exact ND.ce1 (ih σ)
 | ce2 h ih => exact ND.ce2 (ih σ)
 | di1 h ih => exact ND.di1 (ih σ)
 | di2 h ih => exact ND.di2 (ih σ)
 | branchPair h1 h2 ih1 ih2 => exact ND.branchPair (ih1 σ) (ih2 σ)
 | de h1 h2 ih1 ih2 => exact ND.de (ih1 σ) (ih2 σ)
 | wk hs h ih => exact ND.wk (contextSub_rename σ hs) (ih σ)
 | allI h ih =>
   apply ND.allI
   have hx := ih (lift σ)
   simpa only [renameRow, renameContext_shift] using hx
 | allE t h ih =>
   have hx := ND.allE (σ t) (ih σ)
   simpa only [renameRow, rename, rename_subst] using hx
 | exI t h ih =>
   apply ND.exI (σ t)
   have hx := ih σ
   simpa only [renameRow, rename_subst] using hx
 | exE h1 h2 ih1 ih2 =>
   apply ND.exE (ih1 σ)
   have hx := ih2 (lift σ)
   change ND (.seq (ZFR.rename (lift σ) _ :: renameContext (lift σ) (shiftContext _)) (ZFR.rename (lift σ) (shift _))) at hx
   simpa only [renameContext_shift, rename_shift] using hx

end ZFR
end

section
/-! unit: SourceTrace (from ProofSources/SourceTrace.lean) -/
section
namespace ZFR
inductive Base : Row → Prop where
 | ctx {Γ a} : a ∈ Γ → Base (.seq Γ a)
 | pc (Γ a b) : Base (.seq Γ (.imp (.imp (.imp a b) a) a))
inductive Unary : Row → Row → Prop where
 | ii (Γ a b) : Unary (.seq (a::Γ) b) (.seq Γ (.imp a b))
 | exp (Γ a) : Unary (.seq Γ .bot) (.seq Γ a)
 | ce1 (Γ a b) : Unary (.seq Γ (.and a b)) (.seq Γ a)
 | ce2 (Γ a b) : Unary (.seq Γ (.and a b)) (.seq Γ b)
 | di1 (Γ a b) : Unary (.seq Γ a) (.seq Γ (.or a b))
 | di2 (Γ a b) : Unary (.seq Γ b) (.seq Γ (.or a b))
 | wk {Γ Δ} (a) : ContextSub Γ Δ → Unary (.seq Γ a) (.seq Δ a)
 | allI (Γ a) : Unary (.seq (shiftContext Γ) a) (.seq Γ (.all a))
 | allE (Γ a t) : Unary (.seq Γ (.all a)) (.seq Γ (subst t a))
 | exI (Γ a t) : Unary (.seq Γ (subst t a)) (.seq Γ (.ex a))
inductive Binary : Row → Row → Row → Prop where
 | ie (Γ a b) : Binary (.seq Γ (.imp a b)) (.seq Γ a) (.seq Γ b)
 | ci (Γ a b) : Binary (.seq Γ a) (.seq Γ b) (.seq Γ (.and a b))
 | branchPair (Γ a b c) : Binary (.seq (a::Γ) c) (.seq (b::Γ) c) (.branches Γ a b c)
 | de (Γ a b c) : Binary (.seq Γ (.or a b)) (.branches Γ a b c) (.seq Γ c)
 | exE (Γ a c) : Binary (.seq Γ (.ex a)) (.seq (a::shiftContext Γ) (shift c)) (.seq Γ c)

def Rule (r : Row) (xs : List Row) : Prop :=
 Base r ∨ (∃ p, p ∈ xs ∧ Unary p r) ∨ ∃ p q, p ∈ xs ∧ q ∈ xs ∧ Binary p q r
inductive Trace : List Row → Prop where
 | nil : Trace []
 | cons {r xs} : Rule r xs → Trace xs → Trace (r::xs)

theorem Rule.mono {r xs ys} (h : Rule r xs) (sub : ∀ a, a ∈ xs → a ∈ ys) : Rule r ys := by
 rcases h with hb | ⟨p,hp,hu⟩ | ⟨p,q,hp,hq,hb⟩
 · exact Or.inl hb
 · exact Or.inr (Or.inl ⟨p, sub p hp, hu⟩)
 · exact Or.inr (Or.inr ⟨p,q,sub p hp,sub q hq,hb⟩)

theorem Trace.append {xs ys} (h : Trace xs) (hy : Trace ys) : Trace (xs++ys) := by
 induction h with
 | nil => exact hy
 | cons hr ht ih =>
   exact Trace.cons (hr.mono (fun a ha => List.mem_append_left ys ha)) ih

theorem Base.sound {r} (h : Base r) : ND r := by
 cases h with
 | ctx hm => exact ND.ctx hm
 | pc Γ a b => exact ND.pc Γ a b

theorem Unary.sound {p r} (h : Unary p r) (hp : ND p) : ND r := by
 cases h with
 | ii => exact ND.ii hp
 | exp => exact ND.exp hp
 | ce1 => exact ND.ce1 hp
 | ce2 => exact ND.ce2 hp
 | di1 => exact ND.di1 hp
 | di2 => exact ND.di2 hp
 | wk a hs => exact ND.wk hs hp
 | allI => exact ND.allI hp
 | allE Γ a t => exact ND.allE t hp
 | exI Γ a t => exact ND.exI t hp

theorem Binary.sound {p q r} (h : Binary p q r) (hp : ND p) (hq : ND q) : ND r := by
 cases h with
 | ie => exact ND.ie hp hq
 | ci => exact ND.ci hp hq
 | branchPair => exact ND.branchPair hp hq
 | de => exact ND.de hp hq
 | exE => exact ND.exE hp hq

theorem Trace.sound {xs} (h : Trace xs) : ∀ r, r ∈ xs → ND r := by
 induction h with
 | nil => simp
 | @cons r xs hr ht ih =>
   intro a ha
   rcases List.mem_cons.mp ha with he | hm
   · subst a
     rcases hr with hb | ⟨p,hp,hu⟩ | ⟨p,q,hp,hq,hb⟩
     · exact hb.sound
     · exact hu.sound (ih p hp)
     · exact hb.sound (ih p hp) (ih q hq)
   · exact ih a hm

def HasTrace (r : Row) : Prop := ∃ xs, Trace xs ∧ r ∈ xs

theorem Base.hasTrace {r} (h : Base r) : HasTrace r :=
 ⟨[r], Trace.cons (Or.inl h) Trace.nil, List.mem_cons_self⟩

theorem Unary.hasTrace {p r} (h : Unary p r) (hp : HasTrace p) : HasTrace r := by
 obtain ⟨xs,hx,hm⟩ := hp
 exact ⟨r::xs, Trace.cons (Or.inr (Or.inl ⟨p,hm,h⟩)) hx, List.mem_cons_self⟩

theorem Binary.hasTrace {p q r} (h : Binary p q r) (hp : HasTrace p) (hq : HasTrace q) : HasTrace r := by
 obtain ⟨xs,hx,hm⟩ := hp
 obtain ⟨ys,hy,hn⟩ := hq
 exact ⟨r::(xs++ys), Trace.cons (Or.inr (Or.inr ⟨p,q,
   List.mem_append_left ys hm,List.mem_append_right xs hn,h⟩)) (hx.append hy), List.mem_cons_self⟩

theorem ND.hasTrace {r} (h : ND r) : HasTrace r := by
 induction h with
 | ctx hm => exact (Base.ctx hm).hasTrace
 | pc Γ a b => exact (Base.pc Γ a b).hasTrace
 | ii h ih => exact (Unary.ii ..).hasTrace ih
 | ie h1 h2 ih1 ih2 => exact (Binary.ie ..).hasTrace ih1 ih2
 | exp h ih => exact (Unary.exp ..).hasTrace ih
 | ci h1 h2 ih1 ih2 => exact (Binary.ci ..).hasTrace ih1 ih2
 | ce1 h ih => exact (Unary.ce1 ..).hasTrace ih
 | ce2 h ih => exact (Unary.ce2 ..).hasTrace ih
 | di1 h ih => exact (Unary.di1 ..).hasTrace ih
 | di2 h ih => exact (Unary.di2 ..).hasTrace ih
 | branchPair h1 h2 ih1 ih2 => exact (Binary.branchPair ..).hasTrace ih1 ih2
 | de h1 h2 ih1 ih2 => exact (Binary.de ..).hasTrace ih1 ih2
 | wk hs h ih => exact (Unary.wk _ hs).hasTrace ih
 | allI h ih => exact (Unary.allI ..).hasTrace ih
 | allE t h ih => exact (Unary.allE _ _ t).hasTrace ih
 | exI t h ih => exact (Unary.exI _ _ t).hasTrace ih
 | exE h1 h2 ih1 ih2 => exact (Binary.exE ..).hasTrace ih1 ih2

end ZFR
end

section
/-! unit: SemanticBasics (from ProofSources/SemanticBasics.lean) -/
section
namespace C209Soundness
universe u
variable {α : Type u}
abbrev Assignment (α : Type u) := Nat → α
def update (s : Assignment α) (i : Nat) (x : α) : Assignment α :=
  fun j => if j = i then x else s j

theorem update_same (s : Assignment α) (i : Nat) (x y : α) :
    update (update s i x) i y = update s i y := by
  funext j
  by_cases h : j = i <;> simp [update, h]

theorem update_restore (s : Assignment α) (i : Nat) : update s i (s i) = s := by
  funext j
  by_cases h : j = i
  · subst j; simp [update]
  · simp [update, h]

theorem update_commute (s : Assignment α) (i j : Nat) (h : i ≠ j) (x y : α) :
    update (update s i x) j y = update (update s j y) i x := by
  funext k
  by_cases hi : k = i
  · subst k; simp [update, h]
  · by_cases hj : k = j
    · subst k; simp [update, hi]
    · simp [update, hi, hj]

def All (i : Nat) (P : Assignment α → Prop) (s : Assignment α) : Prop :=
  ∀ x, P (update s i x)

theorem head1_sound (i : Nat) (P Q : Assignment α → Prop) (s : Assignment α) :
    All i P s → All i (fun t => P t → Q t) s → All i Q s := by
  intro hp hpq x
  exact hpq x (hp x)

theorem head2_sound (d h : Nat) (s : Assignment α) :
    ¬ All d (fun t => ¬ t h = t d) s := by
  intro hn
  apply hn (s h)
  by_cases hd : h = d
  · subst h; rfl
  · simp [update, hd]

theorem head3_sound (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    s h = s d → mem (s a) (s h) → mem (s a) (s d) := by
  intro he hm
  exact he ▸ hm

theorem head4_sound (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    mem (s h) (s d) → s h = s a → mem (s a) (s d) := by
  intro hm he
  exact he ▸ hm

theorem head5_sound (a d : Nat) (P : Assignment α → Prop) (s : Assignment α) :
    All d (All a P) s → All a (All d P) s := by
  intro hp
  by_cases h : a = d
  · subst a; exact hp
  · intro x y
    have hh := hp y x
    rw [update_commute s d a (Ne.symm h) y x] at hh
    exact hh

theorem head6_sound (d : Nat) (P : Assignment α → Prop) (s : Assignment α) :
    (¬ All d (fun t => ¬ All d P t) s) → P s := by
  intro hn
  apply Classical.byContradiction
  intro hp
  apply hn
  intro x hall
  have h := hall (s d)
  rw [update_same, update_restore] at h
  exact hp h

theorem rho8_sound (A D H U : Prop) :
    ((H → U) → D) → (D → H) → A → H := by
  intro h hd _
  apply Classical.byContradiction
  intro hn
  have hu : H → U := fun hH => False.elim (hn hH)
  exact hn (hd (h hu))

end C209Soundness
end

section
/-! unit: NumericCoding (from ProofSources/NumericCoding.lean) -/
section
namespace C209Soundness

def cantor (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

theorem triangular_ge (s : Nat) : s ≤ s * (s + 1) / 2 := by
  by_cases h : s = 0
  · subst s; simp
  · have hs : 2 ≤ s + 1 := by omega
    have hm := Nat.mul_le_mul_left s hs
    have hd := Nat.div_le_div_right hm (c := 2)
    have he : s * 2 / 2 = s := by omega
    omega

theorem cantor_ge_left (a b : Nat) : a ≤ cantor a b := by
  have h := triangular_ge (a + b)
  unfold cantor
  omega

theorem cantor_ge_right (a b : Nat) : b ≤ cantor a b := by
  unfold cantor
  omega

inductive Formula where
  | truth : Formula
  | imp : Formula → Formula → Formula
  | mem : Nat → Nat → Formula
  | all : Nat → Formula → Formula
  | eq : Nat → Nat → Formula

def Formula.code : Formula → Nat
  | .truth => 0
  | .imp p q => 4 * cantor p.code q.code
  | .mem i j => 4 * cantor i j + 1
  | .all i p => 4 * cantor p.code i + 2
  | .eq i j => 4 * cantor i j + 3

def Formula.LabelsLT : Formula → Nat → Prop
  | .truth, _ => True
  | .imp p q, n => p.LabelsLT n ∧ q.LabelsLT n
  | .mem i j, n => i < n ∧ j < n
  | .all i p, n => i < n ∧ p.LabelsLT n
  | .eq i j, n => i < n ∧ j < n

theorem Formula.labels_mono (p : Formula) {n m : Nat} (h : n ≤ m)
    (hp : p.LabelsLT n) : p.LabelsLT m := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩
  | mem i j => exact ⟨Nat.lt_of_lt_of_le hp.1 h, Nat.lt_of_lt_of_le hp.2 h⟩
  | all i p ih => exact ⟨Nat.lt_of_lt_of_le hp.1 h, ih hp.2⟩
  | eq i j => exact ⟨Nat.lt_of_lt_of_le hp.1 h, Nat.lt_of_lt_of_le hp.2 h⟩

theorem Formula.labels_below_code (p : Formula) : p.LabelsLT p.code := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq =>
      have hp := cantor_ge_left p.code q.code
      have hq := cantor_ge_right p.code q.code
      exact ⟨p.labels_mono (by simp only [Formula.code]; omega) ihp,
        q.labels_mono (by simp only [Formula.code]; omega) ihq⟩
  | mem i j =>
      have hi := cantor_ge_left i j
      have hj := cantor_ge_right i j
      simp only [Formula.LabelsLT, Formula.code]
      omega
  | all i p ih =>
      have hi := cantor_ge_right p.code i
      have hp := cantor_ge_left p.code i
      exact ⟨by simp only [Formula.code]; omega,
        p.labels_mono (by simp only [Formula.code]; omega) ih⟩
  | eq i j =>
      have hi := cantor_ge_left i j
      have hj := cantor_ge_right i j
      simp only [Formula.LabelsLT, Formula.code]
      omega

def Formula.Fresh : Formula → Nat → Prop
  | .truth, _ => True
  | .imp p q, x => p.Fresh x ∧ q.Fresh x
  | .mem i j, x => i ≠ x ∧ j ≠ x
  | .all i p, x => i ≠ x ∧ p.Fresh x
  | .eq i j, x => i ≠ x ∧ j ≠ x

theorem Formula.labels_fresh (p : Formula) (x : Nat) (h : p.LabelsLT x) : p.Fresh x := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | mem i j => exact ⟨Nat.ne_of_lt h.1, Nat.ne_of_lt h.2⟩
  | all i p ih => exact ⟨Nat.ne_of_lt h.1, ih h.2⟩
  | eq i j => exact ⟨Nat.ne_of_lt h.1, Nat.ne_of_lt h.2⟩

theorem Formula.self_fresh (p : Formula) : p.Fresh p.code :=
  p.labels_fresh p.code p.labels_below_code

universe u
variable {α : Type u}
def Formula.eval (mem : α → α → Prop) : Formula → Assignment α → Prop
  | .truth, _ => True
  | .imp p q, s => p.eval mem s → q.eval mem s
  | .mem i j, s => mem (s i) (s j)
  | .all i p, s => ∀ v, p.eval mem (update s i v)
  | .eq i j, s => s i = s j

theorem Formula.eval_fresh (p : Formula) (x : Nat) (hf : p.Fresh x)
    (mem : α → α → Prop) (s : Assignment α) (v : α) :
    p.eval mem (update s x v) ↔ p.eval mem s := by
  induction p generalizing s with
  | truth => exact Iff.rfl
  | imp p q ihp ihq =>
      simp only [Formula.eval]
      rw [ihp hf.1 s, ihq hf.2 s]
  | mem i j => simp only [Formula.eval, update, if_neg hf.1, if_neg hf.2]
  | eq i j => simp only [Formula.eval, update, if_neg hf.1, if_neg hf.2]
  | all i p ih =>
      constructor
      · intro h a
        have ha := h a
        rw [update_commute s x i (Ne.symm hf.1) v a] at ha
        exact (ih hf.2 (update s i a)).mp ha
      · intro h a
        change p.eval mem (update (update s x v) i a)
        rw [update_commute s x i (Ne.symm hf.1) v a]
        exact (ih hf.2 (update s i a)).mpr (h a)

theorem Formula.eval_self_independent (p : Formula) (mem : α → α → Prop)
    (s : Assignment α) (v : α) :
    p.eval mem (update s p.code v) ↔ p.eval mem s :=
  p.eval_fresh p.code p.self_fresh mem s v

end C209Soundness
end

section
/-! unit: CantorInverse (from ProofSources/CantorInverse.lean) -/
section
namespace C209Soundness

theorem triangular_succ (s : Nat) :
    (s+1)*(s+1+1)/2 = s*(s+1)/2 + s+1 := by
  have he : (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [he]
  omega

end C209Soundness
end

section
/-! unit: CantorUniqueness (from ProofSources/CantorUniqueness.lean) -/
section
namespace C209Soundness

theorem triangular_mono {s t : Nat} (h : s ≤ t) :
    s*(s+1)/2 ≤ t*(t+1)/2 := by
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem cantor_interval (a b : Nat) :
    (a+b)*(a+b+1)/2 ≤ cantor a b ∧
    cantor a b < (a+b+1)*(a+b+1+1)/2 := by
  rw [triangular_succ]
  unfold cantor
  omega

theorem cantor_injective {a b c d : Nat} (he : cantor a b = cantor c d) :
    a = c ∧ b = d := by
  have hab := cantor_interval a b
  have hcd := cantor_interval c d
  have hs : a+b = c+d := by
    by_cases hlt : a+b < c+d
    · have ht := triangular_mono (s := a+b+1) (t := c+d) (by omega)
      omega
    · by_cases hgt : c+d < a+b
      · have ht := triangular_mono (s := c+d+1) (t := a+b) (by omega)
        omega
      · omega
  unfold cantor at he
  rw [hs] at he
  omega

end C209Soundness
end

section
/-! unit: SourceEncoding (from ProofSources/SourceEncoding.lean) -/
section
namespace ZFR
open C209Soundness

def sourceNode (t a b : Nat) := 8 * cantor a b + t

theorem sourceNode_inj {t u a b c d : Nat} (ht : t < 8) (hu : u < 8) :
 sourceNode t a b = sourceNode u c d ↔ t = u ∧ a = c ∧ b = d := by
 constructor
 · intro h
   unfold sourceNode at h
   have htu : t = u := by omega
   have hp : cantor a b = cantor c d := by omega
   exact ⟨htu, cantor_injective hp⟩
 · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem sourceNode_tag {t : Nat} (ht : t < 8) (a b : Nat) :
 sourceNode t a b % 8 = t := by unfold sourceNode; omega

theorem sourceNode_payload {t : Nat} (ht : t < 8) (a b : Nat) :
 sourceNode t a b / 8 = cantor a b := by unfold sourceNode; omega

def encodeFormula : Formula → Nat
 | .bot => 0
 | .mem a b => sourceNode 1 a b
 | .eq a b => sourceNode 2 a b
 | .and a b => sourceNode 3 (encodeFormula a) (encodeFormula b)
 | .or a b => sourceNode 4 (encodeFormula a) (encodeFormula b)
 | .imp a b => sourceNode 5 (encodeFormula a) (encodeFormula b)
 | .all a => sourceNode 6 (encodeFormula a) 0
 | .ex a => sourceNode 7 (encodeFormula a) 0

theorem sourceNode_ne_zero {t a b : Nat} (ht : 0 < t) : sourceNode t a b ≠ 0 := by
 unfold sourceNode; omega

theorem encodeFormula_injective : Function.Injective encodeFormula := by
 intro a
 induction a <;> intro b h <;> cases b <;>
 simp only [encodeFormula] at h
 all_goals try { exact False.elim ((sourceNode_ne_zero (by decide)) h) }
 all_goals try { exact False.elim ((sourceNode_ne_zero (by decide)) h.symm) }
 all_goals try { have he := (sourceNode_inj (by decide) (by decide)).mp h; simp_all }
 all_goals try rfl
 all_goals have he := (sourceNode_inj (by decide) (by decide)).mp h
 all_goals simp only [true_and, and_true, eq_self] at he
 all_goals congr 1 <;> first | (apply_assumption; exact he.1) | (apply_assumption; exact he.2) | (apply_assumption; exact he)

/-- Exact Peano cons: successor of right-oriented Cantor pairing. -/
def encodeList {α : Type} (f : α → Nat) : List α → Nat
 | [] => 0
 | x::xs => cantor (f x) (encodeList f xs) + 1

def encodeContext := encodeList encodeFormula

def encodeRow : Row → Nat
 | .seq Γ a => cantor 0 (cantor (encodeContext Γ) (encodeFormula a))
 | .branches Γ a b c => cantor 1 (cantor (encodeContext Γ)
     (cantor (encodeFormula a) (cantor (encodeFormula b) (encodeFormula c))))

def encodeTrace := encodeList encodeRow

theorem encodeList_injective {α : Type} {f : α → Nat} (hf : Function.Injective f) :
 Function.Injective (encodeList f) := by
 intro xs
 induction xs with
 | nil => intro ys h; cases ys <;> simp_all [encodeList]
 | cons x xs ih =>
   intro ys h
   cases ys with
   | nil => simp [encodeList] at h
   | cons y ys =>
     have hp : cantor (f x) (encodeList f xs) = cantor (f y) (encodeList f ys) := by
       simpa only [encodeList, Nat.add_right_cancel_iff] using h
     have hh := cantor_injective hp
     have hx := hf hh.1
     have ht := ih hh.2
     subst_vars
     rfl

theorem encodeContext_injective : Function.Injective encodeContext :=
 encodeList_injective encodeFormula_injective

theorem encodeRow_injective : Function.Injective encodeRow := by
 intro r s h
 cases r <;> cases s <;> simp only [encodeRow] at h
 · have hh := cantor_injective (cantor_injective h).2
   have hc := encodeContext_injective hh.1
   have hf := encodeFormula_injective hh.2
   subst_vars
   rfl
 · have hh := (cantor_injective h).1; omega
 · have hh := (cantor_injective h).1; omega
 · have hh := cantor_injective (cantor_injective h).2
   have ha := cantor_injective hh.2
   have hb := cantor_injective ha.2
   have hΓ := encodeContext_injective hh.1
   have hA := encodeFormula_injective ha.1
   have hB := encodeFormula_injective hb.1
   have hC := encodeFormula_injective hb.2
   subst_vars
   rfl

end ZFR
end

section
/-! unit: ComputableDecoding (from ProofSources/ComputableDecoding.lean) -/
section
namespace C209Soundness

def unpair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => let (a,b) := unpair n
           if a=0 then (b+1,0) else (a-1,b+1)

theorem unpair_spec (n : Nat) : cantor (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      generalize he : unpair n = p at *
      obtain ⟨a,b⟩ := p
      simp only [Prod.fst, Prod.snd] at ih
      simp only [unpair, he]
      by_cases ha : a=0
      · subst a
        simp only [ite_true, cantor, Nat.zero_add, Nat.add_zero] at ih ⊢
        rw [triangular_succ]
        omega
      · simp only [ha, ite_false]
        have hs : a-1+(b+1) = a+b := by omega
        simp only [cantor] at ih ⊢
        rw [hs]
        omega

theorem unpair_left_le (n : Nat) : (unpair n).1 ≤ n := by
  have h := cantor_ge_left (unpair n).1 (unpair n).2
  rw [unpair_spec] at h
  exact h

theorem unpair_right_le (n : Nat) : (unpair n).2 ≤ n := by
  have h := cantor_ge_right (unpair n).1 (unpair n).2
  rw [unpair_spec] at h
  exact h

def decodeNat (n : Nat) : Formula :=
  if h : n=0 then .truth else
    let p := unpair (n/4)
    if n%4=0 then .imp (decodeNat p.1) (decodeNat p.2)
    else if n%4=1 then .mem p.1 p.2
    else if n%4=2 then .all p.2 (decodeNat p.1)
    else .eq p.1 p.2
termination_by n
decreasing_by
  all_goals
    have hq : n/4 < n := Nat.div_lt_self (by omega) (by omega)
    have ha := unpair_left_le (n/4)
    have hb := unpair_right_le (n/4)
    omega

theorem decodeNat_code (n : Nat) : (decodeNat n).code = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [decodeNat]
      split
      · rename_i hz
        simp only [Formula.code]
        omega
      · rename_i hn
        have hq : n/4 < n := Nat.div_lt_self (by omega) (by omega)
        have ha : (unpair (n/4)).1 < n := Nat.lt_of_le_of_lt (unpair_left_le _) hq
        have hb : (unpair (n/4)).2 < n := Nat.lt_of_le_of_lt (unpair_right_le _) hq
        have he := Nat.mod_add_div n 4
        have ht := Nat.mod_lt n (by decide : 0<4)
        dsimp only
        split
        · rename_i h0
          simp only [Formula.code, ih _ ha, ih _ hb, unpair_spec]
          omega
        · rename_i h0
          split
          · rename_i h1
            simp only [Formula.code, unpair_spec]
            omega
          · rename_i h1
            split
            · rename_i h2
              simp only [Formula.code, ih _ ha, unpair_spec]
              omega
            · rename_i h2
              simp only [Formula.code, unpair_spec]
              omega

end C209Soundness
end


