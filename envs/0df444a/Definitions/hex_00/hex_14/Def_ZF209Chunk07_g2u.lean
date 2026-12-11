-- Prove2me | Definitions.hex_00.hex_14.Def_ZF209Chunk07_g2u
-- name    : ZF209Chunk07_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:08:48.231554+00:00
-- url     : https://prove2.me/theorems/0014215b-7549-50bd-83ef-d4289908277a
-- title:
--   ZF209Chunk07_g2u
-- statement:
--   ZF209Chunk07_g2u is the next chunk in the ZF209 development, following the published ZF209Chunk06_g2u chunk. It continues the definability hierarchy argument, importing only the published predecessor chunk.

module

public import Definitions.hex_10.hex_00.Def_ZF209Chunk06_g2u
public import Mathlib.Logic.IsEmpty.Basic

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Tarski.HierarchicalDefinability.Hierarchy (from Vendor/Foundation/FirstOrder/Tarski/HierarchicalDefinability/Hierarchy.lean) -/


/-!
# Formulas sorted by a bounding hierarchy
-/

section

namespace FFL.FirstOrder.Bounding

universe w

structure HierarchySymbol {L : Language} (ℬ : FirstOrder.Bounding L) where
  Γ : SigmaPiDelta
  rank : ℕ

scoped notation:max Γ:max "-[" ℬ:max ", " n "]" => @HierarchySymbol.mk _ ℬ Γ n

namespace HierarchySymbol

variable {L : Language}
variable {ℬ : FirstOrder.Bounding L}

variable (ξ : Type*) (n : ℕ)

protected inductive Semiformula : HierarchySymbol ℬ → Type _ where
  | mkSigma {m} (φ : FirstOrder.Semiformula L ξ n) (hφ : ℬ.Hierarchy 𝚺 m φ := by simp) :
    𝚺-[ℬ, m].Semiformula
  | mkPi {m} (φ : FirstOrder.Semiformula L ξ n) (hφ : ℬ.Hierarchy 𝚷 m φ := by simp) :
    𝚷-[ℬ, m].Semiformula
  | mkDelta {m} : 𝚺-[ℬ, m].Semiformula → 𝚷-[ℬ, m].Semiformula → 𝚫-[ℬ, m].Semiformula

protected abbrev Semisentence (Γ : HierarchySymbol ℬ) (n : ℕ) := Γ.Semiformula Empty n

protected abbrev Sentence (Γ : HierarchySymbol ℬ) := Γ.Semiformula Empty 0

variable {Γ : HierarchySymbol ℬ}

variable {ξ n} {m k n₁ n₂ : ℕ} {ξ₁ ξ₂ : Type*} {Γ' : Polarity}

namespace Semiformula

@[coe] def val {Γ : HierarchySymbol ℬ} : Γ.Semiformula ξ n → FirstOrder.Semiformula L ξ n
  | mkSigma φ _ => φ
  | mkPi    φ _ => φ
  | mkDelta φ _ => φ.val

@[simp] lemma val_mkSigma (φ : FirstOrder.Semiformula L ξ n) (hp : ℬ.Hierarchy 𝚺 m φ) :
  (mkSigma φ hp).val = φ := rfl

@[simp] lemma val_mkPi (φ : FirstOrder.Semiformula L ξ n) (hp : ℬ.Hierarchy 𝚷 m φ) :
    (mkPi φ hp).val = φ := rfl

@[simp] lemma val_mkDelta (φ : 𝚺-[ℬ, m].Semiformula ξ n) (ψ : 𝚷-[ℬ, m].Semiformula ξ n) :
  (mkDelta φ ψ).val = φ.val := rfl

instance : CoeOut (𝚺-[ℬ, 0].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩
instance : CoeOut (𝚷-[ℬ, 0].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩
instance : CoeOut (𝚫-[ℬ, 0].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩

instance : CoeOut (𝚺-[ℬ, 1].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩
instance : CoeOut (𝚷-[ℬ, 1].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩
instance : CoeOut (𝚫-[ℬ, 1].Semisentence n) (FirstOrder.Semisentence L n) := ⟨Semiformula.val⟩

@[simp] lemma sigma_prop : (φ : 𝚺-[ℬ, m].Semiformula ξ n) → ℬ.Hierarchy 𝚺 m φ.val
  | mkSigma _ h => h

@[simp] lemma pi_prop : (φ : 𝚷-[ℬ, m].Semiformula ξ n) → ℬ.Hierarchy 𝚷 m φ.val
  | mkPi _ h => h

@[simp] lemma polarity_prop : {Γ : Polarity} → (φ : Γ-[ℬ, m].Semiformula ξ n) →
    ℬ.Hierarchy Γ m φ.val
  | 𝚺, φ => φ.sigma_prop
  | 𝚷, φ => φ.pi_prop

def sigma : 𝚫-[ℬ, m].Semiformula ξ n → 𝚺-[ℬ, m].Semiformula ξ n
  | mkDelta φ _ => φ

@[simp] lemma sigma_mkDelta (φ : 𝚺-[ℬ, m].Semiformula ξ n) (ψ : 𝚷-[ℬ, m].Semiformula ξ n) :
  (mkDelta φ ψ).sigma = φ := rfl

def pi : 𝚫-[ℬ, m].Semiformula ξ n → 𝚷-[ℬ, m].Semiformula ξ n
  | mkDelta _ φ => φ

@[simp] lemma pi_mkDelta (φ : 𝚺-[ℬ, m].Semiformula ξ n) (ψ : 𝚷-[ℬ, m].Semiformula ξ n) :
  (mkDelta φ ψ).pi = ψ := rfl

lemma val_sigma (φ : 𝚫-[ℬ, m].Semiformula ξ n) : φ.sigma.val = φ.val := by rcases φ; simp

def mkPolarity (φ : FirstOrder.Semiformula L ξ n) :
    (Γ : Polarity) → ℬ.Hierarchy Γ m φ → Γ-[ℬ, m].Semiformula ξ n
  | 𝚺, h => mkSigma φ h
  | 𝚷, h => mkPi φ h

@[simp] lemma val_mkPolarity (φ : FirstOrder.Semiformula L ξ n) {Γ} (h : ℬ.Hierarchy Γ m φ) :
  (mkPolarity φ Γ h).val = φ := by cases Γ <;> rfl

@[simp] lemma hierarchy_sigma (φ : 𝚺-[ℬ, m].Semiformula ξ n) : ℬ.Hierarchy 𝚺 m φ.val := φ.sigma_prop

@[simp] lemma hierarchy_pi (φ : 𝚷-[ℬ, m].Semiformula ξ n) : ℬ.Hierarchy 𝚷 m φ.val := φ.pi_prop

@[simp] lemma hierarchy_zero {Γ Γ' m} (φ : Γ-[ℬ, 0].Semiformula ξ n) : ℬ.Hierarchy Γ' m φ.val := by
  cases Γ
  · exact Hierarchy.of_zero φ.sigma_prop
  · exact Hierarchy.of_zero φ.pi_prop
  · cases φ
    simpa using Hierarchy.of_zero (sigma_prop _)

lemma hierarchy_of_lt {C : HierarchySymbol ℬ} {Γ : Polarity} {s : ℕ} (φ : C.Semiformula ξ n)
    (h : C.rank < s) : ℬ.Hierarchy Γ s φ.val := by
  rcases C with ⟨_ | _ | _, m⟩
  · exact φ.sigma_prop.strict_mono _ h
  · exact φ.pi_prop.strict_mono _ h
  · exact (val_sigma φ ▸ φ.sigma.sigma_prop).strict_mono _ h

variable {M : Type*} [Tarski.Structure L M]

variable (M)

def ProperOn (φ : 𝚫-[ℬ, m].Semisentence n) : Prop :=
  ∀ (e : Fin n → M), φ.sigma.val.Evalb e ↔ φ.pi.val.Evalb e

def ProperWithParamOn (φ : 𝚫-[ℬ, m].Semiformula M n) : Prop :=
  ∀ (e : Fin n → M), φ.sigma.val.Eval e id ↔ φ.pi.val.Eval e id

def ProvablyProperOn (φ : 𝚫-[ℬ, m].Semisentence n) (T : Theory L) : Prop :=
  T ⊢ ∀¹* ((φ.sigma.val ⇜ (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 0))) 🡘 (φ.pi.val ⇜ (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 0))))

variable {M}

lemma ProperOn.iff {φ : 𝚫-[ℬ, m].Semisentence n}
    (h : φ.ProperOn M) (e : Fin n → M) :
    φ.sigma.val.Evalb e ↔ φ.pi.val.Evalb e := h e

lemma ProperWithParamOn.iff {φ : 𝚫-[ℬ, m].Semiformula M n}
    (h : φ.ProperWithParamOn M) (e : Fin n → M) :
    φ.sigma.val.Eval e id ↔ φ.pi.val.Eval e id := h e

lemma ProperOn.iff' {φ : 𝚫-[ℬ, m].Semisentence n}
    (h : φ.ProperOn M) (e : Fin n → M) :
    φ.pi.val.Evalb e ↔ φ.val.Evalb e := by simp [←h.iff, val_sigma]

lemma ProperWithParamOn.iff' {φ : 𝚫-[ℬ, m].Semiformula M n}
    (h : φ.ProperWithParamOn M) (e : Fin n → M) :
    φ.pi.val.Eval e id ↔ φ.val.Eval e id := by simp [←h.iff, val_sigma]

inductive ProvablyProperOn' (T : Theory L) : {Γ : HierarchySymbol ℬ} → {n : ℕ} →
    (φ : Γ.Semisentence n) → Prop
  | sigma (φ : 𝚺-[ℬ, m].Semisentence n) : φ.ProvablyProperOn' T
  | pi (φ : 𝚷-[ℬ, m].Semisentence n) : φ.ProvablyProperOn' T
  | delta (φ : 𝚫-[ℬ, m].Semisentence n) : φ.ProvablyProperOn T → φ.ProvablyProperOn' T

section ProvablyProperOn

variable (T : Theory L)

variable {T}

lemma ProvablyProperOn.properOn
    {φ : 𝚫-[ℬ, m].Semisentence n} (h : φ.ProvablyProperOn T)
    (M : Type w) [Nonempty M] [Tarski.Structure L M] [M↓[L] ⊧* T] : φ.ProperOn M := by
  intro v
  have := by simpa [models_iff] using consequence_iff.mp (Theory.Proof.sound h) M inferInstance
  exact this v

end ProvablyProperOn

def rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) : {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ₁ n₁ →
  Γ.Semiformula ξ₂ n₂
  | 𝚺-[ℬ, _], mkSigma φ hp => mkSigma (ω ▹ φ) (hp.rew ω)
  | 𝚷-[ℬ, _], mkPi φ hp    => mkPi (ω ▹ φ) (hp.rew ω)
  | 𝚫-[ℬ, _], mkDelta φ ψ  => mkDelta (φ.rew ω) (ψ.rew ω)

@[simp] lemma val_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) {Γ : HierarchySymbol ℬ}
    (φ : Γ.Semiformula ξ₁ n₁) : (φ.rew ω).val = ω ▹ φ.val := by
  rcases Γ with ⟨Γ, m⟩; rcases φ with (_ | _ | ⟨⟨p, _⟩, ⟨q, _⟩⟩) <;> simp [rew]

@[simp] lemma ProperOn.rew {φ : 𝚫-[ℬ, m].Semisentence n₁} (h : φ.ProperOn M)
    (ω : Rew L Empty n₁ Empty n₂) : (φ.rew ω).ProperOn M := by
  rcases φ; simp only [ProperOn, Semiformula.rew, sigma_mkDelta, val_rew, Semiformula.eval_rew,
    Empty.eq_elim, pi_mkDelta]
  intro e; exact h.iff _

@[simp] lemma ProperOn.rew' {φ : 𝚫-[ℬ, m].Semisentence n₁} (h : φ.ProperOn M)
    (ω : Rew L Empty n₁ M n₂) : (φ.rew ω).ProperWithParamOn M := by
  rcases φ; intro e; simp [Semiformula.rew, Semiformula.eval_rew, Empty.eq_elim]
  simpa using h.iff _

@[simp] lemma ProperWithParamOn.rew {φ : 𝚫-[ℬ, m].Semiformula M n₁}
    (h : φ.ProperWithParamOn M) (f : Fin n₁ → Semiterm L M n₂) : (φ.rew (Rew.subst
      f)).ProperWithParamOn M := by
  rcases φ; intro e
  simp only [Semiformula.rew, sigma_mkDelta, val_rew, Semiformula.eval_rew, pi_mkDelta]
  exact h.iff _

lemma sigmaZero {Γ} (φ : Γ-[ℬ, 0].Semiformula ξ k) : ℬ.Hierarchy 𝚺 0 φ.val :=
  match Γ with
  | 𝚺 => φ.sigma_prop
  | 𝚷 => φ.pi_prop.of_zero
  | 𝚫 => by simp

def ofZero {Γ'} (φ : Γ'-[ℬ, 0].Semiformula ξ k) : (Γ : HierarchySymbol ℬ) → Γ.Semiformula ξ k
  | 𝚺-[ℬ, _] => mkSigma φ.val φ.sigmaZero.of_zero
  | 𝚷-[ℬ, _] => mkPi φ.val φ.sigmaZero.of_zero
  | 𝚫-[ℬ, _] => mkDelta (mkSigma φ.val φ.sigmaZero.of_zero) (mkPi φ.val φ.sigmaZero.of_zero)

def ofDeltaOne (φ : 𝚫-[ℬ, 1].Semiformula ξ k) :
    (Γ : SigmaPiDelta) → (m : ℕ) → Γ-[ℬ, m+1].Semiformula ξ k
  | 𝚺, m => mkSigma φ.sigma.val (φ.sigma.sigma_prop.mono (by simp))
  | 𝚷, m => mkPi φ.pi.val (φ.pi.pi_prop.mono (by simp))
  | 𝚫,
    m => mkDelta (mkSigma φ.sigma.val (φ.sigma.sigma_prop.mono (by simp))) (mkPi φ.pi.val
      (φ.pi.pi_prop.mono (by simp)))

@[simp] lemma ofZero_val {Γ'} (φ : Γ'-[ℬ, 0].Semiformula ξ n) (Γ) : (ofZero φ Γ).val = φ.val := by
  match Γ with
  | 𝚺-[ℬ, _] => simp [ofZero]
  | 𝚷-[ℬ, _] => simp [ofZero]
  | 𝚫-[ℬ, _] => simp [ofZero]

@[simp] lemma ProperOn.of_zero (φ : Γ'-[ℬ, 0].Semisentence k) (m) :
    (ofZero φ 𝚫-[ℬ, m]).ProperOn M := by
  simp [ProperOn, ofZero]

@[simp] lemma ProperWithParamOn.of_zero (φ : Γ'-[ℬ, 0].Semiformula M k) (m) : (ofZero φ
  𝚫-[ℬ, m]).ProperWithParamOn M := by
  simp [ProperWithParamOn, ofZero]

def verum : {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m] => mkSigma ⊤ (by simp)
  | 𝚷-[ℬ, m] => mkPi ⊤ (by simp)
  | 𝚫-[ℬ, m] => mkDelta (mkSigma ⊤ (by simp)) (mkPi ⊤ (by simp))

def falsum : {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m] => mkSigma ⊥ (by simp)
  | 𝚷-[ℬ, m] => mkPi ⊥ (by simp)
  | 𝚫-[ℬ, m] => mkDelta (mkSigma ⊥ (by simp)) (mkPi ⊥ (by simp))

def and : {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ n → Γ.Semiformula ξ n → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m], φ, ψ => mkSigma (φ.val ⋏ ψ.val) (by simp)
  | 𝚷-[ℬ, m], φ, ψ => mkPi (φ.val ⋏ ψ.val) (by simp)
  | 𝚫-[ℬ, m], φ,
    ψ => mkDelta (mkSigma (φ.sigma.val ⋏ ψ.sigma.val) (by simp)) (mkPi (φ.pi.val ⋏ ψ.pi.val)
      (by simp))

def or : {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ n → Γ.Semiformula ξ n → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m], φ, ψ => mkSigma (φ.val ⋎ ψ.val) (by simp)
  | 𝚷-[ℬ, m], φ, ψ => mkPi (φ.val ⋎ ψ.val) (by simp)
  | 𝚫-[ℬ, m], φ,
    ψ => mkDelta (mkSigma (φ.sigma.val ⋎ ψ.sigma.val) (by simp)) (mkPi (φ.pi.val ⋎ ψ.pi.val)
      (by simp))

def negSigma (φ : 𝚺-[ℬ, m].Semiformula ξ n) : 𝚷-[ℬ, m].Semiformula ξ n := mkPi (∼φ.val) (by simp)

def negPi (φ : 𝚷-[ℬ, m].Semiformula ξ n) : 𝚺-[ℬ, m].Semiformula ξ n := mkSigma (∼φ.val) (by simp)

def negDelta (φ : 𝚫-[ℬ, m].Semiformula ξ n) : 𝚫-[ℬ, m].Semiformula ξ n := mkDelta (φ.pi.negPi)
  (φ.sigma.negSigma)

def ball {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (t : Semiterm L ξ n) :
    {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ (n + 1) → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m], φ => mkSigma (∀¹[R.operator ![#0, Rew.bShift t]] φ.val) (by simp [hR])
  | 𝚷-[ℬ, m], φ => mkPi (∀¹[R.operator ![#0, Rew.bShift t]] φ.val) (by simp [hR])
  | 𝚫-[ℬ, m], φ =>
    mkDelta (mkSigma (∀¹[R.operator ![#0, Rew.bShift t]] φ.sigma.val) (by simp [hR]))
      (mkPi (∀¹[R.operator ![#0, Rew.bShift t]] φ.pi.val) (by simp [hR]))

def bexs {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (t : Semiterm L ξ n) :
    {Γ : HierarchySymbol ℬ} → Γ.Semiformula ξ (n + 1) → Γ.Semiformula ξ n
  | 𝚺-[ℬ, m], φ => mkSigma (∃¹[R.operator ![#0, Rew.bShift t]] φ.val) (by simp [hR])
  | 𝚷-[ℬ, m], φ => mkPi (∃¹[R.operator ![#0, Rew.bShift t]] φ.val) (by simp [hR])
  | 𝚫-[ℬ, m], φ =>
    mkDelta (mkSigma (∃¹[R.operator ![#0, Rew.bShift t]] φ.sigma.val) (by simp [hR]))
      (mkPi (∃¹[R.operator ![#0, Rew.bShift t]] φ.pi.val) (by simp [hR]))

def all (φ : 𝚷-[ℬ, m + 1].Semiformula ξ (n + 1)) : 𝚷-[ℬ, m + 1].Semiformula ξ n := mkPi (∀¹
  φ.val) φ.pi_prop.all

def exs (φ : 𝚺-[ℬ, m + 1].Semiformula ξ (n + 1)) : 𝚺-[ℬ, m + 1].Semiformula ξ n := mkSigma (∃¹
  φ.val) φ.sigma_prop.exs

instance : Top (Γ.Semiformula ξ n) := ⟨verum⟩

instance : Bot (Γ.Semiformula ξ n) := ⟨falsum⟩

instance : Wedge (Γ.Semiformula ξ n) := ⟨and⟩

instance : Vee (Γ.Semiformula ξ n) := ⟨or⟩

instance : Tilde (𝚫-[ℬ, m].Semiformula ξ n) := ⟨negDelta⟩

instance : LogicalConnective (𝚫-[ℬ, m].Semiformula ξ n) where
  arrow φ ψ := ∼φ ⋎ ψ

instance : ExsQuantifier (𝚺-[ℬ, m + 1].Semiformula ξ) := ⟨exs⟩

instance : UnivQuantifier (𝚷-[ℬ, m + 1].Semiformula ξ) := ⟨all⟩

def substSigma (φ : 𝚺-[ℬ, m + 1].Semiformula ξ 1) (F : 𝚺-[ℬ, m + 1].Semiformula ξ (n + 1)) :
    𝚺-[ℬ, m + 1].Semiformula ξ n := (F ⋏ φ.rew (Rew.subst ![#0])).exs

@[simp] lemma val_verum : (⊤ : Γ.Semiformula ξ n).val = ⊤ := by
  rcases Γ with ⟨Γ, m⟩; rcases Γ <;> simp <;> rfl

@[simp] lemma sigma_verum {m} : (⊤ : 𝚫-[ℬ, m].Semiformula ξ n).sigma = ⊤ := by simp [Top.top, verum]

@[simp] lemma pi_verum {m} : (⊤ : 𝚫-[ℬ, m].Semiformula ξ n).pi = ⊤ := by simp [Top.top, verum]

@[simp] lemma val_falsum : (⊥ : Γ.Semiformula ξ n).val = ⊥ := by
  rcases Γ with ⟨Γ, m⟩; rcases Γ <;> simp <;> rfl

@[simp] lemma sigma_falsum {m} : (⊥ : 𝚫-[ℬ, m].Semiformula ξ n).sigma = ⊥ := by simp [Bot.bot,
  falsum]

@[simp] lemma pi_falsum {m} : (⊥ : 𝚫-[ℬ, m].Semiformula ξ n).pi = ⊥ := by simp [Bot.bot, falsum]

@[simp] lemma val_and (φ ψ : Γ.Semiformula ξ n) : (φ ⋏ ψ).val = φ.val ⋏ ψ.val := by
  suffices (φ.and ψ).val = φ.val ⋏ ψ.val from this
  rcases Γ with ⟨Γ, m⟩; rcases Γ <;> simp [and, val, val_sigma]

@[simp] lemma sigma_and (φ ψ : 𝚫-[ℬ, m].Semiformula ξ n) : (φ ⋏ ψ).sigma = φ.sigma ⋏ ψ.sigma := rfl

@[simp] lemma pi_and (φ ψ : 𝚫-[ℬ, m].Semiformula ξ n) : (φ ⋏ ψ).pi = φ.pi ⋏ ψ.pi := rfl

@[simp] lemma val_or (φ ψ : Γ.Semiformula ξ n) : (φ ⋎ ψ).val = φ.val ⋎ ψ.val := by
  suffices (φ.or ψ).val = φ.val ⋎ ψ.val from this
  rcases Γ with ⟨Γ, m⟩; rcases Γ <;> simp [or, val, val_sigma]

@[simp] lemma sigma_or (φ ψ : 𝚫-[ℬ, m].Semiformula ξ n) : (φ ⋎ ψ).sigma = φ.sigma ⋎ ψ.sigma := rfl

@[simp] lemma pi_or (φ ψ : 𝚫-[ℬ, m].Semiformula ξ n) : (φ ⋎ ψ).pi = φ.pi ⋎ ψ.pi := rfl

@[simp] lemma val_negSigma {m} (φ : 𝚺-[ℬ, m].Semiformula ξ n) : φ.negSigma.val = ∼φ.val := by
  simp [negSigma]

@[simp] lemma val_negPi {m} (φ : 𝚷-[ℬ, m].Semiformula ξ n) : φ.negPi.val = ∼φ.val := by simp [negPi]

lemma val_negDelta {m} (φ : 𝚫-[ℬ, m].Semiformula ξ n) : (∼φ).val = ∼φ.pi.val := by simp
  [HTilde.hTilde, Tilde.tilde, negDelta]

@[simp] lemma sigma_negDelta {m} (φ : 𝚫-[ℬ, m].Semiformula ξ n) : (∼φ).sigma = φ.pi.negPi :=
  by simp [HTilde.hTilde, Tilde.tilde, negDelta]

@[simp] lemma sigma_negPi {m} (φ : 𝚫-[ℬ, m].Semiformula ξ n) : (∼φ).pi = φ.sigma.negSigma :=
  by simp [HTilde.hTilde, Tilde.tilde, negDelta]

@[simp] lemma val_ball {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (t : Semiterm L ξ n)
    (φ : Γ.Semiformula ξ (n + 1)) : (ball hR t φ).val = ∀¹[R.operator ![#0,
      Rew.bShift t]] φ.val := by
  rcases Γ with ⟨Γ, m⟩
  rcases Γ <;> simp [ball, val, val_sigma]

@[simp] lemma val_bexs {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (t : Semiterm L ξ n)
    (φ : Γ.Semiformula ξ (n + 1)) : (bexs hR t φ).val = ∃¹[R.operator ![#0,
      Rew.bShift t]] φ.val := by
  rcases Γ with ⟨Γ, m⟩
  rcases Γ <;> simp [bexs, val, val_sigma]

@[simp] lemma val_exsSigma {m} (φ : 𝚺-[ℬ, m + 1].Semiformula ξ (n + 1)) : (exs φ).val = ∃¹
  φ.val := rfl

@[simp] lemma val_allPi {m} (φ : 𝚷-[ℬ, m + 1].Semiformula ξ (n + 1)) : (all φ).val = ∀¹ φ.val := rfl

@[simp] lemma ProperOn.verum : (⊤ : 𝚫-[ℬ, m].Semisentence k).ProperOn M := by intro e; simp

@[simp] lemma ProperOn.falsum : (⊥ : 𝚫-[ℬ, m].Semisentence k).ProperOn M := by intro e; simp

lemma ProperOn.and {φ ψ : 𝚫-[ℬ, m].Semisentence k} (hp : φ.ProperOn M) (hq : ψ.ProperOn M) :
  (φ ⋏ ψ).ProperOn M := by
  intro e; simp [hp.iff, hq.iff]

lemma ProperOn.or {φ ψ : 𝚫-[ℬ, m].Semisentence k} (hp : φ.ProperOn M) (hq : ψ.ProperOn M) : (φ
  ⋎ ψ).ProperOn M := by
  intro e; simp [hp.iff, hq.iff]

lemma ProperOn.neg {φ : 𝚫-[ℬ, m].Semisentence k} (hp : φ.ProperOn M) : (∼φ).ProperOn M := by
  intro e; simp [hp.iff]

lemma ProperOn.eval_neg {φ : 𝚫-[ℬ, m].Semisentence k} (hp : φ.ProperOn M) (e : Fin k → M) :
    (∼φ).val.Evalb e ↔ ¬φ.val.Evalb e := by
  simp [←val_sigma, hp.iff]

lemma ProperOn.ball {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {t}
    {φ : 𝚫-[ℬ, m + 1].Semisentence (k + 1)} (hp : φ.ProperOn M) : (ball hR t φ).ProperOn M := by
  intro e
  simp [Semiformula.ball, hp.iff]

lemma ProperOn.bexs {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {t}
    {φ : 𝚫-[ℬ, m + 1].Semisentence (k + 1)} (hp : φ.ProperOn M) : (bexs hR t φ).ProperOn M := by
  intro e
  simp [Semiformula.bexs, hp.iff]

@[simp] lemma ProperWithParamOn.verum : (⊤ : 𝚫-[ℬ, m].Semiformula M k).ProperWithParamOn M :=
  by intro e; simp

@[simp] lemma ProperWithParamOn.falsum : (⊥ : 𝚫-[ℬ, m].Semiformula M k).ProperWithParamOn M :=
  by intro e; simp

lemma ProperWithParamOn.and {φ ψ : 𝚫-[ℬ, m].Semiformula M k}
    (hp : φ.ProperWithParamOn M) (hq : ψ.ProperWithParamOn M) : (φ ⋏ ψ).ProperWithParamOn M := by
  intro e; simp [hp.iff, hq.iff]

lemma ProperWithParamOn.or {φ ψ : 𝚫-[ℬ, m].Semiformula M k}
    (hp : φ.ProperWithParamOn M) (hq : ψ.ProperWithParamOn M) : (φ ⋎ ψ).ProperWithParamOn M := by
  intro e; simp [hp.iff, hq.iff]

lemma ProperWithParamOn.neg {φ : 𝚫-[ℬ, m].Semiformula M k} (hp : φ.ProperWithParamOn M) :
  (∼φ).ProperWithParamOn M := by
  intro e; simp [hp.iff]

lemma ProperWithParamOn.eval_neg {φ : 𝚫-[ℬ, m].Semiformula M k} (hp : φ.ProperWithParamOn M)
  (e : Fin k → M) :
    (∼φ).val.Eval e id ↔ ¬φ.val.Eval e id := by
  simp [←val_sigma, hp.iff]

lemma ProperWithParamOn.ball {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {t}
    {φ : 𝚫-[ℬ, m].Semiformula M (k + 1)}
    (hp : φ.ProperWithParamOn M) : (ball hR t φ).ProperWithParamOn M := by
  intro e
  simp [Semiformula.ball, hp.iff]

lemma ProperWithParamOn.bexs {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {t}
    {φ : 𝚫-[ℬ, m].Semiformula M (k + 1)}
    (hp : φ.ProperWithParamOn M) : (bexs hR t φ).ProperWithParamOn M := by
  intro e
  simp [Semiformula.bexs, hp.iff]

def graphDelta [L.Eq] (φ : 𝚺-[ℬ, m].Semiformula ξ (k + 1)) : 𝚫-[ℬ, m].Semiformula ξ (k + 1) :=
  match m with
  |     0 => φ.ofZero _
  | m + 1 => mkDelta φ (mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (φ.val ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2)))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)]))) (by
      apply Hierarchy.all
      apply Hierarchy.imp_iff.mpr
      exact ⟨φ.sigma_prop.rew _, by simp [FirstOrder.Semiformula.Operator.eq_def]⟩))

@[simp] lemma graphDelta_val [L.Eq] (φ : 𝚺-[ℬ, m].Semiformula ξ (k + 1)) : φ.graphDelta.val =
  φ.val := by cases m <;> simp [graphDelta]

end Semiformula

end HierarchySymbol

end FFL.FirstOrder.Bounding
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability.Hierarchy (from Vendor/Foundation/FirstOrder/Arithmetic/Definability/Hierarchy.lean) -/


/-!
# Arithmetical hierarchy

This file defines the $\Sigma_n / \Pi_n / \Delta_n$ formulas of arithmetic of first-order logic.

- `𝚺ᴬ_[m].Semiformula ξ n` is a `ArithmeticSemiformula ξ n` which is $\Sigma_m$.
- `𝚷ᴬ_[m].Semiformula ξ n` is a `ArithmeticSemiformula ξ n` which is $\Pi_m$.
- `𝚫ᴬ_[m].Semiformula ξ n` is a pair of `𝚺ᴬ_[m].Semiformula ξ n` and `𝚷ᴬ_[m].Semiformula ξ n`.
- `ProperOn` : `φ.ProperOn M` iff `φ`'s two element `φ.sigma` and `φ.pi` are equivalent on
  model `M`
-/

section

namespace FFL.FirstOrder.Arithmetic

scoped notation:max Γ:max "ᴬ_[" n "]" =>
  @Bounding.HierarchySymbol.mk _ ℬ[<, ℒₒᵣ] Γ n

notation "𝚺ᴬ₀" => (𝚺ᴬ_[0])
notation "𝚷ᴬ₀" => (𝚷ᴬ_[0])
notation "𝚫ᴬ₀" => (𝚫ᴬ_[0])
notation "𝚺ᴬ₁" => (𝚺ᴬ_[1])
notation "𝚷ᴬ₁" => (𝚷ᴬ_[1])
notation "𝚫ᴬ₁" => (𝚫ᴬ_[1])

end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula

universe w

open FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Semiformula (Operator)

variable {ξ : Type*} {n m : ℕ}

variable {Γ : HierarchySymbol ℬ[<, ℒₒᵣ]}

def arithmetic_ball (t : ArithmeticSemiterm ξ n) (φ : Γ.Semiformula ξ (n + 1)) :
    Γ.Semiformula ξ n :=
  ball (R := Operator.LT.lt) (by rfl) t φ

def arithmetic_bexs (t : ArithmeticSemiterm ξ n) (φ : Γ.Semiformula ξ (n + 1)) :
    Γ.Semiformula ξ n :=
  bexs (R := Operator.LT.lt) (by rfl) t φ

@[simp] lemma val_arithmetic_ball (t : ArithmeticSemiterm ξ n)
    (φ : Γ.Semiformula ξ (n + 1)) :
  (arithmetic_ball t φ).val = ∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ.val :=
  val_ball (R := Operator.LT.lt) (by rfl) t φ

@[simp] lemma val_arithmetic_bexs (t : ArithmeticSemiterm ξ n)
    (φ : Γ.Semiformula ξ (n + 1)) :
  (arithmetic_bexs t φ).val = ∃¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), ((Rew.bShift t))])] φ.val :=
  val_bexs (R := Operator.LT.lt) (by rfl) t φ

lemma ProvablyProperOn.arithmetic_ofProperOn (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T]
    {φ : 𝚫ᴬ_[m].Semisentence n}
    (h : ∀ (M : Type w) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T], φ.ProperOn M) :
    φ.ProvablyProperOn T :=
  FirstOrder.Arithmetic.complete.{w} T _
  fun M _ _ ↦ by simpa [models_iff] using! (h M).iff

end FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula
end

section
/-! unit: Foundation.FirstOrder.Tarski.HierarchicalDefinability.Basic (from Vendor/Foundation/FirstOrder/Tarski/HierarchicalDefinability/Basic.lean) -/


/-!
# Definability in a bounding hierarchy
-/

section

-- Retain the established arithmetic API's implicit index binders in this port.
set_option autoImplicit true

namespace FFL.FirstOrder.Bounding

open scoped Bounding

namespace HierarchySymbol

variable {L : Language} {ℬ : FirstOrder.Bounding L}

variable {V : Type*} [Tarski.Structure L V]

abbrev IsDefinedBy (R : (Fin k → V) → Prop) : {ℌ : HierarchySymbol ℬ} → ℌ.Semisentence k → Prop
  | 𝚺-[ℬ, _], φ => FirstOrder.IsDefinedBy R φ.val
  | 𝚷-[ℬ, _], φ => FirstOrder.IsDefinedBy R φ.val
  | 𝚫-[ℬ, _], φ => φ.ProperOn V ∧ FirstOrder.IsDefinedBy R φ.val

abbrev IsDefinedByWithParam (R : (Fin k → V) → Prop) :
    {ℌ : HierarchySymbol ℬ} → ℌ.Semiformula V k → Prop
  | 𝚺-[ℬ, _], φ => FirstOrder.IsDefinedByWithParam R φ.val
  | 𝚷-[ℬ, _], φ => FirstOrder.IsDefinedByWithParam R φ.val
  | 𝚫-[ℬ, _], φ => φ.ProperWithParamOn V ∧ FirstOrder.IsDefinedByWithParam R φ.val

class Defined (R : outParam ((Fin k → V) → Prop)) {ℌ : HierarchySymbol ℬ}
    (φ : ℌ.Semisentence k) where
  defined : IsDefinedBy R φ

variable {ℌ : HierarchySymbol ℬ} {Γ : SigmaPiDelta}

variable (ℌ)

class Definable {k} (P : (Fin k → V) → Prop) : Prop where
  definable : ∃ φ : ℌ.Semiformula V k, IsDefinedByWithParam P φ

abbrev DefinedPred (P : V → Prop) (φ : ℌ.Semisentence 1) : Prop :=
  Defined (fun v ↦ P (v 0)) φ

abbrev DefinedRel (R : V → V → Prop) (φ : ℌ.Semisentence 2) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1)) φ

abbrev DefinedRel₃ (R : V → V → V → Prop) (φ : ℌ.Semisentence 3) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1) (v 2)) φ

abbrev DefinedRel₄ (R : V → V → V → V → Prop) (φ : ℌ.Semisentence 4) : Prop :=
  Defined (fun v ↦ R (v 0) (v 1) (v 2) (v 3)) φ

variable {ℌ}

abbrev DefinedFunction {k} (f : (Fin k → V) → V) (φ : ℌ.Semisentence (k + 1)) : Prop :=
  Defined (fun v ↦ v 0 = f (v ·.succ)) φ

variable (ℌ)

abbrev DefinedFunction₀ (c : V) (φ : ℌ.Semisentence 1) : Prop :=
  DefinedFunction (fun _ => c) φ

abbrev DefinedFunction₁ (f : V → V) (φ : ℌ.Semisentence 2) : Prop :=
  DefinedFunction (fun v => f (v 0)) φ

abbrev DefinedFunction₂ (f : V → V → V) (φ : ℌ.Semisentence 3) : Prop :=
  DefinedFunction (fun v => f (v 0) (v 1)) φ

abbrev DefinedFunction₃ (f : V → V → V → V) (φ : ℌ.Semisentence 4) : Prop :=
  DefinedFunction (fun v => f (v 0) (v 1) (v 2)) φ

abbrev DefinedFunction₄ (f : V → V → V → V → V) (φ : ℌ.Semisentence 5) : Prop :=
  DefinedFunction (fun v => f (v 0) (v 1) (v 2) (v 3)) φ

abbrev DefinedFunction₅ (f : V → V → V → V → V → V) (φ : ℌ.Semisentence 6) : Prop :=
  DefinedFunction (fun v => f (v 0) (v 1) (v 2) (v 3) (v 4)) φ

abbrev DefinablePred (P : V → Prop) : Prop := ℌ.Definable (k := 1) (fun v ↦ P (v 0))

abbrev DefinableRel (P : V → V → Prop) : Prop := ℌ.Definable (k := 2) (fun v ↦ P (v 0) (v 1))

abbrev DefinableRel₃ (P : V → V → V → Prop) : Prop :=
  ℌ.Definable (k := 3) fun v ↦ P (v 0) (v 1) (v 2)

abbrev DefinableRel₄ (P : V → V → V → V → Prop) : Prop :=
  ℌ.Definable (k := 4) fun v ↦ P (v 0) (v 1) (v 2) (v 3)

abbrev DefinableRel₅ (P : V → V → V → V → V → Prop) : Prop :=
  ℌ.Definable (k := 5) fun v ↦ P (v 0) (v 1) (v 2) (v 3) (v 4)

abbrev DefinableRel₆ (P : V → V → V → V → V → V → Prop) : Prop :=
  ℌ.Definable (k := 6) fun v ↦ P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

abbrev DefinableFunction (f : (Fin k → V) → V) : Prop :=
  ℌ.Definable (k := k + 1) fun v ↦ v 0 = f (v ·.succ)

abbrev DefinableFunction₀ (c : V) : Prop := ℌ.DefinableFunction (k := 0) (fun _ ↦ c)

abbrev DefinableFunction₁ (f : V → V) : Prop := ℌ.DefinableFunction (k := 1) (fun v ↦ f (v 0))

abbrev DefinableFunction₂ (f : V → V → V) : Prop :=
  ℌ.DefinableFunction (k := 2) fun v ↦ f (v 0) (v 1)

abbrev DefinableFunction₃ (f : V → V → V → V) : Prop :=
  ℌ.DefinableFunction (k := 3) fun v ↦ f (v 0) (v 1) (v 2)

abbrev DefinableFunction₄ (f : V → V → V → V → V) : Prop :=
  ℌ.DefinableFunction (k := 4) fun v ↦ f (v 0) (v 1) (v 2) (v 3)

abbrev DefinableFunction₅ (f : V → V → V → V → V → V) : Prop :=
  ℌ.DefinableFunction (k := 5) fun v ↦ f (v 0) (v 1) (v 2) (v 3) (v 4)

variable {ℌ}

variable {k} {P Q : (Fin k → V) → Prop}

namespace Defined

lemma df {R : (Fin k → V) → Prop} {φ : ℌ.Semisentence k} (h : Defined R φ) :
  FirstOrder.IsDefinedBy R φ.val :=
  match ℌ with
  | 𝚺-[ℬ, _] => h.defined
  | 𝚷-[ℬ, _] => h.defined
  | 𝚫-[ℬ, _] => h.defined.2

@[simp] lemma proper {R : (Fin k → V) → Prop} {m} {φ : 𝚫-[ℬ, m].Semisentence k}
    [h : Defined R φ] : φ.ProperOn V := h.defined.1

@[simp] lemma iff {R : (Fin k → V) → Prop} {φ : ℌ.Semisentence k} [h : Defined R φ] :
    φ.val.Evalb v ↔ R v := h.df _

@[simp] lemma iff_delta_pi {R : (Fin k → V) → Prop} {φ : (𝚫-[ℬ, m]).Semisentence k}
    [h : Defined R φ] : φ.pi.val.Evalb v ↔ R v := by
  simp [h.proper.iff']

@[simp] lemma iff_delta_sigma {R : (Fin k → V) → Prop} {φ : (𝚫-[ℬ, m]).Semisentence k}
    [h : Defined R φ] : φ.sigma.val.Evalb v ↔ R v := by simp [h.proper.iff]

lemma of_zero {R : (Fin k → V) → Prop} {φ : 𝚺-[ℬ, 0].Semisentence k}
    (h : Defined R φ) : Defined R (φ.ofZero ℌ) := Defined.mk <|
  match ℌ with
  | 𝚺-[ℬ, m] => by intro _; simp
  | 𝚷-[ℬ, m] => by intro _; simp
  | 𝚫-[ℬ, m] =>
    ⟨HierarchySymbol.Semiformula.ProperOn.of_zero (ℬ := ℬ) (M := V)
        (Γ' := 𝚺) φ m, by intro _; simp⟩

lemma of_iff {P Q : (Fin k → V) → Prop} (h : ∀ x, P x ↔ Q x)
    {φ : ℌ.Semisentence k} (H : Defined Q φ) : Defined P φ := by
  rwa [show P = Q from by funext v; simp [h]]

lemma to_definable (φ : ℌ.Semisentence k) (hP : Defined P φ) :
    ℌ.Definable P := ⟨φ.rew Rew.emb, by
      match ℌ with
      | 𝚺-[ℬ, _] => intro; simp [hP.iff]
      | 𝚷-[ℬ, _] => intro; simp [hP.iff]
      | 𝚫-[ℬ, _] => exact ⟨
          fun v ↦ by rcases φ; simpa [HierarchySymbol.Semiformula.rew]
            using hP.proper.rew Rew.emb v,
          by intro; simp⟩⟩

lemma to_definable₀ {φ : 𝚺-[ℬ, 0].Semisentence k} (hP : Defined P φ) :
    ℌ.Definable P := Defined.to_definable (φ.ofZero ℌ) hP.of_zero

end Defined

namespace DefinedFunction

lemma of_eq {f g : (Fin k → V) → V} (h : ∀ x, f x = g x)
    {φ : ℌ.Semisentence (k + 1)} (H : DefinedFunction f φ) : DefinedFunction g φ :=
  Defined.of_iff (by intro; simp [h]) H

lemma graph_delta [L.Eq] [Tarski.Structure.Eq L V] {f : (Fin k → V) → V}
    {φ : 𝚺-[ℬ, m].Semisentence (k + 1)}
    (h : DefinedFunction f φ) : DefinedFunction f φ.graphDelta :=
  ⟨by
      cases m with
      | zero =>
        exact HierarchySymbol.Semiformula.ProperOn.of_zero (ℬ := ℬ) (M := V)
          (Γ' := 𝚺) φ 0
      | succ m =>
        simp only [Semiformula.graphDelta]
        intro e
        simp; tauto,
   by intro v; simp⟩

end DefinedFunction

namespace IsDefinedByWithParam

lemma df {R : (Fin k → V) → Prop} {φ : ℌ.Semiformula V k} (h : IsDefinedByWithParam R φ) :
  FirstOrder.IsDefinedByWithParam R φ.val :=
  match ℌ with
  | 𝚺-[ℬ, _] => h
  | 𝚷-[ℬ, _] => h
  | 𝚫-[ℬ, _] => h.2

lemma iff {R : (Fin k → V) → Prop} {φ : ℌ.Semiformula V k} (h : IsDefinedByWithParam R φ) {v} :
    φ.val.Eval v id ↔ R v := h.df _

lemma proper {R : (Fin k → V) → Prop} {m} {φ : 𝚫-[ℬ, m].Semiformula V k}
    (h : IsDefinedByWithParam R φ) : φ.ProperWithParamOn V := h.1

end IsDefinedByWithParam

namespace DefinableRel

@[simp] instance eq [L.Eq] [Tarski.Structure.Eq L V] : ℌ.DefinableRel (Eq : V → V → Prop) :=
  Defined.to_definable₀ (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Hierarchy.of_open (by simp))) ⟨by intro _; simp⟩

@[simp] instance lt [L.LT] [LT V] [Tarski.Structure.LT L V] :
    ℌ.DefinableRel (LT.lt : V → V → Prop) :=
  Defined.to_definable₀ (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Hierarchy.of_open (by simp))) ⟨by intro _; simp⟩

@[simp] instance mem [L.Mem] [Membership V V] [Tarski.Structure.Mem L V] :
    ℌ.DefinableRel (fun x y : V ↦ x ∈ y) :=
  Defined.to_definable₀ (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Hierarchy.of_open (by simp))) ⟨by intro _; simp⟩

end DefinableRel

namespace Definable

lemma mk' {ℌ : HierarchySymbol ℬ} (φ : ℌ.Semiformula V k) (H : IsDefinedByWithParam P φ) :
  ℌ.Definable P := ⟨φ, H⟩

lemma mkPolarity {Γ : Polarity} (φ : FirstOrder.Semiformula L V k)
    (hp : ℬ.Hierarchy Γ m φ) (hP : ∀ v, P v ↔ φ.Eval v id) :
    Γ-[ℬ, m].Definable P :=
  match Γ with
  | 𝚺 => ⟨.mkSigma φ hp, by intro v; simp [hP]⟩
  | 𝚷 => ⟨.mkPi φ hp, by intro v; simp [hP]⟩

lemma of_zero (h : (Γ'-[ℬ, 0]).Definable P) {ℌ : HierarchySymbol ℬ} : ℌ.Definable P := by
  rcases h with ⟨φ, hφ⟩
  apply Definable.mk' (φ.ofZero ℌ)
  match ℌ with
  | 𝚺-[ℬ, m] | 𝚷-[ℬ, m] => intro _; simp [hφ.iff]
  | 𝚫-[ℬ, m] =>
    constructor
    · simp [HierarchySymbol.Semiformula.ProperWithParamOn,
        HierarchySymbol.Semiformula.ofZero]
    · intro _; simp [hφ.iff]

instance [𝚺-[ℬ, 0].Definable P] (ℌ : HierarchySymbol ℬ) :
    ℌ.Definable P := of_zero (Γ' := 𝚺) inferInstance

lemma of_deltaOne {Γ m} (h : 𝚫-[ℬ, 1].Definable P) : Γ-[ℬ, m+1].Definable P := by
  rcases h with ⟨φ, h⟩
  apply Definable.mk' (φ.ofDeltaOne Γ m)
  match Γ with
  | 𝚺 => intro _; simp [HierarchySymbol.Semiformula.ofDeltaOne, h.iff,
    HierarchySymbol.Semiformula.val_sigma]
  | 𝚷 => intro _; simp [HierarchySymbol.Semiformula.ofDeltaOne, h.iff, h.proper.iff']
  | 𝚫 => exact ⟨by intro _; simp [HierarchySymbol.Semiformula.ofDeltaOne, h.iff,
    HierarchySymbol.Semiformula.val_sigma, h.proper.iff'],
    by intro _; simp [HierarchySymbol.Semiformula.ofDeltaOne, h.df.iff,
      HierarchySymbol.Semiformula.val_sigma]⟩

lemma of_delta (h : 𝚫-[ℬ, m].Definable P) : Γ-[ℬ, m].Definable P := by
  rcases h with ⟨φ, h⟩
  match Γ with
  | 𝚺 => exact ⟨φ.sigma, by intro v; simp [HierarchySymbol.Semiformula.val_sigma, h.df.iff]⟩
  | 𝚷 => exact ⟨φ.pi, by intro v; simp [←h.proper v, HierarchySymbol.Semiformula.val_sigma,
    h.df.iff]⟩
  | 𝚫 => exact ⟨φ, h⟩

instance [𝚫-[ℬ, m].Definable P] (Γ) : Γ-[ℬ, m].Definable P := of_delta inferInstance

lemma delta_iff_sigma_and_pi : 𝚫-[ℬ, m].Definable P ↔
    𝚷-[ℬ, m].Definable P ∧ 𝚺-[ℬ, m].Definable P := by
  constructor
  · intro h
    exact ⟨of_delta (Γ := 𝚷) h, of_delta (Γ := 𝚺) h⟩
  · rintro ⟨hπ, hσ⟩
    rcases hσ with ⟨φ, hφ⟩
    rcases hπ with ⟨ψ, hψ⟩
    exact ⟨.mkDelta φ ψ, by intro v; simp [hφ.df.iff, hψ.df.iff],
      by intro v; simp [hφ.df.iff]⟩

lemma of_sigma_of_pi (hσ : 𝚺-[ℬ, m].Definable P) (hπ : 𝚷-[ℬ, m].Definable P) :
    Γ-[ℬ, m].Definable P :=
  match Γ with
  | 𝚺 => hσ
  | 𝚷 => hπ
  | 𝚫 => by
    rcases hσ with ⟨φ, hp⟩; rcases hπ with ⟨ψ, hq⟩
    exact ⟨.mkDelta φ ψ, by intro v; simp [hp.df.iff, hq.df.iff], by intro v; simp [hp.df.iff]⟩

lemma of_lt {C : HierarchySymbol ℬ} {s : ℕ} (hP : C.Definable P) (h : C.rank < s) :
    Γ-[ℬ, s].Definable P := by
  rcases hP with ⟨φ, hφ⟩
  exact .of_sigma_of_pi
    (.mkPolarity (Γ := 𝚺) φ.val (φ.hierarchy_of_lt h) fun _ ↦ hφ.iff.symm)
    (.mkPolarity (Γ := 𝚷) φ.val (φ.hierarchy_of_lt h) fun _ ↦ hφ.iff.symm)

lemma of_iff (H : ℌ.Definable Q) (h : ∀ x, P x ↔ Q x) : ℌ.Definable P := by
  rwa [show P = Q from by funext v; simp [h]]

lemma retraction (h : ℌ.Definable P) (f : Fin k → Fin l) :
    ℌ.Definable fun v ↦ P fun i ↦ v (f i) := by
  rcases h with ⟨φ, h⟩
  apply Definable.mk' (φ.rew <| Rew.subst fun x ↦ #(f x))
  match ℌ with
  | 𝚺-[ℬ, _] | 𝚷-[ℬ, _] => intro; simp [h.iff, Function.comp_def]
  | 𝚫-[ℬ, _] => exact ⟨h.proper.rew _, by intro; simp [h.iff, Function.comp_def]⟩

lemma retractiont (h : ℌ.Definable P) (f : Fin k → Semiterm L V n) :
    ℌ.Definable fun v ↦ P (fun i ↦ (f i).val v id) := by
  rcases h with ⟨φ, h⟩
  exact ⟨φ.rew (Rew.subst f),
  match ℌ with
  | 𝚺-[ℬ, _] | 𝚷-[ℬ, _] => by intro; simp [h.df.iff, Function.comp_def]
  | 𝚫-[ℬ, _] => ⟨h.proper.rew _, by intro; simp [h.df.iff, Function.comp_def]⟩⟩

@[simp] instance const {P : Prop} : ℌ.Definable (fun _ : Fin k → V ↦ P) := by
  by_cases hP : P
  · apply Definable.mk' ⊤
    match ℌ with
    | 𝚺-[ℬ, m] | 𝚷-[ℬ, m] => intro v; simp [hP]
    | 𝚫-[ℬ, m] => exact ⟨by simp, by intro v; simp [hP]⟩
  · apply Definable.mk' ⊥
    match ℌ with
    | 𝚺-[ℬ, m] | 𝚷-[ℬ, m] => intro v; simp [hP]
    | 𝚫-[ℬ, m] => exact ⟨by simp, by intro v; simp [hP]⟩

lemma and (hP : ℌ.Definable P) (hQ : ℌ.Definable Q) : ℌ.Definable fun x ↦ P x ∧ Q x := by
  rcases hP with ⟨φ, hP⟩
  rcases hQ with ⟨ψ, hQ⟩
  apply Definable.mk' (φ ⋏ ψ)
  match ℌ with
  | 𝚺-[ℬ, m] | 𝚷-[ℬ, m] => intro v; simp [hP.iff, hQ.iff]
  | 𝚫-[ℬ, m] => exact ⟨hP.proper.and hQ.proper, by intro v; simp [hP.iff, hQ.iff]⟩

lemma or (hP : ℌ.Definable P) (hQ : ℌ.Definable Q) : ℌ.Definable fun x ↦ P x ∨ Q x := by
  rcases hP with ⟨φ, hP⟩
  rcases hQ with ⟨ψ, hQ⟩
  apply Definable.mk' (φ ⋎ ψ)
  match ℌ with
  | 𝚺-[ℬ, m] | 𝚷-[ℬ, m] => intro v; simp [hP.iff, hQ.iff]
  | 𝚫-[ℬ, m] => exact ⟨hP.proper.or hQ.proper, by intro v; simp [hP.iff, hQ.iff]⟩

lemma notSigma (h : 𝚺-[ℬ, m].Definable P) : 𝚷-[ℬ, m].Definable fun x ↦ ¬P x := by
  rcases h with ⟨φ, h⟩; exact Definable.mk' φ.negSigma fun v ↦ by simp [h.iff]

lemma notPi (h : 𝚷-[ℬ, m].Definable P) : 𝚺-[ℬ, m].Definable fun x ↦ ¬P x := by
  rcases h with ⟨φ, h⟩
  exact Definable.mk' φ.negPi fun v ↦ by simp [h.iff]

lemma notDelta (h : 𝚫-[ℬ, m].Definable P) : 𝚫-[ℬ, m].Definable fun x ↦ ¬P x := by
  rcases h with ⟨φ, h⟩
  exact Definable.mk' (∼φ) ⟨h.proper.neg, by intro v; simp [h.proper.eval_neg, h.iff]⟩

lemma not (h : Γ.alt-[ℬ, m].Definable P) :
    Γ-[ℬ, m].Definable (fun v ↦ ¬P v) :=
  match Γ with
  | 𝚺 => h.notPi
  | 𝚷 => h.notSigma
  | 𝚫 => h.notDelta

lemma impDelta (hp : 𝚫-[ℬ, m].Definable P) (hq : 𝚫-[ℬ, m].Definable Q) :
    𝚫-[ℬ, m].Definable fun x ↦ P x → Q x := (hp.notDelta.or hq).of_iff (by intro x; simp
      [imp_iff_not_or])

lemma imp (h₁ : Γ.alt-[ℬ, m].Definable P) (h₂ : Γ-[ℬ, m].Definable Q) :
    Γ-[ℬ, m].Definable (fun v ↦ P v → Q v) :=
  (h₁.not.or h₂).of_iff fun _ ↦ imp_iff_not_or

lemma biconditional (h₁ : 𝚫-[ℬ, m].Definable P) (h₂ : 𝚫-[ℬ, m].Definable Q) {Γ} :
    Γ-[ℬ, m].Definable (fun v ↦ P v ↔ Q v) :=
  .of_delta <| ((h₁.impDelta h₂).and (h₂.impDelta h₁)).of_iff <| by intro v; simp
    [iff_iff_implies_and_implies]

lemma ball {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin k → V) → V → Prop}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : Semiterm L V k) :
    ℌ.Definable fun v ↦ ∀ x, R.val ![x, t.val v id] → P v x := by
  rcases h with ⟨φ, h⟩
  match ℌ with
  | 𝚺-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.ball hR t φ, by intro v; simp [h.iff]⟩
  | 𝚷-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.ball hR t φ, by intro v; simp [h.iff]⟩
  | 𝚫-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.ball hR t φ, ⟨h.proper.ball hR,
    by intro v; simp [h.iff]⟩⟩

lemma bexs {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin k → V) → V → Prop}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : Semiterm L V k) :
    ℌ.Definable fun v ↦ ∃ x, R.val ![x, t.val v id] ∧ P v x := by
  rcases h with ⟨φ, h⟩
  match ℌ with
  | 𝚺-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.bexs hR t φ, by intro v; simp [h.iff]⟩
  | 𝚷-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.bexs hR t φ, by intro v; simp [h.iff]⟩
  | 𝚫-[ℬ, m] => exact ⟨HierarchySymbol.Semiformula.bexs hR t φ, ⟨h.proper.bexs hR,
    by intro v; simp [h.iff]⟩⟩

lemma exs {P : (Fin k → V) → V → Prop} (h : 𝚺-[ℬ, m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    𝚺-[ℬ, m + 1].Definable fun v ↦ ∃ x, P v x := by
  rcases h with ⟨φ, h⟩; exact ⟨φ.exs, by intro _; simp [h.iff]⟩

lemma all {P : (Fin k → V) → V → Prop} (h : 𝚷-[ℬ, m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    𝚷-[ℬ, m + 1].Definable fun v ↦ ∀ x, P v x := by
  rcases h with ⟨φ, h⟩; exact ⟨φ.all, by intro _; simp [h.iff]⟩

lemma ballCons {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin (k + 1) → V) → Prop}
    (h : ℌ.Definable P) (t : Semiterm L V k) :
    ℌ.Definable fun v ↦ ∀ x, R.val ![x, t.val v id] → P (x :> v) :=
  ball hR (P := fun v x ↦ P (x :> v)) (h.of_iff fun w ↦ by simp) t

lemma bexsCons {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin (k + 1) → V) → Prop}
    (h : ℌ.Definable P) (t : Semiterm L V k) :
    ℌ.Definable fun v ↦ ∃ x, R.val ![x, t.val v id] ∧ P (x :> v) :=
  bexs hR (P := fun v x ↦ P (x :> v)) (h.of_iff fun w ↦ by simp) t

lemma exsCons {P : (Fin (k + 1) → V) → Prop} (h : 𝚺-[ℬ, m + 1].Definable P) :
    𝚺-[ℬ, m + 1].Definable fun v ↦ ∃ x, P (x :> v) :=
  exs (P := fun v x ↦ P (x :> v)) (h.of_iff fun w ↦ by simp)

lemma conj₂ (Γ : List ι) {R : ι → (Fin k → V) → Prop} (hR : ∀ i, ℌ.Definable (R i)) :
    ℌ.Definable fun x ↦ ∀ i ∈ Γ, R i x :=
  match Γ with
  |          [] => by simp
  |         [i] => by simpa using hR i
  | i :: j :: Γ => by simpa using (hR i).and (conj₂ (j :: Γ) hR)

lemma disj₂ (Γ : List ι) {R : ι → (Fin k → V) → Prop} (hR : ∀ i, ℌ.Definable (R i)) :
    ℌ.Definable fun x ↦ ∃ i ∈ Γ, R i x :=
  match Γ with
  |          [] => by simp
  |         [i] => by simpa using hR i
  | i :: j :: Γ => by simpa using (hR i).or (disj₂ (j :: Γ) hR)

open Classical in
lemma fconj (s : Finset ι) {R : ι → (Fin k → V) → Prop} (h : ∀ i, ℌ.Definable (R i)) :
    ℌ.Definable fun x ↦ ∀ i ∈ s, R i x := by simpa using conj₂ s.toList h

open Classical in
lemma fdisj (s : Finset ι) {R : ι → (Fin k → V) → Prop} (h : ∀ i, ℌ.Definable (R i)) :
    ℌ.Definable fun x ↦ ∃ i ∈ s, R i x := by simpa using disj₂ s.toList h

lemma fintype_all {ι : Type*} [Finite ι] {P : ι → (Fin k → V) → Prop}
    (h : ∀ i, ℌ.Definable fun w : Fin k → V ↦ P i w) :
    ℌ.Definable fun v : Fin k → V ↦ ∀ i, P i v := by
  classical
  simpa using fconj (s := @Finset.univ ι (Fintype.ofFinite ι)) h

lemma fintype_exs {ι : Type*} [Finite ι] {P : ι → (Fin k → V) → Prop}
    (h : ∀ i, ℌ.Definable fun w : Fin k → V ↦ P i w) :
    ℌ.Definable fun v : Fin k → V ↦ ∃ i, P i v := by
  classical
  simpa using fdisj (s := @Finset.univ ι (Fintype.ofFinite ι)) h

lemma equal' [L.Eq] [Tarski.Structure.Eq L V] (i j : Fin k) : ℌ.Definable fun v : Fin k → V
  ↦ v i = v j := by
  simpa using retraction DefinableRel.eq ![i, j]

lemma of_sigma [L.Eq] [Tarski.Structure.Eq L V] {f : (Fin k → V) → V}
    (h : 𝚺-[ℬ, m].DefinableFunction f) {Γ} : Γ-[ℬ, m].DefinableFunction f := by
  cases m with
  | zero => exact of_zero h
  | succ m =>
    apply of_sigma_of_pi
    · exact h
    · have : 𝚷-[ℬ, m + 1].Definable fun v ↦ ∀ y, y = f (v ·.succ) → v 0 = y := all <| imp
        (by simpa using retraction h (0 :> (·.succ.succ)))
        (by simpa using equal' 1 0)
      exact this.of_iff fun v ↦ by simp

lemma exsVec {k l} {P : (Fin k → V) → (Fin l → V) → Prop}
    (h : 𝚺-[ℬ, m + 1].Definable fun w : Fin (k + l) → V ↦ P (fun i ↦ w (i.castAdd l)) (fun j ↦
      w (j.natAdd k))) :
    𝚺-[ℬ, m + 1].Definable fun v : Fin k → V ↦ ∃ ys : Fin l → V, P v ys := by
  induction l generalizing k
  case zero => simpa [Matrix.empty_eq] using h
  case succ l ih =>
    suffices 𝚺-[ℬ, m + 1].Definable fun v : Fin k → V ↦ ∃ y, ∃ ys : Fin l → V, P v (y :> ys) by
      apply of_iff this; intro x
      constructor
      · rintro ⟨ys, h⟩; exact ⟨ys 0, (ys ·.succ), by simpa using h⟩
      · rintro ⟨y, ys, h⟩; exact ⟨_, h⟩
    apply exs
    apply ih
    let g : Fin (k + (l + 1)) → Fin (k + 1 + l) := Matrix.vecAppend rfl (fun x ↦
      x.succ.castAdd l) (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    exact of_iff (retraction h g) (by
      intro v; simp only [g]
      apply iff_of_eq; congr
      · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
      · ext i
        cases i using Fin.cases with
        | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
        | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite])

lemma allVec {k l} {P : (Fin k → V) → (Fin l → V) → Prop}
    (h : 𝚷-[ℬ, m + 1].Definable fun w : Fin (k + l) → V ↦ P (fun i ↦ w (i.castAdd l)) (fun j ↦
      w (j.natAdd k))) :
    𝚷-[ℬ, m + 1].Definable fun v : Fin k → V ↦ ∀ ys : Fin l → V, P v ys := by
  induction l generalizing k
  case zero => simpa [Matrix.empty_eq] using h
  case succ l ih =>
    suffices 𝚷-[ℬ, m + 1].Definable fun v : Fin k → V ↦ ∀ y, ∀ ys : Fin l → V, P v (y :> ys) by
      apply of_iff this; intro x
      constructor
      · intro h y ys; apply h
      · intro h ys; simpa using h (ys 0) (ys ·.succ)
    apply all; apply ih
    let g : Fin (k + (l + 1)) → Fin (k + 1 + l) := Matrix.vecAppend rfl (fun x ↦
      x.succ.castAdd l) (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    exact of_iff (retraction h g) (by
      intro v; simp only [g]
      apply iff_of_eq; congr
      · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
      · ext i
        cases i using Fin.cases with
        | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
        | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite])

private lemma substitution_sigma {f : Fin k → (Fin l → V) → V}
    (hP : 𝚺-[ℬ, m + 1].Definable P)
    (hf : ∀ i, 𝚺-[ℬ, m + 1].DefinableFunction (f i)) :
    𝚺-[ℬ, m + 1].Definable fun z ↦ P (fun i ↦ f i z) := by
  have : 𝚺-[ℬ, m + 1].Definable fun z ↦ ∃ ys : Fin k → V, (∀ i, ys i = f i z) ∧ P ys := by
    apply exsVec; apply and
    · apply fintype_all; intro i
      simpa using retraction (hf i) (i.natAdd l :> fun i ↦ i.castAdd k)
    · exact retraction hP (Fin.natAdd l)
  exact of_iff this <| by
    intro v
    constructor
    · intro hP
      exact ⟨(f · v), by simp, hP⟩
    · rintro ⟨ys, hys, hP⟩
      have : ys = fun i ↦ f i v := funext hys
      rcases this; exact hP

private lemma substitution_pi {f : Fin k → (Fin l → V) → V}
    (hP : 𝚷-[ℬ, m + 1].Definable P)
    (hf : ∀ i, 𝚺-[ℬ, m + 1].DefinableFunction (f i)) :
    𝚷-[ℬ, m + 1].Definable fun z ↦ P (fun i ↦ f i z) := by
  have : 𝚷-[ℬ, m + 1].Definable fun z ↦ ∀ ys : Fin k → V, (∀ i, ys i = f i z) → P ys := by
    apply allVec; apply imp
    · apply fintype_all; intro i
      simpa using retraction (hf i) (i.natAdd l :> fun i ↦ i.castAdd k)
    · exact retraction hP (Fin.natAdd l)
  exact of_iff this <| by
    intro v
    constructor
    · intro h ys e
      have : ys = (f · v) := funext e
      rcases this; exact h
    · intro h; apply h _ (by simp)

lemma substitution {f : Fin k → (Fin l → V) → V}
    (hP : Γ-[ℬ, m + 1].Definable P) (hf : ∀ i, 𝚺-[ℬ, m + 1].DefinableFunction (f i)) :
    Γ-[ℬ, m + 1].Definable fun z ↦ P (fun i ↦ f i z) :=
  match Γ with
  | 𝚺 => substitution_sigma hP hf
  | 𝚷 => substitution_pi hP hf
  | 𝚫 => of_sigma_of_pi (substitution_sigma (of_delta hP) hf) (substitution_pi (of_delta hP) hf)

end Definable

lemma DefinablePred.comp {P : V → Prop} {k} {f : (Fin k → V) → V}
    (hP : Γ-[ℬ, m + 1].DefinablePred P) (hf : 𝚺-[ℬ, m + 1].DefinableFunction f) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f v)) :=
  Definable.substitution (f := ![f]) hP (by simpa using hf)

lemma DefinableRel.comp {P : V → V → Prop} {k} {f g : (Fin k → V) → V}
    (hP : Γ-[ℬ, m + 1].DefinableRel P)
    (hf : 𝚺-[ℬ, m + 1].DefinableFunction f) (hg : 𝚺-[ℬ, m + 1].DefinableFunction g) :
    Γ-[ℬ, m + 1].Definable fun v ↦ P (f v) (g v) :=
  Definable.substitution (f := ![f, g]) hP (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf,
    hg])

lemma DefinableRel₃.comp {k} {P : V → V → V → Prop} {f₁ f₂ f₃ : (Fin k → V) → V}
    (hP : Γ-[ℬ, m + 1].DefinableRel₃ P)
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃]) hP (by simp [Fin.forall_fin_iff_zero_and_forall_succ,
    hf₁, hf₂, hf₃])

lemma DefinableRel₄.comp {k} {P : V → V → V → V → Prop} {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    (hP : Γ-[ℬ, m + 1].DefinableRel₄ P)
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃,
    f₄]) hP (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf₁, hf₂, hf₃, hf₄])

lemma DefinableRel₅.comp {k} {P : V → V → V → V → V → Prop} {f₁ f₂ f₃ f₄ f₅ : (Fin k → V) → V}
    (hP : Γ-[ℬ, m + 1].DefinableRel₅ P)
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄)
    (hf₅ : 𝚺-[ℬ, m + 1].DefinableFunction f₅) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) :=
  Definable.substitution (f := ![f₁, f₂, f₃, f₄,
    f₅]) hP (by simp [Fin.forall_fin_iff_zero_and_forall_succ, hf₁, hf₂, hf₃, hf₄, hf₅])

namespace Definable

lemma comp₁ {k} {P : V → Prop} {f : (Fin k → V) → V}
    [Γ-[ℬ, m + 1].DefinablePred P]
    (hf : 𝚺-[ℬ, m + 1].DefinableFunction f) : Γ-[ℬ, m + 1].Definable fun v ↦ P (f v) :=
  DefinablePred.comp inferInstance hf

lemma comp₂ {k} {P : V → V → Prop} {f g : (Fin k → V) → V}
    [Γ-[ℬ, m + 1].DefinableRel P]
    (hf : 𝚺-[ℬ, m + 1].DefinableFunction f) (hg : 𝚺-[ℬ, m + 1].DefinableFunction g) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f v) (g v)) :=
  DefinableRel.comp inferInstance hf hg

lemma comp₃ {k} {P : V → V → V → Prop} {f₁ f₂ f₃ : (Fin k → V) → V}
    [Γ-[ℬ, m + 1].DefinableRel₃ P]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableRel₃.comp inferInstance hf₁ hf₂ hf₃

lemma comp₄ {k} {P : V → V → V → V → Prop} {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    [Γ-[ℬ, m + 1].DefinableRel₄ P]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  DefinableRel₄.comp inferInstance hf₁ hf₂ hf₃ hf₄

lemma comp₅ {k} {P : V → V → V → V → V → Prop} {f₁ f₂ f₃ f₄ f₅ : (Fin k → V) → V}
    [Γ-[ℬ, m + 1].DefinableRel₅ P]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄)
    (hf₅ : 𝚺-[ℬ, m + 1].DefinableFunction f₅) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) :=
  DefinableRel₅.comp inferInstance hf₁ hf₂ hf₃ hf₄ hf₅

end Definable

section

variable {ℌ : HierarchySymbol ℬ}

lemma DefinablePred.of_iff {P Q : V → Prop}
    (H : ℌ.DefinablePred Q) (h : ∀ x, P x ↔ Q x) : ℌ.DefinablePred P := by
  rwa [show P = Q from by funext v; simp [h]]

lemma DefinableFunction.graph {f : (Fin k → V) → V} (h : ℌ.DefinableFunction f) :
  ℌ.Definable fun v ↦ v 0 = f (v ·.succ) := h

instance DefinableFunction₁.graph {f : V → V} [h : ℌ.DefinableFunction₁ f] :
  ℌ.DefinableRel (Function.Graph f) := h

instance DefinableFunction₂.graph {f : V → V → V} [h : ℌ.DefinableFunction₂ f] :
  ℌ.DefinableRel₃ (Function.Graph₂ f) := h

instance DefinableFunction₃.graph {f : V → V → V → V} [h : ℌ.DefinableFunction₃ f] :
  ℌ.DefinableRel₄ (Function.Graph₃ f) := h

end

namespace DefinableFunction

variable {ℌ : HierarchySymbol ℬ} {f : (Fin k → V) → V}

lemma graph_delta [L.Eq] [Tarski.Structure.Eq L V]
    (h : 𝚺-[ℬ, m].DefinableFunction f) : 𝚫-[ℬ, m].DefinableFunction f := by
  rcases h with ⟨φ, h⟩
  exact ⟨φ.graphDelta, by
    cases m with
    | zero =>
      exact HierarchySymbol.Semiformula.ProperWithParamOn.of_zero (ℬ := ℬ) (M := V)
        (Γ' := 𝚺) φ 0
    | succ m =>
      simp only [Semiformula.graphDelta]
      intro e; simp [h.df.iff]; tauto,
  by intro v; simp [h.df.iff]⟩

instance [L.Eq] [Tarski.Structure.Eq L V] [h : 𝚺-[ℬ, m].DefinableFunction f] :
  𝚫-[ℬ, m].DefinableFunction f :=
  DefinableFunction.graph_delta h

instance [𝚺-[ℬ, 0].DefinableFunction f] : ℌ.DefinableFunction f := inferInstance

lemma of_sigmaOne [L.Eq] [Tarski.Structure.Eq L V]
    (h : 𝚺-[ℬ, 1].DefinableFunction f) {Γ m} : Γ-[ℬ, m + 1].DefinableFunction f :=
      Definable.of_deltaOne (graph_delta h)

@[simp] lemma var [L.Eq] [Tarski.Structure.Eq L V] {k} (i : Fin k) :
    ℌ.DefinableFunction (fun v : Fin k → V ↦ v i) :=
  .of_zero (Γ' := 𝚺) ⟨.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (#i.succ)]) (Hierarchy.of_open (by simp)), by intro _; simp⟩

@[simp] lemma const [L.Eq] [Tarski.Structure.Eq L V] {k} (c : V) :
    ℌ.DefinableFunction (fun _ : Fin k → V ↦ c) :=
  .of_zero (Γ' := 𝚺) ⟨.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.fvar c)]) (Hierarchy.of_open (by simp)), by intro v; simp⟩

@[simp] lemma term_retraction [L.Eq] [Tarski.Structure.Eq L V] (t : Semiterm L V n)
    (e : Fin n → Fin k) :
    ℌ.DefinableFunction fun v : Fin k → V ↦ t.val (fun x ↦ v (e x)) id :=
  .of_zero (Γ' := 𝚺)
    ⟨.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), ((Rew.subst (fun x ↦ #(e x).succ) t))]) (Hierarchy.of_open (by simp)),
      fun v ↦ by
    simp [Semiterm.val_substs, Function.comp_def]⟩

@[simp] lemma term [L.Eq] [Tarski.Structure.Eq L V] (t : Semiterm L V k) :
    ℌ.DefinableFunction fun v : Fin k → V ↦ t.val v id :=
  .of_zero (Γ' := 𝚺) ⟨.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), ((Rew.bShift t))]) (Hierarchy.of_open (by simp)),
    fun v ↦ by simp [Semiterm.val_bShift']⟩

lemma of_eq (g) (h : ∀ v, f v = g v) (H : ℌ.DefinableFunction f) : ℌ.DefinableFunction g := by
  rwa [show g = f from by funext v; simp [h]]

lemma retraction {n} (hf : ℌ.DefinableFunction f) (e : Fin k → Fin n) :
    ℌ.DefinableFunction fun v ↦ f (fun i ↦ v (e i)) :=
  have : ℌ.Definable fun v ↦ v 0 = f fun x ↦ v (e x).succ :=
    Definable.retraction hf (0 :> fun i ↦ (e i).succ)
  this.of_iff (by intro x; simp)

lemma retractiont {n} (hf : ℌ.DefinableFunction f) (t : Fin k → Semiterm L V n) :
    ℌ.DefinableFunction fun v ↦ f (fun i ↦ (t i).val v id) :=
  have := Definable.retractiont (n := n + 1) hf (#0 :> fun i ↦ Rew.bShift (t i))
  this.of_iff (by intro x; simp [Semiterm.val_bShift'])

lemma rel (h : ℌ.DefinableFunction f) :
  ℌ.Definable (fun v ↦ v 0 = f (v ·.succ)) := h

@[simp] lemma nth [L.Eq] [Tarski.Structure.Eq L V] (ℌ : HierarchySymbol ℬ) (i : Fin k) :
  ℌ.DefinableFunction fun w : Fin k → V ↦ w i := by
  apply Definable.of_zero (Γ' := 𝚺)
  exact ⟨.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar i.succ)]) (Hierarchy.of_open (by simp)), by intro v; simp⟩

lemma substitution [L.Eq] [Tarski.Structure.Eq L V] {f : Fin k → (Fin l → V) → V}
    (hF : Γ-[ℬ, m + 1].DefinableFunction F) (hf : ∀ i, 𝚺-[ℬ, m + 1].DefinableFunction (f i)) :
    Γ-[ℬ, m + 1].DefinableFunction fun z ↦ F (fun i ↦ f i z) := by
  simpa using Definable.substitution (f := (· 0) :> fun i w ↦ f i (w ·.succ)) hF <| by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Definable.retraction (hf i) (0 :> (·.succ.succ))

end DefinableFunction

lemma DefinableFunction₁.comp [L.Eq] [Tarski.Structure.Eq L V] {k} {F : V → V} {f : (Fin k → V) → V}
    [hF : Γ-[ℬ, m + 1].DefinableFunction₁ F] (hf : 𝚺-[ℬ, m + 1].DefinableFunction f) :
    Γ-[ℬ, m + 1].DefinableFunction (fun v ↦ F (f v)) :=
  DefinableFunction.substitution (f := ![f]) hF (by simp [hf])

lemma DefinableFunction₂.comp [L.Eq] [Tarski.Structure.Eq L V] {k} {F : V → V → V}
    {f₁ f₂ : (Fin k → V) → V}
    [hF : Γ-[ℬ, m + 1].DefinableFunction₂ F]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂) :
    Γ-[ℬ, m + 1].DefinableFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableFunction.substitution (f := ![f₁,
    f₂]) hF (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₃.comp [L.Eq] [Tarski.Structure.Eq L V] {k} {F : V → V → V → V}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    [hF : Γ-[ℬ, m + 1].DefinableFunction₃ F]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) :
    Γ-[ℬ, m + 1].DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂,
    f₃]) hF (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₄.comp [L.Eq] [Tarski.Structure.Eq L V] {k} {F : V → V → V → V → V}
  {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    [hF : Γ-[ℬ, m + 1].DefinableFunction₄ F]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄) :
    Γ-[ℬ, m + 1].DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂, f₃,
    f₄]) hF (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₅.comp [L.Eq] [Tarski.Structure.Eq L V] {k}
    {F : V → V → V → V → V → V} {f₁ f₂ f₃ f₄ f₅ : (Fin k → V) → V}
    [hF : Γ-[ℬ, m + 1].DefinableFunction₅ F]
    (hf₁ : 𝚺-[ℬ, m + 1].DefinableFunction f₁) (hf₂ : 𝚺-[ℬ, m + 1].DefinableFunction f₂)
    (hf₃ : 𝚺-[ℬ, m + 1].DefinableFunction f₃) (hf₄ : 𝚺-[ℬ, m + 1].DefinableFunction f₄)
    (hf₅ : 𝚺-[ℬ, m + 1].DefinableFunction f₅) :
    Γ-[ℬ, m + 1].DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) :=
  DefinableFunction.substitution (f := ![f₁, f₂, f₃, f₄,
    f₅]) hF (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

namespace Definable

lemma ball_operator {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {Γ}
    {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺-[ℬ, m + 1].DefinableFunction f)
    (h : Γ-[ℬ, m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ ∀ x, R.val ![x, f v] → P v x) := by
  rcases hf with ⟨bf, hbf⟩
  rcases h with ⟨φ, hp⟩
  match Γ with
  | 𝚺 => exact
    ⟨ .mkSigma (∃¹ (bf.val ⋏ (∀¹[R.operator ![#0, #1]] φ.val ⇜ (#0 :> (#·.succ.succ)))))
        (.exs (.and bf.sigma_prop (Hierarchy.ball hR (by simp) (φ.sigma_prop.rew _)))),
      by intro v; simp [hbf.df.iff, hp.df.iff] ⟩
  | 𝚷 => exact
    ⟨ .mkPi (∀¹ (bf.val 🡒 (∀¹[R.operator ![#0, #1]] φ.val ⇜ (#0 :> (#·.succ.succ)))))
        (.all (Hierarchy.imp_iff.mpr ⟨bf.sigma_prop,
          Hierarchy.ball hR (by simp) (φ.pi_prop.rew _)⟩)),
      by intro v; simp [hbf.df.iff, hp.df.iff] ⟩
  | 𝚫 =>
    exact .of_sigma_of_pi
      ⟨ .mkSigma (∃¹ (bf.val ⋏ (∀¹[R.operator ![#0, #1]] φ.sigma.val ⇜ (#0 :> (#·.succ.succ)))))
        (.exs (.and bf.sigma_prop (Hierarchy.ball hR (by simp) (φ.sigma.sigma_prop.rew _)))),
          by intro v; simp [hbf.df.iff, hp.df.iff, HierarchySymbol.Semiformula.val_sigma] ⟩
      ⟨ .mkPi (∀¹ (bf.val 🡒 (∀¹[R.operator ![#0, #1]] φ.pi.val ⇜ (#0 :> (#·.succ.succ)))))
        (.all (Hierarchy.imp_iff.mpr ⟨bf.sigma_prop,
          Hierarchy.ball hR (by simp) (φ.pi.pi_prop.rew _)⟩)),
        by intro v; simp [hbf.df.iff, hp.df.iff, hp.proper.iff'] ⟩

lemma bexs_operator {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {Γ}
    {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺-[ℬ, m + 1].DefinableFunction f)
    (h : Γ-[ℬ, m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γ-[ℬ, m + 1].Definable (fun v ↦ ∃ x, R.val ![x, f v] ∧ P v x) := by
  rcases hf with ⟨bf, hbf⟩
  rcases h with ⟨φ, hp⟩
  match Γ with
  | 𝚺 => exact
    ⟨ .mkSigma (∃¹ (bf.val ⋏ (∃¹[R.operator ![#0, #1]] φ.val ⇜ (#0 :> (#·.succ.succ)))))
        (.exs (.and bf.sigma_prop (Hierarchy.bexs hR (by simp) (φ.sigma_prop.rew _)))),
      by intro v; simp [hbf.df.iff, hp.df.iff] ⟩
  | 𝚷 => exact
    ⟨ .mkPi (∀¹ (bf.val 🡒 (∃¹[R.operator ![#0, #1]] φ.val ⇜ (#0 :> (#·.succ.succ)))))
        (.all (Hierarchy.imp_iff.mpr ⟨bf.sigma_prop,
          Hierarchy.bexs hR (by simp) (φ.pi_prop.rew _)⟩)),
      by intro v; simp [hbf.df.iff, hp.df.iff] ⟩
  | 𝚫 =>
    exact .of_sigma_of_pi
      ⟨ .mkSigma (∃¹ (bf.val ⋏ (∃¹[R.operator ![#0, #1]] φ.sigma.val ⇜ (#0 :> (#·.succ.succ)))))
        (.exs (.and bf.sigma_prop (Hierarchy.bexs hR (by simp) (φ.sigma.sigma_prop.rew _)))),
          by intro v; simp [hbf.df.iff, hp.df.iff, HierarchySymbol.Semiformula.val_sigma] ⟩
      ⟨ .mkPi (∀¹ (bf.val 🡒 (∃¹[R.operator ![#0, #1]] φ.pi.val ⇜ (#0 :> (#·.succ.succ)))))
        (.all (Hierarchy.imp_iff.mpr ⟨bf.sigma_prop,
          Hierarchy.bexs hR (by simp) (φ.pi.pi_prop.rew _)⟩)),
        by intro v; simp [hbf.df.iff, hp.df.iff, hp.proper.iff'] ⟩

end Definable

attribute [aesop 5 (rule_sets := [Definability]) safe]
  DefinableFunction₁.comp
  DefinableFunction₂.comp
  DefinableFunction₃.comp
  DefinableFunction₄.comp
  DefinableFunction₅.comp

attribute [aesop 6 (rule_sets := [Definability]) safe]
  Definable.comp₁
  Definable.comp₂
  Definable.comp₃
  Definable.comp₄
  Definable.comp₅
  Definable.const

attribute [aesop 8 (rule_sets := [Definability]) safe]
  Definable.ball_operator
  Definable.bexs_operator

attribute [aesop 10 (rule_sets := [Definability]) safe]
  Definable.not
  Definable.imp
  Definable.biconditional

attribute [aesop 11 (rule_sets := [Definability]) safe]
  Definable.and
  Definable.or
  Definable.all
  Definable.exs

/-! ### Auxiliary lemmata for aesop  -/

section

variable (P : (Fin k → V) → Prop) (f : (Fin k → V) → V)

instance [𝚺-[ℬ, 1].Definable P] : 𝚺-[ℬ, 0+1].Definable P := inferInstance

instance [𝚷-[ℬ, 1].Definable P] : 𝚷-[ℬ, 0+1].Definable P := inferInstance

instance [𝚫-[ℬ, 1].Definable P] : 𝚫-[ℬ, 0+1].Definable P := inferInstance

instance [𝚺-[ℬ, 1].DefinableFunction f] : 𝚺-[ℬ, 0+1].DefinableFunction f := inferInstance

instance [𝚷-[ℬ, 1].DefinableFunction f] : 𝚷-[ℬ, 0+1].DefinableFunction f := inferInstance

instance [𝚫-[ℬ, 1].DefinableFunction f] : 𝚫-[ℬ, 0+1].DefinableFunction f := inferInstance

instance [𝚺-[ℬ, 2].Definable P] : 𝚺-[ℬ, 0+1+1].Definable P := inferInstance

instance [𝚷-[ℬ, 2].Definable P] : 𝚷-[ℬ, 0+1+1].Definable P := inferInstance

instance [𝚫-[ℬ, 2].Definable P] : 𝚫-[ℬ, 0+1+1].Definable P := inferInstance

instance [𝚺-[ℬ, 2].DefinableFunction f] : 𝚺-[ℬ, 0+1+1].DefinableFunction f := inferInstance

instance [𝚷-[ℬ, 2].DefinableFunction f] : 𝚷-[ℬ, 0+1+1].DefinableFunction f := inferInstance

instance [𝚫-[ℬ, 2].DefinableFunction f] : 𝚫-[ℬ, 0+1+1].DefinableFunction f := inferInstance

end



end HierarchySymbol

variable {L : Language} {ℬ : FirstOrder.Bounding L}
variable {V : Type*} [Tarski.Structure L V] {Γ : Polarity} {s k : ℕ}

variable {ξ : Type*}

lemma definable_of_hierarchy {φ : FirstOrder.Semiformula L ξ k} (hφ : ℬ.Hierarchy Γ s φ)
    (e : ξ → V) :
    Γ-[ℬ, s].Definable fun v ↦ φ.Eval v e :=
  .mkPolarity (Rew.rewriteMap e ▹ φ) (hφ.rew _) fun _ ↦ by simp [Semiformula.eval_rewriteMap]

lemma definablePred_of_hierarchy {φ : FirstOrder.Semiformula L ξ 1} (hφ : ℬ.Hierarchy Γ s φ)
    (e : ξ → V) : Γ-[ℬ, s].DefinablePred fun x ↦ φ.Eval ![x] e :=
  (definable_of_hierarchy hφ e).of_iff fun v ↦ by
    have h : ![v 0] = v := (Matrix.fun_eq_vec_one v).symm
    simp [h]

lemma definableRel_of_hierarchy {φ : FirstOrder.Semiformula L ξ 2} (hφ : ℬ.Hierarchy Γ s φ)
    (e : ξ → V) : Γ-[ℬ, s].DefinableRel fun x y ↦ φ.Eval ![x, y] e :=
  (definable_of_hierarchy hφ e).of_iff fun v ↦ by
    have h : ![v 0, v 1] = v := (Matrix.fun_eq_vec_two v).symm
    simp [h]

namespace HierarchySymbol.Definable

@[elab_as_elim]
theorem sigma_succ_induction {V : Type*} [Tarski.Structure L V] {s : ℕ}
    {motive : (k : ℕ) → (P : (Fin k → V) → Prop) → 𝚺-[ℬ, s + 1].Definable P → Prop}
    (pi : ∀ {k} {P : (Fin k → V) → Prop} (hP : 𝚷-[ℬ, s].Definable P),
      motive k P (hP.of_lt (Nat.lt_succ_self s)))
    (and : ∀ {k} {P Q : (Fin k → V) → Prop}
      (hP : 𝚺-[ℬ, s + 1].Definable P)
      (hQ : 𝚺-[ℬ, s + 1].Definable Q),
      motive k P hP → motive k Q hQ →
      motive k (fun v ↦ P v ∧ Q v) (.and hP hQ))
    (or : ∀ {k} {P Q : (Fin k → V) → Prop}
      (hP : 𝚺-[ℬ, s + 1].Definable P)
      (hQ : 𝚺-[ℬ, s + 1].Definable Q),
      motive k P hP → motive k Q hQ →
      motive k (fun v ↦ P v ∨ Q v) (.or hP hQ))
    (ball : ∀ {k} {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin (k + 1) → V) → Prop}
      (t : Semiterm L V k)
      (hP : 𝚺-[ℬ, s + 1].Definable P),
      motive (k + 1) P hP →
      motive k (fun v ↦ ∀ x, R.val ![x, t.val v id] → P (x :> v)) (.ballCons hR hP t))
    (bexs : ∀ {k} {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) {P : (Fin (k + 1) → V) → Prop}
      (t : Semiterm L V k)
      (hP : 𝚺-[ℬ, s + 1].Definable P),
      motive (k + 1) P hP →
      motive k (fun v ↦ ∃ x, R.val ![x, t.val v id] ∧ P (x :> v)) (.bexsCons hR hP t))
    (exs : ∀ {k} {P : (Fin (k + 1) → V) → Prop} (hP : 𝚺-[ℬ, s + 1].Definable P),
      motive (k + 1) P hP → motive k (fun v ↦ ∃ x, P (x :> v)) (.exsCons hP))
    (k : ℕ) (P : (Fin k → V) → Prop) (hP : 𝚺-[ℬ, s + 1].Definable P) : motive k P hP := by
  obtain ⟨φ, hφ⟩ := id hP
  obtain rfl : P = fun v ↦ φ.val.Eval v id := funext fun v ↦ by simp [hφ.iff]
  have hd : ∀ {k} (ψ : FirstOrder.Semiformula L V k), ℬ.Hierarchy 𝚺 (s + 1) ψ →
    𝚺-[ℬ, s + 1].Definable fun v ↦ ψ.Eval v id := fun ψ hψ ↦ .mkPolarity ψ hψ fun _ ↦ Iff.rfl
  revert hP
  exact Hierarchy.sigma_succ_induction
    (P := fun k ψ ↦ ∀ h : 𝚺-[ℬ, s + 1].Definable fun v ↦ ψ.Eval v id,
      motive k (fun v ↦ ψ.Eval v id) h)
    (fun _ ψ h _ ↦ pi (.mkPolarity ψ h fun _ ↦ Iff.rfl))
    (fun _ ψ χ hψ hχ ihψ ihχ _ ↦ by
      simpa using and (hd ψ hψ) (hd χ hχ) (ihψ <| hd ψ hψ) (ihχ <| hd χ hχ))
    (fun _ ψ χ hψ hχ ihψ ihχ _ ↦ by
      simpa using or (hd ψ hψ) (hd χ hχ) (ihψ <| hd ψ hψ) (ihχ <| hd χ hχ))
    (fun _ hR _ t ψ hψ ih _ ↦ by simpa using ball hR t (hd ψ hψ) (ih <| hd ψ hψ))
    (fun _ hR _ t ψ hψ ih _ ↦ by simpa using bexs hR t (hd ψ hψ) (ih <| hd ψ hψ))
    (fun _ ψ hψ ih _ ↦ by simpa using exs (hd ψ hψ) (ih <| hd ψ hψ))
    k φ.val φ.sigma_prop

end HierarchySymbol.Definable

open HierarchySymbol

scoped notation Γ "-Predicate " P " via " φ => HierarchySymbol.DefinedPred Γ P φ
scoped notation Γ "-Relation " P " via " φ => HierarchySymbol.DefinedRel Γ P φ
scoped notation Γ "-Relation₃ " P " via " φ => HierarchySymbol.DefinedRel₃ Γ P φ
scoped notation Γ "-Relation₄ " P " via " φ => HierarchySymbol.DefinedRel₄ Γ P φ
scoped notation Γ "-Function₀ " c " via " φ => HierarchySymbol.DefinedFunction₀ Γ c φ
scoped notation Γ "-Function₁ " f " via " φ => HierarchySymbol.DefinedFunction₁ Γ f φ
scoped notation Γ "-Function₂ " f " via " φ => HierarchySymbol.DefinedFunction₂ Γ f φ
scoped notation Γ "-Function₃ " f " via " φ => HierarchySymbol.DefinedFunction₃ Γ f φ
scoped notation Γ "-Function₄ " f " via " φ => HierarchySymbol.DefinedFunction₄ Γ f φ
scoped notation Γ "-Function₅ " f " via " φ => HierarchySymbol.DefinedFunction₅ Γ f φ
scoped notation Γ "-Predicate " P => DefinablePred Γ P
scoped notation Γ "-Relation " P => DefinableRel Γ P
scoped notation Γ "-Relation₃ " P => DefinableRel₃ Γ P
scoped notation Γ "-Relation₄ " P => DefinableRel₄ Γ P
scoped notation Γ "-Relation₅ " P => DefinableRel₅ Γ P
scoped notation Γ "-Function₁ " f => DefinableFunction₁ Γ f
scoped notation Γ "-Function₂ " f => DefinableFunction₂ Γ f
scoped notation Γ "-Function₃ " f => DefinableFunction₃ Γ f
scoped notation Γ "-Function₄ " f => DefinableFunction₄ Γ f
scoped notation Γ "-Predicate[" V "] " P " via " φ => HierarchySymbol.DefinedPred (V := V) Γ P φ
scoped notation Γ "-Relation[" V "] " P " via " φ => HierarchySymbol.DefinedRel (V := V) Γ P φ
scoped notation Γ "-Relation₃[" V "] " P " via " φ => HierarchySymbol.DefinedRel₃ (V := V) Γ P φ
scoped notation Γ "-Relation₄[" V "] " P " via " φ => HierarchySymbol.DefinedRel₄ (V := V) Γ P φ
scoped notation Γ "-Function₀[" V "] " c " via " φ =>
  HierarchySymbol.DefinedFunction₀ (V := V) Γ c φ
scoped notation Γ "-Function₁[" V "] " f " via " φ =>
  HierarchySymbol.DefinedFunction₁ (V := V) Γ f φ
scoped notation Γ "-Function₂[" V "] " f " via " φ =>
  HierarchySymbol.DefinedFunction₂ (V := V) Γ f φ
scoped notation Γ "-Function₃[" V "] " f " via " φ =>
  HierarchySymbol.DefinedFunction₃ (V := V) Γ f φ
scoped notation Γ "-Function₄[" V "] " f " via " φ =>
  HierarchySymbol.DefinedFunction₄ (V := V) Γ f φ
scoped notation Γ "-Function₅[" V "] " f " via " φ =>
  HierarchySymbol.DefinedFunction₅ (V := V) Γ f φ
scoped notation Γ "-Predicate[" V "] " P => DefinablePred (V := V) Γ P
scoped notation Γ "-Relation[" V "] " P => DefinableRel (V := V) Γ P
scoped notation Γ "-Relation₃[" V "] " P => DefinableRel₃ (V := V) Γ P
scoped notation Γ "-Relation₄[" V "] " P => DefinableRel₄ (V := V) Γ P
scoped notation Γ "-Relation₅[" V "] " P => DefinableRel₅ (V := V) Γ P
scoped notation Γ "-Function₁[" V "] " f => DefinableFunction₁ (V := V) Γ f
scoped notation Γ "-Function₂[" V "] " f => DefinableFunction₂ (V := V) Γ f
scoped notation Γ "-Function₃[" V "] " f => DefinableFunction₃ (V := V) Γ f
scoped notation Γ "-Function₄[" V "] " f => DefinableFunction₄ (V := V) Γ f

end FFL.FirstOrder.Bounding
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability.Definable (from Vendor/Foundation/FirstOrder/Arithmetic/Definability/Definable.lean) -/


/-!
# Arithmetical aesop (config := { terminal := true }) (rule_sets := [Definability])
-/

section

namespace FFL.FirstOrder.Bounding.HierarchySymbol

open FFL.FirstOrder.Arithmetic
open PeanoMinus
open FFL.FirstOrder.Semiformula (Operator)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

namespace DefinableRel

@[simp] instance arithmetic_le [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableRel (LE.le : V → V → Prop) :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (by simp)) ⟨by intro _; simp⟩

end DefinableRel

namespace DefinableFunction₂

@[simp] instance arithmetic_add {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₂ ((· + ·) : V → V → V) :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)])]) (by simp)) ⟨by intro _; simp⟩

@[simp] instance arithmetic_mul {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₂ ((· * ·) : V → V → V) :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)])]) (by simp)) ⟨by intro _; simp⟩

@[simp] instance arithmetic_hAdd {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₂ (HAdd.hAdd : V → V → V) := arithmetic_add

@[simp] instance arithmetic_hMul {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₂ (HMul.hMul : V → V → V) := arithmetic_mul

end DefinableFunction₂

namespace DefinableFunction₁

@[simp] protected instance arithmetic_sq [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₁ fun x : V ↦ x ^ 2 :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 1)])]) (by simp)) ⟨by intro _; simp [sq]⟩

@[simp] instance arithmetic_pow3 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₁ fun x : V ↦ x ^ 3 :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 1)]), (Semiterm.bvar 1)])]) (by simp))
    ⟨by intro _; simp [Arithmetic.pow_three]⟩

@[simp] instance arithmetic_pow4 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} :
    ℌ.DefinableFunction₁ fun x : V ↦ x ^ 4 :=
  Defined.to_definable₀
    (φ := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 1), (Semiterm.bvar 1)]), (Semiterm.bvar 1)]), (Semiterm.bvar 1)])]) (by simp))
    ⟨by intro _; simp [pow_four]⟩

end DefinableFunction₁

namespace Definable

variable {k : ℕ} {Γ : SigmaPiDelta} {m : ℕ}

lemma arithmetic_ball {P : (Fin k → V) → V → Prop}
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∀ x < t.val v id, P v x :=
  ball (R := Operator.LT.lt) (by rfl) h t

lemma arithmetic_bexs {P : (Fin k → V) → V → Prop}
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∃ x < t.val v id, P v x :=
  bexs (R := Operator.LT.lt) (by rfl) h t

lemma arithmetic_ball' [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {P : (Fin k → V) → V → Prop} {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∀ x ≤ t.val v id, P v x :=
  (arithmetic_ball h (Semiterm.Operator.Add.add.operator ![(t), (Semiterm.numeral 1)])).of_iff fun _ ↦ by simp [lt_succ_iff_le]

lemma arithmetic_bexs' [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {P : (Fin k → V) → V → Prop} {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]}
    (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∃ x ≤ t.val v id, P v x :=
  (arithmetic_bexs h (Semiterm.Operator.Add.add.operator ![(t), (Semiterm.numeral 1)])).of_iff fun _ ↦ by simp [lt_succ_iff_le]

lemma arithmetic_ballCons {P : (Fin (k + 1) → V) → Prop}
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} (h : ℌ.Definable P)
    (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∀ x < t.val v id, P (x :> v) :=
  arithmetic_ball (P := fun v x ↦ P (x :> v)) (h.of_iff fun _ ↦ by simp) t

lemma arithmetic_bexsCons {P : (Fin (k + 1) → V) → Prop}
    {ℌ : HierarchySymbol ℬ[<, ℒₒᵣ]} (h : ℌ.Definable P)
    (t : ArithmeticSemiterm V k) :
    ℌ.Definable fun v ↦ ∃ x < t.val v id, P (x :> v) :=
  arithmetic_bexs (P := fun v x ↦ P (x :> v)) (h.of_iff fun _ ↦ by simp) t

lemma arithmetic_ball_lt {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[m + 1].Definable fun v ↦ ∀ x < f v, P v x :=
  ball_operator (R := Operator.LT.lt) (by rfl) hf h

lemma arithmetic_bexs_lt {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[m + 1].Definable fun v ↦ ∃ x < f v, P v x :=
  bexs_operator (R := Operator.LT.lt) (by rfl) hf h

lemma arithmetic_ball_le [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γᴬ_[m + 1].Definable (fun v ↦ ∀ x ≤ f v, P v x) := by
  have h₁ : Γᴬ_[m + 1].Definable (fun v ↦ ∀ x < f v + 1, P v x) :=
    arithmetic_ball_lt (DefinableFunction₂.comp hf (.const 1)) h
  exact h₁.of_iff fun v ↦ by simp [lt_succ_iff_le]

lemma arithmetic_bexs_le [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γᴬ_[m + 1].Definable (fun v ↦ ∃ x ≤ f v, P v x) := by
  have h₁ : Γᴬ_[m + 1].Definable (fun v ↦ ∃ x < f v + 1, P v x) :=
    arithmetic_bexs_lt (DefinableFunction₂.comp hf (.const 1)) h
  exact h₁.of_iff fun v ↦ by simp [lt_succ_iff_le]

lemma arithmetic_ball_lt' {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[m + 1].Definable fun v ↦ ∀ {x}, x < f v → P v x := arithmetic_ball_lt hf h

lemma arithmetic_ball_le' [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f)
    (h : Γᴬ_[m + 1].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[m + 1].Definable fun v ↦ ∀ {x}, x ≤ f v → P v x := arithmetic_ball_le hf h

@[elab_as_elim]
theorem arithmetic_sigma_succ_induction
    {motive : (k : ℕ) → (P : (Fin k → V) → Prop) → 𝚺ᴬ_[m + 1].Definable P → Prop}
    (pi : ∀ {k} {P : (Fin k → V) → Prop} (hP : 𝚷ᴬ_[m].Definable P),
      motive k P (hP.of_lt (Nat.lt_succ_self m)))
    (and : ∀ {k} {P Q : (Fin k → V) → Prop}
      (hP : 𝚺ᴬ_[m + 1].Definable P) (hQ : 𝚺ᴬ_[m + 1].Definable Q),
      motive k P hP → motive k Q hQ → motive k (fun v ↦ P v ∧ Q v) (.and hP hQ))
    (or : ∀ {k} {P Q : (Fin k → V) → Prop}
      (hP : 𝚺ᴬ_[m + 1].Definable P) (hQ : 𝚺ᴬ_[m + 1].Definable Q),
      motive k P hP → motive k Q hQ → motive k (fun v ↦ P v ∨ Q v) (.or hP hQ))
    (ball : ∀ {k} {P : (Fin (k + 1) → V) → Prop} (t : ArithmeticSemiterm V k)
      (hP : 𝚺ᴬ_[m + 1].Definable P),
      motive (k + 1) P hP → motive k (fun v ↦ ∀ x < t.val v id, P (x :> v))
        (arithmetic_ballCons hP t))
    (bexs : ∀ {k} {P : (Fin (k + 1) → V) → Prop} (t : ArithmeticSemiterm V k)
      (hP : 𝚺ᴬ_[m + 1].Definable P),
      motive (k + 1) P hP → motive k (fun v ↦ ∃ x < t.val v id, P (x :> v))
        (arithmetic_bexsCons hP t))
    (exs : ∀ {k} {P : (Fin (k + 1) → V) → Prop} (hP : 𝚺ᴬ_[m + 1].Definable P),
      motive (k + 1) P hP → motive k (fun v ↦ ∃ x, P (x :> v)) (.exsCons hP))
    (k : ℕ) (P : (Fin k → V) → Prop) (hP : 𝚺ᴬ_[m + 1].Definable P) : motive k P hP := by
  apply sigma_succ_induction
    (motive := motive) pi and or ?_ ?_ exs k P hP
  · intro k R hR P t hP ih
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa using ball t hP ih
  · intro k R hR P t hP ih
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa using bexs t hP ih

attribute [aesop 8 (rule_sets := [Definability]) safe]
  arithmetic_ball_lt arithmetic_ball_le arithmetic_bexs_lt arithmetic_bexs_le

end Definable

end FFL.FirstOrder.Bounding.HierarchySymbol
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability.BoundedDefinable (from Vendor/Foundation/FirstOrder/Arithmetic/Definability/BoundedDefinable.lean) -/


section
namespace FFL.FirstOrder

open scoped Arithmetic

variable {ξ : Type*} {n k l : ℕ}
variable {V : Type*} [ORingStructure V]
variable {ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]} {Γ Γ' : SigmaPiDelta}

namespace Arithmetic

open PeanoMinus

variable (ℌ)

class Bounded (f : (Fin k → V) → V) : Prop where
  bounded : ∃ t : ArithmeticSemiterm V k, ∀ v : Fin k → V, f v ≤ t.val v id

abbrev Bounded₁ (f : V → V) : Prop := Bounded (k := 1) (fun v ↦ f (v 0))

abbrev Bounded₂ (f : V → V → V) : Prop := Bounded (k := 2) (fun v ↦ f (v 0) (v 1))

abbrev Bounded₃ (f : V → V → V → V) : Prop := Bounded (k := 3) (fun v ↦ f (v 0) (v 1) (v 2))

instance (f : (Fin k → V) → V) [h : Bounded f] : Bounded f := by
  rcases h with ⟨t, ht⟩
  exact ⟨t, by simpa⟩

variable {ℌ}

namespace Bounded

@[simp] lemma var [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {k} (i : Fin k) : Bounded fun v : Fin k → V ↦ v i :=
  ⟨#i, by intro _; simp⟩

@[simp] lemma const [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {k} (c : V) : Bounded (fun _ : Fin k → V ↦ c) :=
  ⟨&c, by intro _; simp⟩

@[simp] lemma term_retraction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (t : ArithmeticSemiterm V n) (e : Fin n → Fin k) :
    Bounded fun v : Fin k → V ↦ t.val (fun x ↦ v (e x)) id :=
  ⟨Rew.subst (fun x ↦ #(e x)) t, by intro _; simp [Semiterm.val_substs, Function.comp_def]⟩

@[simp] lemma term [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (t : ArithmeticSemiterm V k) :
    Bounded fun v : Fin k → V => t.val v id :=
  ⟨t, by intro _; simp⟩

lemma retraction {f : (Fin k → V) → V} (hf : Bounded f) (e : Fin k → Fin n) :
    Bounded fun v ↦ f (fun i ↦ v (e i)) := by
  rcases hf with ⟨t, ht⟩
  exact ⟨Rew.subst (fun x ↦ #(e x)) t,
    by intro _; simp [Semiterm.val_substs, Function.comp_def, ht]⟩

lemma comp [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {k} {f : (Fin l → V) → V} {g : Fin l → (Fin k → V) → V}
    (hf : Bounded f) (hg : ∀ i, Bounded (g i)) :
    Bounded (fun v ↦ f (g · v)) where
  bounded := by
    rcases hf.bounded with ⟨tf, htf⟩
    choose tg htg using fun i ↦ (hg i).bounded
    exact ⟨Rew.subst tg tf, by
      intro v
      simpa [Semiterm.val_substs, Function.comp_def]
        using! le_trans (htf (g · v))
          (Tarski.Structure.Monotone.term_monotone tf (fun i ↦ htg i v) (by simp))⟩

end Bounded

lemma Bounded₁.comp [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {f : V → V} {k} {g : (Fin k → V) → V}
    (hf : Bounded₁ f) (hg : Bounded g) :
    Bounded (fun v ↦ f (g v)) := Bounded.comp hf (l := 1) (fun _ ↦ hg)

lemma Bounded₂.comp [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {f : V → V → V} {k} {g₁ g₂ : (Fin k → V) → V}
    (hf : Bounded₂ f) (hg₁ : Bounded g₁) (hg₂ : Bounded g₂) :
    Bounded (fun v ↦ f (g₁ v) (g₂ v)) :=
  Bounded.comp hf (g := ![g₁, g₂]) (fun i ↦ by cases i using Fin.cases <;> simp [*])

lemma Bounded₃.comp [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {f : V → V → V → V} {k} {g₁ g₂ g₃ : (Fin k → V) → V}
    (hf : Bounded₃ f) (hg₁ : Bounded g₁) (hg₂ : Bounded g₂) (hg₃ : Bounded g₃) :
    Bounded (fun v ↦ f (g₁ v) (g₂ v) (g₃ v)) := Bounded.comp hf (g := ![g₁, g₂, g₃])
      (fun i ↦ by
        cases i using Fin.cases with
        | zero => simp [*]
        | succ i =>
          cases i using Fin.cases with
          | zero => simp [*]
          | succ i => simp [*])

namespace Bounded₂

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

instance add : Bounded₂ ((· + ·) : V → V → V) where
  bounded := ⟨(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), by intro _; simp⟩

instance mul : Bounded₂ ((· * ·) : V → V → V) where
  bounded := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), by intro _; simp⟩

instance hAdd : Bounded₂ (HAdd.hAdd : V → V → V) where
  bounded := ⟨(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), by intro _; simp⟩

instance hMul : Bounded₂ (HMul.hMul : V → V → V) where
  bounded := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), by intro _; simp⟩

end Bounded₂

def DefinableBoundedFunction {k} (f : (Fin k → V) → V) :=
  Bounded f ∧ 𝚺ᴬ₀.DefinableFunction f

abbrev DefinableBoundedFunction₁ (f : V → V) : Prop :=
  DefinableBoundedFunction (k := 1) (fun v => f (v 0))

abbrev DefinableBoundedFunction₂ (f : V → V → V) : Prop :=
  DefinableBoundedFunction (k := 2) (fun v => f (v 0) (v 1))

abbrev DefinableBoundedFunction₃ (f : V → V → V → V) : Prop :=
  DefinableBoundedFunction (k := 3) (fun v => f (v 0) (v 1) (v 2))

lemma DefinableBoundedFunction.bounded {f : (Fin k → V) → V} (h : DefinableBoundedFunction f) :
    Bounded f := h.1

lemma DefinableBoundedFunction₁.bounded {f : V → V} (h : DefinableBoundedFunction₁ f) :
    Bounded₁ f := h.1

lemma DefinableBoundedFunction₂.bounded {f : V → V → V} (h : DefinableBoundedFunction₂ f) :
    Bounded₂ f := h.1

lemma DefinableBoundedFunction₃.bounded {f : V → V → V → V} (h : DefinableBoundedFunction₃ f) :
    Bounded₃ f := h.1

lemma DefinableBoundedFunction.definable {f : (Fin k → V) → V} (h : DefinableBoundedFunction f) :
    ℌ.DefinableFunction f := .of_zero h.2

lemma DefinableBoundedFunction₁.definable {f : V → V} (h : DefinableBoundedFunction₁ f) :
    ℌ.DefinableFunction₁ f := .of_zero h.2

lemma DefinableBoundedFunction₂.definable {f : V → V → V} (h : DefinableBoundedFunction₂ f) :
    ℌ.DefinableFunction₂ f := .of_zero h.2

lemma DefinableBoundedFunction₃.definable {f : V → V → V → V} (h : DefinableBoundedFunction₃ f) :
    ℌ.DefinableFunction₃ f := .of_zero h.2

namespace DefinableBoundedFunction

lemma of_polybounded_of_definable (f : (Fin k → V) → V) [hb : Bounded f]
    [hf : 𝚺ᴬ₀.DefinableFunction f] :
    DefinableBoundedFunction f := ⟨hb, hf⟩

@[simp] lemma of_polybounded_of_definable₁ (f : V → V) [hb : Bounded₁ f]
    [hf : 𝚺ᴬ₀.DefinableFunction₁ f] :
    DefinableBoundedFunction₁ f := ⟨hb, hf⟩

@[simp] lemma of_polybounded_of_definable₂ (f : V → V → V) [hb : Bounded₂ f]
    [hf : 𝚺ᴬ₀.DefinableFunction₂ f] :
    DefinableBoundedFunction₂ f := ⟨hb, hf⟩

@[simp] lemma of_polybounded_of_definable₃ (f : V → V → V → V) [hb : Bounded₃ f]
    [hf : 𝚺ᴬ₀.DefinableFunction₃ f] :
    DefinableBoundedFunction₃ f := ⟨hb, hf⟩

lemma retraction {f : (Fin k → V) → V} (hf : DefinableBoundedFunction f) (e : Fin k → Fin n) :
    DefinableBoundedFunction fun v ↦ f (fun i ↦ v (e i)) :=
  ⟨hf.bounded.retraction e, hf.definable.retraction e⟩

lemma of_iff {f g : (Fin k → V) → V} (H : DefinableBoundedFunction f) (h : ∀ v, f v = g v) :
    DefinableBoundedFunction g := by
  have : f = g := by funext v; simp [h]
  rcases this
  exact H

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

@[simp] lemma var {k} (i : Fin k) : DefinableBoundedFunction (fun v : Fin k → V ↦ v i) :=
  ⟨by simp, by simp⟩

@[simp] lemma const {k} (c : V) : DefinableBoundedFunction (fun _ : Fin k → V ↦ c) :=
  ⟨by simp, by simp⟩

@[simp] lemma term_retraction (t : ArithmeticSemiterm V n) (e : Fin n → Fin k) :
    DefinableBoundedFunction fun v : Fin k → V ↦ t.val (fun x ↦ v (e x)) id := ⟨by simp, by simp⟩

@[simp] lemma term (t : ArithmeticSemiterm V k) :
    DefinableBoundedFunction fun v : Fin k → V ↦ t.val v id := ⟨by simp, by simp⟩

end DefinableBoundedFunction

end Arithmetic

namespace Bounding.HierarchySymbol

open Arithmetic

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

namespace Definable

variable {P Q : (Fin k → V) → Prop}

lemma arithmetic_ball_blt {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∀ x < f v, P v x := by
  rcases hf.bounded with ⟨bf, hbf⟩
  have : ℌ.Definable fun v ↦ ∃ x ≤ bf.val v id, x = f v ∧ ∀ y < x, P v y := by
    apply arithmetic_bexs'; apply Definable.and
    · exact hf.definable
    · suffices ℌ.Definable fun x ↦
          ∀ y < (#0).val (L := ℒₒᵣ) x id, P (fun x_1 ↦ x x_1.succ) y by simpa
      apply arithmetic_ball ?_ #0
      simpa using h.retraction (0 :> (·.succ.succ))
  exact this.of_iff <| fun v ↦ ⟨fun h ↦ ⟨f v, hbf v, rfl, h⟩, by rintro ⟨y, hy, rfl, h⟩; exact h⟩

lemma arithmetic_bexs_blt {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∃ x < f v, P v x := by
  rcases hf.bounded with ⟨bf, hbf⟩
  have : ℌ.Definable fun v ↦ ∃ x ≤ bf.val v id, x = f v ∧ ∃ y < x, P v y := by
    apply arithmetic_bexs'; apply Definable.and
    · exact hf.definable
    · suffices ℌ.Definable fun x ↦
          ∃ y < (#0).val (L := ℒₒᵣ) x id, P (fun x_1 ↦ x x_1.succ) y by simpa
      apply arithmetic_bexs ?_ #0
      simpa using h.retraction (0 :> (·.succ.succ))
  exact this.of_iff <| fun v ↦ ⟨fun h ↦ ⟨f v, hbf v, rfl, h⟩, by rintro ⟨y, hy, rfl, h⟩; exact h⟩

lemma arithmetic_ball_ble {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∀ x ≤ f v, P v x := by
  rcases hf.bounded with ⟨bf, hbf⟩
  have : ℌ.Definable fun v ↦ ∃ x ≤ bf.val v id, x = f v ∧ ∀ y ≤ x, P v y := by
    apply arithmetic_bexs'; apply Definable.and
    · exact hf.definable
    · suffices ℌ.Definable fun x ↦
          ∀ y ≤ (#0).val (L := ℒₒᵣ) x id, P (fun x_1 ↦ x x_1.succ) y by simpa
      apply arithmetic_ball' ?_ #0
      simpa using h.retraction (0 :> (·.succ.succ))
  exact this.of_iff <| fun v ↦ ⟨fun h ↦ ⟨f v, hbf v, rfl, h⟩, by rintro ⟨y, hy, rfl, h⟩; exact h⟩

lemma arithmetic_bexs_ble {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∃ x ≤ f v, P v x := by
  rcases hf.bounded with ⟨bf, hbf⟩
  have : ℌ.Definable fun v ↦ ∃ x ≤ bf.val v id, x = f v ∧ ∃ y ≤ x, P v y := by
    apply arithmetic_bexs'; apply Definable.and
    · exact hf.definable
    · suffices ℌ.Definable fun x ↦
          ∃ y ≤ (#0).val (L := ℒₒᵣ) x id, P (fun x_1 ↦ x x_1.succ) y by simpa
      apply arithmetic_bexs' ?_ #0
      simpa using h.retraction (0 :> (·.succ.succ))
  exact this.of_iff <| fun v ↦ ⟨fun h ↦ ⟨f v, hbf v, rfl, h⟩, by rintro ⟨y, hy, rfl, h⟩; exact h⟩

lemma arithmetic_ball_blt_zero {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : Γᴬ_[0].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[0].Definable fun v ↦ ∀ x < f v, P v x := arithmetic_ball_blt hf h

lemma arithmetic_bexs_blt_zero {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : Γᴬ_[0].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[0].Definable fun v ↦ ∃ x < f v, P v x := arithmetic_bexs_blt hf h

lemma arithmetic_ball_ble_zero {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : Γᴬ_[0].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[0].Definable fun v ↦ ∀ x ≤ f v, P v x := arithmetic_ball_ble hf h

lemma arithmetic_bexs_ble_zero {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : Γᴬ_[0].Definable fun w ↦ P (w ·.succ) (w 0)) :
    Γᴬ_[0].Definable fun v ↦ ∃ x ≤ f v, P v x := arithmetic_bexs_ble hf h

lemma arithmetic_bexs_vec_le_boundedFunction {k} {φ : Fin l → (Fin k → V) → V}
    {P : (Fin k → V) → (Fin l → V) → Prop}
    (pp : ∀ i, DefinableBoundedFunction (φ i))
    (hP : ℌ.Definable fun w : Fin (k + l) → V ↦
      P (fun i ↦ w (i.castAdd l)) (fun j ↦ w (j.natAdd k))) :
    ℌ.Definable fun v ↦ ∃ w ≤ (φ · v), P v w := by
  induction l generalizing k
  case zero => simpa [Matrix.empty_eq (α := V)] using hP
  case succ l ih =>
    simp only [Fin.exists_le_vec_iff_exists_le_exists_vec]
    apply arithmetic_bexs_ble (pp 0)
    apply ih
    · intro i; apply DefinableBoundedFunction.retraction (pp i.succ)
    · let g : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
        Matrix.vecAppend rfl (fun x ↦ x.succ.castAdd l)
          (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
      exact of_iff (retraction hP g) <| by
        intro v; simp only [g]
        apply iff_of_eq; congr
        · ext i; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
        · ext i
          cases i using Fin.cases with
          | zero => simp only [Matrix.cons_val_zero]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]
          | succ i => simp only [Matrix.cons_val_succ]; congr 1; ext; simp [Matrix.vecAppend_eq_ite]

lemma arithmetic_bounded_substitution {f : Fin k → (Fin l → V) → V}
    (hP : ℌ.Definable P) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.Definable fun z ↦ P (f · z) := by
  have : ℌ.Definable fun v ↦ ∃ w ≤ (f · v), (∀ i, w i = f i v) ∧ P w := by
    apply arithmetic_bexs_vec_le_boundedFunction hf
    apply Definable.and
    · apply fintype_all; intro i
      simpa using retraction (.of_zero (hf i).2) (i.natAdd l :> Fin.castAdd k)
    · apply retraction hP
  apply of_iff this <| by
    intro v; constructor
    · intro h; exact ⟨(f · v), by intro i; simp, by simp, h⟩
    · rintro ⟨w, hw, e, h⟩
      rcases funext e
      exact h

open DefinableBoundedFunction

lemma arithmetic_bounded_comp₁ {k} {P : V → Prop} {f : (Fin k → V) → V}
    [hP : ℌ.DefinablePred P]
    (hf : DefinableBoundedFunction f) :
    ℌ.Definable fun v ↦ P (f v) :=
  hP.arithmetic_bounded_substitution (f := ![f]) (by simp [*])

lemma arithmetic_bounded_comp₂ {k} {R : V → V → Prop} {f₁ f₂ : (Fin k → V) → V}
    [hR : ℌ.DefinableRel R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma arithmetic_bounded_comp₃ {k} {R : V → V → V → Prop}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    [hR : ℌ.DefinableRel₃ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂, f₃])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma arithmetic_bounded_comp₄ {k} {R : V → V → V → V → Prop}
    {f₁ f₂ f₃ f₄ : (Fin k → V) → V} [hR : ℌ.DefinableRel₄ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) (hf₄ : DefinableBoundedFunction f₄) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) (f₄ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂, f₃, f₄])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma arithmetic_bounded_comp₁_zero {k} {P : V → Prop} {f : (Fin k → V) → V}
    [hP : Γᴬ_[0].DefinablePred P]
    (hf : DefinableBoundedFunction f) :
    Γᴬ_[0].Definable fun v ↦ P (f v) :=
  hP.arithmetic_bounded_substitution (f := ![f]) (by simp [*])

lemma arithmetic_bounded_comp₂_zero {k} {R : V → V → Prop} {f₁ f₂ : (Fin k → V) → V}
    [hR : Γᴬ_[0].DefinableRel R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    Γᴬ_[0].Definable fun v ↦ R (f₁ v) (f₂ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma arithmetic_bounded_comp₃_zero {k} {R : V → V → V → Prop}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    [hR : Γᴬ_[0].DefinableRel₃ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    Γᴬ_[0].Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂, f₃])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma arithmetic_bounded_comp₄_zero {k} {R : V → V → V → V → Prop}
    {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    [hR : Γᴬ_[0].DefinableRel₄ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) (hf₄ : DefinableBoundedFunction f₄) :
    Γᴬ_[0].Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) (f₄ v) :=
  hR.arithmetic_bounded_substitution (f := ![f₁, f₂, f₃, f₄])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

end Definable

lemma DefinableFunction.arithmetic_bounded_comp {k} {F : (Fin l → V) → V}
    {f : Fin l → (Fin k → V) → V}
    (hF : ℌ.DefinableFunction F) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.DefinableFunction (fun v ↦ F (f · v)) := by
  simpa using
    hF.arithmetic_bounded_substitution
      (f := (· 0) :> fun i w ↦ f i (w ·.succ)) <| by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using DefinableBoundedFunction.retraction (hf i) Fin.succ

lemma DefinableFunction₁.arithmetic_bounded_comp {k} {F : V → V} {f : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₁ F) (hf : DefinableBoundedFunction f) :
    ℌ.DefinableFunction (fun v ↦ F (f v)) :=
  DefinableFunction.arithmetic_bounded_comp hF (f := ![f]) (by simp [*])

lemma DefinableFunction₂.arithmetic_bounded_comp {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₂ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    ℌ.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableFunction.arithmetic_bounded_comp hF (f := ![f₁, f₂])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

lemma DefinableFunction₃.arithmetic_bounded_comp {k} {F : V → V → V → V}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₃ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    ℌ.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableFunction.arithmetic_bounded_comp hF (f := ![f₁, f₂, f₃])
    (by simp [Fin.forall_fin_iff_zero_and_forall_succ, *])

end Bounding.HierarchySymbol

namespace Arithmetic

open PeanoMinus Bounding.HierarchySymbol

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma DefinableBoundedFunction₁.comp {k} {F : V → V} {f : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₁ F) (hf : DefinableBoundedFunction f) :
    DefinableBoundedFunction (fun v ↦ F (f v)) :=
  ⟨hF.bounded.comp hf.bounded,
    hF.definable.arithmetic_bounded_comp hf⟩

lemma DefinableBoundedFunction₂.comp {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₂ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  ⟨hF.bounded.comp hf₁.bounded hf₂.bounded,
    hF.definable.arithmetic_bounded_comp hf₁ hf₂⟩

lemma DefinableBoundedFunction₃.comp {k} {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₃ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  ⟨hF.bounded.comp hf₁.bounded hf₂.bounded hf₃.bounded,
    hF.definable.arithmetic_bounded_comp hf₁ hf₂ hf₃⟩

lemma DefinableBoundedFunction.comp₁ {k} {F : V → V} {f : (Fin k → V) → V}
    [hFb : Bounded₁ F] [hFd : 𝚺ᴬ₀.DefinableFunction₁ F]
    (hf : DefinableBoundedFunction f) :
    DefinableBoundedFunction (fun v ↦ F (f v)) := DefinableBoundedFunction₁.comp ⟨hFb, hFd⟩ hf

lemma DefinableBoundedFunction.comp₂ {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    [hFb : Bounded₂ F] [hFd : 𝚺ᴬ₀.DefinableFunction₂ F]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableBoundedFunction₂.comp ⟨hFb, hFd⟩ hf₁ hf₂

lemma DefinableBoundedFunction.comp₃ {k} {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    [hFb : Bounded₃ F] [hFd : 𝚺ᴬ₀.DefinableFunction₃ F]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableBoundedFunction₃.comp ⟨hFb, hFd⟩ hf₁ hf₂ hf₃

section

attribute [aesop (rule_sets := [Definability]) norm]
  sq
  Arithmetic.pow_three
  pow_four

attribute [aesop 5 (rule_sets := [Definability]) safe]
  DefinableBoundedFunction.comp₁
  DefinableBoundedFunction.comp₂
  DefinableBoundedFunction.comp₃

attribute [aesop 6 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bounded_comp₁_zero
  Definable.arithmetic_bounded_comp₂_zero
  Definable.arithmetic_bounded_comp₃_zero
  Definable.arithmetic_bounded_comp₄_zero

attribute [aesop 8 (rule_sets := [Definability]) safe]
  Definable.arithmetic_ball_blt_zero
  Definable.arithmetic_ball_ble_zero
  Definable.arithmetic_bexs_blt_zero
  Definable.arithmetic_bexs_ble_zero

example (c : V) : DefinableBoundedFunction₂ (fun x _ : V ↦ c + 2 * x^2) := by aesop (config := { terminal := true }) (rule_sets := [Definability])

example {ex : V → V} [h : 𝚫ᴬ₁.DefinableFunction₁ ex] :
    𝚺ᴬ₁.DefinableRel (fun x y : V ↦ ∃ z, x < y ↔ ex (ex (ex (ex x))) = z) := by
  aesop (config := { terminal := true }) (rule_sets := [Definability])

example {ex : V → V} [h : 𝚺ᴬ₁.DefinableFunction₁ ex] :
    𝚺ᴬ₁.DefinableRel (fun x y : V ↦ ∀ z < ex y, x < y ↔ ex (ex x) = z) := by
  aesop (config := { terminal := true }) (rule_sets := [Definability])

end

end Arithmetic

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness (from Vendor/Foundation/FirstOrder/Tarski/HierarchicalDefinability/Absoluteness.lean) -/


/-!
# Absoluteness for bounding hierarchies

Bounded formulas are absolute along embeddings whose image contains every element bounded
by an image element. $\Sigma_1$ formulas are upward absolute and $\Pi_1$ formulas downward
absolute. $\Delta_1$ formulas are both upward and downward absolute.
-/

section

namespace FFL.FirstOrder.Bounding

open scoped _root_.FFL.FirstOrder.Bounding
open Tarski.Structure

variable {L : Language} {ℬ : Bounding L}
variable {R : Semiformula.Operator L 2}
variable {M N ξ : Type*} [Tarski.Structure L M] [Tarski.Structure L N]

/-- An embedding whose image is initial for every bounding operator. -/
class IsInitial (ℬ : Bounding L) (ι : M ↪ₛ[L] N) : Prop where
  operator_iff {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (a b : M) :
    R.val ![a, b] ↔ R.val ![ι a, ι b]
  initial {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) (a : M) (b : N) :
    R.val ![b, ι a] → ∃ c : M, ι c = b

variable (ι : M ↪ₛ[L] N)
variable [ℬ.IsInitial ι]

private lemma ball_upward {n} {R : Semiformula.Operator L 2} (hR : R ∈ ℬ)
    (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1))
    (ih : ∀ e ε, φ.Eval e ε → φ.Eval (ι ∘ e) (ι ∘ ε))
    (e : Fin n → M) (ε : ξ → M) :
    (∀¹[R.operator ![#0, Rew.bShift t]] φ).Eval e ε →
      (∀¹[R.operator ![#0, Rew.bShift t]] φ).Eval (ι ∘ e) (ι ∘ ε) := by
  simp only [Semiformula.eval_ball, Semiformula.eval_operator,
    Matrix.comp₂, Semiterm.val_bvar,
    Matrix.cons_val_zero, Semiterm.val_bShift, ← HomClass.val_term ι]
  intro h b hb
  obtain ⟨c, rfl⟩ := IsInitial.initial (ℬ := ℬ) (ι := ι) hR (t.val e ε) b hb
  simpa only [Matrix.comp_vecCons''] using
    ih (c :> e) ε (h c ((IsInitial.operator_iff (ℬ := ℬ) (ι := ι) hR _ _).mpr hb))

private lemma bexs_upward {n} {R : Semiformula.Operator L 2} (hR : R ∈ ℬ)
    (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1))
    (ih : ∀ e ε, φ.Eval e ε → φ.Eval (ι ∘ e) (ι ∘ ε))
    (e : Fin n → M) (ε : ξ → M) :
    (∃¹[R.operator ![#0, Rew.bShift t]] φ).Eval e ε →
      (∃¹[R.operator ![#0, Rew.bShift t]] φ).Eval (ι ∘ e) (ι ∘ ε) := by
  simp only [Semiformula.eval_bexs, Semiformula.eval_operator,
    Matrix.comp₂, Semiterm.val_bvar,
    Matrix.cons_val_zero, Semiterm.val_bShift, ← HomClass.val_term ι]
  rintro ⟨c, hc, hp⟩
  exact ⟨ι c, (IsInitial.operator_iff (ℬ := ℬ) (ι := ι) hR _ _).mp hc,
    by simpa only [Matrix.comp_vecCons''] using ih (c :> e) ε hp⟩

lemma bounded_absolute {n} {φ : Semiformula L ξ n} (hφ : ℬ.Closure φ)
    (e : Fin n → M) (ε : ξ → M) :
    φ.Eval e ε ↔ φ.Eval (ι ∘ e) (ι ∘ ε) := by
  induction hφ generalizing ε with
  | verum | falsum => simp
  | rel | nrel => simp [Function.comp_def, ← EmbeddingClass.rel ι, HomClass.val_term]
  | and _ _ ihp ihq => simp [ihp, ihq]
  | or _ _ ihp ihq => simp [ihp, ihq]
  | @ball n R φ t hR ht hφ ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    constructor
    · exact ball_upward ι hR t _ (fun e ε ↦ (ih e ε).mp) e ε
    · simp only [Semiformula.eval_ball, Semiformula.eval_operator,
        Matrix.comp₂, Semiterm.val_bvar,
        Matrix.cons_val_zero, Semiterm.val_bShift, ← HomClass.val_term ι]
      intro h c hc
      apply (ih (c :> e) ε).mpr
      simpa only [Matrix.comp_vecCons''] using
        h (ι c) ((IsInitial.operator_iff (ℬ := ℬ) (ι := ι) hR _ _).mp hc)
  | @bexs n R φ t hR ht hφ ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    constructor
    · exact bexs_upward ι hR t _ (fun e ε ↦ (ih e ε).mp) e ε
    · simp only [Semiformula.eval_bexs, Semiformula.eval_operator,
        Matrix.comp₂, Semiterm.val_bvar,
        Matrix.cons_val_zero, Semiterm.val_bShift, ← HomClass.val_term ι]
      rintro ⟨b, hb, hp⟩
      obtain ⟨c, rfl⟩ := IsInitial.initial (ℬ := ℬ) (ι := ι) hR (t.val e ε) b hb
      exact ⟨c, (IsInitial.operator_iff (ℬ := ℬ) (ι := ι) hR _ _).mpr hb,
        (ih (c :> e) ε).mpr (by simpa only [Matrix.comp_vecCons''] using hp)⟩

lemma sigma_one_upward {n} {φ : Semiformula L ξ n} (hφ : ℬ.Hierarchy 𝚺 1 φ)
    (e : Fin n → M) (ε : ξ → M) :
    φ.Eval e ε → φ.Eval (ι ∘ e) (ι ∘ ε) := by
  revert e ε
  apply Hierarchy.sigma_succ_induction (s := 0) (P := fun n φ ↦ ∀ (e : Fin n → M) (ε : ξ → M),
    φ.Eval e ε → φ.Eval (ι ∘ e) (ι ∘ ε)) _ _ _ _ _ _ n φ hφ
  · intro n φ h e ε
    exact (bounded_absolute ι (Hierarchy.zero_iff_bounded.mp h) e ε).mp
  · intro n φ ψ _ _ ihp ihq e ε h
    exact ⟨ihp e ε h.1, ihq e ε h.2⟩
  · intro n φ ψ _ _ ihp ihq e ε
    exact Or.imp (ihp e ε) (ihq e ε)
  · intro R hR n t φ _ ih e ε
    exact ball_upward ι hR t φ ih e ε
  · intro R hR n t φ _ ih e ε
    exact bexs_upward ι hR t φ ih e ε
  · intro n φ _ ih e ε
    simp only [Semiformula.eval_ex]
    rintro ⟨x, hx⟩
    exact ⟨ι x, by simpa only [Matrix.comp_vecCons''] using ih (x :> e) ε hx⟩

lemma pi_one_downward {n} {φ : Semiformula L ξ n} (hφ : ℬ.Hierarchy 𝚷 1 φ)
    (e : Fin n → M) (ε : ξ → M) :
    φ.Eval (ι ∘ e) (ι ∘ ε) → φ.Eval e ε := by
  have h := sigma_one_upward ι hφ.neg e ε
  classical
  have h₁ : ¬φ.Eval e ε → ¬φ.Eval (ι ∘ e) (ι ∘ ε) := by simpa using h
  exact not_imp_not.mp h₁

lemma sigmaZero_absolute {k} (φ : 𝚺-[ℬ, 0].Semisentence k) (v : Fin k → M) :
    φ.val.Evalb v ↔ φ.val.Evalb (ι ∘ v) := by
  simpa [Semiformula.Evalb, Function.comp_def, Empty.eq_elim] using
    bounded_absolute ι (Hierarchy.zero_iff_bounded.mp φ.sigma_prop) v Empty.elim

lemma sigmaOne_upward_absolute {k} (φ : 𝚺-[ℬ, 1].Semisentence k) (v : Fin k → M) :
    φ.val.Evalb v → φ.val.Evalb (ι ∘ v) := by
  simpa [Semiformula.Evalb, Function.comp_def, Empty.eq_elim] using
    sigma_one_upward ι φ.sigma_prop v Empty.elim

lemma piOne_downward_absolute {k} (φ : 𝚷-[ℬ, 1].Semisentence k) (v : Fin k → M) :
    φ.val.Evalb (ι ∘ v) → φ.val.Evalb v := by
  simpa [Semiformula.Evalb, Function.comp_def, Empty.eq_elim] using
    pi_one_downward ι φ.pi_prop v Empty.elim

lemma deltaOne_absolute {k} (φ : 𝚫-[ℬ, 1].Semisentence k)
    (properM : φ.ProperOn M) (properN : φ.ProperOn N) (v : Fin k → M) :
    φ.val.Evalb v ↔ φ.val.Evalb (ι ∘ v) :=
  ⟨by simpa [HierarchySymbol.Semiformula.val_sigma] using
      sigmaOne_upward_absolute ι φ.sigma v,
   by simpa [properM.iff', properN.iff'] using
      piOne_downward_absolute ι φ.pi v⟩

lemma HierarchySymbol.Defined.sigmaZero_absolute {k}
    {R : (Fin k → M) → Prop} {R' : (Fin k → N) → Prop} {φ : 𝚺-[ℬ, 0].Semisentence k}
    (hR : 𝚺-[ℬ, 0].Defined R φ) (hR' : 𝚺-[ℬ, 0].Defined R' φ) (v : Fin k → M) :
    R v ↔ R' (ι ∘ v) := by
  simpa [hR.iff, hR'.iff] using Bounding.sigmaZero_absolute ι φ v

lemma HierarchySymbol.DefinedFunction.sigmaZero_absolute_func {k}
    {f : (Fin k → M) → M} {f' : (Fin k → N) → N} {φ : 𝚺-[ℬ, 0].Semisentence (k + 1)}
    (hf : 𝚺-[ℬ, 0].DefinedFunction f φ) (hf' : 𝚺-[ℬ, 0].DefinedFunction f' φ) (v : Fin k → M) :
    ι (f v) = f' (ι ∘ v) := by
  simpa [Function.comp_def] using
    HierarchySymbol.Defined.sigmaZero_absolute ι hf hf' (f v :> v)

lemma HierarchySymbol.Defined.shigmaOne_absolute {k}
    {R : (Fin k → M) → Prop} {R' : (Fin k → N) → Prop} {φ : 𝚫-[ℬ, 1].Semisentence k}
    (hR : 𝚫-[ℬ, 1].Defined R φ) (hR' : 𝚫-[ℬ, 1].Defined R' φ) (v : Fin k → M) :
    R v ↔ R' (ι ∘ v) := by
  simpa using deltaOne_absolute ι φ hR.proper hR'.proper v

lemma HierarchySymbol.DefinedFunction.shigmaOne_absolute_func {k}
    {f : (Fin k → M) → M} {f' : (Fin k → N) → N} {φ : 𝚺-[ℬ, 1].Semisentence (k + 1)}
    (hf : 𝚺-[ℬ, 1].DefinedFunction f φ) (hf' : 𝚺-[ℬ, 1].DefinedFunction f' φ) (v : Fin k → M) :
    ι (f v) = f' (ι ∘ v) := by
  have h := sigmaOne_upward_absolute ι φ (f v :> v)
  simpa [hf.iff, hf'.iff, Function.comp_def] using h

lemma models_iff_of_Sigma0 {n} {σ : Semisentence L n}
    (hσ : ℬ.Hierarchy 𝚺 0 σ) {e : Fin n → M} :
    σ.Evalb (ι ∘ e) ↔ σ.Evalb e := by
  simpa [Semiformula.Evalb, Function.comp_def, Empty.eq_elim] using
    (bounded_absolute ι (Hierarchy.zero_iff_bounded.mp hσ) e Empty.elim).symm

lemma models_iff_of_Delta1 {n} {σ : 𝚫-[ℬ, 1].Semisentence n}
    (hσ : σ.ProperOn M) (hσN : σ.ProperOn N) {e : Fin n → M} :
    σ.val.Evalb (ι ∘ e) ↔ σ.val.Evalb e :=
  (deltaOne_absolute ι σ hσ hσN e).symm

end FFL.FirstOrder.Bounding
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability.Absoluteness (from Vendor/Foundation/FirstOrder/Arithmetic/Definability/Absoluteness.lean) -/


section
namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic
open Bounding (HierarchySymbol)
open PeanoMinus R0

lemma nat_modelsWithParam_iff_models_substs {k : ℕ} {v : Fin k → ℕ} {φ : ArithmeticSemisentence k} :
    φ.Evalb v ↔ ℕ↓[ℒₒᵣ] ⊧ (φ ⇜ (fun i ↦ Semiterm.Operator.numeral ℒₒᵣ (v i))) := by
  simp [models_iff, Function.comp_def, Matrix.empty_eq]

variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- The natural-number embedding into a model of $\mathsf{PA^-}$. -/
def natCastEmbedding : ℕ ↪ₛ[ℒₒᵣ] V where
  toFun := Nat.cast
  func' := by
    intro k f v
    cases f with
    | zero => exact Nat.cast_zero
    | one => exact Nat.cast_one
    | add => exact Nat.cast_add _ _
    | mul => exact Nat.cast_mul _ _
  rel' := by
    intro k r v
    cases r with
    | eq => exact Nat.cast_inj.mpr
    | lt => exact Nat.cast_lt.mpr
  toFun_inj := Nat.cast_injective
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact Nat.cast_inj.mp
    | lt => exact Nat.cast_lt.mp

@[simp] lemma natCastEmbedding_apply (n : ℕ) : natCastEmbedding V n = (n : V) := rfl

instance : ℬ[<, ℒₒᵣ].IsInitial (natCastEmbedding V) where
  operator_iff := by
    intro R hR a b
    obtain rfl := Set.mem_singleton_iff.mp hR
    simp
  initial := by
    intro R hR a b hb
    obtain rfl := Set.mem_singleton_iff.mp hR
    have hb : b < (a : V) := by simpa using hb
    obtain ⟨c, rfl⟩ := eq_nat_of_lt_nat hb
    exact ⟨c, rfl⟩

lemma modelsWithParam_iff_models_substs {k : ℕ} {v : Fin k → ℕ}
    {φ : ArithmeticSemisentence k} :
    φ.Evalb (M := V) (Nat.cast ∘ v) ↔
      V↓[ℒₒᵣ] ⊧ (φ ⇜ fun i ↦ Semiterm.Operator.numeral ℒₒᵣ (v i)) := by
  simp [models_iff, Function.comp_def, Matrix.empty_eq, numeral_eq_natCast]

lemma sigmaZero_absolute {k} (φ : 𝚺ᴬ₀.Semisentence k) (v : Fin k → ℕ) :
    φ.val.Evalb v ↔ φ.val.Evalb (M := V) (Nat.cast ∘ v) :=
  Bounding.sigmaZero_absolute (natCastEmbedding V) φ v

lemma Defined.sigmaZero_absolute {k} {R : (Fin k → ℕ) → Prop} {R' : (Fin k → V) → Prop}
    {φ : 𝚺ᴬ₀.Semisentence k}
    (hR : HierarchySymbol.Defined R φ) (hR' : HierarchySymbol.Defined R' φ)
    (v : Fin k → ℕ) :
    R v ↔ R' (Nat.cast ∘ v) :=
  HierarchySymbol.Defined.sigmaZero_absolute (natCastEmbedding V) hR hR' v

lemma DefinedFunction.sigmaZero_absolute_func {k} {f : (Fin k → ℕ) → ℕ} {f' : (Fin k → V) → V}
    {φ : 𝚺ᴬ₀.Semisentence (k + 1)}
    (hf : HierarchySymbol.DefinedFunction f φ)
    (hf' : HierarchySymbol.DefinedFunction f' φ) (v : Fin k → ℕ) :
    (f v : V) = f' (Nat.cast ∘ v) :=
  HierarchySymbol.DefinedFunction.sigmaZero_absolute_func (natCastEmbedding V) hf hf' v

lemma sigmaOne_upward_absolute {k} (φ : 𝚺ᴬ₁.Semisentence k) (v : Fin k → ℕ) :
    φ.val.Evalb v → φ.val.Evalb (M := V) (Nat.cast ∘ v) :=
  Bounding.sigmaOne_upward_absolute (natCastEmbedding V) φ v

lemma piOne_downward_absolute {k} (φ : 𝚷ᴬ₁.Semisentence k) (v : Fin k → ℕ) :
    φ.val.Evalb (M := V) (Nat.cast ∘ v) → φ.val.Evalb v :=
  Bounding.piOne_downward_absolute (natCastEmbedding V) φ v

lemma deltaOne_absolute {k} (φ : 𝚫ᴬ₁.Semisentence k)
    (properNat : φ.ProperOn ℕ) (proper : φ.ProperOn V) (v : Fin k → ℕ) :
    φ.val.Evalb v ↔ φ.val.Evalb (M := V) (Nat.cast ∘ v) :=
  Bounding.deltaOne_absolute (natCastEmbedding V) φ properNat proper v

lemma Defined.shigmaOne_absolute {k} {R : (Fin k → ℕ) → Prop} {R' : (Fin k → V) → Prop}
    {φ : 𝚫ᴬ₁.Semisentence k}
    (hR : HierarchySymbol.Defined R φ) (hR' : HierarchySymbol.Defined R' φ)
    (v : Fin k → ℕ) :
    R v ↔ R' (Nat.cast ∘ v) :=
  HierarchySymbol.Defined.shigmaOne_absolute (natCastEmbedding V) hR hR' v

lemma DefinedFunction.shigmaOne_absolute_func {k} {f : (Fin k → ℕ) → ℕ} {f' : (Fin k → V) → V}
    {φ : 𝚺ᴬ₁.Semisentence (k + 1)}
    (hf : HierarchySymbol.DefinedFunction f φ)
    (hf' : HierarchySymbol.DefinedFunction f' φ) (v : Fin k → ℕ) :
    (f v : V) = f' (Nat.cast ∘ v) :=
  HierarchySymbol.DefinedFunction.shigmaOne_absolute_func (natCastEmbedding V) hf hf' v

variable {V}

lemma models_iff_of_Sigma0 {n : ℕ} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 σ) {e : Fin n → ℕ} :
    σ.Evalb (M := V) (Nat.cast ∘ e) ↔ σ.Evalb e :=
  Bounding.models_iff_of_Sigma0 (natCastEmbedding V) hσ

lemma models_iff_of_Delta1 {n : ℕ} {σ : 𝚫ᴬ₁.Semisentence n}
    (hσ : σ.ProperOn ℕ) (hσV : σ.ProperOn V) {e : Fin n → ℕ} :
    σ.val.Evalb (M := V) (Nat.cast ∘ e) ↔ σ.val.Evalb e :=
  Bounding.models_iff_of_Delta1 (natCastEmbedding V) hσ hσV

variable {T : ArithmeticTheory} [𝗣𝗔⁻ ⪯ T] [T.SoundOnHierarchy 𝚺 1]

noncomputable instance : 𝗥₀ ⪯ T :=
  Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance

theorem sigma_one_completeness_iff_param {n : ℕ} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) {e : Fin n → ℕ} :
    ℕ ⊧/e σ ↔ T ⊢ (σ ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x)) := Iff.trans
  (by simp [models_iff, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq])
  (sigma_one_completeness_iff (T := T) (by simp [hσ]))

lemma models_iff_provable_of_Sigma0_param [V↓[ℒₒᵣ] ⊧* T] {n : ℕ} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 σ) {e : Fin n → ℕ} :
    V ⊧/(Nat.cast ∘ e) σ ↔ T ⊢ (σ ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x)) := by
  calc
    V ⊧/(Nat.cast ∘ e) σ ↔ ℕ ⊧/e σ        := by
      simp [models_iff_of_Sigma0 hσ]
  _             ↔ T ⊢ (σ ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x)) := by
      apply sigma_one_completeness_iff_param (by simp [hσ.of_zero])

lemma models_iff_provable_of_Delta1_param [V↓[ℒₒᵣ] ⊧* T] {n : ℕ}
    {σ : 𝚫ᴬ₁.Semisentence n}
    (hσ : σ.ProperOn ℕ) (hσV : σ.ProperOn V) {e : Fin n → ℕ} :
    V ⊧/(Nat.cast ∘ e) σ.val ↔ T ⊢ (σ.val ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x)) := by
  calc
    V ⊧/(Nat.cast ∘ e) σ.val ↔ ℕ ⊧/e σ.val        := by
      simp [models_iff_of_Delta1 hσ hσV]
  _                 ↔ ℕ ⊧/e σ.sigma.val  := by
      simp [HierarchySymbol.Semiformula.val_sigma]
  _                 ↔ T ⊢ (σ.sigma.val ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x)) := by
      apply sigma_one_completeness_iff_param (by simp)
  _                 ↔ T ⊢ (σ.val ⇜ fun x ↦ Semiterm.Operator.numeral ℒₒᵣ (e x))       := by
      simp [HierarchySymbol.Semiformula.val_sigma]

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability.PrenexDefinable (from Vendor/Foundation/FirstOrder/Arithmetic/Definability/PrenexDefinable.lean) -/


/-!
# Definability by prenex formulas
-/

section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] {k : ℕ}

variable (Γ : Polarity) (s : ℕ)

structure IsPrenexDefinedBy (R : (Fin k → V) → Prop)
    (φ : ArithmeticSemisentence k) : Prop where
  prenexHierarchy : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ
  defined : FirstOrder.IsDefinedBy R φ

structure IsPrenexDefinedByWithParam (R : (Fin k → V) → Prop) (φ : ArithmeticSemiformula V k) :
    Prop where
  prenexHierarchy : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ
  defined : FirstOrder.IsDefinedByWithParam R φ

abbrev PrenexDefinable {k} (P : (Fin k → V) → Prop) :=
  ∃ φ, IsPrenexDefinedByWithParam Γ s P φ

abbrev PrenexDefinablePred (P : V → Prop) : Prop :=
  PrenexDefinable Γ s (k := 1) fun v ↦ P (v 0)

abbrev PrenexDefinableRel (R : V → V → Prop) : Prop :=
  PrenexDefinable Γ s (k := 2) fun v ↦ R (v 0) (v 1)

abbrev PrenexDefinableRel₃ (R : V → V → V → Prop) : Prop :=
  PrenexDefinable Γ s (k := 3) fun v ↦ R (v 0) (v 1) (v 2)

abbrev PrenexDefinableRel₄ (R : V → V → V → V → Prop) : Prop :=
  PrenexDefinable Γ s (k := 4) fun v ↦ R (v 0) (v 1) (v 2) (v 3)

variable {Γ s}

namespace PrenexDefinable

lemma of_iff {P Q : (Fin k → V) → Prop} (h : PrenexDefinable Γ s Q) (H : ∀ v, P v ↔ Q v) :
    PrenexDefinable Γ s P := by
  rwa [show P = Q from by funext v; simp [H]];

lemma definable {P : (Fin k → V) → Prop} (h : PrenexDefinable Γ s P) :
    Γᴬ_[s].Definable P := by
  obtain ⟨φ, hs, hφ⟩ := h;
  exact .mkPolarity φ hs.hierarchy fun v ↦ (hφ v).symm;

lemma exists_eval_iff {P : (Fin k → V) → Prop} (h : PrenexDefinable Γ s P) :
    ∃ (e : ℕ → V) (φ : ArithmeticSemiformula ℕ k),
      ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ ∧ ∀ v, P v ↔ φ.Eval v e := by
  classical
  obtain ⟨φ, hs, hφ⟩ := h;
  have : Inhabited V := Classical.inhabited_of_nonempty';
  use φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ;
  and_intros;
  · exact hs.rew _;
  · intro v;
    simp [Semiformula.eval_rewriteMap, hφ];

lemma of_prenexHierarchy {ξ : Type*} {m : ℕ} {θ : ArithmeticSemiformula ξ (m + 2)}
    (hθ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s θ) (e : Fin m → V) (f : ξ → V) :
    PrenexDefinableRel Γ s fun x y ↦ Semiformula.Eval (y :> x :> e) f θ := by
  use Rew.bind (#1 :> #0 :> fun i : Fin m ↦ (&(e i) : ArithmeticSemiterm V 2))
    (fun x : ξ ↦ (&(f x) : ArithmeticSemiterm V 2)) ▹ θ;
  constructor;
  · exact hθ.rew _;
  · intro v;
    simp only [Semiformula.eval_rew];
    have hb : (Semiterm.val (L := ℒₒᵣ) (M := V) v id) ∘
        (Rew.bind (#1 :> #0 :> fun i : Fin m ↦ (&(e i) : ArithmeticSemiterm V 2))
          (fun x : ξ ↦ (&(f x) : ArithmeticSemiterm V 2))) ∘ Semiterm.bvar
        = (v 1 :> v 0 :> e : Fin (m + 2) → V) := by
      funext i;
      cases i using Fin.cases with
      | zero => simp;
      | succ i =>
        cases i using Fin.cases with
        | zero => simp;
        | succ i => simp;
    have hf : (Semiterm.val (L := ℒₒᵣ) (M := V) v id) ∘
        (Rew.bind (#1 :> #0 :> fun i : Fin m ↦ (&(e i) : ArithmeticSemiterm V 2))
          (fun x : ξ ↦ (&(f x) : ArithmeticSemiterm V 2))) ∘ Semiterm.fvar
        = f := by
      funext x; simp;
    rw [hb, hf];

end PrenexDefinable

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Definability (from Vendor/Foundation/FirstOrder/Arithmetic/Definability.lean) -/

end

section
/-! unit: Foundation.Vorspiel.ExistsUnique (from Vendor/Foundation/Vorspiel/ExistsUnique.lean) -/


section

namespace Classical
variable {α : Sort*} {p : α → Prop} {r : α → α → Prop}

noncomputable def choose! (h : ∃! x, p x) : α := choose h.exists

lemma choose!_spec (h : ∃! x, p x) : p (choose! h) := choose_spec h.exists

lemma choose_uniq {x : α} (h : ∃! x, p x) (hx : p x) : x = choose! h := h.unique hx (choose!_spec h)

@[simp] lemma choose!_eq_iff_right {x : α} (h : ∃! x, p x) : x = choose! h ↔ p x :=
  ⟨by rintro rfl; exact choose!_spec h, choose_uniq _⟩

@[simp] lemma choose!_eq_iff_left {x : α} (h : ∃! x, p x) : choose! h = x ↔ p x := by
  rw [eq_comm]
  exact choose!_eq_iff_right h

lemma exitsUnique_extend (h : ∀ x, p x → ∃! y, r x y) (default : α) (x : α) :
    ∃! y, (p x → r x y) ∧ (¬p x → y = default) := by
  by_cases hx : p x
  · simpa [hx] using h _ hx
  · simp [hx]

noncomputable def extendedChoose! (h : ∀ x, p x → ∃! y, r x y)
    (default : α) (x : α) : α := choose (exitsUnique_extend h default x).exists

lemma extendedchoose!_spec {x : α} (h : ∀ x, p x → ∃! y, r x y) (default : α) (hx : p x) :
    r x (extendedChoose! h default x) :=
  choose_spec (exitsUnique_extend h default x).exists |>.1 hx

lemma extendedchoose!_spec_not {x : α} (h : ∀ x, p x → ∃! y, r x y) (default : α) (hx : ¬p x) :
    extendedChoose! h default x = default :=
  choose_spec (exitsUnique_extend h default x).exists |>.2 hx

lemma extendedChoose!_uniq {x y : α} (h : ∀ x, p x → ∃! y, r x y) (default : α)
    (hpx : p x) (hrx : r x y) : y = extendedChoose! h default x :=
  (h x hpx).unique hrx (extendedchoose!_spec h default hpx)

lemma extendedChoose!_eq_iff {x y : α} (h : ∀ x, p x → ∃! y, r x y) (default : α) (hpx : p x) :
    y = extendedChoose! h default x ↔ r x y :=
  ⟨by rintro rfl; exact extendedchoose!_spec h default hpx, extendedChoose!_uniq h default hpx⟩

end Classical

end
end


