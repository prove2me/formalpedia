-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.exists_machineBudget_with_private
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:23:05.244571+00:00
-- url     : https://prove2.me/submissions/6fa2f3a1-e248-4395-a85b-ef0c16b7f52f

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_3c.hex_a8.Thm_OAI_Computability_BorderVNP_CellPrivate_translateClock_physical
import Theorems.hex_8e.hex_c6.Thm_OAI_Computability_BorderVNP_FieldProcessor_lemma7_1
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
-- OAI.Computability.RationalHitting.Procedures
section

namespace OAI

namespace RationalHitting

namespace TimeBound

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

attribute [instance] Procedure.finite Procedure.decEq

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma listCode_length_le {A : Type} (ca : A → List Bool) (l : List A) (B : ℕ)
    (h : ∀ a∈l,(ca a).length≤B) : (listCode ca l).length≤l.length*(2*B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp
    nlinarith only [ht,ha]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Width clipping fixes every admissible source record. -/
theorem Record.clipProfile_eq (r : Record) (hr : r.ProfileWidthOK) : r.clipProfile = r := by
  cases r with
  | profile c p w hist rs => simp [clipProfile, Nat.min_eq_right (show w ≤ hist.length from hr)]
  | zero | equal | box => rfl

/-- The complete native emitter produces the original public guard sequence on admissible data. -/
theorem Directory.clipProfiles_eq (D : Directory) (hd : D.ProfileWidths) : D.clipProfiles = D := by
  have hr : D.records.map Record.clipProfile = D.records := by
    simpa using List.map_congr_left (g := id) (fun r h => r.clipProfile_eq (hd r h))
  unfold clipProfiles
  rw [hr]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackLift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

variable [DecidableEq K] [DecidableEq L]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutinePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackLoop
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeNamed
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Relabel a finite-control machine with all instructions preserved,
including both targets of each binary choice. -/
theorem stopsWithin_lift {K L Q R : Type*} [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels)
    (n : ℕ) (q : Q) (s : Stacks K) :
    StopsWithin target n (labels q) (installStacks ports base s) ↔ StopsWithin src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [StopsWithin, hc, StopsWithin]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

variable [Fintype Q]

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

end TeamGuard

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBytecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

private theorem seek_run (f : Flags) (s a : List Bool) (k : ℕ) (v : List Bool) :
    ∃ t ≤ 3*k+1, StackRuns code t (f,.seek) (bank (List.replicate k true ++ false :: s) v a)
      (f,.pick) (bank s (v.drop k) ((v.take k).reverse ++ a)) := by
  induction k generalizing v a with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases v with
    | nil =>
      obtain ⟨t, ht, h⟩ := ih a []
      refine ⟨t+1+1, by omega, ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      simpa using h
    | cons x v =>
      obtain ⟨t, ht, h⟩ := ih (x::a) v
      refine ⟨t+1+1+1, by omega, ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      simpa using h

private theorem restore_run (f : Flags) (s : List Bool) (b : Bool) (a v : List Bool) :
    StackRuns code (2*a.length+1) (f,.restore b) (bank s v a)
      (f,.emit b) (bank s (a.reverse ++ v) []) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | cons x a ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*a.length+2+1=(2*a.length+1)+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    simpa using ih (x::v)

private theorem pick_run (f : Flags) (s a v : List Bool) :
    ∃ t ≤ 2, StackRuns code t (f,.pick) (bank s v a) (f,.restore (v.head?.getD false)) (bank s v a) := by
  cases v with
  | nil => refine ⟨1, by decide, ?_⟩; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..
  | cons b v => refine ⟨2, by decide, ?_⟩; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..

/-- A read copies the selected bit and leaves all earlier bits at their original addresses
under the new top. Out-of-range reads copy a zero. -/
theorem read_run (f : Flags) (s v : List Bool) (k : ℕ) :
    ∃ t ≤ 5*k+8, StackRuns code t (f,.fetch) (bank ((Op.read k).bits ++ s) v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by
  obtain ⟨t, ht, h⟩ := seek_run f s [] k v
  rw [List.append_nil] at h
  obtain ⟨u, hu, hp⟩ := pick_run f s (v.take k).reverse (v.drop k)
  have r := restore_run f s ((v.drop k).head?.getD false) (v.take k).reverse (v.drop k)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at r
  have emit : StackRuns code 1 (f,.emit ((v.drop k).head?.getD false)) (bank s v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..
  have all := (((h.trans hp).trans r).trans emit)
  have hk : (v.take k).length ≤ k := by simp
  refine ⟨t+u+(2*(v.take k).length+1)+1+1+1+1, ?_, ?_⟩
  · exact show t+u+(2*(v.take k).length+1)+1+1+1+1 ≤ 5*k+8 by omega
  simp [Op.bits]
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  simpa using all

private theorem deterministic_run (o : Op) (ho : o ≠ .guess) (f : Flags) (s v : List Bool) :
    ∃ t ≤ o.ticks, StackRuns code t (f,.fetch) (bank (o.bits ++ s) v [])
      ((o.effect f v false).1,.fetch) (bank s (o.effect f v false).2 []) := by
  cases o with
  | guess => exact (ho rfl).elim
  | read k => exact read_run f s v k
  | literal b =>
    refine ⟨3, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 3 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | nand =>
    refine ⟨7, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 7 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | guard | sign =>
    refine ⟨6, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 6 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..

private theorem guess_decode (f : Flags) (s v : List Bool) :
    StackRuns code 2 (f,.fetch) (bank (Op.guess.bits ++ s) v []) (f,.choose) (bank s v []) := by
  simp only [Op.bits, List.cons_append, List.nil_append]
  iterate 2 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  exact .nil ..

private theorem value_deterministic {o : Op} (h : o ≠ .guess) (ops : List Op)
    (f : Flags) (v : List Bool) :
    value (o :: ops) f v = value ops (o.effect f v false).1 (o.effect f v false).2 := by
  cases o <;> first | rfl | exact (h rfl).elim

/-- On every initial value stack every branch of the actual finite machine stops at this
clock and its signed sum is exactly the instruction-stream semantics. -/
theorem execute (ops : List Op) (f : Flags) (v : List Bool) (t : ℕ) (ht : budget ops ≤ t) :
    StopsWithin code t (f,.fetch) (bank (stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (stream ops) v []) = value ops f v := by
  induction ops generalizing f v t with
  | nil =>
    have h : 2 ≤ t := ht
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 l]
    simp only [stream, List.flatMap_nil, StopsWithin, code, bank, TeamStack.paths,
      List.head?_nil, Option.elim_none, negative, value, true_and]
  | cons o ops ih =>
    have h : o.ticks + budget ops ≤ t := by simpa [budget, Nat.add_assoc] using ht
    change StopsWithin code t (f,.fetch) (bank (o.bits ++ stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (o.bits ++ stream ops) v []) = _
    by_cases hg : o = .guess
    · subst o
      change 4 + budget ops ≤ t at h
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      have hb : budget ops ≤ l := by omega
      have hlo := ih f (false::v) l hb
      have hhi := ih f (true::v) l hb
      have hd := guess_decode f (stream ops) v
      rw [show t = (l+1+1)+2 by omega, hd.stopsWithin_iff, TeamGuard.runs_paths hd negative]
      simp only [StopsWithin, code, TeamStack.paths, setValues, bank, value]
      exact ⟨⟨hlo.1, hhi.1⟩, congrArg₂ (·+·) hlo.2 hhi.2⟩
    · obtain ⟨d, hd, run⟩ := deterministic_run o hg f (stream ops) v
      have he : t = t-d+d := by omega
      rw [he, run.stopsWithin_iff, TeamGuard.runs_paths run negative, value_deterministic hg]
      exact ih _ _ _ (by omega)

/-- The physical cost of decoding the bytecode is linear in the length of its private
working stream. The read offset is paid for on each use. -/
theorem budget_le (ops : List Op) : budget ops ≤ 5*(stream ops).length+2 := by
  induction ops with
  | nil => simp [budget, stream]
  | cons o ops ih =>
    have h : o.ticks ≤ 5*o.bits.length := by
      cases o <;> simp [Op.ticks, Op.bits]
      omega
    change (o.ticks + (ops.map Op.ticks).sum) + 2 ≤ 5*(o.bits ++ stream ops).length+2
    rw [List.length_append, Nat.mul_add]
    unfold budget at ih
    omega

end CellMacro

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateRepresentation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

/-- The bit-track simulation preserves every signed accepting multiplicity and its clock. -/
theorem track_paths (a : Alphabet Γ g) (P : TapeTable Q Γ m) (fuel : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) :
    paths (trackTable a P) fuel q (tracks a ts) = tapePaths P a.blank fuel q ts := by
  induction fuel generalizing q ts with
  | zero => rfl
  | succ n ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [paths, tapePaths]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change paths (trackTable a P) n c.next ((c.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, ih]
    | two l r =>
      change paths (trackTable a P) n l.next ((l.tracks a).apply (tracks a ts)) +
        paths (trackTable a P) n r.next ((r.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, tracks_apply, ih, ih]

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactOutcomes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

private theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBooleanBytecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

private theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTermCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

private theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

private theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLiteralLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- This test includes the full range check, so out-of-width rows cannot alias
in-range rows. -/
theorem wordIs_correct («as» : List NatExpr) (j : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    (wordIs «as» j).eval e bank = true ↔ word bank («as».map (NatExpr.eval e)) = j := by
  induction «as» generalizing j with
  | nil => simp [wordIs, Term.eval, word, eq_comm]
  | cons a «as» ih =>
    simp only [wordIs, Term.eval, Bool.and_eq_true, Term.eval_equal,
      List.map_cons, word]
    rw [ih]
    by_cases hb : bank (a.eval e) = true
    · simp [hb]; omega
    · have hz := Bool.eq_false_iff.mpr hb
      simp [hz]; omega

/-- Table selection reads precisely the row addressed by the local bits. -/
theorem rowTest_correct {α : Type} («as» : List NatExpr) (test : α → Bool) (rows : List α)
    (e : List ℕ) (bank : ℕ → Bool) :
    (rowTest «as» test rows).eval e bank = true ↔
      ∃ v, rows[word bank («as».map (NatExpr.eval e))]? = some v ∧ test v = true := by
  simp only [rowTest, Term.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨⟨v, i⟩, hm, hv⟩, ht⟩
    cases h : test v <;> simp [h] at hv
    subst_vars
    rw [wordIs_correct] at ht
    refine ⟨v, ?_, h⟩
    simpa [ht] using (List.mem_zipIdx_iff_getElem?.mp hm)
  · rintro ⟨v, hv, h⟩
    let i := word bank («as».map (NatExpr.eval e))
    exact ⟨wordIs «as» i, ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr hv, by simp [h]⟩,
      (wordIs_correct ..).mpr rfl⟩

/-- The selected row address uses the same actual wire numbers as the one-copy
table's denotation. -/
theorem tableWires_eval (offset : NatExpr) (wires : List ℕ) (e : List ℕ) :
    (tableWires offset wires).map (NatExpr.eval e) = wires.map (offset.eval e + ·) := by
  simp [tableWires, List.map_map, Function.comp_def, NatExpr.eval]

/-- The compiled validity check accepts just the successful one-copy reads. -/
theorem factorPass_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorPass off copy f).eval e bank = true ↔
      (f.observe bank (off.eval e) (copy.eval e)).isSome := by
  cases f with
  | truth wires rows => simp [factorPass, Factor.observe, rowTest_correct, tableWires_eval]
  | sign wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | gadget wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | unary i p => simp [factorPass, Factor.observe, Term.eval, NatExpr.eval]; exact decide_eq_true_iff

/-- The bit emitted into the sign accumulator is the sign of the selected row. -/
theorem factorSign_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (b : Bool) (g : Option ℕ) (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSign off f).eval e bank = b := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSign, rowTest_correct, tableWires_eval, hv]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGuessBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAuxSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

end CellMacro

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Prefix

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

private theorem flatActs {α : Type*} (xs : List α) (emit : α → List Op)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, ∀ ops f v, value (emit x ++ ops) f v = value ops (step (lookup v) f x) v)
    (ops : List Op) (f : Flags) (v : List Bool) :
    value (xs.flatMap emit ++ ops) f v = value ops (xs.foldl (step (lookup v)) f) v := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Folding a sequence of compact fragments composes their flag updates. -/
theorem sequence_acts {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, Acts (s x) e (fun bank f => step bank f x)) :
    Acts (sequence (xs.map s)) e (fun bank f => xs.foldl (step bank) f) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flatActs xs _ step h ops f v

/-- One loop body suffices for every copy in an interval. -/
theorem loop_acts (n : ℕ) (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → ℕ → Flags)
    (h : ∀ i < n, Acts s (i :: e) (fun bank f => step bank f i)) :
    Acts (.loop (.lit n) s) e (fun bank f => (List.range n).foldl (step bank) f) :=
  fun ops f v => flatActs _ _ _ (fun i hi => h i (List.mem_range.mp hi)) ops f v

private theorem shift_zip {α : Type*} (xs : List α) (n k : ℕ) :
    xs.zipIdx (n+k) = (xs.zipIdx k).map (fun z => (z.1, n + z.2)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    exact congrArg _ (ih (k + 1))

private theorem indexedVisits (base stride count start : ℕ) (fs : List Factor) :
    ((List.range count).flatMap (fun i => fs.map (fun f => (⟨f, base+i*stride, i⟩ : Occurrence)))).zipIdx start =
      (List.range count).flatMap (fun i => fs.zipIdx.map (fun fj =>
        ((⟨fj.1, base+i*stride, i⟩ : Occurrence), start+i*fs.length+fj.2))) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    have hl := BoxBlock.length_visits (⟨base, n, stride, fs⟩ : BoxBlock)
    simp only [BoxBlock.visits] at hl
    rw [hl, List.zipIdx_map, ← Nat.add_zero (start + n * fs.length),
      shift_zip fs (start + n * fs.length) 0]
    simp [List.map_map, Function.comp_def]

private theorem block_acts (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (b.fragment start body) e (fun bank st => (b.visits.zipIdx start).foldl (step bank) st) := by
  let g (i : ℕ) (z : Factor × ℕ) : Occurrence × ℕ :=
    (⟨z.1, b.base + i * b.stride, i⟩, start + i * b.factors.length + z.2)
  have hk := loop_acts b.copies _ e (fun bank st i =>
    b.factors.zipIdx.foldl (fun s z => step bank s (g i z)) st) (fun i _ => sequence_acts
      b.factors.zipIdx _ (i :: e) (fun bank st z => step bank st (g i z)) (fun z _ =>
        h z.1 (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
          (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0) (i :: e)))
  intro ops st v
  unfold BoxBlock.fragment
  rw [hk ops st v]
  simp only [BoxBlock.visits, indexedVisits, List.foldl_flatMap, List.foldl_map, g]

/-- The unexpanded sparse scan produces the same signed guard-state update as
visiting the complete list of indexed factor occurrences. -/
theorem sweep_acts (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (sweep body bs start) e (fun bank st =>
      ((bs.flatMap BoxBlock.visits).zipIdx start).foldl (step bank) st) := by
  induction bs generalizing start with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro ops f v
    simp only [sweep, Stmt.expand, List.append_assoc, List.flatMap_cons, List.zipIdx_append,
      List.foldl_append, BoxBlock.length_visits]
    rw [block_acts b start body e step h, ih]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- Prefix flags count exactly the strict predecessors used in the manuscript's route. -/
theorem count_matches (bank : ℕ → Bool) (s : Port) (w t i : ℕ) :
    count (selects bank s w t) i = earlier bank s w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count, ih]
    by_cases h : t = label bank s w i <;> simp [earlier, List.range_succ, selects, h, eq_comm]

/-- Every flag of a passing checker is the Boolean equality to the exact occurrence
rank. The remaining constraints are precisely the original sparse profile semantics. -/
theorem accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) :
    Accept bank copies s w hist routes flags ↔
      profileValid bank copies s w hist routes ∧
      ∀ t < hist.length, ∀ i ≤ copies, ∀ k ≤ copies,
        flags t i k = decide (earlier bank s w t i = k) := by
  constructor
  · rintro ⟨hr,hc,hl⟩
    have correct (t : ℕ) (ht : t < hist.length) (i : ℕ) (hi : i ≤ copies) (k : ℕ) (hk : k ≤ copies) :
        flags t i k = decide (earlier bank s w t i = k) := by
      simpa only [count_matches] using (valid_iff copies copies _ _).mp (hc ⟨t,ht⟩).1 i hi k hk
    refine ⟨⟨hr,?_,?_⟩,correct⟩
    · intro t
      have hh := (hc t).2.2
      rw [correct _ t.isLt _ le_rfl _ (hc t).2.1, decide_eq_true_eq] at hh
      exact hh
    · intro r hm
      have h := hl r hm
      refine ⟨h.1,?_⟩
      intro i hi hm lane hl
      have hk : earlier bank s w r.term i ≤ copies :=
        (count_matches bank s w r.term i) ▸ (count_le _ i).trans hi.le
      exact h.2 i hi _ hk lane hl hm (by rw [correct _ h.1 _ hi.le _ hk]; simp)
  · rintro ⟨⟨hr,hc,hl⟩,correct⟩
    refine ⟨hr,?_,?_⟩
    · intro t
      have hk : hist[t] ≤ copies := by
        rw [← hc t, ← count_matches]; exact count_le _ _
      refine ⟨(valid_iff ..).mpr ?_, hk, ?_⟩
      · intro i hi k hk
        rw [count_matches]; exact correct _ t.isLt _ hi _ hk
      · rw [correct _ t.isLt _ le_rfl _ hk, hc t]; simp
    · intro r hm
      have h := hl r hm
      refine ⟨h.1, ?_⟩
      intro i hi k hk lane hLane hs hflag
      rw [correct _ h.1 _ hi.le _ hk,decide_eq_true_eq] at hflag
      rw [← hflag]
      exact h.2 _ hi hs _ hLane

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

private theorem tests_congr {s : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Prop}
    (h : Tests s e p) (he : ∀ b, p b ↔ q b) : Tests s e q :=
  checks_congr h (fun bank => by simp only [he bank])

private theorem tests_term (a : Term) (e : List ℕ) (P : (ℕ → Bool) → Prop)
    (h : ∀ b, a.eval e b = true ↔ P b) : Tests a.guard e P :=
  checks_congr (term_checks a e) (fun b => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h b))

private theorem tests_loop (n : ℕ) (s : Stmt) (e : List ℕ) (P : ℕ → (ℕ → Bool) → Prop)
    (h : ∀ i < n, Tests s (i::e) (P i)) :
    Tests (.loop (.lit n) s) e (fun b => ∀ i < n, P i b) :=
  checks_congr (loop_checks (.lit n) s e (fun i b => decide (P i b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,NatExpr.eval]))

private theorem tests_seq {a b : Stmt} {e : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (h : Tests a e P) (j : Tests b e Q) : Tests (.seq a b) e (fun v => P v ∧ Q v) :=
  checks_congr (seq_checks h j) fun v => by simp

private theorem tests_list {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (P : α → (ℕ → Bool) → Prop) (h : ∀ x ∈ xs, Tests (s x) e (P x)) :
    Tests (sequence (xs.map s)) e (fun b => ∀ x ∈ xs, P x b) :=
  checks_congr (sequence_checks xs s e (fun x b => decide (P x b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,decide_eq_true_eq]))

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (js : List ℕ) :
    word bank (js.map (off+·)) = word (data off bank) js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : bank (off+j) <;> simp [word,data,ih,h]

/-- Interpreting the match predicate is equality to the true selector label. -/
theorem selectTerm_correct (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (selectTerm off p w t i).eval e b = true ↔ label (data off b) p w (i.eval e) = t := by
  rw [selectTerm,wordIs_correct,label,← word_shift]
  simp [Port.lanes,List.map_map,Function.comp_def,portExpr,NatExpr.eval]

private theorem rangeGen_checks (off copies : ℕ) (s : Port) (w terms : ℕ) (e : List ℕ) :
    Tests (rangeGen off copies s w terms) e (fun b => ∀ i < copies, label (data off b) s w i < terms) := by
  apply tests_loop
  intro i _
  apply tests_term
  intro b
  simp only [Term.eval_any, List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩, hm⟩
    have he := (selectTerm_correct ..).mp hm
    change label (data off b) s w i = t at he
    omega
  · intro h
    refine ⟨_, ⟨label (data off b) s w i,h,rfl⟩, (selectTerm_correct ..).mpr rfl⟩

private theorem termGen_checks (base off copies : ℕ) (s : Port) (w t advertised : ℕ) (e : List ℕ) :
    Tests (termGen base off copies s w t advertised) e
      (fun b => CountCheck (data off b) copies s w t advertised (bankFlags b base copies)) := by
  apply tests_seq
  · apply generator_checks
    intro bank i
    apply Bool.eq_iff_iff.mpr
    rw [selectTerm_correct, selects, decide_eq_true_eq]
    rfl
  · apply tests_term
    intro b
    by_cases h : advertised ≤ copies <;> simp [h,Term.eval,flagTerm,address,bankFlags,NatExpr.eval]

private theorem implies_eval (a b : Term) (e : List ℕ) (v : ℕ → Bool) :
    (a.implies b).eval e v = true ↔ (a.eval e v = true → b.eval e v = true) := by
  cases ha : a.eval e v <;> simp [Term.implies,Term.eval,ha]

private theorem routeGen_checks (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) (e : List ℕ) :
    Tests (routeGen base off copies s w terms r) e
      (fun b => RouteCheck (data off b) copies s w terms (bankFlags b base copies) r) := by
  apply tests_seq
  · apply tests_term; intro b; simp [Term.eval]
  · apply tests_congr (tests_loop copies _ e (fun i b => ∀ k < copies+1, ∀ l < r.lanes,
      label (data off b) s w i = r.term → bankFlags b base copies r.term i k = true →
        data off b (r.original.atBit i l) = data off b (r.compact.atBit k l)) ?_)
    · intro b; simp only [Nat.lt_succ_iff]
    · intro i _
      apply tests_loop
      intro k _
      apply tests_loop
      intro l _
      apply tests_term
      intro b
      simp only [laneTest,implies_eval,Term.eval, Bool.and_eq_true, selectTerm_correct, Term.eval_equal,
        decide_eq_true_eq, eval_flagTerm, portExpr, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
        List.getD_cons_succ, bankFlags, data, and_imp]

/-- The compact generator checks all and only the profile constraints, including
the uniquely forced private count flags, and preserves the bank for its continuation. -/
theorem profileGen_checks (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) :
    Tests (profileGen base off copies s w hist routes) e
      (fun b => Accept (data off b) copies s w hist routes (bankFlags b base copies)) := by
  apply tests_seq (rangeGen_checks off copies s w hist.length e)
  apply tests_seq
  · apply tests_congr (tests_list hist.zipIdx (fun p => termGen base off copies s w p.2 p.1) e
      (fun p b => CountCheck (data off b) copies s w p.2 p.1 (bankFlags b base copies))
      (fun p _ => termGen_checks base off copies s w p.2 p.1 e))
    intro b
    constructor
    · intro h t
      exact h (hist[t],t.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    · rintro h ⟨v,i⟩ hm
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      change hist[i] = v at he
      change CountCheck (data off b) copies s w i v (bankFlags b base copies)
      rw [← he]
      exact h ⟨i,hi⟩
  · apply tests_list
    intro r _
    exact routeGen_checks base off copies s w hist.length r e

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseFactorCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

private theorem word_offset (ws : List ℕ) (bank : ℕ → Bool) (shift off : ℕ) :
    word bank (ws.map (shift + off + ·)) = word (data shift bank) (ws.map (off + ·)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, word, ih]
    simp [data, Nat.add_assoc]
    rfl

/-- Physical offsets behind the auxiliary scratch region realize the original
unshifted site-box assignment. -/
theorem Factor.observe_shift (f : Factor) (shift off copy : ℕ) (bank : ℕ → Bool) :
    (f.shift shift).observe bank (shift+off) copy = f.observe (data shift bank) off copy := by
  cases f <;> simp only [Factor.shift, observe, word_offset, Port.atBit_shift]; simp [data, Nat.add_assoc]
  rfl

private theorem sign_total (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSign off f).eval e bank =
      ((f.observe bank (off.eval e) (copy.eval e)).map Prod.fst).getD false := by
  cases h : f.observe bank (off.eval e) (copy.eval e) with
  | some bg => exact factorSign_correct f off copy e bank bg.1 bg.2 h
  | none =>
    cases f with
    | sign ws rs =>
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [factorSign, rowTest_correct, tableWires_eval] at ht
      simp only [Factor.observe, Option.map_eq_none_iff] at h
      simp [h] at ht
    | _ => rfl

private theorem factor_acts (aux : ℕ) (f : Factor) (idx off copy : NatExpr) (e : List ℕ) :
    Acts (factorBody aux f idx off copy) e (fun bank st =>
      updateObservation (f.observe (data aux bank) (off.eval e) (copy.eval e)) st) := by
  intro ops st v
  simp only [factorBody, Stmt.expand, List.append_assoc, Term.value_guard, Term.value_sign]
  have hpass := Bool.eq_iff_iff.mpr (factorPass_correct (f.shift aux) (.add (.lit aux) off) copy e (lookup v))
  rw [hpass, sign_total (f.shift aux) (.add (.lit aux) off) copy e (lookup v)]
  simp only [NatExpr.eval, Factor.observe_shift, updateObservation]

/-- The generator scans all repeated one-copy boxes while preserving their actual
order and signs. No expanded list of per-copy factor records is an input. -/
theorem factor_sweep (D : Directory) (aux : ℕ) (e : List ℕ) :
    Acts (sweep (factorBody aux) D.blocks 0) e (fun bank st =>
      D.occurrences.foldl (fun f o => updateObservation (o.factor.observe (data aux bank) o.offset o.copy) f) st) := by
  intro ops f v
  have h := sweep_acts (factorBody aux) D.blocks 0 e
    (fun bank st z => updateObservation (z.1.factor.observe (data aux bank) z.1.offset z.1.copy) st)
    (factor_acts aux) ops f v
  rw [D.blocks_visits] at h
  rw [h]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D.occurrences]
  simp only [List.foldl_map]

/-- The compiled indicator matches the original occurrence, on both passing and
malformed assignments. -/
theorem factorSelect_total (id aux : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSelect (.add (.lit aux) off) id (f.shift aux)).eval e bank =
      selected id (data aux bank) ⟨f, off.eval e, copy.eval e⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | gadget wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, rowTest_correct, NatExpr.eval,
      tableWires_eval, word_offset]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | truth wires rows => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp
  | sign wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | unary i p => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

namespace Prefix

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- The match term reads only the declared selector lanes. -/
theorem selectTerm_bounded (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) (e : List ℕ)
    (A : ℕ) (h : ∀ k < w, off+s.atBit (i.eval e) k ≤ A) : (selectTerm off s w t i).Bounded e A := by
  apply wordIs_bounded
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact h k (List.mem_range.mp hk)

/-- The selector-range guard for each copy reads a disjunction of the allowed codes. -/
theorem rangeGen_work_le (off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A) :
    work (rangeGen off copies s w terms) e ≤ copies*guardCost A (maxNodes w terms) := by
  apply work_loop_le
  intro i hi
  apply Term.work_guard_le
  · apply Term.bounded_any
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    apply selectTerm_bounded
    exact h i hi
  · rw [Term.nodes_any, List.length_map, List.length_range]
    have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
      (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
    simp only [List.length_map,List.length_range] at hh
    unfold maxNodes
    nlinarith

/-- One term's rectangular prefix table and its final histogram comparison. -/
theorem termGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms t adv : ℕ) (e : List ℕ)
    (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A) :
    work (termGen base off copies s w t adv) e ≤ ((copies+1)*(copies+1)+1)*guardCost A (maxNodes w terms) := by
  rw [termGen,work_seq]
  have h := generator_work_le (termBase base copies t) copies copies A (maxNodes w terms)
    (selectTerm off s w t) e (fun i hi => selectTerm_bounded _ _ _ _ _ _ _ (hs i hi))
    (by rw [selectTerm_nodes]; unfold maxNodes; nlinarith) hf
  have hz : work ((if adv ≤ copies then flagTerm (termBase base copies t) copies (.lit copies) (.lit adv)
      else .lit false).guard) e ≤ guardCost A (maxNodes w terms) := by
    split <;> rename_i ha <;> apply Term.work_guard_le
    · exact hf copies le_rfl adv ha
    · simp [maxNodes]; nlinarith
    · trivial
    · simp [Term.nodes,maxNodes]; nlinarith
  rw [Nat.succ_mul]
  omega

/-- Rank-mediated lane comparisons use one guard per copy, count candidate and lane. -/
theorem routeGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (r : Route)
    (e : List ℕ) (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes, off+r.original.atBit i j ≤ A ∧
      off+r.compact.atBit k j ≤ A ∧ address (termBase base copies r.term) copies i k ≤ A) :
    work (routeGen base off copies s w terms r) e ≤
      (1+copies*(copies+1)*r.lanes)*guardCost A (maxNodes w terms) := by
  let C := guardCost A (maxNodes w terms)
  rw [routeGen, work_seq]
  have hg : work (Term.lit (decide (r.term < terms))).guard e ≤ C :=
    Term.work_guard_le _ _ trivial (by simp [Term.nodes,maxNodes]; nlinarith)
  have hloop := work_loop_le (.lit copies) _ e ((copies+1)*(r.lanes*C)) (fun i hi =>
    work_loop_le (.lit (copies+1)) _ (i::e) (r.lanes*C) (fun k hk =>
      work_loop_le (.lit r.lanes) _ (k::i::e) C (fun j hj =>
        show work (laneTest base off copies s w r).guard (j::k::i::e) ≤ C from by
          change k < copies+1 at hk
          obtain ⟨ha,hb,hc⟩ := hf i hi k (by omega) j hj
          apply Term.work_guard_le
          · simp only [laneTest,Term.implies,Term.Bounded,Term.bounded_equal,bounded_flagTerm,
              portExpr,NatExpr.eval,Port.eval_expr,List.getD_cons_zero,List.getD_cons_succ]
            exact ⟨⟨selectTerm_bounded off s w r.term (.index 2) (j::k::i::e) A (hs i hi),hc⟩,ha,hb⟩
          · simp only [laneTest,Term.implies,Term.nodes,Term.nodes_equal,selectTerm_nodes,nodes_flagTerm]
            unfold maxNodes; nlinarith)))
  change work _ e ≤ copies*((copies+1)*(r.lanes*C)) at hloop
  change _ + _ ≤ (1+copies*(copies+1)*r.lanes)*C
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Uniform private clock bound for one whole profile. The read span `A` includes
the named ports and the guessed count tables. -/
theorem profileGen_budget_le (base off copies : ℕ) (s : CellSparse.Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) (A L : ℕ) (hA : ReadBound base off copies s w hist.length routes A)
    (hL : ∀ r ∈ routes, r.lanes ≤ L) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤
      5*(copies + hist.length*((copies+1)*(copies+1)+1) + routes.length*(1+copies*(copies+1)*L))*
        guardCost A (maxNodes w hist.length)+2 := by
  let C := guardCost A (maxNodes w hist.length)
  have hx := rangeGen_work_le off copies s w hist.length e A hA.selector
  have ht := sum_map_le hist.zipIdx (fun p => work (termGen base off copies s w p.2 p.1) e)
    (((copies+1)*(copies+1)+1)*C) (fun p hp => by
      have hh := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hh
      exact termGen_work_le base off copies s w hist.length p.2 p.1 e A hA.selector (hA.flags p.2 hi))
  have hr := sum_map_le routes (fun r => work (routeGen base off copies s w hist.length r) e)
    ((1+copies*(copies+1)*L)*C) (fun r h => (routeGen_work_le base off copies s w hist.length r e A
      hA.selector (hA.lanes r h)).trans (Nat.mul_le_mul_right C (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hL r h)) 1)))
  have hb := budget_le ((profileGen base off copies s w hist routes).expand e)
  change _ ≤ 5*work (profileGen base off copies s w hist routes) e+2 at hb
  simp only [profileGen,work_seq,work_sequence,List.map_map,Function.comp_def] at hb
  simp only [List.length_zipIdx] at ht
  change _ ≤ copies*C at hx
  change _ ≤ 5*(copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*L))*C+2
  apply hb.trans
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc hist.length, Nat.mul_assoc routes.length]
  omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open scoped Classical
open CellMacro (Op)

/-- The physical address used by the checker is its slab base plus the
numeric row-major index, with the candidate count varying fastest. -/
theorem flagAddress (base copies terms : ℕ) (t : Fin terms) (i k : Fin (copies+1)) :
    Prefix.address (termBase base copies t) copies i k =
      base + (flagIndex copies terms (t, i, k)).val := by
  change base + t.val * ((copies + 1) * (copies + 1)) + i.val * (copies + 1) + k.val =
    base + (k.val + (copies + 1) * i.val + ((copies + 1) * (copies + 1)) * t.val)
  ring

/-- Each addressed bit in the canonical auxiliary word equals the corresponding flag. -/
theorem canonicalAux_at (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (t : Fin terms) (i k : Fin (copies+1)) :
    canonicalAux bank copies terms s w (flagIndex copies terms (t,i,k)) =
      decide (earlier bank s w t i = k) := by
  unfold canonicalAux
  rw [Equiv.symm_apply_apply]

/-- Characterization for a slab at any offset, including a profile row
embedded between other profile or gadget-count rows. -/
theorem accept_iff_aux (dataBank physical : ℕ → Bool) (base copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (x : Fin (auxSize copies hist.length) → Bool)
    (hx : ∀ q, physical (base + q.val) = x q) :
    Accept dataBank copies s w hist routes (bankFlags physical base copies) ↔
      profileValid dataBank copies s w hist routes ∧ x = canonicalAux dataBank copies hist.length s w := by
  have hg (t : Fin hist.length) (i k : Fin (copies+1)) :
      bankFlags physical base copies t i k = x (flagIndex copies hist.length (t,i,k)) := by
    rw [bankFlags, flagAddress base copies hist.length t i k, hx]
  rw [accept_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨t,i,k⟩, rfl⟩ := (flagIndex copies hist.length).surjective q
    rw [canonicalAux_at, ← hg]
    exact h t t.isLt i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl t ht i hi k hk
    let t' : Fin hist.length := ⟨t, ht⟩
    let i' : Fin (copies+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (copies+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg t' i' k').trans (canonicalAux_at ..)

/-- The checker sees the untouched original assignment after the prepended
slab and reads the guessed vector at its row-major addresses. -/
theorem accept_stack_iff (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (v : List Bool) (x : Fin (auxSize copies hist.length) → Bool) :
    Accept (data (auxSize copies hist.length) (lookup (List.ofFn x ++ v))) copies s w hist routes
        (bankFlags (lookup (List.ofFn x ++ v)) 0 copies) ↔
      profileValid (lookup v) copies s w hist routes ∧ x = canonicalAux (lookup v) copies hist.length s w := by
  have hd : data (auxSize copies hist.length) (lookup (List.ofFn x ++ v)) = lookup v :=
    funext (lookup_after_prefix x v)
  rw [hd]
  apply accept_iff_aux
  intro q
  rw [Nat.zero_add, lookup_prefix]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellStackTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

private theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

private theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

private theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
private theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

private theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFieldDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

private theorem pop_input (bits bits' : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .input bits' = bank bits' a s := by
  funext k; cases k <;> simp [bank]

private theorem pop_count (bits : List Bool) (a s a' : ℕ) :
    Function.update (bank bits a s) .count (List.replicate a' true) = bank bits a' s := by
  funext k; cases k <;> simp [bank]

private theorem pop_scratch (bits : List Bool) (a s s' : ℕ) :
    Function.update (bank bits a s) .scratch (List.replicate s' true) = bank bits a s' := by
  funext k; cases k <;> simp [bank]

private theorem push_count (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .count (true :: List.replicate a true) = bank bits (a+1) s := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

private theorem push_scratch (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .scratch (true :: List.replicate s true) = bank bits a (s+1) := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

private theorem double_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (3*a+1) (.double b) (bank bits a s)
      (.restore b) (bank bits 0 (2*a+s)) := by
  induction a generalizing s with
  | zero =>
    simp only [mul_zero, zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | succ a ih =>
    rw [Nat.mul_succ, show 3*a+3+1 = (3*a+1)+1+1+1 by omega, Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    rw [show 2*a+2+s = 2*a+(s+1+1) by omega]; exact ih _

private theorem restore_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (2*s+1) (.restore b) (bank bits a s) (.low b) (bank bits (s+a) 0) := by
  induction s generalizing a with
  | zero =>
    simp only [mul_zero, zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | succ s ih =>
    rw [Nat.mul_succ, show 2*s+2+1 = (2*s+1)+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    rw [show s+1+a = s+(a+1) by omega]; exact ih _

/-- The finite-control parser expands the compact binary field privately and preserves
the following fields, including for a zero-length digit string and leading zeroes. -/
theorem run (bs suffix : List Bool) (a : ℕ) :
    StackRuns code (steps a bs) .tag (bank (frame bs ++ suffix) a 0) .done
      (bank suffix (magnitude a bs) 0) := by
  induction bs generalizing a with
  | nil =>
    simp only [frame, steps, magnitude, List.cons_append, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact .nil ..
  | cons b bs ih =>
    let s := frame bs ++ suffix
    have d := double_run s b a 0
    rw [Nat.add_zero] at d
    have r := restore_run s b 0 (2*a)
    rw [Nat.add_zero] at r
    have lo : StackRuns code 1 (.low b) (bank s (2*a) 0) .tag (bank s (2*a+b.toNat) 0) := by
      cases b <;> ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one]) <;> exact .nil ..
    have next := (((d.trans r).trans lo).trans (ih (2*a+b.toNat)))
    rw [steps, show 7*a+5+steps (2*a+b.toNat) bs =
      ((3*a+1 + (2*(2*a)+1) + 1) + steps (2*a+b.toNat) bs)+1+1 by omega]
    simp only [frame, List.cons_append, magnitude]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch, push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none, List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])
    exact next

private theorem magnitude_ge (a : ℕ) (bs : List Bool) : a ≤ magnitude a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact le_trans (by omega : a ≤ 2*a+b.toNat) (ih _)

/-- The tape cost is linear in the number of digits times the magnitude actually used.
This permits small local offsets to be supplied in a common padded word format. -/
theorem steps_le (a : ℕ) (bs : List Bool) :
    steps a bs ≤ (7*magnitude a bs+5)*bs.length+1 := by
  induction bs generalizing a with
  | nil => simp [steps, magnitude]
  | cons b bs ih =>
    have hg := magnitude_ge (2*a+b.toNat) bs
    have hr := ih (2*a+b.toNat)
    simp only [steps, magnitude, List.length_cons, Nat.mul_succ]
    omega

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportedWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

private theorem word_cons (b : ℕ → Bool) (i : ℕ) (is : List ℕ) :
    word b (i::is) = Nat.bit (b i) (word b is) := by
  cases h : b i <;> simp [word, Nat.bit, h, Nat.add_comm]

/-- A binary subtotal fits in its declared number of bits. -/
theorem word_bound (b : ℕ → Bool) (is : List ℕ) : word b is < 2 ^ is.length := by
  induction is with
  | nil => simp [word]
  | cons i is ih =>
    simp only [List.length_cons, Nat.pow_succ, word]
    split <;> omega

/-- The digit at each valid index is exactly the named bit in the original bank. -/
theorem word_digit (b : ℕ → Bool) (is : List ℕ) (i : ℕ) (h : i < is.length) :
    (word b is).testBit i = b is[i] := by
  induction is generalizing i with
  | nil => simp at h
  | cons a is ih =>
    rw [word_cons]
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)

/-- Provided the candidate fits the binary field, the checks are equivalent to
equality with the proposed subtotal. -/
theorem digitChecks_correct (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ)
    (b : ℕ → Bool) (hk : k.eval e < 2 ^ bits.length) :
    (digitChecks off bits k).eval e b = true ↔ word (data off b) bits = k.eval e := by
  simp only [digitChecks, Term.eval_all, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Term.eval_equal, Term.eval, NatExpr.eval]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits.length
    · rw [word_digit _ _ _ hi]
      exact of_decide_eq_true (h (bits[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
    · have hp : 2 ^ bits.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bound ..).trans_le hp), Nat.testBit_lt_two_pow (hk.trans_le hp)]
  · intro h
    rintro ⟨a,i⟩ hm
    have hx := List.mem_zipIdx_iff_getElem?.mp hm
    have hi : i < bits.length := by
      by_contra! hg
      simp [List.getElem?_eq_none_iff.mpr hg] at hx
    have ha : bits[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
    apply decide_eq_true
    change b (off+a) = (k.eval e).testBit i
    rw [← h, word_digit _ _ _ hi, ha]
    rfl

/-- The final one-hot row can contain a true bit only at the reported count. -/
theorem finishCount_checks (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (finishCount base off cap bits) e (fun b =>
      ∀ k ≤ cap, b (Prefix.address base cap cap k) = true → word (data off b) bits = k) := by
  apply Prefix.checks_congr (loop_checks (.lit (cap+1)) _ e (fun k b =>
    decide (b (Prefix.address base cap cap k) = true → word (data off b) bits = k)) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, NatExpr.eval, Nat.lt_succ_iff, decide_eq_true_eq]
  · intro k hk ops st v
    have hk' : k ≤ cap := Nat.le_of_lt_succ hk
    by_cases h : k < 2 ^ bits.length
    · have hle : k - min cap (2 ^ bits.length - 1) = 0 := by omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hle, ite_true, Term.value_guard]
      have hd := digitChecks_correct off bits (.index 0) (k::e) (lookup v) h
      have he : (Term.implies (Prefix.flagTerm base cap (.lit cap) (.index 0))
            (digitChecks off bits (.index 0))).eval (k::e) (lookup v) =
          decide (lookup v (Prefix.address base cap cap k) = true → word (data off (lookup v)) bits = k) := by
        apply Bool.eq_iff_iff.mpr
        cases hb : lookup v (Prefix.address base cap cap k) <;>
          simp [Term.implies, Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval] at hb ⊢ <;>
          simp [hb, hd, NatExpr.eval]
      rw [he]
    · have hne : k - min cap (2 ^ bits.length - 1) ≠ 0 := by
        have : 0 < (2:ℕ)^bits.length := Nat.pow_pos (by decide)
        omega
      have hbad : word (data off (lookup v)) bits ≠ k := by
        have := word_bound (data off (lookup v)) bits
        omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hne, ite_false, Term.value_guard]
      simp [Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval, hbad]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Prefix

/-- All rows reuse the same initialization program. -/
theorem initGen_mass_le (base cap : ℕ) : (initGen base cap).mass ≤ 300 := by
  let f := flagTerm base cap (.lit 0) (.index 0)
  have h := f.guard_mass_le
  have h' := f.not.guard_mass_le
  change 2+(3+f.guard.mass+f.not.guard.mass) ≤ 300
  simp [f,Term.mass,NatExpr.mass] at h h' ⊢
  omega

/-- A symbolic single-row check has fixed syntax outside the two copies of the
compiled match test. The size bound includes all gate expansion and temporary reads. -/
theorem stepGen_mass_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).mass ≤ 2000+160*i.mass+120*m.mass := by
  let k := NatExpr.index 0
  let a := rowTest base cap i.weaken k m.weaken (.lit false)
  let b := rowTest base cap i.weaken k m.weaken (flagTerm base cap i.weaken (.sub k (.lit 1)))
  have ha := a.guard_mass_le
  have hb := b.guard_mass_le
  change 2+(3+a.guard.mass+b.guard.mass) ≤ _
  simp only [a,b,k,rowTest,Term.mass_equal,Term.mass,mass_flagTerm,NatExpr.mass,
    Term.mass_weaken,NatExpr.mass_weaken] at ha hb ⊢
  omega

/-- Prefix initialization and all transitions occupy a single compact program even
when the number of prefix flags grows quadratically. -/
theorem generator_mass_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).mass ≤ 2500+120*(m (.index 0)).mass := by
  have h := initGen_mass_le base cap
  have h' := stepGen_mass_le base cap (.index 0) (m (.index 0))
  simp only [NatExpr.mass] at h'
  simp only [generator,Stmt.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

private theorem mass_selector (off : ℕ) (p : Port) (w t depth : ℕ) :
    (selectTerm off p w t (.index depth)).mass ≤ 40*w+1 := by
  apply (mass_wordIs _ t 15 ?_).trans
  · simp
  · intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp [portExpr,Port.expr,NatExpr.mass]

private theorem mass_range (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).mass ≤ 600*(w+1)*(terms+1) := by
  let ts := (List.range terms).map fun t => selectTerm off s w t (.index 0)
  have h := (Term.any ts).guard_mass_le
  have ht := sum_map_le ts Term.mass (40*w+1) (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact mass_selector ..)
  have hl : ts.length = terms := by simp [ts]
  rw [Term.mass_any,hl] at h
  rw [hl] at ht
  change 2+(Term.any ts).guard.mass ≤ _
  nlinarith

private theorem mass_term (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).mass ≤ 6000*(w+1) := by
  let origin := termBase base copies t
  have h := generator_mass_le origin copies copies (selectTerm off s w t)
  have hs := mass_selector off s w t 0
  have hfin : ((if adv ≤ copies then flagTerm origin copies (.lit copies) (.lit adv)
      else .lit false).guard).mass ≤ 114 := by
    split <;> apply (Term.guard_mass_le _).trans <;> simp [Term.mass,NatExpr.mass]
  change 1+_+_ ≤ _
  dsimp only [origin] at h hfin
  omega

private theorem mass_route (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).mass ≤ 2000*(w+1) := by
  have h := (laneTest base off copies s w r).guard_mass_le
  have hs := mass_selector off s w r.term 2
  simp only [laneTest,Term.implies,Term.mass,Term.mass_equal,mass_flagTerm,NatExpr.mass,
    portExpr,Port.expr] at h
  have ht := (Term.lit (decide (r.term < terms))).guard_mass_le
  simp only [Term.mass] at ht
  simp only [routeGen,Stmt.mass,NatExpr.mass,laneTest,Term.implies,portExpr,Port.expr]; omega

/-- Static syntax is linear in the selector bit width and in the number of term
and route records, independently of copies, histogram counts and route lane counts. -/
theorem profileGen_mass_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).mass ≤ 10000*(w+1)*(hist.length+routes.length+1) := by
  have h₀ := mass_range off copies s w hist.length
  have h₁ := sum_map_le hist.zipIdx (fun p => (termGen base off copies s w p.2 p.1).mass)
    (6000*(w+1)) (fun p _ => mass_term ..)
  have h₂ := sum_map_le routes (fun r => (routeGen base off copies s w hist.length r).mass)
    (2000*(w+1)) (fun r _ => mass_route ..)
  simp only [List.length_zipIdx] at h₁
  simp only [profileGen,Stmt.mass,mass_sequence,List.map_map,Function.comp_def,List.length_map,List.length_zipIdx]
  nlinarith

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

theorem field_sequence_le (l : List Stmt) {M : ℕ} (hl : ∀ s ∈ l, s.field ≤ M) : (sequence l).field ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons s l ih => exact max_le (hl s List.mem_cons_self) (ih fun t ht => hl _ (.tail _ ht))

theorem Term.fields_any (ts : List Term) (M : ℕ) (h : ∀ a ∈ ts, a.Fields M) : (Term.any ts).Fields M := by
  induction ts with
  | nil => trivial
  | cons a ts ih => exact ⟨h a List.mem_cons_self,ih (fun t ht => h _ (.tail _ ht))⟩

theorem NatExpr.field_weaken_le (a : NatExpr) : a.weaken.field ≤ a.field + 1 := by
  induction a <;> simp [weaken,field] <;> omega

/-- Shift to the candidate-count scope, reserving one extra unit for its lexical
counter depth. -/
theorem Term.fields_weaken (a : Term) {M : ℕ} (ha : a.Fields M) : a.weaken.Fields (M+1) := by
  induction a with
  | lit _ => trivial
  | wire v => exact v.field_weaken_le.trans (Nat.succ_le_succ ha)
  | paramBit v i => exact ⟨v.field_weaken_le.trans (Nat.succ_le_succ ha.1),i.field_weaken_le.trans (Nat.succ_le_succ ha.2)⟩
  | not a ih => exact ih ha
  | and a b ih ih' | or a b ih ih' => exact ⟨ih ha.1,ih' ha.2⟩

/-- Compiler-generated temporary depths do not exceed the starting depth plus
the Boolean node count. All other numeric fields come from the test itself. -/
theorem Term.emit_field_le (t : Term) {d M : ℕ} (hm : t.Fields M) (hd : d+t.nodes ≤ M) :
    (t.emit d).field ≤ M := by
  induction t generalizing d with
  | lit _ => exact Nat.zero_le _
  | wire a => exact max_le (show d ≤ M by omega) hm
  | paramBit a b => exact max_le hm.1 hm.2
  | not a ih =>
    simp only [nodes] at hd
    exact max_le (ih hm (by omega)) (Nat.zero_le _)
  | and a b ha hb | or a b ha hb =>
    simp only [nodes] at hd
    have he := ha hm.1 (show d+a.nodes ≤ M by omega)
    have hf := hb hm.2 (show d+1+b.nodes ≤ M by omega)
    simp [emit,sequence,Stmt.field,flip,he,hf]

theorem Term.guard_field_le (t : Term) {M : ℕ} (hm : t.Fields M) (hn : t.nodes ≤ M) : t.guard.field ≤ M :=
  max_le (t.emit_field_le hm (by simpa using hn)) (Nat.zero_le _)

namespace Prefix

/-- Numeric fields in the prefix generator are bounded by its explicit origin,
dimension, selector fields and the selector's bounded temporary depth. -/
theorem generator_field_le (base copies cap : ℕ) (m : NatExpr → Term) (M : ℕ)
    (hb : base ≤ M+1) (hc : cap+1 ≤ M+1) (hj : copies ≤ M+1)
    (hm : (m (.index 0)).Fields M) (hn : 4*(m (.index 0)).nodes+19 ≤ M+1) :
    (generator base copies cap m).field ≤ M+1 := by
  have hz : (flagTerm base cap (.lit 0) (.index 0)).Fields (M+1) := flag_fields _ _ _ _ hb hc (Nat.zero_le _) (Nat.zero_le _)
  have hinit : (initGen base cap).field ≤ M+1 := by
    simp only [initGen,Stmt.field,NatExpr.field,max_le_iff]
    exact ⟨hc,⟨Nat.zero_le _,Nat.zero_le _⟩,
      (Term.guard_field_le _ hz (by simp)),
      (Term.guard_field_le _ hz (by simp [Term.nodes]; omega))⟩
  have test (prior : Term) (hp : prior.Fields (M+1)) (hs : prior.nodes = 1) :
      (rowTest base cap (.index 1) (.index 0) (m (.index 0)).weaken prior).guard.field ≤ M+1 := by
    apply Term.guard_field_le
    · simp only [rowTest, Term.fields_equal, Term.Fields]
      refine ⟨flag_fields _ _ _ _ hb hc ?_ (Nat.zero_le _),
        ⟨Term.fields_weaken _ hm,flag_fields _ _ _ _ hb hc (by change 1 ≤ M+1; omega) (Nat.zero_le _)⟩,
        Term.fields_weaken _ hm,hp⟩
      simp [NatExpr.field]
    · simp [rowTest,Term.nodes,hs]; omega
  have h₀ := test (.lit false) trivial rfl
  have h₁ := test (flagTerm base cap (.index 1) (NatExpr.sub (.index 0) (.lit 1))) (flag_fields _ _ _ _ hb hc
    (by change 1 ≤ M+1; omega) (by simp [NatExpr.field])) rfl
  simp only [generator,Stmt.field,max_le_iff,NatExpr.field,stepGen,NatExpr.weaken]
  exact ⟨hinit,hj,hc,⟨Nat.zero_le _,Nat.zero_le _⟩,h₀,h₁⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetFinishCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Address leaves may add nodes to the syntax mass, beyond the Boolean gate count. -/
theorem Term.nodes_le_mass (t : Term) : t.nodes ≤ t.mass := by
  induction t <;> simp_all [nodes,mass] <;> omega

private theorem mass_all (l : List Term) :
    (Term.all l).mass = (l.map Term.mass).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Term.all,Term.mass] at ih ⊢; omega

/-- One constant-size comparison per reported bit, including its Boolean equality gates. -/
theorem digitChecks_mass (off : ℕ) (bits : List ℕ) :
    (digitChecks off bits (.index 0)).mass = 16*bits.length+1 := by
  simp [digitChecks,mass_all,List.map_map,Function.comp_def,Term.mass,NatExpr.mass,List.map_const']
  omega

/-- The final candidate loop contributes a constant number of syntax nodes plus a
linear scan of the binary reported digits, independently of its numerical trip count. -/
theorem finishCount_mass_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).mass ≤ 500*(bits.length+1) := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hm : flag.mass = 8 := rfl
  have ha := (flag.implies (digitChecks off bits (.index 0))).guard_mass_le
  have hb := flag.not.guard_mass_le
  change 2 + (5 + (flag.implies _).guard.mass + flag.not.guard.mass) ≤ _
  simp only [Term.implies,Term.mass,digitChecks_mass,hm] at ha hb ⊢
  omega

private theorem fields_all (ts : List Term) {B : ℕ} (h : ∀ t ∈ ts, t.Fields B) : (Term.all ts).Fields B := by
  induction ts with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih (fun t ht => h t (.tail _ ht))⟩

private theorem digits_fields (off : ℕ) (bits : List ℕ) {B : ℕ}
    (h : ∀ b ∈ bits, off+b ≤ B) (hl : bits.length ≤ B) :
    (digitChecks off bits (.index 0)).Fields B := by
  apply fields_all
  intro t ht
  obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hit,hai⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
  rw [Term.fields_equal]
  exact ⟨h _ (hai ▸ List.getElem_mem _),Nat.zero_le _,hit.le.trans hl⟩

/-- The candidate cutoff is at most the actual occurrence cap. It contributes no
exponential literal even for a long reported field. -/
theorem finishCount_field_le (base off cap : ℕ) (bits : List ℕ) {B : ℕ}
    (hb : base ≤ B) (hc : cap+1 ≤ B) (ha : ∀ b ∈ bits, off+b ≤ B)
    (hd : 16*bits.length+20 ≤ B) : (finishCount base off cap bits).field ≤ B := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hf : flag.Fields B := by
    simp [flag,Prefix.flagTerm,Term.Fields,NatExpr.field,hb,hc]
  have hu := digits_fields off bits ha (by omega)
  have ht := Nat.min_le_left cap (2^bits.length-1)
  apply max_le hc (max_le (max_le (max_le (Nat.zero_le _) (ht.trans (by omega))) (Nat.zero_le _)) ?_)
  refine max_le (Term.guard_field_le _ (show (flag.implies _).Fields B from ⟨hf,hu⟩) ?_)
    (Term.guard_field_le _ (show flag.not.Fields B from hf) ?_)
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.implies,Term.mass,Prefix.mass_flagTerm,NatExpr.mass,digitChecks_mass]; omega
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.mass,Prefix.mass_flagTerm,NatExpr.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAuxRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- The loops expand to the actual nondeterministic pushes and deterministic pops. -/
theorem expand_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    (localFlags len checker).expand env =
      List.replicate len .guess ++ checker.expand env ++ CellMacro.discardBlock len := by
  simp [localFlags, Stmt.expand, NatExpr.eval, CellMacro.discardBlock,
    List.flatMap_def, List.map_const', List.append_assoc]

/-- Allocating and discharging `len` flags adds exactly thirteen binary
instruction symbols per slot to the private stream. -/
theorem work_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    work (localFlags len checker) env = work checker env + 13 * len := by
  simp [localFlags, work_loop, NatExpr.eval, CellMacro.Op.bits, List.map_const']
  omega

/-- If passing flags imply validity, and a valid data bank has exactly one
passing finite flag vector, the scoped checker is an ordinary multiplicity-one
guard. It leaves both the sign and the original wire bank intact. -/
theorem localFlags_checks (len : ℕ) (checker : Stmt) (env : List ℕ)
    (aux pass : (ℕ → Bool) → Prop) (hchecker : Profile.Tests checker env aux)
    (hsound : ∀ (v : List Bool) (x : Fin len → Bool), aux (lookup (List.ofFn x ++ v)) → pass (lookup v))
    (hunique : ∀ v : List Bool, pass (lookup v) → ∃! x : Fin len → Bool, aux (lookup (List.ofFn x ++ v))) :
    Profile.Tests (localFlags len checker) env pass := by
  intro ops f v
  obtain ⟨canonical, he⟩ : ∃ canonical : Fin len → Bool, ∀ x : Fin len → Bool,
      aux (lookup (List.ofFn x ++ v)) ↔ pass (lookup v) ∧ x = canonical := by
    by_cases h : pass (lookup v)
    · obtain ⟨c, hc, hu⟩ := hunique v h
      exact ⟨c, fun x => ⟨fun hx => ⟨h, hu x hx⟩, fun ⟨_, hx⟩ => hx.symm ▸ hc⟩⟩
    · exact ⟨fun _ => false, fun x => by simp [h, mt (hsound v x) h]⟩
  rw [expand_localFlags, CellMacro.value_uniqueBlock len canonical (pass (lookup v))]
  · by_cases h : pass (lookup v)
    · cases f
      simp [h]
    · simp [h, CellMacro.value_failed]
  · intro x tail
    simpa only [he] using hchecker tail f (List.ofFn x ++ v)

/-- Exact semantics of the scoped profile generator under arbitrary continuations. -/
theorem profileRow_checks (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (env : List ℕ) :
    Profile.Tests (profileRow copies selector w hist routes) env
      (fun bank => profileValid bank copies selector w hist routes) := by
  apply localFlags_checks _ _ _ _ _ (Profile.profileGen_checks 0 (Profile.auxSize copies hist.length) copies selector w hist routes env)
  · intro v x h
    exact ((Profile.accept_stack_iff copies selector w hist routes v x).mp h).1
  · intro v h
    let c := Profile.canonicalAux (lookup v) copies hist.length selector w
    refine ⟨c, (Profile.accept_stack_iff ..).mpr ⟨h, rfl⟩, ?_⟩
    intro x hx
    exact ((Profile.accept_stack_iff ..).mp hx).2

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuards
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- A sparse record contributes exactly its validity guard and restores all
data and sign slots before the following instruction stream. -/
theorem recordGuard_checks (boxes : List (List Factor)) (r : Record) (env : List ℕ) :
    Profile.Tests (recordGuard boxes r) env (fun bank => r.Valid boxes bank) := by
  cases r with
  | zero copies lanes p =>
    apply Prefix.checks_congr (zeroRow_correct copies lanes p env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact zero_checks_iff ..)
  | equal copies lanes p q =>
    apply Prefix.checks_congr (equalRow_correct copies lanes p q env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact equal_checks_iff ..)
  | profile copies s w hist routes => exact profileRow_checks copies s w hist routes env
  | box id base copies stride =>
    apply Prefix.checks_congr (term_checks (Term.lit (decide (id < boxes.length))) env)
    intro bank
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h : id < boxes.length),
      fun h => decide_eq_true (of_decide_eq_true h : (Record.box id base copies stride).Valid boxes bank)⟩

/-- Running all descriptor guards checks exactly the record clause in the
signed cell weight, preserving every subsequent continuation. -/
theorem Directory.recordGuards_checks (D : Directory) (env : List ℕ) :
    Profile.Tests D.recordGuards env (fun bank => ∀ r ∈ D.records, r.Valid D.boxes bank) := by
  apply Prefix.checks_congr (sequence_checks D.records (recordGuard D.boxes) env
    (fun r bank => decide (r.Valid D.boxes bank)) (fun r _ => recordGuard_checks D.boxes r env))
  intro bank
  exact Bool.eq_iff_iff.mpr (by simp)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

private theorem port_le {M off i k : ℕ} {p : CellSparse.Port} (hp : PortBound M p)
    (ho : off ≤ (M+1)^3) (hi : i ≤ M) (hk : k ≤ M) :
    off+p.atBit i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+(M+M*M+M*M) := by obtain ⟨_,_,_⟩ := hp; unfold Port.atBit; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

private theorem flags_le {M base copies t i k : ℕ} (hb : base ≤ (M+1)^3) (hc : copies ≤ M) (ht : t ≤ M)
    (hi : i ≤ M) (hk : k ≤ M) : address (termBase base copies t) copies i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+M*((M+1)*(M+1))+M*(M+1)+M := by unfold termBase address; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

/-- At scale `M` the complete profile check, including all decoded unary offsets, has
a fixed degree-nine private clock. No cost assumption about compiled tests is needed. -/
theorem budget_polynomial {base off copies w M : ℕ} {s : CellSparse.Port} {hist : List ℕ}
    {routes : List Route} (e : List ℕ) (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3)
    (hc : copies ≤ M) (hw : w ≤ M) (hh : hist.length ≤ M) (hr : routes.length ≤ M)
    (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤ 15000*(M+2)^9 := by
  let A := 4*(M+1)^3
  have ha : ReadBound base off copies s w hist.length routes A := by
    constructor
    · intro i hi k hk; exact port_le hs hoff (hi.le.trans hc) (hk.le.trans hw)
    · intro t ht i hi k hk
      exact flags_le hbase hc (ht.le.trans hh) (hi.trans hc) (hk.trans hc)
    · intro r hm i hi k hk j hj
      obtain ⟨ht,hl,hp,hp'⟩ := hroute r hm
      exact ⟨port_le hp hoff (hi.le.trans hc) (hj.le.trans hl), port_le hp' hoff (hk.trans hc) (hj.le.trans hl),
        flags_le hbase hc ht (hi.le.trans hc) (hk.trans hc)⟩
  apply (profileGen_budget_le _ _ _ _ _ _ _ e A M ha (fun r hm => (hroute _ hm).2.1)).trans
  let N := 40*(M+1)^2
  have hn : maxNodes w hist.length ≤ N := by
    change (40*w+40)*(hist.length+1) ≤ 40*(M+1)^2
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ = _ := by ring
  have htests : copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*M) ≤
      M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M) := by gcongr
  have hguard : guardCost A (maxNodes w hist.length) ≤ N*(A+N+20)+5 := by unfold guardCost; gcongr
  calc
    _ ≤ 5*(M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M))*(N*(A+N+20)+5)+2 := by gcongr
    _ ≤ _ := by
      dsimp [N,A]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem port_read_le {M i k : ℕ} {p : CellSparse.Port} (hp : Profile.PortBound M p)
    (hi : i ≤ M) (hk : k ≤ M) : p.atBit i k ≤ M + M*M + M*M := by
  obtain ⟨_,_,_⟩ := hp
  unfold Port.atBit
  gcongr

/-- The length of the working binary stream is bounded by the physical
instruction clock, including every unary offset. -/
theorem work_le_budget (s : Stmt) (env : List ℕ) : work s env ≤ budget (s.expand env) := by
  have h (ops : List Op) : (stream ops).length ≤ (ops.map Op.ticks).sum := by
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      have ho : o.bits.length ≤ o.ticks := by
        cases o <;> simp [Op.bits, Op.ticks]
        omega
      change (o.bits ++ stream ops).length ≤ o.ticks + (ops.map Op.ticks).sum
      rw [List.length_append]
      exact Nat.add_le_add ho ih
  exact (h _).trans (Nat.le_add_right _ _)

private theorem range_cost {M c l : ℕ} (hc : c ≤ M) (hl : l ≤ M) (t : Term) (env : List ℕ)
    (ht : t.nodes ≤ 9) (hread : ∀ i < c, ∀ k < l, t.Bounded (k::i::env) (M+M*M+M*M)) :
    work (.loop (.lit c) (.loop (.lit l) t.guard)) env ≤ 16000*(M+2)^9 := by
  let cost := 9*(M+M*M+M*M+9+20)+5
  have h := work_loop_le (.lit c) _ env (l*cost) (fun i hi =>
    work_loop_le (.lit l) _ (i::env) cost (fun k hk => Term.work_guard_le _ _ (hread i hi k hk) ht))
  change work _ env ≤ c*(l*cost) at h
  apply h.trans
  calc
    _ ≤ M*(M*cost) := by gcongr
    _ ≤ _ := by
      dsimp [cost]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

/-- A single bounded record uses at most degree-nine expanded bytecode length. -/
theorem recordGuard_work_le {M : ℕ} (boxes : List (List Factor)) (r : Record) (env : List ℕ)
    (hr : r.GuardBound M) : work (recordGuard boxes r) env ≤ 16000*(M+2)^9 := by
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    exact port_read_le hp (hi.le.trans hc) (hk.le.trans hl)
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    apply (Term.bounded_equal ..).mpr
    exact ⟨port_read_le hp (hi.le.trans hc) (hk.le.trans hl),
      port_read_le hq (hi.le.trans hc) (hk.le.trans hl)⟩
  | box id base c stride =>
    have h : work (recordGuard boxes (.box id base c stride)) env = 7 := rfl
    rw [h]
    have := Nat.one_le_pow 9 (M+2) (by omega)
    omega
  | profile c s w hist routes =>
    obtain ⟨hc, hw, hh, hr, hs, hroutes⟩ := hr
    let len := Profile.auxSize c hist.length
    have hlen : len ≤ (M+1)^3 := by
      change hist.length * ((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    have hb := Profile.budget_polynomial (base := 0) (off := len) env (Nat.zero_le _) hlen
      hc hw hh hr hs hroutes
    have hc' := (work_le_budget _ _).trans hb
    have hpow : (M+1)^3 ≤ (M+2)^9 :=
      (Nat.pow_le_pow_left (by omega : M+1 ≤ M+2) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    change work (localFlags len _) env ≤ _
    rw [work_localFlags]
    change work (Profile.profileGen 0 len c s w hist routes) env + 13*len ≤ _
    omega

/-- The sum of the expanded binary lengths of all public record guards. -/
theorem Directory.recordGuards_work_le (D : Directory) (env : List ℕ) (M : ℕ)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    work D.recordGuards env ≤ D.records.length * (16000*(M+2)^9) := by
  rw [Directory.recordGuards, work_sequence, List.map_map]
  exact sum_map_le D.records _ _ (fun r hr => recordGuard_work_le D.boxes r env (h r hr))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBinarySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

private theorem port_fields (off : ℕ) (p : Port) (i k : NatExpr) {B : ℕ} (ho : off ≤ B)
    (hp : PortBound B p) (hi : i.field ≤ B) (hk : k.field ≤ B) : (portExpr off p i k).field ≤ B := by
  simp [portExpr,Port.expr,NatExpr.field,ho,hp.1,hp.2.1,hp.2.2,hi,hk]

private theorem selectTerm_fields (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {B : ℕ}
    (ho : off ≤ B) (hp : PortBound B p) (hw : w ≤ B) (hi : i.field ≤ B) :
    (selectTerm off p w t i).Fields B := by
  apply wordIs_fields
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact port_fields _ _ _ _ ho hp hi ((List.mem_range.mp hk).le.trans hw)

private theorem flag_fields' (base cap : ℕ) (i k : NatExpr) {B : ℕ} (hb : base ≤ B) (hc : cap+1 ≤ B)
    (hi : i.field ≤ B) (hk : k.field ≤ B) : (flagTerm base cap i k).Fields B := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

private theorem portBound_mono {M B : ℕ} {p : Port} (h : PortBound M p) (hle : M ≤ B) : PortBound B p :=
  ⟨h.1.trans hle,h.2.1.trans hle,h.2.2.trans hle⟩

private theorem nodes_range (off : ℕ) (s : Port) (w terms : ℕ) :
    (Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).nodes ≤ maxNodes w terms := by
  rw [Term.nodes_any, List.length_map, List.length_range]
  have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
    (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
  simp only [List.length_map,List.length_range] at hh
  unfold maxNodes
  nlinarith

/-- The largest literal in the descriptor is bounded cubically by the numeric
cell scale. Scratch offsets are charged alongside original wire and flag offsets. -/
theorem profileGen_field_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3
  have hMB : M+3 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have ho : off ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hs' : PortBound B s := portBound_mono hs (by omega)
  have horig (t : ℕ) (ht : t ≤ M) : termBase base copies t ≤ B := by
    unfold termBase
    calc
      _ ≤ (M+1)^3+M*((M+1)*(M+1)) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hmax : maxNodes w hist.length ≤ B := by
    unfold maxNodes
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hrow : 4*(10*w+1)+19 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  change _ ≤ B+1
  refine max_le ?_ (max_le (field_sequence_le _ ?_) (field_sequence_le _ ?_))
  · apply Nat.le_succ_of_le
    apply max_le (hc.trans (by omega))
    apply Term.guard_field_le
    · apply Term.fields_any
      intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      exact selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _)
    · exact (nodes_range off s w hist.length).trans hmax
  · intro st hst
    obtain ⟨⟨adv,t⟩,hp,rfl⟩ := List.mem_map.mp hst
    have ht : t < hist.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    have hb := horig t (ht.le.trans hh)
    apply max_le
    · exact generator_field_le _ _ _ _ B hb.step (by omega) (by omega)
        (selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _))
        (by simp [selectTerm_nodes]; omega)
    · apply Nat.le_succ_of_le
      split <;> rename_i h <;> apply Term.guard_field_le
      · exact flag_fields' _ _ _ _ hb (by omega) (by change copies ≤ B; omega) (by change adv ≤ B; omega)
      · simp; omega
      · trivial
      · change 1 ≤ B; omega
  · intro st hst
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hst
    obtain ⟨ht,hl,hpo,hpc⟩ := hroute r hr
    have hb := horig r.term ht
    apply Nat.le_succ_of_le
    apply max_le (Term.guard_field_le (.lit _) trivial (by change 1 ≤ B; omega))
    refine max_le (show copies ≤ B by omega) (max_le (show copies+1 ≤ B by omega)
      (max_le (show r.lanes ≤ B by omega) (Term.guard_field_le _ ?_ ?_)))
    · simp only [laneTest,Term.implies,Term.Fields,Term.fields_equal]
      refine ⟨⟨selectTerm_fields _ _ _ _ _ ho hs' (by omega) (by change 2 ≤ B; omega),
        flag_fields' _ _ _ _ hb (by omega) (by change 2 ≤ B; omega) (by change 1 ≤ B; omega)⟩,?_,?_⟩
      · exact port_fields _ _ _ _ ho (portBound_mono hpo (by omega)) (by change 2 ≤ B; omega) (Nat.zero_le _)
      · exact port_fields _ _ _ _ ho (portBound_mono hpc (by omega)) (by change 1 ≤ B; omega) (Nat.zero_le _)
    · simp [laneTest,Term.implies,Term.nodes]; omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

private theorem foldl_checks {α : Type*} (xs : List α) (p : α → Bool) (f : Flags) :
    xs.foldl (fun s x => (⟨s.ok && p x, s.minus⟩ : Flags)) f =
      ⟨f.ok && xs.all p, f.minus⟩ := by
  induction xs generalizing f with
  | nil => simp
  | cons a xs ih => simp [ih, Bool.and_assoc]

/-- A compact box sweep checks every indexed occurrence and preserves its sign and bank. -/
theorem sweep_tests (body : FactorBody) (D : Directory) (e : List ℕ)
    (p : (ℕ → Bool) → Occurrence → ℕ → Prop)
    (h : ∀ f j off i env, Profile.Tests (body f j off i) env (fun b =>
      p b ⟨f,off.eval env,i.eval env⟩ (j.eval env))) :
    Profile.Tests (sweep body D.blocks 0) e (fun b => ∀ z ∈ D.occurrences.zipIdx, p b z.1 z.2) := by
  intro ops st v
  have hs := sweep_acts body D.blocks 0 e
    (fun b s z => (⟨s.ok && decide (p b z.1 z.2), s.minus⟩ : Flags)) h ops st v
  rw [D.blocks_visits] at hs
  rw [hs]
  simp only []
  rw [foldl_checks D.occurrences.zipIdx (fun z => decide (p (lookup v) z.1 z.2)) st]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

/-- A range guard only removes an assignment with an actually selected out-of-range identifier. -/
theorem rangeTerm_correct (limit : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (rangeTerm limit off f).eval e b =
      ((f.observe b (off.eval e) (copy.eval e)).bind Prod.snd).all (fun a => decide (a < limit)) := by
  cases f with
  | gadget ws rows =>
    have he : (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).eval e b =
        (rows[word b (ws.map (off.eval e + ·))]?).any (fun id => decide (limit ≤ id)) := by
      apply Bool.eq_iff_iff.mpr
      rw [rowTest_correct, tableWires_eval]
      cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    simp only [rangeTerm, Term.eval, he, Factor.observe]
    cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    rename_i a
    by_cases h : limit ≤ a <;> simp [h, show a < limit ↔ ¬ limit ≤ a by omega]
  | truth ws rows => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl
  | sign ws rows => simp [rangeTerm, Term.eval, Factor.observe]; cases rows[word b (ws.map (off.eval e + ·))]? <;> rfl
  | unary i p => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl

/-- Exact semantics of the range check, including missing entries. -/
theorem Directory.rangeGuard_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.rangeGuard e (fun b => ∀ o ∈ D.occurrences,
      ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o _ =>
    ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h o ho
      have hm : o ∈ D.occurrences.zipIdx.map Prod.fst := by simpa using ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      exact h z hz
    · intro h z hz
      have hm : z.1 ∈ D.occurrences.zipIdx.map Prod.fst := List.mem_map.mpr ⟨z,hz,rfl⟩
      exact h z.1 (by simpa using hm)
  · intro f j off copy env ops st v
    rw [Term.value_guard, rangeTerm_correct _ f off copy]
    simp

namespace Gadget

/-- The sparse traversal generates each and every transition of the rectangular count table. -/
theorem steps_checks (D : Directory) (cap aux id : ℕ) (e : List ℕ) :
    Profile.Tests (sweep (stepBody cap aux id) D.blocks 0) e (fun bank =>
      ∀ i < D.occurrences.length, Prefix.Step cap i
        ((D.occurrences[i]?).any (selected id (data aux bank)))
        (fun j k => bank (Prefix.address 0 cap j k))) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o idx => Prefix.Step cap idx
    (selected id (data aux b) o) (fun j k => b (Prefix.address 0 cap j k))) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have hm : (D.occurrences[i], i) ∈ D.occurrences.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
      simpa [List.getElem?_eq_getElem hi] using h (D.occurrences[i],i) hm
    · intro h z hz
      have he := List.mem_zipIdx_iff_getElem?.mp hz
      have hi : z.2 < D.occurrences.length := by
        by_contra! hf
        simp [List.getElem?_eq_none_iff.mpr hf] at he
      simpa [he] using h z.2 hi
  · intro f j off copy env
    apply Prefix.checks_congr (Prefix.stepGen_checks 0 cap j (factorSelect (.add (.lit aux) off) id (f.shift aux)) env)
    intro b
    rw [factorSelect_total id aux f off copy]

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

private theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

namespace Gadget

/-- The actual repeated-box traversal and binary comparison implement the auxiliary relation. -/
theorem checker_tests (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    let cap := D.occurrences.length
    Profile.Tests (checker D id bits) e (Accept cap ((cap+1)*(cap+1)) bits id D) := by
  unfold checker
  rw [D.visitCount_eq]
  apply Prefix.checks_congr (Prefix.seq_checks (Prefix.initGen_checks 0 _ e)
    (Prefix.seq_checks (steps_checks D _ _ id e) (finishCount_checks 0 _ _ bits e)))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Accept, Prefix.Valid, matchAt, and_assoc]

/-- No multiplicative factor is introduced by the auxiliary flags, even in a
sum with arbitrary following guards, signs, and guesses. -/
theorem row_checks (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (row D id bits) e (fun b => word b bits = (D.occurrences.map (selected id b)).count true) := by
  unfold row
  rw [D.visitCount_eq]
  apply localFlags_checks _ _ _ _ _ (checker_tests D id bits e)
  · intro v x h
    exact ((accept_stack_iff D id bits v x).mp h).1
  · intro v h
    refine ⟨canonicalAux D id (lookup v), (accept_stack_iff D id bits v _).mpr ⟨h,rfl⟩, ?_⟩
    intro x hx
    exact ((accept_stack_iff D id bits v x).mp hx).2

end Gadget

private theorem map_count_true {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map p).count true = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h, ih]

/-- Every announced count equals the number of actually selected positions. -/
theorem Directory.subtotalGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.subtotalGuards e (fun b => ∀ a : Fin D.reportedCounts.length,
      D.occurrences.countP (selected a.val b) = word b D.reportedCounts[a]) := by
  apply Prefix.checks_congr (sequence_checks D.reportedCounts.zipIdx
    (fun z => Gadget.row D z.2 z.1) e (fun z b => decide (word b z.1 = (D.occurrences.map (selected z.2 b)).count true))
    (fun z _ => Prefix.checks_congr (Gadget.row_checks D z.2 z.1 e) (fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq])))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, map_count_true]
  constructor
  · intro h a
    have hm : (D.reportedCounts[a],a.val) ∈ D.reportedCounts.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem a.isLt)
    exact (h _ hm).symm
  · intro h z hz
    have he := List.mem_zipIdx_iff_getElem?.mp hz
    have hi : z.2 < D.reportedCounts.length := by
      by_contra! hf
      simp [List.getElem?_eq_none_iff.mpr hf] at he
    have hfield := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
    simpa [← hfield] using (h ⟨z.2,hi⟩).symm

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSweepCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem fragment_mass (w : Factor → ℕ) (b : BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 →
      (body f j off copy).mass ≤ w f) :
    (b.fragment start body).mass ≤ 3 + b.factors.length + (b.factors.map w).sum := by
  let emit (z : Factor × ℕ) := body z.1
    (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
    (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0)
  have hh := sum_map_mono b.factors.zipIdx (Stmt.mass ∘ emit) (w ∘ Prod.fst)
    (fun z hz => h z.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)) _ _ _ le_rfl le_rfl le_rfl)
  have eq : b.factors.zipIdx.map (w ∘ Prod.fst) = b.factors.map w := by
    rw [← List.map_map, List.zipIdx_map_fst]
  rw [eq] at hh
  change 2+(sequence (b.factors.zipIdx.map emit)).mass ≤ _
  rw [mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  omega

/-- A static copy of each factor body, its row delimiter, and one loop header per block. -/
theorem sweep_mass_le (w : Factor → ℕ) (bs : List BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 → (body f j off copy).mass ≤ w f) :
    (sweep body bs start).mass ≤ sweepMass w bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    have hb := fragment_mass w b body start (h b List.mem_cons_self)
    have ht := ih (start + b.copies*b.factors.length) (fun y hy => h y (.tail _ hy))
    simp only [sweep,Stmt.mass,sweepMass,List.map_cons,List.sum_cons] at ht ⊢
    omega

private theorem fragment_field (b : BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hb : b.HeaderBound M) (hs : start ≤ M) (hM : M ≤ B)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.field ≤ M → off.field ≤ M → copy.field ≤ M →
      (body f j off copy).field ≤ B) : (b.fragment start body).field ≤ B := by
  obtain ⟨hbase,hstride,hcopies,hlen⟩ := hb
  apply max_le (hcopies.trans hM) (field_sequence_le _ ?_)
  intro t ht
  obtain ⟨⟨f,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  have hget := List.mem_zipIdx_iff_getElem?.mp hi
  have hix := (List.getElem?_eq_some_iff.mp hget).1
  apply h f (List.mem_of_getElem? hget) _ _ _ <;> simp only [NatExpr.field,max_le_iff] <;> omega

/-- All derived start indices are bounded by the last global occurrence number, while
the lexical index and per-block offsets use only the public header fields. -/
theorem sweep_field_le (bs : List BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hM : M ≤ B) (hs : start + (bs.map fun b => b.copies*b.factors.length).sum ≤ M)
    (hb : ∀ b ∈ bs, b.HeaderBound M)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.field ≤ M → off.field ≤ M → copy.field ≤ M → (body f j off copy).field ≤ B) :
    (sweep body bs start).field ≤ B := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons] at hs
    apply max_le (fragment_field _ _ _ (hb _ List.mem_cons_self) (by omega) hM (h _ List.mem_cons_self))
    exact ih _ (by omega) (fun x hx => hb x (.tail _ hx)) (fun x hx => h x (.tail _ hx))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A bank prefix shifts the address bound of every original wire by its length. -/
theorem Factor.readBound_shift (f : Factor) (aux off copy A : ℕ) (h : f.ReadBound off copy A) :
    (f.shift aux).ReadBound (aux + off) copy (aux + A) := by
  cases f <;> simp only [Factor.shift, Factor.ReadBound, Port.atBit_shift, Nat.add_assoc,
    Nat.add_le_add_iff_left] at h ⊢ <;> exact h

/-- Each selected row contributes at most one word equality and one disjunction node. -/
theorem rowTest_nodes_le {α : Type} («as» : List NatExpr) (p : α → Bool) (rs : List α) :
    (rowTest «as» p rs).nodes ≤ rs.length*(10*«as».length+2)+1 := by
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs «as» z.2) else none
  have hlen : ts.length ≤ rs.length := by
    exact (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hs := sum_map_le ts Term.nodes (10*«as».length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member «as» p rs t ht
    rw [OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_nodes])
  change (Term.any ts).nodes ≤ _
  rw [Term.nodes_any]
  calc
    _ ≤ ts.length*(10*«as».length+2)+1 := by rw [show 10*«as».length+2 = 10*«as».length+1+1 by omega, Nat.mul_succ]; omega
    _ ≤ _ := by gcongr

private theorem row_nodes {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {M : ℕ} (h : ws.length ≤ M ∧ rs.length ≤ M) :
    (rowTest (tableWires off ws) p rs).nodes + 1 ≤ factorNodeBound M := by
  have hr := rowTest_nodes_le (tableWires off ws) p rs
  rw [show (tableWires off ws).length = ws.length by simp [tableWires]] at hr
  have hb := Nat.mul_le_mul h.2 (show 10*ws.length+2 ≤ 10*M+2 by omega)
  unfold factorNodeBound
  nlinarith

private theorem row_bounded {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (e : List ℕ) {A : ℕ} (h : ∀ w ∈ ws, off.eval e + w ≤ A) :
    (rowTest (tableWires off ws) p rs).Bounded e A := by
  apply Term.bounded_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ t ht
  apply OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_bounded
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact h _ hw

/-- Size of the positive-or-present factor test, including the unary-use equality. -/
theorem factorPass_nodes_le (off copy : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorPass off copy f).nodes ≤ factorNodeBound M := by
  cases f with
  | truth w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | sign w r | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun _ => true) r h)
  | unary w p => simp [factorPass, Term.nodes, factorNodeBound]; nlinarith

/-- Size of the sign parity test. -/
theorem factorSign_nodes_le (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSign off f).nodes ≤ factorNodeBound M := by
  cases f with
  | sign w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of one gadget selector, used in every generated count candidate. -/
theorem factorSelect_nodes_le (off : NatExpr) (id : ℕ) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSelect off id f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun x => decide (x = id)) r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of the test for an out-of-range identifier. -/
theorem rangeTerm_nodes_le (limit : ℕ) (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (rangeTerm limit off f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact row_nodes off w (fun x => decide (limit ≤ x)) r h
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- All reads of the factor-presence test are covered by its physical address bound. -/
theorem factorPass_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorPass off copy f).Bounded e A := by
  cases f with
  | truth w r => exact row_bounded off w id r e h
  | sign w r | gadget w r => exact row_bounded off w (fun _ => true) r e h
  | unary w p => exact (Term.bounded_equal ..).mpr h

/-- All reads of a sign table occur at its original wires. -/
theorem factorSign_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSign off f).Bounded e A := by
  cases f with
  | sign w r => exact row_bounded off w id r e h
  | _ => trivial

/-- The gadget-ID test is bounded even for a missing or out-of-range table row. -/
theorem factorSelect_bounded (off copy : NatExpr) (id : ℕ) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSelect off id f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (x = id)) r e h
  | _ => trivial

/-- The range test inspects only its actual private table wires. -/
theorem rangeTerm_bounded (limit : ℕ) (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (rangeTerm limit off f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (limit ≤ x)) r e h
  | _ => trivial

/-- One sign update costs the same five-symbol opcode as a guard. -/
theorem Term.work_sign_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.sign e ≤ guardCost A N := by
  have hw := t.work_guard_le e hA hN
  simpa only [sign, guard, work_seq, work_fixed, guardCost, Op.bits, List.length_cons, List.length_nil] using hw

/-- One box contributes its copy multiplicity times its one-copy row count. The
per-row hypothesis can use both the occurring factor and its absolute row number. -/
theorem BoxBlock.fragment_work_le (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ b.visits →
      j.eval env < start + b.visits.length → work (body f j off i) env ≤ C) :
    work (b.fragment start body) e ≤ b.visits.length*C := by
  rw [BoxBlock.length_visits, Nat.mul_assoc]
  apply work_loop_le
  intro i hi
  change i < b.copies at hi
  rw [work_sequence]
  simp only [List.map_map]
  apply (sum_map_le b.factors.zipIdx _ C ?_).trans_eq (by simp)
  intro z hz
  have hi' := List.mem_zipIdx_iff_getElem?.mp hz
  have hzlt : z.2 < b.factors.length := by
    by_contra! hh
    simp [List.getElem?_eq_none_iff.mpr hh] at hi'
  have hzmem : z.1 ∈ b.factors := List.mem_of_getElem? hi'
  apply h
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨z.1,hzmem,rfl⟩⟩
  · simp only [NatExpr.eval, List.getD_cons_zero, BoxBlock.length_visits]
    have hu : (i+1)*b.factors.length ≤ b.copies*b.factors.length := by gcongr; omega
    rw [Nat.succ_mul] at hu
    omega

/-- Aggregate any uniform per-occurrence work bound over the compact repeated-box sweep. -/
theorem sweep_work_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ bs.flatMap BoxBlock.visits →
      j.eval env < start + (bs.flatMap BoxBlock.visits).length → work (body f j off i) env ≤ C) :
    work (sweep body bs start) e ≤ (bs.flatMap BoxBlock.visits).length*C := by
  induction bs generalizing start with
  | nil => simp [sweep, work, Stmt.expand, stream]
  | cons b bs ih =>
    rw [sweep, work_seq, List.flatMap_cons, List.length_append, Nat.add_mul]
    apply Nat.add_le_add
    · apply b.fragment_work_le
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_left _ hz)
      simp only [List.flatMap_cons, List.length_append]; omega
    · apply ih
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_right _ hz)
      simp only [List.flatMap_cons, List.length_append, BoxBlock.length_visits]
      omega

/-- Bound a directory sweep by the privately expanded number of visited factors. -/
theorem Directory.sweep_work_le (D : Directory) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ D.occurrences →
      j.eval env < D.visitCount → work (body f j off i) env ≤ C) :
    work (sweep body D.blocks 0) e ≤ D.visitCount*C := by
  rw [D.visitCount_eq, ← D.blocks_visits]
  apply BorderVNP.CellSparse.sweep_work_le
  simpa only [D.blocks_visits, Nat.zero_add, D.visitCount_eq] using h

/-- Expanded work of the sign/presence scan, charging both tests on each row. -/
theorem factorSweep_work_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work (sweep (factorBody aux) D.blocks 0) e ≤ D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  have hA := f.readBound_shift aux _ _ _ hr
  have hM := (f.tableBound_shift aux M).mpr ht
  let physical := NatExpr.add (.lit aux) off
  have h₁ := Term.work_guard_le _ env (factorPass_bounded physical i (f.shift aux) env hA)
    (factorPass_nodes_le physical i (f.shift aux) hM)
  have h₂ := Term.work_sign_le _ env (factorSign_bounded physical i (f.shift aux) env hA)
    (factorSign_nodes_le physical (f.shift aux) hM)
  rw [factorBody, work_seq]
  change _ ≤ 2*guardCost (aux+A) (factorNodeBound M)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by simp [two_mul, guardCost])

/-- Expanded work of all gadget range checks. -/
theorem Directory.rangeGuard_work_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work D.rangeGuard e ≤ D.visitCount*guardCost A (factorNodeBound M) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  exact Term.work_guard_le _ _ (rangeTerm_bounded _ off i f env hr) (rangeTerm_nodes_le _ off f ht)

/-- All candidate prefix flags and gadget selectors are charged for every original row. -/
theorem Gadget.steps_work_le (D : Directory) (cap aux id : ℕ) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A)
    (ha : ∀ i ≤ D.visitCount, ∀ k ≤ cap, Prefix.address 0 cap i k ≤ aux + A) :
    work (sweep (stepBody cap aux id) D.blocks 0) e ≤
      D.visitCount*((cap+1)*guardCost (aux+A) (4*factorNodeBound M+19)) := by
  apply D.sweep_work_le
  intro f j off i env hz hj
  obtain ⟨ht,hr⟩ := h _ hz
  let physical := NatExpr.add (.lit aux) off
  have hn := factorSelect_nodes_le physical id (f.shift aux) ((f.tableBound_shift aux M).mpr ht)
  apply Prefix.stepGen_work_le _ _ _ _ _ _ _
  · exact factorSelect_bounded physical i id (f.shift aux) env (f.readBound_shift aux _ _ _ hr)
  · dsimp only [physical] at hn
    omega
  · exact fun k hk => ⟨ha _ hj.le k hk, ha _ hj k hk⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSignedResult
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem map_read_some {α β : Type*} (read : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM read = some ys) : xs.map read = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map (List.map some)) h
  | cons x xs ih =>
    cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs] at h
    subst ys
    simp [hx, ih _ hs]

private theorem all_present_iff {α β : Type*} (read : α → Option β) (xs : List α) :
    xs.all (fun x => (read x).isSome) = (xs.mapM read).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs, ih]

private theorem fold_ok {α : Type*} (read : α → Option (Bool × Option ℕ)) (xs : List α) (f : Flags) :
    (xs.foldl (fun flags o => updateObservation (read o) flags) f).ok =
      (f.ok && xs.all (fun x => (read x).isSome)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    exact Bool.and_assoc ..

/-- After an absent factor the success flag stays false, regardless of the incoming flags. -/
theorem factorFlags_none (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (hobs : D.observations bank = none) : (D.factorFlags bank f).ok = false := by
  unfold Directory.factorFlags
  rw [fold_ok, all_present_iff]
  change (f.ok && (D.observations bank).isSome) = false
  simp [hobs]

private theorem fold_present (obs : List (Bool × Option ℕ)) (f : Flags) :
    (obs.map some).foldl (fun flags z => updateObservation z flags) f =
      ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  induction obs generalizing f with
  | nil => rfl
  | cons z zs ih => simpa [updateObservation] using ih (updateObservation (some z) f)

/-- Successful reads retain the input guard and accumulate exactly the recorded sign bits. -/
theorem factorFlags_some (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (obs : List (Bool × Option ℕ)) (hobs : D.observations bank = some obs) :
    D.factorFlags bank f = ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  have hm := map_read_some (readObservation bank) D.occurrences obs hobs
  change D.occurrences.foldl _ f = _
  have h := fold_present obs f
  rw [← hm, List.foldl_map] at h
  exact h

private theorem selected_in_list (obs : List (Bool × Option ℕ)) (id : ℕ) :
    (obs.map some).countP (fun z => (z.bind Prod.snd) == some id) =
      (obs.filterMap Prod.snd).count id := by
  induction obs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o <;> simp [List.countP_cons, List.count_cons, ih]

/-- Count each selected gadget exactly once per occurrence, with repetitions retained. -/
theorem selected_count (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (id : ℕ) :
    D.occurrences.countP (selected id bank) = (obs.filterMap Prod.snd).count id := by
  have h := selected_in_list obs id
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.countP_map] at h
  exact h

private theorem range_in_list (obs : List (Bool × Option ℕ)) (limit : ℕ) :
    (obs.map some).all (fun z => (z.bind Prod.snd).all (fun a => decide (a < limit))) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  induction obs with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o with
    | none => exact ih
    | some a =>
      change (decide (a < limit) && _) = true ↔ ∀ x ∈ a :: zs.filterMap Prod.snd, x < limit
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

/-- Scanning all selected identifiers detects precisely the out-of-range observations. -/
theorem selectedInRange_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (limit : ℕ) :
    D.occurrences.all (selectedInRange limit bank) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  have h := range_in_list obs limit
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.all_map] at h
  exact h

/-- The full range and per-position equality tests are exactly the directory's count predicate. -/
theorem countsValid_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) :
    countsValid bank D.reportedCounts obs ↔
      D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
        ∀ id : Fin D.reportedCounts.length,
          D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id] := by
  simp only [countsValid, selectedInRange_iff D bank obs hobs, selected_count D bank obs hobs]

/-- Combine any implementations of the record, count and range tests with the actual factor
sweep. The signed output is the incoming multiplicity times the exact directory weight. -/
theorem Directory.weight_eq_signedGuards (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (wires counts : Bool)
    (hw : wires = true ↔ ∀ r ∈ D.records, r.Valid D.boxes bank)
    (hc : counts = true ↔ D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
      ∀ id : Fin D.reportedCounts.length,
        D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id]) :
    let g := D.factorFlags bank ⟨f.ok && wires, f.minus⟩
    TeamTape.haltWeight (g.ok && counts) g.minus =
      TeamTape.haltWeight f.ok f.minus * D.weight bank := by
  dsimp only
  cases hobs : D.observations bank with
  | none => simp [factorFlags_none D bank _ hobs, Directory.weight, hobs, TeamTape.haltWeight]
  | some obs =>
    have hpass : wires = true ∧ counts = true ↔
        (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs :=
      and_congr hw (hc.trans (countsValid_iff D bank obs hobs).symm)
    rw [factorFlags_some D bank _ obs hobs]
    have hxor (b : Bool) : (obs.map Prod.fst).foldl Bool.xor b =
        (b ^^ (obs.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := obs.map Prod.fst) (a₁ := b) (a₂ := false))
    simp only [Directory.weight, hobs, ← hpass, hxor f.minus, TeamTape.haltWeight]
    cases f.ok <;> cases f.minus <;> cases wires <;> cases counts <;>
      cases (obs.map Prod.fst).foldl Bool.xor false <;> decide

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxFactorCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every one-copy factor consumes at least one syntax node. -/
theorem Factor.one_le_staticMass (f : Factor) : 1 ≤ f.staticMass := by
  cases f <;> simp [staticMass] <;> nlinarith

private theorem row_mass {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (ho : off.mass ≤ 7) : (rowTest (tableWires off ws) p rs).mass ≤ 30*((ws.length+1)*(rs.length+1)) := by
  let «as» := tableWires off ws
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs «as» z.2) else none
  have hl : ts.length ≤ rs.length := (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hsum := sum_map_le ts Term.mass (28*ws.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := OAI.Computability.BorderVNP.CellSparse.rowTest_member _ _ _ _ ht
    apply (OAI.Computability.BorderVNP.CellSparse.Profile.mass_wordIs _ j 9 ?_).trans_eq
    · simp [«as»,tableWires]
    · intro a ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      change 1+off.mass+1 ≤ 9
      omega)
  have hm := Nat.mul_le_mul_right (28*ws.length+1) hl
  change (Term.any ts).mass ≤ _
  rw [Term.mass_any]
  nlinarith

private theorem pass_mass (f : Factor) (off copy : NatExpr) (ho : off.mass ≤ 7) (hc : copy.mass ≤ 1) :
    (factorPass off copy f).mass ≤ 50*f.staticMass := by
  cases f with
  | truth w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | sign w r | gadget w r => exact (row_mass off w (fun _ => true) r ho).trans (by simp only [Factor.staticMass]; omega)
  | unary w p => simp [factorPass, Term.mass, Port.expr, NatExpr.mass, Factor.staticMass]; omega

private theorem sign_mass (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (factorSign off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | sign w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

/-- Syntax mass of a gadget selector with the shifted copy-offset expression. -/
theorem factorSelect_mass_le (off : NatExpr) (id : ℕ) (f : Factor) (ho : off.mass ≤ 7) :
    (factorSelect off id f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r => exact (row_mass off w (fun x => decide (x = id)) r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

private theorem range_mass (limit : ℕ) (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (rangeTerm limit off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r =>
    have ht := row_mass off w (fun x => decide (limit ≤ x)) r ho
    have hp := Factor.one_le_staticMass (.gadget w r)
    change 1 + (rowTest ..).mass ≤ _
    change 1 ≤ (w.length+1)*(r.length+1) at hp
    simp only [Factor.staticMass]
    omega
  | _ => change 1 ≤ _; omega

/-- Public syntax of a presence/sign update, independent of all numerical offsets. -/
theorem factorBody_mass_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hOff : off.mass ≤ 5) (hCopy : copy.mass ≤ 1) :
    (factorBody aux f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  let g := f.shift aux
  let pass := factorPass a copy g
  let sign := factorSign a g
  have hp : pass.mass ≤ 50*f.staticMass := by simpa [pass,g] using pass_mass g a copy ha hCopy
  have hs : sign.mass ≤ 50*f.staticMass := by simpa [sign,g] using sign_mass g a ha
  have hg := pass.guard_mass_le
  have ht := sign.emit_mass_le 0
  have hf := f.one_le_staticMass
  change 1 + pass.guard.mass + (1 + (sign.emit 0).mass + 1) ≤ _
  omega

/-- Public syntax of an out-of-range guard. -/
theorem rangeBody_mass_le (limit : ℕ) (f : Factor) (off : NatExpr) (hOff : off.mass ≤ 5) :
    (rangeTerm limit off f).guard.mass ≤ 10000*f.staticMass := by
  have h := range_mass limit f off (by omega)
  have hg := (rangeTerm limit off f).guard_mass_le
  have hf := f.one_le_staticMass
  omega

/-- The candidate loop stores a fixed template and two copies of the same gadget test. -/
theorem Gadget.stepBody_mass_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hIdx : idx.mass ≤ 7) (hOff : off.mass ≤ 5) :
    (stepBody cap aux id f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  have hm := factorSelect_mass_le a id (f.shift aux) ha
  rw [Factor.staticMass_shift] at hm
  have h := Prefix.stepGen_mass_le 0 cap idx (factorSelect a id (f.shift aux))
  have hf := f.one_le_staticMass
  change (Prefix.stepGen 0 cap idx (factorSelect a id (f.shift aux))).mass ≤ _
  omega

private theorem row_fields {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {B : ℕ} (ho : off.field ≤ B) (hw : ∀ w ∈ ws, w ≤ B) :
    (rowTest (tableWires off ws) p rs).Fields B := by
  apply Term.fields_any
  intro t ht
  obtain ⟨j,rfl⟩ := OAI.Computability.BorderVNP.CellSparse.rowTest_member _ _ _ _ ht
  apply OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_fields
  intro a ha
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp ha
  exact max_le ho (hw _ h)

/-- Field bounds for a gadget-ID selector depend only on the actual wire literals. -/
theorem factorSelect_fields (off : NatExpr) (id : ℕ) (f : Factor) {M B : ℕ}
    (hf : f.FieldBound M) (hM : M ≤ B) (ho : off.field ≤ B) : (factorSelect off id f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (x=id)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem shifted_fields (aux : ℕ) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (h : aux+M ≤ B) : (f.shift aux).FieldBound B := by
  have hM : M ≤ B := by omega
  constructor
  · rw [Factor.tableBound_shift]
    have ht := hf.1
    cases f <;> simp_all [Factor.TableBound] <;> omega
  · have hg := hf.2
    cases f <;> simp only [Factor.shift, Port.shift] at hg ⊢
    all_goals first | exact fun w hw => (hg w hw).trans hM | exact ⟨hg.1.trans hM,by omega,hg.2.2.1.trans hM,hg.2.2.2.trans hM⟩

private theorem pass_fields (off copy : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) (hc : copy.field ≤ B) : (factorPass off copy f).Fields B := by
  cases f with
  | truth w r => exact row_fields off w id r ho hf.2
  | sign w r | gadget w r => exact row_fields off w (fun _ => true) r ho hf.2
  | unary w p =>
    have ⟨hw,hb,hcs,hls⟩ := hf.2
    simp [factorPass,Term.Fields,Port.expr,NatExpr.field,ho,hc,hw,hb,hcs,hls]

private theorem sign_fields (off : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) : (factorSign off f).Fields B := by
  cases f with
  | sign w r => exact row_fields off w id r ho hf.2
  | _ => trivial

private theorem range_fields (limit : ℕ) (off : NatExpr) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (hM : M ≤ B) (ho : off.field ≤ B) : (rangeTerm limit off f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (limit ≤ x)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem capacity_bounds (M : ℕ) : M ≤ capacity M ∧ (M+1)^2 + M ≤ capacity M ∧
    4*factorNodeBound M+19 ≤ capacity M ∧ capacity M+1 ≤ 10000*(M+2)^3 := by
  simp only [capacity, factorNodeBound]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- Numeric fields in the ordinary sign/presence template, including temporary stack addresses. -/
theorem factorBody_field_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ} (hf : f.FieldBound M)
    (hAux : aux ≤ (M+1)^2) (hOff : off.field ≤ M) (hCopy : copy.field ≤ M) :
    (factorBody aux f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := (f.tableBound_shift aux M).mpr hf.1
  have hp := factorPass_nodes_le a copy g ht
  have hs := factorSign_nodes_le a g ht
  apply (le_trans · (show capacity M ≤ 10000*(M+2)^3 by omega))
  change max (factorPass a copy g).guard.field (factorSign a g).sign.field ≤ _
  exact max_le (Term.guard_field_le _ (pass_fields a copy g hg hfield (hCopy.trans hM)) (by omega))
    (max_le (Term.emit_field_le _ (sign_fields a g hg hfield) (by omega)) (Nat.zero_le _))

/-- Numeric fields in the range guard contain no gadget-value numeral. -/
theorem rangeBody_field_le (limit : ℕ) (f : Factor) (off : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hOff : off.field ≤ M) :
    (rangeTerm limit off f).guard.field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,_,hn,hB⟩ := capacity_bounds M
  have h := rangeTerm_nodes_le limit off f hf.1
  exact (Term.guard_field_le _ (range_fields limit off f hf hM (hOff.trans hM)) (by omega)).trans (by omega)

private theorem step_fields (cap : ℕ) (i : NatExpr) (m : Term) {B : ℕ}
    (hc : cap ≤ B) (hi : i.field ≤ B) (hm : m.Fields B) (hn : 4*m.nodes+19 ≤ B) :
    (Prefix.stepGen 0 cap i m).field ≤ B+1 := by
  let k := NatExpr.index 0
  let j := i.weaken
  let t := m.weaken
  have hj : j.field ≤ B+1 := i.field_weaken_le.trans (by omega)
  have ht : t.Fields (B+1) := m.fields_weaken hm
  have htn : t.nodes = m.nodes := m.nodes_weaken
  have hf (x y : NatExpr) (hx : x.field ≤ B+1) (hy : y.field ≤ B+1) :
      (Prefix.flagTerm 0 cap x y).Fields (B+1) := OAI.Computability.BorderVNP.CellSparse.Prefix.flag_fields _ _ _ _ (Nat.zero_le _) (by omega) hx hy
  have hk : k.field ≤ B+1 := Nat.zero_le _
  have hnext : (.add j (.lit 1) : NatExpr).field ≤ B+1 := max_le hj (by change 1 ≤ B+1; omega)
  have hrow (prior : Term) (hp : prior.Fields (B+1)) (hpn : prior.nodes = 1) :
      (Prefix.rowTest 0 cap j k t prior).guard.field ≤ B+1 := by
    apply Term.guard_field_le
    · apply (Term.fields_equal ..).mpr
      exact ⟨hf _ _ hnext hk,⟨ht,hf _ _ hj hk⟩,ht,hp⟩
    · simp [Prefix.rowTest,Term.nodes,hpn,htn]; omega
  have h₁ := hrow (.lit false) trivial rfl
  have h₂ := hrow (Prefix.flagTerm 0 cap j (.sub k (.lit 1))) (hf _ _ hj (max_le hk (by change 1 ≤ B+1; omega))) rfl
  exact max_le (show cap+1 ≤ B+1 by omega) (max_le (Nat.zero_le _) (max_le h₁ h₂))

/-- Numeric fields in the gadget count-step template, including a fresh lexical scope. -/
theorem Gadget.stepBody_field_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hCap : cap ≤ M) (hAux : aux ≤ (M+1)^2)
    (hIdx : idx.field ≤ M) (hOff : off.field ≤ M) :
    (stepBody cap aux id f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := factorSelect_nodes_le a id g ((f.tableBound_shift aux M).mpr hf.1)
  exact (step_fields cap idx (factorSelect a id g) (hCap.trans hM) (hIdx.trans hM)
    (factorSelect_fields a id g hg le_rfl hfield) (by omega)).trans hB

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseCompiled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- The combined count check rejects unrecognized identifiers and verifies every announced subtotal. -/
theorem Directory.countGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.countGuards e (fun b =>
      D.occurrences.all (selectedInRange D.reportedCounts.length b) = true ∧
        ∀ id : Fin D.reportedCounts.length, D.occurrences.countP (selected id.val b) = word b D.reportedCounts[id]) := by
  apply Prefix.checks_congr (Prefix.seq_checks (D.rangeGuard_checks e) (D.subtotalGuards_checks e))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, selectedInRange]

/-- For an arbitrary physical wire assignment and incoming sign and guard, the
compiled sparse checker evaluates to the exact signed weight of the cell. -/
theorem Directory.value_checkAssignment (D : Directory) (e : List ℕ) (f : Flags) (v : List Bool) :
    value (D.checkAssignment.expand e) f v = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) := by
  let wires := @decide (∀ r ∈ D.records, r.Valid D.boxes (lookup v)) (Classical.propDecidable _)
  let counts := @decide (D.occurrences.all (selectedInRange D.reportedCounts.length (lookup v)) = true ∧
    ∀ id : Fin D.reportedCounts.length,
      D.occurrences.countP (selected id.val (lookup v)) = word (lookup v) D.reportedCounts[id]) (Classical.propDecidable _)
  let g := D.factorFlags (lookup v) ⟨f.ok && wires, f.minus⟩
  have hdata : Profile.data 0 (lookup v) = lookup v := funext fun i => by simp [Profile.data]
  calc
    value (D.checkAssignment.expand e) f v =
        value ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e)
          ⟨f.ok && wires, f.minus⟩ v := by
      simpa only [checkAssignment, Stmt.expand, wires] using D.recordGuards_checks e
        ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e) f v
    _ = value (D.countGuards.expand e) g v := by
      simpa only [hdata, g, factorFlags] using factor_sweep D 0 e (D.countGuards.expand e) ⟨f.ok && wires,f.minus⟩ v
    _ = TeamTape.haltWeight (g.ok && counts) g.minus := by
      simpa only [List.append_nil, value, counts] using D.countGuards_checks e [] g v
    _ = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) :=
      D.weight_eq_signedGuards (lookup v) f wires counts (by simp [wires]) (by simp [counts])

/-- Complete signed cell multiplicity, including every private wire exactly once. -/
theorem Directory.value_program (D : Directory) (privateWires : ℕ) (e : List ℕ) (external : List Bool) :
    value ((D.program privateWires).expand e) ⟨true,false⟩ external =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  have h : ((D.program privateWires).expand e) =
      List.replicate privateWires .guess ++ D.checkAssignment.expand e := by
    simp [program, Stmt.expand, NatExpr.eval, List.flatMap_def, List.map_const']
  rw [h, value_guessBlock]
  apply Finset.sum_congr rfl
  intro x _
  simp [D.value_checkAssignment, TeamTape.haltWeight]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exposing all ports incurs no instructions. -/
theorem runs_plain {f : FiniteRoutine K} {t : ℕ} {s u : Stacks K} (h : f.Runs t s u) :
    (plain f).Runs t s u := by
  apply f.runs_onPorts_framed Sum.inl_injective h (fun _ => rfl) (fun _ => rfl)
  intro p hp
  cases p with
  | inl k => exact (hp k rfl).elim
  | inr e => exact e.elim

/-- Running a mounted fragment leaves every caller port outside its image unchanged. -/
theorem runs_mount (r : Fragment K) {ports : K → L} (hp : Function.Injective ports)
    {t : ℕ} {s u : Stacks K} {a b : Stacks L} (h : r.Runs t s u)
    (hin : ∀ k, a (ports k) = s k) (hout : ∀ k, b (ports k) = u k)
    (hother : ∀ l, (∀ k, ports k ≠ l) → b l = a l) : (r.mount ports).Runs t a b := by
  apply r.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨hp, Function.injective_id⟩) h
  · intro p; cases p with | inl k => exact hin k | inr j => rfl
  · intro p; cases p with | inl k => exact hout k | inr j => rfl
  · intro p hn
    cases p with
    | inl l => exact hother l (fun k hk => hn (.inl k) (congrArg Sum.inl hk))
    | inr j => rfl

/-- Calls can be linked without moving or copying their common registers. -/
theorem runs_seq (a b : Fragment K) {s u v : Stacks K} {t₁ t₂ : ℕ}
    (ha : a.Runs t₁ s u) (hb : b.Runs t₂ u v) : (seq a b).Runs (t₁+t₂) s v := by
  apply FiniteRoutine.Runs.followedBy (t := (seq a b).bank u)
  · apply a.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) ha
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl
  · apply b.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) hb
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

private theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

private theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.RAMTape CellMacro.Generator

variable {K : Type} [DecidableEq K]

private theorem at_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b : List Bool) :
    bank s src dst i o b (.inl src) = i := by simp [bank, hd]

private theorem at_dst (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inl dst) = o := by simp [bank, -Sum.elim_update_left]

private theorem set_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl src) x = bank s src dst x o b := by
  funext p
  rcases p with k | u
  · by_cases h : k = src <;> by_cases j : k = dst <;> simp_all [bank, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_dst (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl dst) x = bank s src dst i x b := by
  funext p
  rcases p with k | u
  · by_cases h : k = dst <;> simp [bank, h, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_back (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inr ()) x = bank s src dst i o x := by
  funext p
  rcases p with k | ⟨⟩ <;> simp [bank, -Sum.elim_update_left]

section

variable (s : Stacks K) {src dst : K} (hd : src ≠ dst)

local notation "M" => Routine.standalone (routine src dst)
local notation "B" => bank s src dst

include hd in
private theorem scan (payload suffix out back : List Bool) :
    StackRuns M (3*payload.length) (some .tag) (B (frameBits payload ++ suffix) out back)
      (some .tag) (B (false :: suffix) out (payload.reverse ++ back)) := by
  induction payload generalizing back with
  | nil => exact .nil ..
  | cons bit rest ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*rest.length + 3 = 3*rest.length+1+1+1 by omega]
    simp only [frameBits, CellMacro.FieldDecoder.frame, List.cons_append, List.reverse_cons,
      List.append_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih _

include hd in
private theorem zeros (pad : ℕ) (suffix out back : List Bool) :
    StackRuns M pad (some .padding) (B (List.replicate pad false ++ suffix) out back)
      (some .padding) (B suffix out back) := by
  induction pad with
  | zero => exact .nil ..
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih

private theorem restore (back out : List Bool) :
    StackRuns M (2*back.length+1) (some .restore) (B [] out back) none
      (B [] (back.reverse ++ out) []) := by
  induction back generalizing out with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*bs.length+2+1 = (2*bs.length+1)+1+1 by omega]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih _

private theorem startBank (s : Stacks K) (src dst : K) :
    (decode src dst).bank s = bank s src dst (s src) (s dst) [] := by
  simp [decode, bank, Fragment.bank]

/-- The decoder consumes the entire source, writes the payload in original order
and empties its scratch. All public stacks outside the two indicated ports retain
their original contents. The clock is exact, including the two empty-stack checks. -/
theorem decode_run {src dst : K} (different : src ≠ dst) (payload : List Bool) (pad : ℕ)
    (s : Stacks K) (input : s src = frameBits payload ++ List.replicate pad false)
    (empty : s dst = []) :
    (decode src dst).Runs (5*payload.length + pad + 3) s
      (Function.update (Function.update s src []) dst payload) := by
  have read := scan s different payload (List.replicate pad false) [] []
  rw [List.append_nil] at read
  have stop : StackRuns (routine src dst).standalone 1 (some .tag)
      (bank s src dst (false :: List.replicate pad false) [] payload.reverse) (some .padding)
      (bank s src dst (List.replicate pad false) [] payload.reverse) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  have padding := zeros s different pad [] [] payload.reverse
  rw [List.append_nil] at padding
  have done : StackRuns (routine src dst).standalone 1 (some .padding)
      (bank s src dst [] [] payload.reverse) (some .restore) (bank s src dst [] [] payload.reverse) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  have copy := restore s (src := src) (dst := dst) payload.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at copy
  have all := (((read.trans stop).trans padding).trans done).trans copy
  rw [show 5*payload.length+pad+3 = 3*payload.length+1+pad+1+(2*payload.length+1) by omega]
  change StackRuns (routine src dst).standalone _ _ ((decode src dst).bank s) _ _
  rw [startBank, input, empty]
  exact all

end

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

private theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

private theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

private theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

private theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

private theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Reversing the completed private stream consumes two stack steps per bit and one exit. -/
theorem reverseStream_run (bits : List Bool) :
    reverseStream.Runs (2*bits.length + 1) (io [] [] bits.reverse) (io bits [] []) := by
  apply Fragment.runs_plain
  simpa [io] using VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := IO.out) (dst := IO.row)
    (by decide) (io [] [] bits.reverse) (io bits [] []) rfl (by simp [io]) (by
      intro k ho hr
      cases k <;> simp_all [io])

/-- The exact preparation cost adds decoder and generator steps to the private reverse sweep. -/
theorem prefix_run (decode generate : Fragment IO) {wire payload bits : List Bool} {a b : ℕ}
    (parse : decode.Runs a (io [] wire []) (io payload [] []))
    (expand : generate.Runs b (io payload [] []) (io [] [] bits.reverse)) :
    (prepare decode generate).Runs (a + (b + (2*bits.length+1))) (io [] wire []) (io bits [] []) :=
  Fragment.runs_seq _ _ parse (Fragment.runs_seq _ _ expand (reverseStream_run bits))

private theorem bytePort_injective (prep : Fragment IO) : Function.Injective (bytePort prep) := by
  intro x y h; cases x <;> cases y <;> simp_all [bytePort]

private theorem installed (prep : Fragment IO) (bits : List Bool) :
    installStacks (bytePort prep) (prep.bank (io bits [] [])) (CellMacro.bank bits [] []) =
      prep.bank (io bits [] []) := by
  apply installStacks_eq (bytePort_injective prep)
  intro k; cases k <;> rfl

/-- One complete finite signed table, with a deterministic front end and genuine fresh
choices in its bytecode. Its signed sum on a compact description is the cell value. -/
theorem stack_value (prep : Fragment IO) (wire : List Bool) (ops : List CellMacro.Op)
    {cost clock : ℕ} (compiled : prep.Runs cost (io [] wire []) (io (CellMacro.stream ops) [] []))
    (time : cost + CellMacro.budget ops ≤ clock) :
    StopsWithin (program prep) clock (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ∧
      TeamStack.paths (program prep) (negative prep) clock (.inl prep.body.body.entry)
        (prep.bank (io [] wire [])) = CellMacro.value ops ⟨true,false⟩ [] := by
  let available := clock-cost
  have clockEq : clock = available + cost := by dsimp [available]; omega
  have room : CellMacro.budget ops ≤ available := by dsimp [available]; omega
  have prepRun := TeamLink.routine_id compiled (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  have vm := CellMacro.execute ops ⟨true,false⟩ [] available room
  have stop := (stopsWithin_lift (target := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])).2 vm.1
  have count := TeamGuard.paths_lift (target := program prep) (neg := CellMacro.negative)
    (neg' := negative prep) (bytePort prep) (bytePort_injective prep) Sum.inr
    (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl) (fun _ => rfl) available
    byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [installed] at stop count
  rw [clockEq, prepRun.stopsWithin_iff, TeamGuard.runs_paths prepRun]
  exact ⟨stop, count.trans vm.2⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open CellMacro.Address (depth)

private theorem wordIs_fitsAddr («as» : List NatExpr) (j d : ℕ) (h : ∀ a ∈ «as», depth a+1 ≤ d) :
    (wordIs «as» j).FitsAddr d := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨(Term.equal_fitsAddr ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,
      ih _ (fun a ha => h _ (.tail _ ha))⟩

/-- A match uses the fixed-depth port formula with one stack-offset adjustment. -/
theorem selectTerm_fitsAddr (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {d : ℕ}
    (hd : depth i+5 ≤ d) : (selectTerm off p w t i).FitsAddr d := by
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,Port.expr,depth]; omega

private theorem rangeGen_fitsDepth (off copies : ℕ) (s : Port) (w t : ℕ) :
    (rangeGen off copies s w t).FitsDepth 8 3 := by
  refine ⟨by decide,by simp [depth],Term.guard_fitsDepth _ (Term.any_fitsAddr _ _ ?_) _⟩
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  exact selectTerm_fitsAddr _ _ _ _ _ (by decide)

private theorem termGen_fitsDepth (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).FitsDepth 8 3 := by
  constructor
  · exact generator_fitsDepth _ _ _ _ (by decide) (selectTerm_fitsAddr _ _ _ _ _ (by decide)) (by decide)
  · apply Term.guard_fitsDepth
    split <;> simp [Term.FitsAddr,flagTerm,depth]

private theorem routeGen_fitsDepth (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).FitsDepth 8 3 := by
  refine ⟨Term.guard_fitsDepth (.lit _) trivial _,by decide,by simp [depth],by decide,by simp [depth],by decide,by simp [depth],?_⟩
  apply Term.guard_fitsDepth
  simp only [laneTest,Term.implies,Term.FitsAddr,Term.equal_fitsAddr]
  refine ⟨⟨selectTerm_fitsAddr _ _ _ _ _ (by decide),?_⟩,?_,?_⟩ <;>
    simp [flagTerm,Term.FitsAddr,depth,portExpr,Port.expr]

/-- Three lexical branch/loop levels and eight arithmetic levels suffice for every
profile, regardless of the histogram, route count, repeated copies and wire offsets. -/
theorem profileGen_fitsDepth (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) : (profileGen base off copies s w hist routes).FitsDepth 8 3 := by
  refine ⟨rangeGen_fitsDepth .., sequence_fitsDepth _ ?_, sequence_fitsDepth _ ?_⟩
  · intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact termGen_fitsDepth ..
  · intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact routeGen_fitsDepth ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- The two scratch-management loops require just one control level;
neither wraps the profile checker in another loop. -/
theorem localFlags_fitsDepth {d h : ℕ} (len : ℕ) (s : Stmt) (hs : s.FitsDepth d h) (hh : 0 < h) :
    (localFlags len s).FitsDepth d h := by
  simpa only [localFlags, Stmt.FitsDepth, depth, Nat.zero_le, true_and, and_true, hh] using hs

/-- A single record has uniform depth for the fixed cell decoder. -/
theorem recordGuard_fitsDepth (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).FitsDepth 8 3 := by
  cases r with
  | zero c l p =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.FitsAddr, Port.expr, depth]
  | equal c l p q =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.equal_fitsAddr, Term.FitsAddr, Port.expr, depth]
  | profile c p w hist routes =>
    exact localFlags_fitsDepth _ _ (Profile.profileGen_fitsDepth ..) (by decide)
  | box id base copies stride => exact Term.guard_fitsDepth (.lit _) trivial _

/-- Sequential composition of arbitrarily many public records preserves the
fixed decoder depths, including each profile's flag initialization and disposal. -/
theorem Directory.recordGuards_fitsDepth (D : Directory) :
    D.recordGuards.FitsDepth 8 3 := by
  apply sequence_fitsDepth
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_fitsDepth D.boxes r

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)
open OAI.Computability.BorderVNP.CellSparse.Profile (wordIs_fitsAddr)

private theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

private theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

private theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

private theorem setRow_C195 (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

private theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow_C195] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

private theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopCounter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

private theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchPrimitives
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured

variable {K : Type} [DecidableEq K]

/-- The checked clearing loop costs at most four instructions per bit and two at termination. -/
theorem clearStack_run (k : K) (s : Stacks K) :
    ∃ t ≤ 4*(s k).length+2, (clearStack k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, run⟩ := erase_run k s
  exact ⟨t, by omega, run⟩

/-- The empty branch begins with the original bank, costing only the test instruction. -/
theorem ifEmpty_empty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k = []) (h : zero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+1) s u := by
  apply OAI.Computability.BorderVNP.CellMacro.Structured.test_empty (s := (ifEmpty k zero nonzero).bank s) (v := (ifEmpty k zero nonzero).bank u)
    (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = [] from hs)
  apply zero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Testing a nonempty stack costs the pop and its restoring push; the called
fragment sees exactly the original state regardless of the leading bit. -/
theorem ifEmpty_nonempty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k ≠ []) (h : nonzero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+2) s u := by
  obtain ⟨bit, rest, hb⟩ := List.exists_cons_of_ne_nil hs
  have branch : (nonzero.body.onPorts (Sum.map id Sum.inr)).Runs t
      ((ifEmpty k zero nonzero).bank s) ((ifEmpty k zero nonzero).bank u) := by
    apply nonzero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl
  rw [show t+2 = 1+t+1 by omega]
  cases bit with
  | false => exact OAI.Computability.BorderVNP.CellMacro.Structured.test_false (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = false :: rest from hb) branch
  | true => exact OAI.Computability.BorderVNP.CellMacro.Structured.test_true (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = true :: rest from hb) branch

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellMoveWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellExpressionCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

private theorem io_set_row (row env out newRow : List Bool) :
    Function.update (io row env out) IO.row newRow = io newRow env out := by
  funext k; cases k <;> rfl

private theorem single_set {K : Type} [DecidableEq K] (k : K) (xs ys : List Bool) :
    Function.update (single k xs) k ys = single k ys := Function.update_idem ..

/-- Actual elementary steps, with empty private registers on both ends of the call. -/
theorem pairCall_run (p : Procedure (pairCode ca cb) cc f) (a : A) (b : B) (out : List Bool) :
    ∃ t ≤ (pairClock p).eval ((pairCode ca cb (a,b)).length+1),
      (pairCall p).Runs t (io (ca a) (cb b) out) (io (cc (f (a,b))) (cb b) out) := by
  let s₀ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (fun _ => [])
  let s₁ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (single p.input (cb b))
  let s₂ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.input (pairCode ca cb (a,b)))
  let s₃ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.output (cc (f (a,b))))
  let s₄ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (cc (f (a,b))) (cb b) out) (fun _ => [])
  obtain ⟨t₁, ht₁, h₁⟩ := Fragment.copyWord_run (src := Sum.inl IO.env) (dst := Sum.inr p.input)
    (by simp) s₀
  have e₁ : Function.update s₀ (.inr p.input) (s₀ (.inl .env)) = s₁ := Fragment.update_right ..
  rw [e₁] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := Fragment.prepend_run (src := Sum.inl IO.row) (dst := Sum.inr p.input)
    (by simp) s₁
  have e₂ : Function.update (Function.update s₁ (.inl .row) []) (.inr p.input)
      (codeWord (s₁ (.inl .row)) ++ s₁ (.inr p.input)) = s₂ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (codeWord (ca a) ++ single p.input (cb b) p.input) = _
    rw [Fragment.update_left, io_set_row, Fragment.update_right, single_self, single_set]
    rfl
  rw [e₂] at h₂
  obtain ⟨v, hv, h⟩ := p.correct (a,b)
  obtain ⟨t₃, ht₃, h₃⟩ := Structured.run h
  let call := Fragment.plain (Structured.lower p.program)
  have hcall : (call.mount Sum.inr).Runs t₃ s₂ s₃ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain h₃)
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₄, ht₄, h₄⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl IO.row)
    (by simp) s₃ rfl
  have e₄ : Function.update (Function.update s₃ (.inr p.output) []) (.inl .row) (s₃ (.inr p.output)) = s₄ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (single p.output (cc (f (a,b))) p.output) = _
    rw [Fragment.update_right, single_set, single_nil, Fragment.update_left, single_self, io_set_row]
  rw [e₄] at h₄
  refine ⟨t₁+(t₂+(t₃+t₄)), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁
    (Fragment.runs_seq _ _ h₂ (Fragment.runs_seq _ _ hcall h₄)))⟩
  change t₁ ≤ 2*(7*(cb b).length+2*0+7) at ht₁
  change t₂ ≤ 2*(6*(ca a).length+5) at ht₂
  change t₄ ≤ 2*(4*(single p.output (cc (f (a,b))) p.output).length+3) at ht₄
  rw [single_self] at ht₄
  have hsize := p.size (a,b)
  simp only [pairClock, TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_variable,
    TimeBound.eval_numeral, pairCode_length] at *
  omega

/-- Evaluate the packed syntax tree in its original lexical environment. -/
theorem eval_run (d : ℕ) (e : CellSparse.NatExpr) (env : List ℕ) (out : List Bool)
    (hd : Address.depth e ≤ d) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d e,env)).length+1),
      (eval d).Runs t (io (Coding.code (Address.pack d e)) (Coding.code env) out)
        (io (e.eval env).bits (Coding.code env) out) := by
  have h := pairCall_run (Address.machine d).choose (Address.pack d e) env out
  rw [Address.eval_pack e env hd] at h
  exact h

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- The canonical binary result is the empty word exactly on equality. -/
theorem difference_bits_empty (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits = [] ↔ a.eval env = b.eval env := by
  constructor
  · intro h
    have hzero := wordValue_bits ((difference a b).eval env)
    rw [h] at hzero
    change 0 = a.eval env - b.eval env + (b.eval env - a.eval env) at hzero
    omega
  · intro h
    change (a.eval env - b.eval env + (b.eval env - a.eval env)).bits = []
    rw [h, Nat.sub_self]
    rfl

/-- The equality expression adds two layers to the larger syntax depth. -/
theorem depth_difference (a b : NatExpr) :
    Address.depth (difference a b) = max (Address.depth a) (Address.depth b) + 2 := by
  simp [difference, Address.depth, max_comm]

namespace Branch

private theorem tempPorts_injective : Function.Injective tempPorts := by
  intro a b h
  cases a <;> cases b <;> simp_all [tempPorts, temp]

private theorem setRow (s e o t x : List Bool) :
    Function.update (work s e o t) row x = work x e o t := by
  funext i
  rcases i with i | ⟨⟩
  · cases i <;> simp [work, row, io]
  · simp [work, row]

private theorem setTemp (s e o t x : List Bool) :
    Function.update (work s e o t) temp x = work s e o x := by
  funext i
  rcases i with i | ⟨⟩ <;> simp [work, temp]

private theorem mount_temp (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (s : List Bool) :
    (f.mount tempPorts).Runs n (work s e o i) (work s e' o' r) := by
  apply f.runs_mount tempPorts_injective hf
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · rintro (k | ⟨⟩) hk
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · exact (hk .row rfl).elim

private theorem mount_row (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (tmp : List Bool) :
    (f.mount (Sum.inl : IO → Ports)).Runs n (work i e o tmp) (work r e' o' tmp) := by
  apply f.runs_mount Sum.inl_injective hf
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rintro (k | ⟨⟩) hk
    · exact (hk k rfl).elim
    · rfl

private theorem split_work (w rest e o : List Bool) :
    ∃ t ≤ 2*(7*w.length+10), (Fragment.split row temp).Runs t
      (work (codeWord w ++ rest) e o []) (work rest e o w) := by
  obtain ⟨t, ht, hr⟩ := Fragment.split_run (src := row) (dst := temp) (by decide)
    (work (codeWord w ++ rest) e o []) w rest rfl rfl
  exact ⟨t, ht, by simpa only [setRow, setTemp] using hr⟩

private theorem equal_run (child : Fragment IO) {n : ℕ} (yes no env out out' : List Bool)
    (h : child.Runs n (io yes env out) (io [] env out')) :
    ∃ t ≤ n + 2*(7*yes.length+10) + 4*no.length+2,
      (onEqual child).Runs t (work (codeWord yes ++ no) env out []) (work [] env out' []) := by
  obtain ⟨a, ha, split⟩ := split_work yes no env out
  obtain ⟨b, hb, clear⟩ := Fragment.clearStack_run row (work no env out yes)
  rw [setRow] at clear
  change b ≤ 4*no.length+2 at hb
  exact ⟨a+(b+n), by omega, Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear (mount_temp child h []))⟩

private theorem different_run (child : Fragment IO) {n : ℕ} (yes no val env out out' : List Bool)
    (h : child.Runs n (io no env out) (io [] env out')) :
    ∃ t ≤ n + 4*val.length + 2*(7*yes.length+10) + 4*yes.length+4,
      (onDifferent child).Runs t (work (codeWord yes ++ no) env out val) (work [] env out' []) := by
  obtain ⟨a, ha, clear₁⟩ := Fragment.clearStack_run temp (work (codeWord yes ++ no) env out val)
  rw [setTemp] at clear₁
  change a ≤ 4*val.length+2 at ha
  obtain ⟨b, hb, split⟩ := split_work yes no env out
  obtain ⟨c, hc, clear₂⟩ := Fragment.clearStack_run temp (work no env out yes)
  rw [setTemp] at clear₂
  change c ≤ 4*yes.length+2 at hc
  exact ⟨a+(b+(c+n)), by omega, Fragment.runs_seq _ _ clear₁ (Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear₂ (mount_row child h [])))⟩

/-- The dispatcher evaluates the condition once and runs precisely the selected
child. Its private word is empty at both ends of the call. -/
theorem dispatch_run (evaluator child : Fragment IO) (cond yes no value env out out' : List Bool)
    {te tc : ℕ} (he : evaluator.Runs te (io cond env out) (io value env out))
    (hc : child.Runs tc (io (if value = [] then yes else no) env out) (io [] env out')) :
    ∃ t ≤ te+tc+overhead cond yes no value, (dispatch evaluator child).Runs t
      (io (branchPayload cond yes no) env out) (io [] env out') := by
  obtain ⟨a, ha, split⟩ := split_work cond (codeWord yes ++ no) env out
  have ev := mount_temp evaluator he (codeWord yes ++ no)
  let w := work (codeWord yes ++ no) env out value
  let f := Fragment.ifEmpty temp (onEqual child) (onDifferent child)
  have finish : ∃ t ≤ tc+2*(7*yes.length+10)+4*no.length+4*value.length+4*yes.length+6,
      f.Runs t w (work [] env out' []) := by
    by_cases hv : value = []
    · subst value
      obtain ⟨t, ht, hr⟩ := equal_run child yes no env out out' (by simpa using hc)
      exact ⟨t+1, by simp; omega, Fragment.ifEmpty_empty (k := temp) (by rfl) hr⟩
    · obtain ⟨t, ht, hr⟩ := different_run child yes no value env out out' (by simpa [hv] using hc)
      exact ⟨t+2, by omega, Fragment.ifEmpty_nonempty (k := temp) hv hr⟩
  obtain ⟨b, hb, ret⟩ := finish
  refine ⟨a+(te+b), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ split (Fragment.runs_seq _ _ ev ret))⟩
  unfold overhead
  omega

/-- The actual compact address encoding gives the branch semantics of
`CellSparse.Stmt.ifEq` on every lexical loop environment. -/
theorem dispatch_equalities (evaluator child : Fragment IO) (d : ℕ) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {te tc : ℕ}
    (he : evaluator.Runs te (io (Coding.code (Address.pack d (difference a b))) (Coding.code env) out)
      (io ((difference a b).eval env).bits (Coding.code env) out))
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ te+tc+overhead (Coding.code (Address.pack d (difference a b))) yes no
      ((difference a b).eval env).bits, (dispatch evaluator child).Runs t
      (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
      (io [] (Coding.code env) out') := by
  apply dispatch_run _ _ _ _ _ _ _ _ _ he
  simpa only [difference_bits_empty] using hc

/-- Evaluate a bounded-depth comparison with the installed arithmetic procedure.
The sole recursive premise is the run of the selected child on its original environment. -/
theorem eval_dispatch (d : ℕ) (child : Fragment IO) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {tc : ℕ} (hd : max (Address.depth a) (Address.depth b)+2 ≤ d)
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d (difference a b),env)).length+1) + tc +
      overhead (Coding.code (Address.pack d (difference a b))) yes no ((difference a b).eval env).bits,
      (dispatch (eval d) child).Runs t
        (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
        (io [] (Coding.code env) out') := by
  obtain ⟨e, he, run⟩ := eval_run d (difference a b) env out (depth_difference a b ▸ hd)
  obtain ⟨t, ht, ret⟩ := dispatch_equalities (eval d) child d a b env yes no out out' run hc
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.add_le_add_right he tc) _), ret⟩

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private theorem two_right (x y : List Bool) : two x y 1 = y := rfl

private theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

private theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

private theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

private theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

private theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

private theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

private theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

private theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

private theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopIteration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem Frame.update_store (f : Frame) (k : Ports) (w : List Bool) :
    Function.update f.store k w = (f.set k w).store := by
  funext i
  rcases k with k | k <;> rcases i with i | i <;> cases k <;> cases i <;> simp [store,set]

private theorem childPorts_inj : Function.Injective childPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [childPorts]

/-- One iteration runs its child on the current index and leaves the next canonical index,
including at a binary carry. The saved body and all remaining iteration markers survive. -/
theorem iteration_run (child : Fragment IO) (body env out newOut remain : List Bool)
    (i : ℕ) {t : ℕ} (hchild : child.Runs t (io body (codeWord i.bits ++ env) out)
      (io [] (codeWord i.bits ++ env) newOut)) :
    let f : Frame := {row := body,env := env,out := out,remaining := remain,index := i.bits}
    ∃ d ≤ overhead body env i + t,
      (iteration child).Runs d f.store ({f with out := newOut, index := (i+1).bits}).store := by
  intro f
  let f₁ : Frame := {f with callRow := body}
  let f₂ : Frame := {f₁ with callEnv := env}
  let f₃ : Frame := {f₂ with temp := i.bits}
  let f₄ : Frame := {f₃ with temp := [], callEnv := codeWord i.bits ++ env}
  let f₅ : Frame := {f₄ with callRow := [], out := newOut}
  let f₆ : Frame := {f₅ with callEnv := []}
  obtain ⟨a,ha,ra⟩ := Fragment.copyWord_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .callRow) (by simp) f.store
  rw [Frame.update_store] at ra
  obtain ⟨b,hb,rb⟩ := Fragment.copyWord_run (src := (Sum.inl IO.env : Ports)) (dst := .inr .callEnv) (by simp) f₁.store
  rw [Frame.update_store] at rb
  obtain ⟨c,hc,rc⟩ := Fragment.copyWord_run (src := (Sum.inr Aux.index : Ports)) (dst := .inr .temp) (by simp) f₂.store
  rw [Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := Fragment.prepend_run (src := (Sum.inr Aux.temp : Ports)) (dst := .inr .callEnv) (by simp) f₃.store
  rw [Frame.update_store,Frame.update_store] at rd
  have re : (child.mount childPorts).Runs t f₄.store f₅.store := by
    apply child.runs_mount childPorts_inj hchild
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k|k <;> cases k <;> first | rfl | exact (hk .out rfl).elim | exact (hk .row rfl).elim
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .callEnv) f₅.store
  rw [Frame.update_store] at rg
  obtain ⟨j,hj,rj⟩ := Fragment.advance_run (.inr .index) f₆.store i rfl
  rw [Frame.update_store] at rj
  refine ⟨a+(b+(c+(d+(t+(g+j))))), ?_, ?_⟩
  · simp only [Frame.store, f, f₁, f₂, f₃, f₄, f₅, List.length_nil, mul_zero, add_zero,
      List.length_append, codeWord_length] at ha hb hc hd hg
    unfold overhead
    omega
  · exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ re (Fragment.runs_seq _ _ rg rj)))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

private theorem limitPorts_inj : Function.Injective limitPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [limitPorts]

/-- Starting at zero, the native ascending loop visits exactly the pure generator's
ordinal list. -/
theorem emittedRange_zero (emit : ℕ → List Bool) (n : ℕ) :
    emittedRange emit 0 n = (List.range n).flatMap emit := by
  have h (i n : ℕ) : emittedRange emit i n = (List.range' i n).flatMap emit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [emittedRange, List.range'_succ, List.flatMap_cons, ih]
  rw [List.range_eq_range']; exact h 0 n

private theorem sweep_run (child : Fragment IO) (body env out : List Bool) (emit : ℕ → List Bool)
    (cost : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ sweepCost body env cost i n,
      (Fragment.each (.inr .remaining) (iteration child)).Runs t (baseFrame body env out i n).store
        (baseFrame body env ((emittedRange emit i n).reverse ++ out) (i+n) 0).store := by
  induction n generalizing i out with
  | zero =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,hc⟩ := h i le_rfl (by omega) out
    obtain ⟨u,hu,hr⟩ := iteration_run child body env out ((emit i).reverse ++ out) (List.replicate n true) i hc
    obtain ⟨v,hv,ht⟩ := ih ((emit i).reverse ++ out) (i+1) (fun j hj hj' => h j (by omega) (by omega))
    refine ⟨1+u+v, ?_, ?_⟩
    · rw [sweepCost]; omega
    · simp only [emittedRange, List.reverse_append, List.append_assoc, show i+(n+1) = i+1+n by omega]
      apply Fragment.each_cons (u := (baseFrame body env ((emit i).reverse ++ out) (i+1) n).store)
        (rest := List.replicate n true) (by simp [baseFrame,Frame.store,List.replicate_succ]) _ ht
      rw [Frame.update_store]
      exact hr

/-- The actual repeat instruction emits the concatenated private bytecode for all copies.
Expression time and child time refer to checked executions of the installed fragments. -/
theorem dispatch_run (evaluator child : Fragment IO) (expr body env out : List Bool)
    (n : ℕ) (emit : ℕ → List Bool) (cost : ℕ → ℕ) {e : ℕ}
    (he : evaluator.Runs e (io expr env out) (io n.bits env out))
    (hc : ∀ j < n, ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ overheadDispatch expr body n + e + sweepCost body env cost 0 n,
      (dispatch evaluator child).Runs t (io (payload expr body) env out)
        (io [] env (((List.range n).flatMap emit).reverse ++ out)) := by
  let f : Frame := {row := payload expr body,env := env,out := out}
  let f₁ : Frame := {f with row := body, limit := expr}
  let f₂ : Frame := {f₁ with limit := n.bits}
  let newOut := ((List.range n).flatMap emit).reverse ++ out
  let f₃ := baseFrame body env newOut n 0
  obtain ⟨a,ha,ra⟩ := Fragment.split_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .limit)
    (by simp) f.store expr body rfl rfl
  rw [Frame.update_store,Frame.update_store] at ra
  have rb : (evaluator.mount limitPorts).Runs e f₁.store f₂.store := by
    apply evaluator.runs_mount limitPorts_inj he
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · rintro (j|j) hj <;> cases j <;> first | rfl | exact (hj .row rfl).elim
  obtain ⟨b,hb,rc⟩ := loopBound_run (src := (Sum.inr Aux.limit : Ports)) (dst := .inr .remaining)
    (by simp) f₂.store n rfl rfl
  rw [Frame.update_store,Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := sweep_run child body env out emit cost 0 n (fun j _ hj => hc j (by omega))
  rw [emittedRange_zero, Nat.zero_add] at rd
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .index) f₃.store
  rw [Frame.update_store] at rg
  obtain ⟨k,hk,rk⟩ := Fragment.erase_run (.inl .row) (baseFrame body env newOut 0 0).store
  rw [Frame.update_store] at rk
  refine ⟨a+(e+(b+(d+(g+k)))), ?_, ?_⟩
  · change g ≤ 2*(2*n.bits.length+1) at hg
    change k ≤ 2*(2*body.length+1) at hk
    unfold overheadDispatch; omega
  · have hi : f.store = Sum.elim (io (payload expr body) env out) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    have ho : ((baseFrame body env newOut 0 0).set (.inl .row) []).store =
        Sum.elim (io [] env newOut) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    rw [hi] at ra
    rw [ho] at rk
    apply Fragment.runs_hide
    exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ rg rk))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private theorem reverseOnto_run {K : Type} [DecidableEq K] {src dst : K} (hd : src ≠ dst)
    (s : Stacks K) :
    ∃ t ≤ 4*(s src).length+2, (reverseOnto src dst).Runs t s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_reverse hd s)
  exact ⟨t, by omega, Fragment.runs_plain hr⟩

/-- The time for a literal instruction depends only on the number of bits emitted. -/
theorem fixedLeaf_run (bits env out : List Bool) :
    ∃ t ≤ 4*bits.length+2, fixedLeaf.Runs t (io bits env out) (io [] env (bits.reverse ++ out)) := by
  obtain ⟨t, ht, hr⟩ := reverseOnto_run (src := IO.row) (dst := IO.out) (by decide) (io bits env out)
  refine ⟨t, ht, ?_⟩
  unfold fixedLeaf
  convert hr using 1
  funext j
  cases j <;> simp [io]

private theorem setRow_C197 (r e o c x : List Bool) :
    Function.update (state r e o c) rowPort x = state x e o c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, rowPort]
  · simp [state, rowPort]

private theorem setCount (r e o c x : List Bool) :
    Function.update (state r e o c) countPort x = state r e o x := by
  funext i
  rcases i with j | ⟨⟩ <;> simp [state, countPort]

private theorem setOut (r e o c x : List Bool) :
    Function.update (state r e o c) outPort x = state r e x c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, outPort]
  · simp [state, outPort]

private theorem pushOut_run (b : Bool) (r e o c : List Bool) :
    (pushOut b).Runs 1 (state r e o c) (state r e (b::o) c) := by
  have h := Routine.runs_push outPort b (state r e o c)
  rw [setOut] at h
  exact Fragment.runs_plain h

private theorem readHeader_run (r e o c : List Bool) :
    readHeader.Runs 3 (state r e o c) (state r e (false::true::true::o) c) :=
  Fragment.runs_seq _ _ (pushOut_run true ..) (Fragment.runs_seq _ _ (pushOut_run true ..) (pushOut_run false ..))

private theorem emitRead_run (k : ℕ) (e o : List Bool) :
    ∃ t ≤ (7*k+8)*k.bits.length+4*k+9, emitRead.Runs t (io k.bits e o)
      (io [] e ((Op.read k).bits.reverse ++ o)) := by
  obtain ⟨a, ha, hdecode⟩ := loopBound_run (src := rowPort) (dst := countPort) (by decide)
    (state k.bits e o []) k rfl rfl
  rw [setRow_C197, setCount] at hdecode
  let tag := false :: true :: true :: o
  obtain ⟨b, hb, htransfer⟩ := reverseOnto_run (src := countPort) (dst := outPort) (by decide)
    (state [] e tag (List.replicate k true))
  rw [setCount, setOut] at htransfer
  change b ≤ 4*(List.replicate k true).length+2 at hb
  rw [List.length_replicate] at hb
  change (reverseOnto countPort outPort).Runs b _ (state [] e ((List.replicate k true).reverse ++ tag) []) at htransfer
  rw [List.reverse_replicate] at htransfer
  have hlast := pushOut_run false [] e (List.replicate k true ++ tag) []
  have eqBits : false :: (List.replicate k true ++ tag) = (Op.read k).bits.reverse ++ o := by
    simp [Op.bits, tag, List.append_assoc]
  rw [eqBits] at hlast
  refine ⟨a+(3+(b+1)), by omega, Fragment.runs_hide ?_⟩
  exact Fragment.runs_seq _ _ hdecode (Fragment.runs_seq _ _ (readHeader_run ..)
    (Fragment.runs_seq _ _ htransfer hlast))

/-- An indexed read pays for evaluating the address, decoding it to unary and
emitting that many markers. Its enclosing environment is preserved. -/
theorem readLeaf_run (evaluator : Fragment IO) (payload env out : List Bool) (k : ℕ) {te : ℕ}
    (he : evaluator.Runs te (io payload env out) (io k.bits env out)) :
    ∃ t ≤ te+(7*k+8)*k.bits.length+4*k+9, (readLeaf evaluator).Runs t
      (io payload env out) (io [] env ((Op.read k).bits.reverse ++ out)) := by
  obtain ⟨b, hb, hr⟩ := emitRead_run k env out
  exact ⟨te+b, by omega, Fragment.runs_seq _ _ he hr⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateProcedure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- All source derivations lower to native returning stack traces with exactly the original clock. -/
theorem lower_runs {p : Program K} {s u : Store K} {t : ℕ} (h : Runs p s u t) :
    (lower p).Runs t s u := by
  induction h with
  | skip s => exact Routine.runs_ret s
  | push s k b => exact Routine.runs_push k b s
  | seq _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact FiniteRoutine.Runs.followedBy ih₁ ih₂
  | cases_nil hs _ ih => exact Routine.runs_popCase_empty _ _ _ _ hs ih
  | cases_false hs _ ih => exact Routine.runs_popCase_false _ _ _ _ hs ih
  | cases_true hs _ ih => exact Routine.runs_popCase_true _ _ _ _ hs ih
  | @loop_nil k p q s hs => exact Routine.Runs.popLoop_empty k (fun _ => true) (lower p).body (lower q).body hs
  | @loop_false k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_false_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂
  | @loop_true k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_true_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- The private invocation executes the source trace and spends at most eight
steps per input and output symbol plus twelve boundary steps for the two moves. -/
theorem call_runs (p : Procedure ea eb f) (port : K) {x y : List Bool} {c : ℕ}
    (h : Runs p.program (singletonStore p.input x) (singletonStore p.output y) c)
    (s : Stacks K) (hs : s port = x) :
    ∃ t ≤ c+8*x.length+8*y.length+12, (call p port).Runs t s (Function.update s port y) := by
  let cleared := Function.update s port []
  let s₀ : Stacks (K ⊕ p.K) := Sum.elim s (fun _ => [])
  let s₁ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.input x)
  let s₂ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.output y)
  let s₃ : Stacks (K ⊕ p.K) := Sum.elim (Function.update s port y) (fun _ => [])
  obtain ⟨t₁,ht₁,h₁⟩ := Fragment.moveWord_run (src := Sum.inl port) (dst := Sum.inr p.input) (by simp) s₀ rfl
  have e₁ : Function.update (Function.update s₀ (.inl port) []) (.inr p.input) (s₀ (.inl port)) = s₁ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (s port) = _
    rw [Fragment.update_left,Fragment.update_right,hs]
    rfl
  rw [e₁] at h₁
  let body := Fragment.plain (lower p.program)
  have h₂ : (body.mount Sum.inr).Runs c s₁ s₂ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain (lower_runs h))
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₃,ht₃,h₃⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl port) (by simp) s₂
    (Function.update_self ..)
  have hy : s₂ (.inr p.output) = y := by
    change singletonStore p.output y p.output = y
    rw [singletonStore,Function.update_self]
  have e₃ : Function.update (Function.update s₂ (.inr p.output) []) (.inl port) (s₂ (.inr p.output)) = s₃ := by
    rw [hy]
    dsimp only [s₂,s₃,cleared,singletonStore]
    rw [Fragment.update_right, Function.update_idem, Function.update_eq_self, Fragment.update_left, Function.update_idem]
  rw [e₃] at h₃
  refine ⟨t₁+(c+t₃), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁ (Fragment.runs_seq _ _ h₂ h₃))⟩
  change t₁ ≤ 2*(4*(s port).length+3) at ht₁
  rw [hs] at ht₁
  rw [hy] at ht₃
  omega

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

private theorem extend_stops {Q : Type} {k : ℕ} (P : Table Q k)
    {fuel more : ℕ} {q : Q} {t : Fin k → Track} (h : TeamPrivateValue.Stops P fuel q t)
    (le : fuel ≤ more) : TeamPrivateValue.Stops P more q t ∧ paths P more q t = paths P fuel q t := by
  induction fuel generalizing more q t with
  | zero => exact h.elim
  | succ f ih =>
    cases more with
    | zero => omega
    | succ g =>
      have fg : f ≤ g := Nat.le_of_succ_le_succ le
      cases op : P q (heads t) with
      | halt a b => simp [TeamPrivateValue.Stops,paths,op]
      | one c =>
        have h' := ih (q := c.next) (t := c.apply t) (by simpa only [TeamPrivateValue.Stops,op] using h) fg
        simpa only [TeamPrivateValue.Stops,paths,op] using h'
      | two l r =>
        obtain ⟨hl,hr⟩ : TeamPrivateValue.Stops P f l.next (l.apply t) ∧ TeamPrivateValue.Stops P f r.next (r.apply t) :=
          by simpa only [TeamPrivateValue.Stops,op] using h
        obtain ⟨sl,vl⟩ := ih hl fg
        obtain ⟨sr,vr⟩ := ih hr fg
        simp only [TeamPrivateValue.Stops,paths,op,sl,sr,vl,vr,and_self]

/-- Native signed evaluation of a packed sparse descriptor. The decoder's budget
depends only on the words read from the burst. Generator work, the private reverse
sweep and the signed instruction stream are charged against the native clock. -/
theorem packed_value {w : ℕ} (generate : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (expand : generate.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1) + CellMacro.budget ops) ≤ n^25) :
    let table := trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate)
    let startTracks := inputTracks generate (CompactFrame.pack w payload)
    TeamPrivateValue.Stops table (nativeClock n) (entry generate) startTracks ∧
      paths table (nativeClock n) (entry generate) startTracks = CellMacro.value ops ⟨true,false⟩ [] := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend generate
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have r := prefix_run (CompactFrame.decode IO.env IO.row) generate parsed expand
  have lim : a + (genCost + (2*(CellMacro.stream ops).length+1)) + CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock
    omega
  have stack := stack_value prep wire ops r lim
  let nativeInput := input (none : Option Bool) some (tapePorts generate (.inl .env)) wire
  have bank : CellMacro.StackTape.values (tapePorts generate) nativeInput = prep.bank (io [] wire []) := by
    rw [CellMacro.StackTape.values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have sim := CellMacro.StackTape.simulation (tapePorts generate) (program prep) (negative prep)
    (stackClock n) (.inl prep.body.body.entry) nativeInput
  rw [bank] at sim
  have small := (TeamPrivateValue.track_stops_iff CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).2 (sim.1.2 stack.1)
  have extend := extend_stops _ small (show 2*stackClock n ≤ nativeClock n from (Nat.mul_div_le ..).trans (Nat.le_succ _))
  exact ⟨extend.1, extend.2.trans ((track_paths CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).trans
      (sim.2.trans stack.2))⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape CellDispatch

/-- The local signed multiplicity uses only the compact burst and equals its generated
private instruction value. No expanded instruction stream is supplied in the burst. -/
theorem sum_choices_packed {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {cost : ℕ}
    (compiled : gen.Runs cost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2*(3*((CompactFrame.pack w payload).length*w)+cost+
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) :
    ∑ o ∈ choices gen n (CompactFrame.pack w payload), o.2.value = CellMacro.value ops ⟨true,false⟩ [] :=
  (TeamPrivateCall.sum_outcomes ..).trans (packed_value gen n hw payload ops compiled time).2

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes needed to add two scoped scratch-management loops. -/
theorem mass_localFlags (len : ℕ) (s : Stmt) : (localFlags len s).mass = 12 + s.mass := by
  simp [localFlags, Stmt.mass, NatExpr.mass]; omega

/-- A record's generator uses only the bounded static template above. -/
theorem recordGuard_mass_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).mass ≤ r.guardMassBound := by
  cases r with
  | zero c l p =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).not
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 11 := rfl
    omega
  | equal c l p q =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 45 := rfl
    omega
  | profile c p w hist routes =>
    rw [recordGuard, profileRow, mass_localFlags]
    exact Nat.add_le_add_left (Profile.profileGen_mass_le ..) _
  | box id base copies stride =>
    change 3 ≤ 1024
    decide

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The numeric iteration counts do not multiply the syntax of a wiring row. -/
theorem Directory.recordGuards_mass_le (D : Directory) : D.recordGuards.mass ≤ D.recordMass := by
  rw [recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _

/-- Scoping temporary guesses adds only the count of allocated flags to the numeric fields. -/
theorem field_localFlags (len : ℕ) (s : Stmt) :
    (localFlags len s).field = max len s.field := by
  simp [localFlags, Stmt.field, NatExpr.field, max_comm]

private theorem portFields {M B : ℕ} {p : Port} (hp : Profile.PortBound M p)
    (hM : M ≤ B) (hB : 1 ≤ B) : (p.expr (.index 1) (.index 0)).field ≤ B := by
  rcases hp with ⟨hb,hc,hl⟩
  simp only [Port.expr, NatExpr.field, max_le_iff]
  omega

/-- The largest wiring literal comes either from a bounded public port or from the
locally allocated prefix rectangle for a histogram. -/
theorem recordGuard_field_le (boxes : List (List Factor)) (r : Record) {M : ℕ}
    (hr : r.GuardBound M) : (recordGuard boxes r).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3+1
  have hB : M+10 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  change _ ≤ B
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · exact portFields hp (by omega) (by omega)
    · change 2 ≤ B; omega
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · rw [Term.fields_equal]
      exact ⟨portFields hp (by omega) (by omega), portFields hq (by omega) (by omega)⟩
    · change 9 ≤ B; omega
  | box id base c stride => exact Nat.zero_le _
  | profile c p w hist routes =>
    obtain ⟨hc,hw,hh,_,hs,hr⟩ := hr
    have hn : Profile.auxSize c hist.length ≤ (M+1)^3 := by
      change hist.length*((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    rw [recordGuard,profileRow,field_localFlags]
    apply max_le (hn.trans ?_) (Profile.profileGen_field_le (Nat.zero_le _) hn hc hw hh hs hr)
    nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- All wiring rows obey a common cubic literal bound. -/
theorem Directory.recordGuards_field_le (D : Directory) {M : ℕ} (h : ∀ r ∈ D.records, r.GuardBound M) :
    D.recordGuards.field ≤ 100*(M+2)^3+1 := by
  apply field_sequence_le
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact recordGuard_field_le _ _ (h _ hr)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRowsCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

/-- The one-hot rectangle and its copy loops remain symbolic; a subtotal row has one
static box scan plus a linear number of nodes in the binary output width. -/
theorem row_mass_le (D : Directory) (id : ℕ) (bits : List ℕ) {S : ℕ}
    (h : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    (row D id bits).mass ≤ S + 999*(bits.length+1) := by
  rw [row,mass_localFlags]
  have hi := Prefix.initGen_mass_le 0 D.visitCount
  have hf := finishCount_mass_le 0 ((D.visitCount+1)^2) D.visitCount bits
  simp only [checker,Stmt.mass,← pow_two]
  omega

private theorem init_field {cap B : ℕ} (hc : cap+1 ≤ B) (hB : 2 ≤ B) :
    (Prefix.initGen 0 cap).field ≤ B := by
  let t := Prefix.flagTerm 0 cap (.lit 0) (.index 0)
  have h : t.Fields B := by simp [t,Prefix.flagTerm,Term.Fields,NatExpr.field,hc]
  change max (cap+1) (max (max 0 0) (max t.guard.field t.not.guard.field)) ≤ B
  apply max_le hc (max_le (by simp) ?_)
  exact max_le (Term.guard_field_le _ h (by change 1 ≤ B; omega)) (Term.guard_field_le _ h hB)

/-- Field widths for a single subtotal scan, including the quadratic flag offset. -/
theorem row_field_le (D : Directory) (id : ℕ) (bits : List ℕ) {M : ℕ}
    (hc : D.visitCount ≤ M) (hb : bits.length ≤ M) (ha : ∀ a ∈ bits, a ≤ M)
    (hscan : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤ 10000*(M+2)^3) :
    (row D id bits).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hdim : 16*M+20+(M+1)^2 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have haux : (D.visitCount+1)^2 ≤ (M+1)^2 := by gcongr
  rw [row,field_localFlags]
  simp only [checker,Stmt.field,← pow_two]
  apply max_le (haux.trans (by omega)) (max_le (init_field (by omega) (by omega)) (max_le hscan ?_))
  exact finishCount_field_le 0 _ _ _ (Nat.zero_le _) (by omega) (fun a h => by have := ha a h; omega) (by omega)

end Gadget

private theorem sum_zip_le {α : Type} (xs : List α) (f : α × ℕ → ℕ) (w : α → ℕ)
    (S : ℕ) (h : ∀ z ∈ xs.zipIdx, f z ≤ S + 999*(w z.1+1)) :
    (xs.zipIdx.map f).sum ≤ xs.length*S + 999*((xs.map w).sum + xs.length) := by
  have hh (ys : List (α × ℕ)) (hf : ∀ z ∈ ys, f z ≤ S+999*(w z.1+1)) :
      (ys.map f).sum ≤ ys.length*S + 999*((ys.map (w ∘ Prod.fst)).sum + ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := hf y List.mem_cons_self
      have h₂ := ih (fun z hz => hf z (.tail _ hz))
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons]
      rw [Nat.succ_mul ys.length S]
      omega
  have eq : xs.zipIdx.map (w ∘ Prod.fst) = xs.map w := by rw [← List.map_map,List.zipIdx_map_fst]
  simpa only [List.length_zipIdx,eq] using hh _ h

/-- Each ID incurs one static scan; the final comparisons also account for the
sum of the named report widths, without padding them to the maximum width. -/
theorem Directory.subtotalGuards_mass_le (D : Directory) (S : ℕ)
    (h : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    D.subtotalGuards.mass ≤ D.reportedCounts.length*S + 1000*(D.reportWidth + D.reportedCounts.length+1) := by
  rw [subtotalGuards,mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  have bound := sum_zip_le D.reportedCounts (fun z => (Gadget.row D z.2 z.1).mass) List.length S
    (fun z _ => Gadget.row_mass_le D z.2 z.1 (h z.2))
  change _ ≤ _ + 1000*((D.reportedCounts.map List.length).sum + D.reportedCounts.length+1)
  exact (Nat.add_le_add_right (Nat.add_le_add_left bound _) _).trans (by omega)

/-- All report rows use the same numeric scale as their one-copy factor scans. -/
theorem Directory.subtotalGuards_field_le (D : Directory) {M : ℕ} (hc : D.visitCount ≤ M)
    (hb : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M)
    (hscan : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤
      10000*(M+2)^3) : D.subtotalGuards.field ≤ 10000*(M+2)^3 := by
  apply field_sequence_le
  intro t ht
  obtain ⟨⟨bits,id⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,ha⟩ := hb bits (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  exact Gadget.row_field_le _ _ _ hc hl ha (hscan id)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPacketSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

private theorem updateSpare (r e o z v : List Bool) : Function.update (bank r e o z) scratch v =
    bank r e o v := by funext k; cases k <;> simp [scratch,bank]
private theorem updateOut (r e o z v : List Bool) : Function.update (bank r e o z) out v =
    bank r e v z := by
  funext k; cases k with
  | inr u => simp [out,bank]
  | inl j => cases j <;> simp [out,bank,io]

private theorem emitBit_run (b : Bool) (r e o z : List Bool) :
    (emitBit b).Runs 2 (bank r e o z) (bank r e (b::false::o) z) := by
  have h := Routine.runs_push out false (bank r e o z)
  rw [updateOut] at h
  have h' := Routine.runs_push out b (bank r e (false::o) z)
  rw [updateOut] at h'
  exact h.followedBy h'

private theorem emit_run (r e : List Bool) (z o : List Bool) :
    emitLiterals.Runs (3*z.length+1) (bank r e o z)
      (bank r e ((stream (z.map Op.literal)).reverse ++ o) []) := by
  induction z generalizing o with
  | nil => exact Routine.Runs.popLoop_empty scratch (fun _ => true) (emitBit false) (emitBit true) rfl
  | cons b z ih =>
    have h : (stream ((b::z).map Op.literal)).reverse ++ o =
        (stream (z.map Op.literal)).reverse ++ b::false::o := by
      simp [stream,Op.bits,List.append_assoc]
    rw [h,show 3*(b::z).length+1 = 1+2+(3*z.length+1) by simp; omega]
    apply Routine.Runs.popLoop_continue scratch (fun _ => true) (emitBit false) (emitBit true) (b := b) (hstack := rfl) (hrep := rfl) _ (ih _)
    rw [updateSpare]
    cases b <;> exact emitBit_run _ _ _ _ _

/-- Seeding costs five private stack steps per real external bit plus two terminating pops. -/
theorem seed_run (ext description acc : List Bool) :
    seed.Runs (5*ext.length+2) (bank ext description acc [])
      (bank [] description ((stream (ext.reverse.map Op.literal)).reverse ++ acc) []) := by
  have rev := VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := row) (dst := scratch)
    (by decide) (bank ext description acc []) (bank [] description acc ext.reverse) rfl (by simp [bank,row,scratch,io])
    (by intro k a b; cases k with
        | inl j => cases j <;> simp_all [bank,row,io]
        | inr u => cases u; exact (b rfl).elim)
  have fill := emit_run [] description ext.reverse acc
  rw [List.length_reverse] at fill
  change (VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).Runs (2*ext.length+1) _ _ at rev
  rw [show 5*ext.length+2 = (2*ext.length+1)+(3*ext.length+1) by omega]
  exact Fragment.runs_plain (rev.followedBy fill)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

private theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAddressLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Sequencing arbitrarily many commands with bounded lexical indices preserves the bound. -/
theorem sequence_lexical_le (xs : List Stmt) {k : ℕ} (h : ∀ s ∈ xs, s.lexical ≤ k) :
    (sequence xs).lexical ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons s xs ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

private theorem header_length (e : NatExpr) :
    (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e)).length ≤ 10 + 2*e.field.size + e.lexical := by
  have hb (b : Bool) : (Coding.code b).length = 1 := rfl
  cases e <;> simp [OAI.Computability.BorderVNP.CellMacro.Address.fields, NatExpr.field, NatExpr.lexical, hb, ← Nat.size_eq_bits_len] <;> omega

private theorem bounds_children (e : NatExpr) :
    ((OAI.Computability.BorderVNP.CellMacro.Address.children e).1.field ≤ e.field ∧ (OAI.Computability.BorderVNP.CellMacro.Address.children e).1.lexical ≤ e.lexical) ∧
    ((OAI.Computability.BorderVNP.CellMacro.Address.children e).2.field ≤ e.field ∧ (OAI.Computability.BorderVNP.CellMacro.Address.children e).2.lexical ≤ e.lexical) := by
  cases e <;> simp [OAI.Computability.BorderVNP.CellMacro.Address.children, NatExpr.field, NatExpr.lexical]

private theorem pack_length_rec (d : ℕ) (e : NatExpr) (M J : ℕ) (he : e.field ≤ M) (hj : e.lexical ≤ J) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+M.size+J) := by
  have hu := (header_length e).trans (show 10+2*e.field.size+e.lexical ≤ 10+2*M.size+J by
    have := Nat.size_le_size he; omega)
  induction d generalizing e with
  | zero => change (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e)).length ≤ 64*(1+M.size+J); omega
  | succ d ih =>
    obtain ⟨⟨fl,jl⟩,fr,jr⟩ := bounds_children e
    have hl := ih (OAI.Computability.BorderVNP.CellMacro.Address.children e).1 (fl.trans he) (jl.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fl.trans he); omega))
    have hr := ih (OAI.Computability.BorderVNP.CellMacro.Address.children e).2 (fr.trans he) (jr.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fr.trans he); omega))
    change (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e, pack d (OAI.Computability.BorderVNP.CellMacro.Address.children e).1, pack d (OAI.Computability.BorderVNP.CellMacro.Address.children e).2)).length ≤ _
    simp only [prod_code_length] at hu
    simp only [prod_code_length, pow_succ (64 : ℕ) (d+1)]
    have hp : 1 ≤ 64^(d+1) := Nat.one_le_pow _ _ (by decide)
    have hbase := Nat.mul_le_mul_right (1+M.size+J) hp
    rw [Nat.one_mul] at hbase
    rw [Nat.mul_right_comm (64^(d+1)) 64 (1+M.size+J)]
    omega

/-- Fixed-depth encoding size is linear in the binary literal width and numerical
lexical index. Both children, including the zero padding at leaves, are accounted for. -/
theorem pack_length (d : ℕ) (e : NatExpr) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+e.field.size+e.lexical) :=
  pack_length_rec d e _ _ le_rfl le_rfl

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- Runtime counters change the expansion and costs, while the sparse description depends
only on the input generator. -/
theorem job_inputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).map Job.input = wire d s := by
  induction s generalizing env with
  | fixed o => cases o <;> rfl
  | seq a b iha ihb => simp [jobs,wire,iha,ihb]
  | _ => rfl

/-- The chronological concatenation of dynamic command outputs is the full emitted bytecode. -/
theorem job_outputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).flatMap Job.output = stream (s.expand env) := by
  induction s generalizing env with
  | fixed o => cases o <;> simp [jobs,readJob,fixedJob,stream,Stmt.expand,NatExpr.eval]
  | seq a b iha ihb => simp [jobs,Stmt.expand,iha,ihb,stream]
  | loop | ifEq => simp [jobs]
  | nil | read | bit => simp [jobs,readJob,Stmt.expand,stream]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

private theorem set_input (r e o z : List Bool) :
    Function.update (io r e o) .row z = io z e o := by funext i; cases i <;> simp [io]

private theorem zeroTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : lo.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_false (s := io (false::r) env out) rfl
  rwa [set_input]

private theorem oneTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : hi.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (true::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_true (s := io (true::r) env out) rfl
  rwa [set_input]

private theorem low {d h t : ℕ} {r env out emitted : List Bool}
    (hr : (leaves d).Runs t (io r env out) (io [] env emitted)) :
    (handler d h).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  cases h <;> exact zeroTag hr

private theorem scan_checked {d h : ℕ} {s : Stmt} {env : List ℕ} (acc : List Bool)
    (ok : ∀ j ∈ jobs (clocks d) d s env, checked d h env j) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env),
      (generate d h).Runs t (io (serialized d s) (Coding.code env) acc)
        (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ acc)) := by
  obtain ⟨t, ht, hr⟩ := scan_run (handler d h) Job.input Job.output Job.ticks (Coding.code env)
    (jobs (clocks d) d s env) acc ok
  rw [job_inputs, job_outputs] at hr
  exact ⟨t,ht,hr⟩

private theorem fixed_ok (d h : ℕ) (env : List ℕ) (o : Op) :
    checked d h env ⟨[false,false,false] ++ o.bits,o.bits,3+4*o.bits.length+2⟩ := by
  intro out
  obtain ⟨t,ht,hr⟩ := fixedLeaf_run o.bits (Coding.code env) out
  exact ⟨t+1+1+1, show t+1+1+1 ≤ 3+4*o.bits.length+2 by omega, low (zeroTag (zeroTag hr))⟩

private theorem read_ok (d h : ℕ) (a : NatExpr) (env : List ℕ) (ha : Address.depth a ≤ d) :
    ∀ j ∈ jobs (clocks d) d (.read a) env, checked d h env j := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  intro out
  obtain ⟨e,he,run⟩ := eval_run d a env out ha
  obtain ⟨t,ht,hr⟩ := readLeaf_run (eval d) (exprBits d a) (Coding.code env) out (a.eval env) run
  refine ⟨t+1+1+1, ?_, low (zeroTag (oneTag hr))⟩
  change t+1+1+1 ≤ 3+_+(7*(a.eval env)+8)*(a.eval env).bits.length+4*(a.eval env)+9
  change e ≤ (clocks d).expr a env at he
  omega

private theorem all_checked (d h : ℕ) (s : Stmt) (env : List ℕ) (hs : s.FitsDepth d h) :
    ∀ j ∈ jobs (clocks d) d s env, checked d h env j := by
  induction s generalizing h env with
  | nil => simp [jobs]
  | fixed o =>
    cases o with
    | read k => exact read_ok d h (.lit k) env (Nat.zero_le _)
    | literal b | guess | nand | guard | sign =>
      intro j hj; obtain rfl := List.mem_singleton.mp hj; exact fixed_ok d h env _
  | read a => exact read_ok d h a env hs
  | bit v i =>
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨t,ht,hr⟩ := bitLeaf_run d v i env acc hs.1 hs.2
    refine ⟨t+1+1, ?_, low (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).bit v i env
    change t ≤ (clocks d).bit v i env at ht
    omega
  | seq a b iha ihb =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact iha _ env hs.1 j h
    · exact ihb _ env hs.2 j h
  | loop a b ih =>
    obtain ⟨hh, ha, hb⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨e,he,evalRun⟩ := eval_run d a env acc ha
    let emit (i : ℕ) := stream (b.expand (i::env))
    let cost (i : ℕ) := scanCost (jobs (clocks d) d b (i::env))
    have child (i : ℕ) (_hi : i < a.eval env) (out : List Bool) :
        ∃ t ≤ cost i, (generate d h).Runs t (io (serialized d b) (codeWord i.bits ++ Coding.code env) out)
          (io [] (codeWord i.bits ++ Coding.code env) ((emit i).reverse ++ out)) :=
      scan_checked out (ih h (i::env) hb)
    obtain ⟨t,ht,hr⟩ := Loop.dispatch_run (eval d) (generate d h) (exprBits d a) (serialized d b)
      (Coding.code env) acc (a.eval env) emit cost evalRun child
    have hemit : (List.range (a.eval env)).flatMap emit = stream ((Stmt.loop a b).expand env) := by
      simp [Stmt.expand,emit,stream,List.flatMap_assoc]
    rw [hemit] at hr
    refine ⟨t+1+1, ?_, oneTag (zeroTag hr)⟩
    change t+1+1 ≤ 2+Loop.overheadDispatch (exprBits d a) (serialized d b) (a.eval env)+
      (clocks d).expr a env+Loop.sweepCost (serialized d b) (Coding.code env) cost 0 (a.eval env)
    change e ≤ (clocks d).expr a env at he
    omega
  | ifEq a b y n ihy ihn =>
    obtain ⟨hh, hd, hy, hn⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    let branch := Stmt.ifEq a b y n
    let answer := (stream (branch.expand env)).reverse ++ acc
    let c := if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env)
      else scanCost (jobs (clocks d) d n env)
    have choice : ∃ t ≤ c, (generate d h).Runs t
        (io (if a.eval env = b.eval env then serialized d y else serialized d n) (Coding.code env) acc)
        (io [] (Coding.code env) answer) := by
      by_cases eq : a.eval env = b.eval env
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_true] using
          scan_checked acc (ihy h env hy)
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_false] using
          scan_checked acc (ihn h env hn)
    obtain ⟨tc,htc,hc⟩ := choice
    obtain ⟨t,ht,hr⟩ := Branch.eval_dispatch d (generate d h) a b env (serialized d y)
      (serialized d n) acc answer hd hc
    refine ⟨t+1+1, ?_, oneTag (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).expr (difference a b) env+c+Branch.overhead _ _ _ _
    change t ≤ (clocks d).expr (difference a b) env+tc+Branch.overhead _ _ _ _ at ht
    dsimp only [exprBits]
    omega

/-- The actual fixed finite private generator expands every compact input satisfying its
declared syntax depths into exactly the required chronological instruction stream, within
the sum of the individual field, iteration, and command scan bounds. -/
theorem generate_run (d h : ℕ) (s : Stmt) (env : List ℕ) (out : List Bool) (hs : s.FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env), (generate d h).Runs t
      (io (serialized d s) (Coding.code env) out)
      (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ out)) :=
  scan_checked out (all_checked d h s env hs)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Every lexical word is framed separately, including a zero loop counter. -/
theorem env_length (env : List ℕ) (h U : ℕ) (he : env.length ≤ h) (hu : ∀ i ∈ env, i ≤ U) :
    (Coding.code env).length ≤ h*(2*U.size+1) := by
  apply (listCode_length_le Nat.bits env U.size ?_).trans (Nat.mul_le_mul_right _ he)
  intro i hi
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hu i hi)

private theorem argument_bounds {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (a b : NatExpr) (ha : a.field ≤ M) (hb : b.field ≤ M)
    (ja : a.lexical ≤ J) (jb : b.lexical ≤ J) :
    (Coding.code (Address.pack d a,env)).length+1 ≤ visitScale d h * visitWidth M U J ∧
      (Coding.code ((Address.pack d a,Address.pack d b),env)).length+1 ≤ visitScale d h * visitWidth M U J := by
  let W := visitWidth M U J
  have aB (e : NatExpr) (hf : e.field ≤ M) (hj : e.lexical ≤ J) :
      (Coding.code (Address.pack d e)).length ≤ 64^(d+1)*W :=
    (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by
      have := Nat.size_le_size hf; dsimp [W,visitWidth]; omega))
  have h₁ := aB a ha ja
  have h₂ := aB b hb jb
  have hs := (env_length env h U he hu).trans (Nat.mul_le_mul_left h (show 2*U.size+1 ≤ 3*W by
    dsimp [W,visitWidth]; omega))
  have Wpos : 1 ≤ W := by dsimp [W,visitWidth]; omega
  rw [← Nat.mul_assoc, Nat.mul_comm h 3, Nat.mul_assoc] at hs
  change _ ≤ (6*64^(d+1)+3*h+4)*W ∧ _ ≤ (6*64^(d+1)+3*h+4)*W
  simp only [prod_code_length,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem expr_value_le (d : ℕ) (e : NatExpr) (env : List ℕ) (hd : Address.depth e ≤ d) :
    (e.eval env).bits.length ≤ (clocks d).expr e env := by
  let p := (Address.machine d).choose
  have bound := p.size (Address.pack d e,env)
  rw [Address.eval_pack e env hd] at bound
  apply bound.trans
  change p.bound.eval _ ≤ (pairClock p).eval _
  simp only [pairClock,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_variable,TimeBound.eval_numeral]
  omega

/-- One visited expression has bounded input length, bounded clock, and a bounded binary result. -/
theorem expression_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (e : NatExpr) (hd : Address.depth e ≤ d) (hf : e.field ≤ M)
    (hj : e.lexical ≤ J) :
    (Coding.code (Address.pack d e,env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).expr e env ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (e.eval env).bits.length ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu e e hf hf hj hj).1
  have cost := (evalClock d).monotone input
  have value := expr_value_le d e env hd
  change _ ≤ (evalClock d).eval _ at value
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

/-- Extracting a bit pays for the packed pair of addresses and the shared lexical environment. -/
theorem bit_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (v i : NatExpr) (hv : v.field ≤ M) (hi : i.field ≤ M)
    (jv : v.lexical ≤ J) (ji : i.lexical ≤ J) :
    (Coding.code ((Address.pack d v,Address.pack d i),env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).bit v i env ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu v i hv hi jv ji).2
  have cost := (bitClock d).monotone input
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSerializedLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

private theorem single_length (w : List Bool) : (records [w]).length = 2*w.length+2 := by
  simp [records, codeWord_length, Nat.add_assoc]

private theorem bounded_expr (d M J : ℕ) (e : NatExpr) (hm : e.field ≤ M) (hj : e.lexical ≤ J) :
    (exprBits d e).length ≤ 64^(d+1)*(1+M.size+J) :=
  (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by have := Nat.size_le_size hm; omega))

private theorem bounded_stream (d M J : ℕ) (s : Stmt) (h : ℕ)
    (fit : s.FitsDepth d h) (hf : s.field ≤ M) (hj : s.lexical ≤ J) :
    (serialized d s).length ≤ (16^(h+1)*(64^(d+1)*(1+M.size+J)))*s.mass := by
  let B := 64^(d+1)*(1+M.size+J)
  have hB : 2 ≤ B := by
    have hpow : 64^1 ≤ 64^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show 2 ≤ 64^(d+1) by norm_num at hpow; omega) (show 1 ≤ 1+M.size+J by omega)
    simpa [B] using this
  have hframe (k : ℕ) : 16*B ≤ 16^(k+1)*B := by
    have hh : 16^1 ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul_right B (by simpa using hh)
  have addr (e : NatExpr) (hm : e.field ≤ M) (he : e.lexical ≤ J) : (exprBits d e).length ≤ B :=
    bounded_expr d M J e hm he
  change (serialized d s).length ≤ (16^(h+1)*B)*s.mass
  induction s generalizing h with
  | nil => simp [serialized,wire,records,Stmt.mass]
  | fixed op =>
    cases op <;> simp only [serialized, wire, Stmt.mass, single_length, List.length_append,
      List.length_cons, List.length_nil, Op.bits, Nat.mul_one] at *
    case read k =>
      have := addr (.lit k) hf (Nat.zero_le _)
      have := hframe h
      omega
    all_goals have := hframe h; omega
  | read e =>
    have := addr e hf hj
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one]
    omega
  | bit a b =>
    have ha := addr a (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := addr b (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one, prod_code_length]
    unfold exprBits at ha hb
    omega
  | seq a b ia ib =>
    have ha := ia h fit.1 (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := ib h fit.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    simp only [serialized, wire, records_append, List.length_append, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have ha := addr e (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
      have hs := ih h fit.2.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, Loop.payload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ⊢
      omega
  | ifEq a b s t ihs iht =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have hab := addr (difference a b) (by rw [difference_field]; exact (max_le_iff.mp hf).1)
        (by rw [difference_lexical]; exact (max_le_iff.mp hj).1)
      have hs := ihs h fit.2.2.1 (max_le_iff.mp (max_le_iff.mp hf).2).1
        (max_le_iff.mp (max_le_iff.mp hj).2).1
      have ht := iht h fit.2.2.2 (max_le_iff.mp (max_le_iff.mp hf).2).2
        (max_le_iff.mp (max_le_iff.mp hj).2).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, branchPayload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ht ⊢
      omega

/-- Binary size of the entire compact record stream used by the actual finite dispatcher. -/
theorem serialized_length (d h : ℕ) (s : Stmt) (fit : s.FitsDepth d h) :
    (serialized d s).length ≤ (16^(h+1)*64^(d+1))*s.mass*(1+s.field.size+s.lexical) := by
  have H := bounded_stream d s.field s.lexical s h fit le_rfl le_rfl
  convert H using 1
  ring

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A disjunction uses precisely the counters available to its components. -/
theorem Term.any_lexical_le («as» : List Term) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) : (Term.any «as»).lexical ≤ k := by
  induction «as» with
  | nil => exact Nat.zero_le _
  | cons a «as» ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

/-- Entering one additional loop raises referenced indices by at most one. -/
theorem NatExpr.weaken_lexical_le (a : NatExpr) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a <;> simp only [weaken,lexical,max_le_iff] <;> omega

theorem Term.weaken_lexical_le (a : Term) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a with
  | lit _ => exact Nat.zero_le _
  | wire a => exact a.weaken_lexical_le
  | paramBit a b =>
    simp only [weaken,lexical,max_le_iff]
    have := a.weaken_lexical_le; have := b.weaken_lexical_le; omega
  | not _ ih => exact ih
  | and a b iha ihb | or a b iha ihb => simp only [weaken,lexical,max_le_iff]; omega

/-- A word equality against a static number mentions only its bit-address counters. -/
theorem wordIs_lexical_le («as» : List NatExpr) (j : ℕ) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) :
    (wordIs «as» j).lexical ≤ k := by
  induction «as» generalizing j with
  | nil => exact Nat.zero_le _
  | cons a «as» ih =>
    simp only [wordIs,Term.equal_lexical,Term.lexical,max_zero,max_le_iff]
    exact ⟨h _ List.mem_cons_self, ih _ (fun t ht => h _ (.tail _ ht))⟩

namespace Prefix

/-- One row check embeds the caller's copy expression and predicate under a single fresh candidate loop. -/
theorem stepGen_lexical_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).lexical ≤ max i.lexical m.lexical + 1 := by
  simp only [stepGen,Stmt.lexical,NatExpr.lexical,Term.guard_lexical, rowTest,Term.equal_lexical,
    Term.lexical,flagTerm_lexical,zero_max,max_zero,max_le_iff]
  have := i.weaken_lexical_le
  have := m.weaken_lexical_le
  omega

/-- A complete prefix table only needs one index beyond those used by its match expression. -/
theorem generator_lexical_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).lexical ≤ (m (.index 0)).lexical+1 := by
  simpa [generator,Stmt.lexical,NatExpr.lexical] using stepGen_lexical_le base cap (.index 0) (m (.index 0))

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem row_lexical {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool)
    (rs : List α) : (rowTest (tableWires off ws) p rs).lexical ≤ off.lexical := by
  apply Term.any_lexical_le
  intro t ht
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  simp [NatExpr.lexical]

/-- A gadget selector references only counters in its supplied offset. -/
theorem factorSelect_lexical_le (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).lexical ≤ off.lexical := by
  cases f with
  | gadget ws rs => exact row_lexical off ws (fun x => decide (x = id)) rs
  | _ => exact Nat.zero_le _

private theorem pass_lexical (off copy : NatExpr) (f : Factor) :
    (factorPass off copy f).lexical ≤ max off.lexical copy.lexical := by
  cases f with
  | truth w r => exact (row_lexical off w id r).trans (le_max_left ..)
  | sign w r | gadget w r => exact (row_lexical off w (fun _ => true) r).trans (le_max_left ..)
  | unary w p => simp [factorPass, Term.lexical, NatExpr.lexical]

private theorem sign_lexical (off : NatExpr) (f : Factor) : (factorSign off f).lexical ≤ off.lexical := by
  cases f with
  | sign w r => exact row_lexical off w id r
  | _ => exact Nat.zero_le _

private theorem range_lexical (off : NatExpr) (limit : ℕ) (f : Factor) : (rangeTerm limit off f).lexical ≤ off.lexical := by
  cases f with
  | gadget w r => exact row_lexical off w (fun x => decide (limit ≤ x)) r
  | _ => exact Nat.zero_le _

private theorem fragment_lexical (b : BoxBlock) (start : ℕ) (body : FactorBody) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (b.fragment start body).lexical ≤ K := by
  refine max_le (Nat.zero_le _) (sequence_lexical_le _ ?_)
  intro s hs
  obtain ⟨fj,_,rfl⟩ := List.mem_map.mp hs
  exact h _ _ _ _ rfl rfl rfl

/-- Each sparse box introduces only the innermost copy counter. All three
arguments passed to the body have lexical index zero, irrespective of its copy stride. -/
theorem sweep_lexical_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (sweep body bs start).lexical ≤ K := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih => exact max_le (fragment_lexical b start body h) (ih _)

/-- The complete factor scan fits the directory interpreter's lexical-index bound. -/
theorem factorSweep_lexical_le (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f _ off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a,NatExpr.lexical,hoff]
  have hp := pass_lexical a i (f.shift aux)
  have hs := sign_lexical a (f.shift aux)
  change max (factorPass a i (f.shift aux)).guard.lexical (factorSign a (f.shift aux)).sign.lexical ≤ 2
  simp only [Term.guard_lexical, Term.sign_lexical, max_le_iff]
  omega

/-- All range checks fit the same lexical-index bound. -/
theorem Directory.rangeGuard_lexical_le (D : Directory) : D.rangeGuard.lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off i _ hoff _
  rw [Term.guard_lexical]
  exact (range_lexical off _ f).trans (by omega)

/-- The prefix count steps add only the candidate counter under the box-copy counter. -/
theorem Gadget.steps_lexical_le (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off _ hj hoff _
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a, NatExpr.lexical, hoff]
  have hs := factorSelect_lexical_le a id (f.shift aux)
  exact (Prefix.stepGen_lexical_le 0 cap j (factorSelect a id (f.shift aux))).trans (by omega)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- A static term match reads lanes of the given symbolic copy only. -/
theorem selectTerm_lexical_le (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).lexical ≤ i.lexical := by
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,NatExpr.lexical]

private theorem rangeGen_lexical_le (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).lexical ≤ 0 := by
  simp only [rangeGen,Stmt.lexical,NatExpr.lexical,zero_max,Term.guard_lexical]
  apply Term.any_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact selectTerm_lexical_le ..

private theorem termGen_lexical_le (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).lexical ≤ 1 := by
  apply max_le
  · have h := generator_lexical_le (termBase base copies t) copies copies (selectTerm off s w t)
    have h₁ := selectTerm_lexical_le off s w t (.index 0)
    change _ ≤ 0 at h₁
    omega
  · rw [Term.guard_lexical]
    split <;> simp [Term.lexical,NatExpr.lexical]

private theorem routeGen_lexical_le (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).lexical ≤ 2 := by
  simp only [routeGen,Stmt.lexical,Term.guard_lexical,Term.lexical,NatExpr.lexical,zero_max,
    laneTest,Term.implies_lexical,Term.equal_lexical,flagTerm_lexical,portExpr,Port.expr_lexical,max_le_iff]
  have h := selectTerm_lexical_le off s w r.term (.index 2)
  change _ ≤ 2 at h
  omega

/-- The deepest three-loop route reads copy index 2, candidate index 1, and lane
index 0. All other profile checks stay within this same absolute index bound. -/
theorem profileGen_lexical_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).lexical ≤ 2 := by
  apply max_le ((rangeGen_lexical_le ..).trans (by decide))
  apply max_le <;> apply sequence_lexical_le <;> intro a ha <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  · exact (termGen_lexical_le ..).trans (by decide)
  · exact routeGen_lexical_le ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExternalBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

/-- The actual expansion emits one chronological literal instruction per specified bit. -/
theorem expand_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (pushLiterals bits s).expand env = bits.map Op.literal ++ s.expand env := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.expand,ih]

private theorem value_literal_stack (bits : List Bool) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (bits.map Op.literal ++ ops) f bank = value ops f (bits.reverse ++ bank) := by
  induction bits generalizing bank with
  | nil => rfl
  | cons b bits ih => simp [value, Op.effect, ih]

/-- The literal records reconstruct the specified bank without changing either Boolean flag. -/
theorem value_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) (f : Flags) :
    value ((withExternal external s).expand env) f [] = value (s.expand env) f external := by
  rw [withExternal,expand_push,value_literal_stack,List.reverse_reverse,List.append_nil]

/-- The actual seeded sparse cell computes the sum over its private assignments, retaining
the exact supplied boundary values at their original offsets. -/
theorem value_external_directory (D : Directory) (privateWires : ℕ) (external : List Bool) (env : List ℕ) :
    value ((withExternal external (D.program privateWires)).expand env) ⟨true,false⟩ [] =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  rw [value_withExternal, D.value_program]

private theorem byte_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((pushLiterals bits s).expand env)).length =
        2*bits.length + (stream (s.expand env)).length ∧
      budget ((pushLiterals bits s).expand env) = 3*bits.length + budget (s.expand env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    obtain ⟨x,y⟩ := ih
    change ((Op.literal b).bits ++ stream ((pushLiterals bits s).expand env)).length = _ ∧
      (3+(((pushLiterals bits s).expand env).map Op.ticks).sum)+2 = _
    rw [List.length_append, show (Op.literal b).bits.length = 2 from rfl, List.length_cons]
    change (((pushLiterals bits s).expand env).map Op.ticks).sum+2 = _ at y
    omega

/-- Two emitted bits and three interpreter ticks suffice for each supplied external bit. -/
theorem byteCosts_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((withExternal external s).expand env)).length =
        2*external.length + (stream (s.expand env)).length ∧
      budget ((withExternal external s).expand env) = 3*external.length + budget (s.expand env) := by
  simpa only [withExternal, List.length_reverse] using byte_push external.reverse s env

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes in the complete validator, including private-wire guessing, all
public wiring guards, the signed factor checks, and all reported subtotal checks. -/
theorem Directory.program_mass_le (D : Directory) (p : ℕ) :
    (D.program p).mass ≤ D.recordMass + D.boxMass + D.gadgetMass + 10 := by
  have hf : (sweep (factorBody 0) D.blocks 0).mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ idx off copy _ ho hi => factorBody_mass_le 0 f idx off copy ho hi)
  have hr : D.rangeGuard.mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ _ off _ _ ho _ => rangeBody_mass_le D.reportedCounts.length f off ho)
  have ht := D.subtotalGuards_mass_le D.boxMass (fun id => sweep_mass_le _ _ _ _
    (fun _ _ f _ idx off copy hj ho _ => Gadget.stepBody_mass_le _ _ id f idx off copy hj ho))
  have hp := D.recordGuards_mass_le
  simp only [program,checkAssignment,countGuards,Stmt.mass,NatExpr.mass,gadgetMass]
  rw [Nat.succ_mul D.reportedCounts.length D.boxMass]
  omega

/-- Each literal in the complete generator is polynomially bounded by the physical
directory parameters, including fields introduced by the private flag rectangles. -/
theorem Directory.program_field_le (D : Directory) (p : ℕ) {M : ℕ} (h : D.CompactFields p M) :
    (D.program p).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hM : M ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hbox := fun b hb => (h.boxes b hb).1
  have visit : 0+(D.blocks.map fun b => b.copies*b.factors.length).sum ≤ M := by simpa only [Nat.zero_add,Directory.visitCount] using h.visits
  have hf := sweep_field_le D.blocks (factorBody 0) 0 hM visit hbox
    (fun b hb f hf idx off copy _ ho hi => factorBody_field_le 0 f idx off copy ((h.boxes b hb).2 _ hf)
      (Nat.zero_le _) ho hi)
  have hr : D.rangeGuard.field ≤ B := sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf _ off _ _ ho _ => rangeBody_field_le D.reportedCounts.length f off ((h.boxes b hb).2 _ hf) ho)
  have ht := D.subtotalGuards_field_le h.visits h.reports (fun id => sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf idx off copy hj ho _ => Gadget.stepBody_field_le _ _ id f idx off copy ((h.boxes b hb).2 _ hf)
      h.visits (by gcongr; exact h.visits) hj ho))
  have hrec := D.recordGuards_field_le h.records
  have hsmall : 100*(M+2)^3+1 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  exact max_le (max_le (h.privateWires.trans hM) (Nat.zero_le _))
    (max_le (hrec.trans hsmall) (max_le hf (max_le hr ht)))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Compact directory fields bound all addresses of all expanded factor occurrences,
including copies of a repeated box and outer reported-use wires. -/
theorem Directory.CompactFields.boxBounds {D : Directory} {p M : ℕ} (h : D.CompactFields p M) :
    D.BoxBounds M (4*(M+1)^3) := by
  intro o ho
  rw [← D.blocks_visits] at ho
  obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨i,hi,ho'⟩ := List.mem_flatMap.mp ho
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho'
  obtain ⟨hbase,hstride,hcopies,_⟩ := (h.boxes b hb).1
  have hiM := (List.mem_range.mp hi).le.trans hcopies
  obtain ⟨ht,hf'⟩ := (h.boxes b hb).2 f hf
  refine ⟨ht,?_⟩
  have addr (x : ℕ) (hx : x ≤ M) : b.base + i*b.stride + x ≤ 4*(M+1)^3 := by
    calc
      _ ≤ M + M*M + M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs => exact fun w hw => addr w (hf' w hw)
  | unary w port =>
    obtain ⟨hw,hpb,hpc,_⟩ := hf'
    refine ⟨addr w hw,?_⟩
    calc
      _ = port.base + i*port.copyStride := by simp [Port.atBit]
      _ ≤ M + M*M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]

/-- Complete private binary instruction-stream length for the actual generated
program, in terms of the compact field, descriptor-count and subtotal-count bounds. -/
theorem Directory.program_work_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    work (D.program p) env ≤ 30000*(M+2)^10 := by
  let A := 4*(M+1)^3
  have hM : M ≤ A := by dsimp [A]; nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hguess : work (.loop (.lit p) (.fixed .guess)) env = 2*p := by
    simp [work_loop,NatExpr.eval,Op.bits,List.map_const',Nat.mul_comm]
  have hw := D.recordGuards_work_le env M h.records
  have hb := h.boxBounds
  have hf := factorSweep_work_le D 0 env hb
  have hrg := D.rangeGuard_work_le env hb
  have hs := D.subtotalGuards_work_polynomial env hb h.visits hg le_rfl (fun bits hbits =>
    ⟨(h.reports bits hbits).1, fun b hbit => ((h.reports bits hbits).2 b hbit).trans hM⟩)
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,work_seq,hguess]
  calc
    _ ≤ 2*M + (M*(16000*(M+2)^9) +
          (M*(2*guardCost A (factorNodeBound M)) + (M*guardCost A (factorNodeBound M) + 5000*(M+2)^8))) := by
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h.privateWires)
      apply Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ hr))
      apply Nat.add_le_add (by simpa [A] using hf.trans (Nat.mul_le_mul_right _ h.visits))
      exact Nat.add_le_add (hrg.trans (Nat.mul_le_mul_right _ h.visits)) hs
    _ ≤ _ := by
      dsimp [guardCost,factorNodeBound,A]
      nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5),
        Nat.zero_le (M^6),Nat.zero_le (M^7),Nat.zero_le (M^8),Nat.zero_le (M^9),Nat.zero_le (M^10)]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

private theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

private theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

private theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

private theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

private theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

private theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

private theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellScanCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

private theorem scan_single (j : Job) : scanCost [j] = 14*j.input.length+j.ticks+22 := by
  simp [scanCost]; omega

private theorem record_single (row : List Bool) : (records [row]).length = 2*row.length+2 := by
  simp [records,codeWord_length]

private theorem scan_append (xs ys : List Job) : scanCost (xs++ys) ≤ scanCost xs + scanCost ys := by
  simp [scanCost]; omega

private theorem loop_sweep_le (body env : List Bool) (cost weight : ℕ → ℕ) (B cap i n : ℕ)
    (hover : ∀ j, i ≤ j → j < i+n → 1 + Loop.overhead body env j ≤ B)
    (hchild : ∀ j, i ≤ j → j < i+n → cost j ≤ B*(cap+weight j)) :
    Loop.sweepCost body env cost i n ≤ 1+B*(n*(1+cap)+((List.range' i n).map weight).sum) := by
  induction n generalizing i with
  | zero => simp [Loop.sweepCost]
  | succ n ih =>
    have ho := hover i le_rfl (by omega)
    have hc := hchild i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hk => hover j (by omega) (by omega))
      (fun j hj hk => hchild j (by omega) (by omega))
    simp only [Loop.sweepCost, List.range'_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [Nat.mul_add,Nat.mul_one] at hc hh ⊢
    omega

private theorem read_cost (d : ℕ) (e : NatExpr) (env : List ℕ) (X : ℕ)
    (h₁ : ([false,false,true] ++ exprBits d e).length ≤ X)
    (h₂ : (clocks d).expr e env ≤ X) (h₃ : (e.eval env).bits.length ≤ X) (hX : 1 ≤ X) :
    scanCost (jobs (clocks d) d (.read e) env) ≤ 1000*X*(1+CellSparse.work (.read e) env) := by
  let n := e.eval env
  have hc := Nat.mul_le_mul_left (7*n+8) h₃
  have hx := Nat.mul_le_mul_left n hX
  change scanCost [OAI.Computability.BorderVNP.CellMacro.Generator.readJob _ _ _ _] ≤ _
  rw [scan_single]
  change 14*([false,false,true] ++ exprBits d e).length +
    (3+(clocks d).expr e env+(7*n+8)*n.bits.length+4*n+9)+22 ≤ _
  have hw : CellSparse.work (.read e) env = n+4 := by simp [CellSparse.work,stream,Stmt.expand,Op.bits,n]
  rw [hw]
  nlinarith only [h₁,h₂,hc,hx,hX]

private theorem fixed_cost (o : Op) (X : ℕ) (hX : 1 ≤ X)
    (hrow : ([false,false,false] ++ o.bits).length ≤ X) :
    scanCost [OAI.Computability.BorderVNP.CellMacro.Generator.fixedJob o] ≤ 1000*X := by
  rw [scan_single]
  change 14*([false,false,false] ++ o.bits).length+(3+4*o.bits.length+2)+22 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

private theorem loop_charge {expr body : List Bool} {k X costExpr : ℕ}
    (hin : ([true,false] ++ Loop.payload expr body).length ≤ X) (he : expr.length ≤ X)
    (hb : body.length ≤ X) (hk : k.bits.length ≤ X) (hc : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,false] ++ Loop.payload expr body).length +
      (2+Loop.overheadDispatch expr body k+costExpr)+22+1 ≤ 1000*X*(k+1) := by
  have hh := Nat.mul_le_mul_left (7*k+8) hk
  unfold Loop.overheadDispatch
  nlinarith only [hin,he,hb,hk,hc,hX,hh]

private theorem branch_charge {cond yes no : List Bool} {X vlen costExpr : ℕ}
    (hin : ([true,true] ++ branchPayload cond yes no).length ≤ X) (hc : cond.length ≤ X)
    (hy : yes.length ≤ X) (hn : no.length ≤ X) (hv : vlen ≤ X) (hcost : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,true] ++ branchPayload cond yes no).length + 2+costExpr+
      20*(cond.length+yes.length+no.length+vlen+3)+22 ≤ 1000*X := by omega

private theorem scan_bound {d H M J S : ℕ} (s : Stmt) (h : ℕ) (env : List ℕ)
    (fit : s.FitsDepth d h) (lit : s.LiteralLoops) (depthEnv : env.length+h ≤ H)
    (vals : ∀ i ∈ env, i ≤ M) (fields : s.field ≤ M) (lex : s.lexical ≤ J)
    (serial : (serialized d s).length ≤ S) :
    scanCost (jobs (clocks d) d s env) ≤
      1000*visitSize d H M J S * ((M+2)^h*s.mass + CellSparse.work s env) := by
  let X := visitSize d H M J S
  let B := 1000*X
  have hX : 1 ≤ X := by dsimp [X,visitSize]; omega
  have hS : S ≤ X := by dsimp [X,visitSize]; omega
  have hV : (visitClock d H).eval (visitWidth M M J) ≤ X := by dsimp [X,visitSize]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  change scanCost _ ≤ B*((M+2)^h*s.mass+CellSparse.work s env)
  induction s generalizing h env with
  | nil =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    change 1 ≤ B*((M+2)^h*1+0)
    simp only [Nat.mul_one,Nat.add_zero]
    exact one_le_mul_of_one_le_of_one_le hB hpow
  | fixed o =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    cases o with
    | read k =>
      have hrow : ([false,false,true] ++ exprBits d (.lit k)).length ≤ X := by
        simp only [serialized,wire,record_single] at serial; omega
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) fields (Nat.zero_le _)
      have hh := read_cost d (.lit k) env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
      change scanCost (jobs _ d (.read (.lit k)) env) ≤ _
      exact hh.trans (Nat.mul_le_mul_left _ (by change 1+CellSparse.work (.read (.lit k)) env ≤ (M+2)^h*1+CellSparse.work (.read (.lit k)) env; omega))
    | literal b | guess | nand | sign | guard =>
      apply (fixed_cost _ X hX ?_).trans
      · exact Nat.le_mul_of_pos_right B (by change 0 < (M+2)^h*1+_; omega)
      · simp only [serialized,wire,record_single] at serial; omega
  | read e =>
    have hrow : ([false,false,true] ++ exprBits d e).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    have hv := expression_visit (d := d) (h := H) (by omega) vals e fit fields lex
    have hh := read_cost d e env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_; omega)) _))
  | bit v i =>
    have hb := bit_visit (d := d) (h := H) (by omega) vals v i (max_le_iff.mp fields).1
      (max_le_iff.mp fields).2 (max_le_iff.mp lex).1 (max_le_iff.mp lex).2
    have hcost := hb.2.trans hV
    change scanCost [_] ≤ _
    rw [scan_single]
    have hrow : ([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    change 14*([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length+
      (2+(clocks d).bit v i env)+22 ≤ _
    have hbase : 1 ≤ (M+2)^h*(Stmt.bit v i).mass+CellSparse.work (.bit v i) env :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_+_; omega)).trans (Nat.le_add_right ..)
    apply le_trans _ (Nat.mul_le_mul_left B hbase)
    change _ ≤ 1000*X*1; rw [Nat.mul_one]; omega
  | seq a b ha hb =>
    have hs : (serialized d a).length+(serialized d b).length ≤ S := by
      simpa only [serialized,wire,records_append,List.length_append] using serial
    have h₁ := ha h env fit.1 lit.1 depthEnv vals (max_le_iff.mp fields).1 (max_le_iff.mp lex).1 (by omega)
    have h₂ := hb h env fit.2 lit.2 depthEnv vals (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 (by omega)
    apply (scan_append ..).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    simp only [Stmt.mass,work_seq,Nat.mul_add,Nat.mul_one]
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      obtain ⟨⟨k,rfl⟩,hchild⟩ := lit
      let expr := exprBits d (.lit k)
      let body := serialized d s
      have hs : (records [[true,false] ++ Loop.payload expr body]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,false] ++ Loop.payload expr body).length ≤ X := by omega
      simp only [Loop.payload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hsBody : body.length ≤ S := by omega
      have he : expr.length ≤ X := by omega
      have hk : k ≤ M := (max_le_iff.mp fields).1
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) hk (Nat.zero_le _)
      have hkbits : k.bits.length ≤ X := hv.2.2.trans hV
      have base := loop_charge hin he (hsBody.trans hS) hkbits (hv.2.1.trans hV) hX
      have hEnv : (Coding.code env).length ≤ X := (env_length env H M (by omega) vals).trans (by dsimp [X,visitSize]; omega)
      let cap := (M+2)^h*s.mass
      let weights := fun i => CellSparse.work s (i::env)
      have hsweep := loop_sweep_le body (Coding.code env)
        (fun i => scanCost (jobs (clocks d) d s (i::env))) weights B cap 0 k
        (fun j _ hj => by
          have hj' := Nat.size_le_size (show j ≤ k by omega)
          rw [← Nat.size_eq_bits_len j, ← Nat.size_eq_bits_len k] at hj'
          dsimp [Loop.overhead,B]; omega)
        (fun j _ hj => ih h (j::env) fit.2.2 hchild (by simp; omega)
          (by intro i hi; rcases List.mem_cons.mp hi with rfl|hh; omega; exact vals _ hh)
          (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 hsBody)
      rw [← List.range_eq_range'] at hsweep
      change scanCost [_] ≤ _
      rw [scan_single,work_loop]
      change 14*([true,false] ++ Loop.payload expr body).length+
        (2+Loop.overheadDispatch expr body k+(clocks d).expr (.lit k) env+
        Loop.sweepCost body (Coding.code env) _ 0 k)+22 ≤
        B*((M+2)^(h+1)*(1+1+s.mass)+((List.range k).map weights).sum)
      have room : k+1+k*(1+cap) ≤ (M+2)^(h+1)*(1+1+s.mass) := by
        have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hcap := Nat.mul_le_mul_right cap hk
        have hmul := Nat.mul_le_mul_left (M+2) hpow
        rw [pow_succ']; dsimp [cap] at hcap ⊢
        nlinarith only [hcap,hmul,hk]
      have htotal := Nat.mul_le_mul_left B (Nat.add_le_add_right room ((List.range k).map weights).sum)
      dsimp only [B] at base hsweep htotal ⊢
      simp only [Nat.mul_add,Nat.mul_one] at base hsweep htotal ⊢
      omega
  | ifEq a b y n iy ino =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      let e := difference a b
      let cond := exprBits d e
      let yes := serialized d y
      let no := serialized d n
      have hs : (records [[true,true] ++ branchPayload cond yes no]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,true] ++ branchPayload cond yes no).length ≤ X := by omega
      simp only [branchPayload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals e
        (by rw [show e = difference a b from rfl,depth_difference]; exact fit.2.1)
        (by rw [show e = difference a b from rfl,difference_field]; exact (max_le_iff.mp fields).1)
        (by rw [show e = difference a b from rfl,difference_lexical]; exact (max_le_iff.mp lex).1)
      have base := branch_charge hin (by omega) (by omega) (by omega) (hv.2.2.trans hV) (hv.2.1.trans hV) hX
      have h₁ := iy h env fit.2.2.1 lit.1 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).1
        (max_le_iff.mp (max_le_iff.mp lex).2).1 (show yes.length ≤ S by omega)
      have h₂ := ino h env fit.2.2.2 lit.2 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).2
        (max_le_iff.mp (max_le_iff.mp lex).2).2 (show no.length ≤ S by omega)
      have room (m : ℕ) (hm : m ≤ (Stmt.ifEq a b y n).mass-1) :
          1+(M+2)^h*m ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass := by
        have hp := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hmass : m+1 ≤ (Stmt.ifEq a b y n).mass := by simp only [Stmt.mass] at *; omega
        have hmul := Nat.mul_le_mul_left ((M+2)^h) hmass
        have hstep := Nat.mul_le_mul_right (Stmt.ifEq a b y n).mass
          (Nat.pow_le_pow_right (show 0 < M+2 by omega) (Nat.le_succ h))
        change (M+2)^h*(Stmt.ifEq a b y n).mass ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass at hstep
        simp only [Nat.mul_add,Nat.mul_one] at hmul
        omega
      change scanCost [_] ≤ _
      rw [scan_single]
      change 14*([true,true] ++ branchPayload cond yes no).length + (2+(clocks d).expr e env+
        (if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env) else scanCost (jobs (clocks d) d n env))+
        20*(cond.length+yes.length+no.length+(e.eval env).bits.length+3))+22 ≤ _
      by_cases hab : a.eval env = b.eval env
      · rw [ite_eq_left hab,show CellSparse.work (.ifEq a b y n) env = CellSparse.work y env by simp [CellSparse.work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room y.mass (by simp [Stmt.mass]; omega)) (CellSparse.work y env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₁ ⊢; omega
      · rw [ite_eq_right hab,show CellSparse.work (.ifEq a b y n) env = CellSparse.work n env by simp [CellSparse.work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room n.mass (by simp [Stmt.mass]; omega)) (CellSparse.work n env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₂ ⊢; omega

/-- The generator clock for a bounded-depth program with literal loop bounds. The descriptor
mass pays for repeated empty scans. The emitted stream pays for all unary read offsets. -/
theorem scanCost_le (s : Stmt) (d H : ℕ) (fit : s.FitsDepth d H) (lit : s.LiteralLoops) :
    scanCost (jobs (clocks d) d s []) ≤
      1000*visitSize d H s.field s.lexical (serialized d s).length *
        ((s.field+2)^H*s.mass + CellSparse.work s []) :=
  scan_bound s H [] fit lit (by simp) (by simp) le_rfl le_rfl le_rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem all_lexical (l : List Term) {bound : ℕ} (h : ∀ t ∈ l, t.lexical ≤ bound) :
    (Term.all l).lexical ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t ts ih => exact max_le (h t List.mem_cons_self) (ih (fun u hu => h u (.tail _ hu)))

/-- Scratch allocation and disposal contain only a binary bound and fixed opcodes. -/
theorem localFlags_lexical (len : ℕ) (s : Stmt) : (localFlags len s).lexical = s.lexical := by
  simp [localFlags, Stmt.lexical, NatExpr.lexical]

/-- Every public record uses at most three nested counter positions, indexed from zero. -/
theorem recordGuard_lexical_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).lexical ≤ 2 := by
  cases r with
  | zero c l p => simp [recordGuard, zeroRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | equal c l p q => simp [recordGuard, equalRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | profile c s w hist routes =>
    rw [recordGuard, profileRow, localFlags_lexical]
    exact Profile.profileGen_lexical_le ..
  | box id base c stride => simp [recordGuard, Term.lexical]

/-- The whole stream of public guards preserves the absolute index bound. -/
theorem Directory.recordGuards_lexical_le (D : Directory) : D.recordGuards.lexical ≤ 2 := by
  apply sequence_lexical_le
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_lexical_le D.boxes r

/-- The comparison to each supplied count bit uses the innermost lexical counter. -/
theorem finishCount_lexical_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).lexical ≤ 2 := by
  have hb : (digitChecks off bits (.index 0)).lexical ≤ 2 := by
    apply all_lexical
    intro t ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.lexical, NatExpr.lexical]
  simpa [finishCount, Stmt.lexical, NatExpr.lexical, Term.lexical] using hb

/-- Complete subtotal rows retain the bound, including their signed-box traversal. -/
theorem Gadget.row_lexical_le (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).lexical ≤ 2 := by
  rw [Gadget.row, localFlags_lexical]
  simp only [Gadget.checker, Stmt.lexical, max_le_iff]
  exact ⟨by simp, Gadget.steps_lexical_le D _ _ id, finishCount_lexical_le 0 _ _ bits⟩

/-- At most two is stored in any unary lexical-reference field in a full
cell program, independently of all loop trip counts and private data. -/
theorem Directory.program_lexical_le (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).lexical ≤ 2 := by
  simp only [Directory.program, Directory.checkAssignment, Directory.countGuards,
    Stmt.lexical, NatExpr.lexical, max_le_iff]
  refine ⟨⟨by decide, by decide⟩, D.recordGuards_lexical_le, factorSweep_lexical_le D 0,
    D.rangeGuard_lexical_le, sequence_lexical_le _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_lexical_le D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

/-- One polynomial in the base parameter's binary width suffices for all lexical and
arithmetic visits when the largest literal and largest actual counter have polynomial bounds. -/
theorem visitClock_polynomial_fields (d h J C₁ k₁ C₂ k₂ : ℕ) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ n M U : ℕ,
      M ≤ C₁*(n+2)^k₁ → U ≤ C₂*(n+2)^k₂ →
      (visitClock d h).eval (visitWidth M U J) ≤ A*(n.size+1)^k := by
  let B := 1+J+C₁.size+C₂.size+k₁+k₂
  obtain ⟨A,k,hA,hk,growth⟩ := (visitClock d h).growth
  refine ⟨A*B^k,k,Nat.mul_pos hA (pow_pos (show 0 < B by dsimp [B]; omega) _),hk,?_⟩
  intro n M U hM hU
  have bm := size_of_polynomial_field hM
  have bu := size_of_polynomial_field hU
  have w : visitWidth M U J ≤ B*(n.size+1) := by
    dsimp [B,visitWidth]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  have h := growth (visitWidth M U J) (by dsimp [visitWidth]; omega)
  apply h.trans
  calc A*(visitWidth M U J)^k ≤ A*(B*(n.size+1))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Every input dimension fits in the physical logarithmic width, for every positive batch
count, including the zero-dimensional input. -/
theorem size_le_logWidth (n r : ℕ) (hr : 1 ≤ r) : n.size ≤ TeamScales.logWidth r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have rone : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have x : 0 < 2*(n : ℝ)*r := by positivity
  have ceil : Real.logb 2 (2*(n : ℝ)*r) ≤ (TeamScales.logWidth r n : ℝ) := Nat.le_ceil _
  have bound := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) x).mp ceil
  rw [Real.rpow_natCast] at bound
  have strict : (n : ℝ) < 2*(n : ℝ)*r := by nlinarith only [npos, mul_nonneg npos.le (sub_nonneg.mpr rone)]
  rw [Nat.size_le]
  exact_mod_cast strict.trans_le bound

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Static syntax mass grows quadratically with the physical local load. -/
theorem Directory.program_mass_quadratic (D : Directory) (p : ℕ) {A M : ℕ} (h : D.StaticBounds A M) :
    (D.program p).mass ≤ directoryMassCoefficient A*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have ha : A*X ≤ A*X^2 := Nat.mul_le_mul_left A hX2
  obtain ⟨hr,hb,hw,hn⟩ := h
  apply (D.program_mass_le p).trans
  unfold Directory.gadgetMass
  calc
    _ ≤ A*X^2 + A*X + ((A*X+1)*(A*X) + 1000*(A*X^2+A*X+1)) + 10 := by
      gcongr
    _ ≤ _ := by
      change _ ≤ directoryMassCoefficient A*X^2
      unfold directoryMassCoefficient
      nlinarith only [ha,hX,hX2,Nat.zero_le (A*X^2)]

/-- Length of the actual framed command stream from an arbitrary polynomial upper bound
on its source fields. The numerical exponent enters only the constant coefficient. -/
theorem Directory.program_serialized_length_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (h : D.StaticBounds A M) (hf : D.CompactFields p U) (hu : U ≤ B*(n+2)^j) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  let s := D.program p
  have hp : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  have hu' : U+2 ≤ (B+2)*(n+2)^j := by rw [Nat.add_mul]; omega
  have hfield : s.field ≤ (10000*(B+2)^3)*(n+2)^(3*j) := by
    apply (D.program_field_le p hf).trans
    calc 10000*(U+2)^3 ≤ 10000*((B+2)*(n+2)^j)^3 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm j 3]; ring
  have hsize := size_of_polynomial_field hfield
  have hlex : s.lexical ≤ 2 := D.program_lexical_le p
  have hdigits : 1+s.field.size+s.lexical ≤ ((10000*(B+2)^3).size+3*j+3)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  apply (serialized_length 8 3 s (D.program_fitsDepth p)).trans
  calc
    _ ≤ (16^4*64^9)*(directoryMassCoefficient A*(M+1)^2)*
          (((10000*(B+2)^3).size+3*j+3)*(n.size+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (D.program_mass_quadratic p h)) hdigits
    _ = _ := by ring

/-- The cubic field scale from local and external loads gives one logarithmic factor
in the global length, uniformly over all cells and all private-wire counts. -/
theorem uniform_program_input_size (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n M E p : ℕ, ∀ D : Directory, M ≤ n → E ≤ n →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      (D.program p).mass ≤ C*(M+1)^2 ∧
      (serialized 8 (D.program p)).length ≤ C*(M+1)^2*(n.size+1) := by
  let C := 16^4*64^9 * directoryMassCoefficient A * ((10000*((32:ℕ)+2)^3).size+3*3+3)
  refine ⟨C+directoryMassCoefficient A+1, by omega, ?_⟩
  intro n M E p D hM hE hs hf
  have hn : M+E+1 ≤ 2*(n+2) := by omega
  have hu : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans
    rw [mul_pow]; omega
  exact ⟨(D.program_mass_quadratic p hs).trans (Nat.mul_le_mul_right _ (by omega)),
    (D.program_serialized_length_le p hs hf hu).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show C ≤ C+directoryMassCoefficient A+1 by omega)))⟩

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem loopLit (n : ℕ) {s : Stmt} (h : s.LiteralLoops) :
    (Stmt.loop (.lit n) s).LiteralLoops := ⟨⟨n,rfl⟩,h⟩

private theorem seqMap {α : Type*} (l : List α) (s : α → Stmt) (h : ∀ a, (s a).LiteralLoops) :
    (sequence (l.map s)).LiteralLoops := by
  apply sequence_literalLoops
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  exact h a

/-- The flag-block machinery contributes only the two literal trip counts. -/
theorem localFlags_literalLoops (n : ℕ) {s : Stmt} (hs : s.LiteralLoops) : (localFlags n s).LiteralLoops :=
  ⟨loopLit n trivial, hs, loopLit n ⟨trivial,trivial,trivial⟩⟩

private theorem initLit (base cap : ℕ) : (Prefix.initGen base cap).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem stepLit (base cap : ℕ) (i : NatExpr) (m : Term) : (Prefix.stepGen base cap i m).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem generatorLit (base copies cap : ℕ) (m : NatExpr → Term) :
    (Prefix.generator base copies cap m).LiteralLoops :=
  ⟨initLit _ _,loopLit _ (stepLit ..)⟩

/-- All loops in a public profile checker repeat a literal number of times. -/
theorem Profile.profileGen_literalLoops (base off c : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (rs : List Route) :
    (Profile.profileGen base off c s w hist rs).LiteralLoops :=
  ⟨loopLit _ (Term.guard_literalLoops _),
    seqMap _ _ (fun _ => ⟨generatorLit .., Term.guard_literalLoops _⟩),
    seqMap _ _ (fun _ => ⟨Term.guard_literalLoops _,loopLit _ (loopLit _ (loopLit _ (Term.guard_literalLoops _)))⟩)⟩

private theorem recordLit (boxes : List (List Factor)) (r : Record) : (recordGuard boxes r).LiteralLoops := by
  cases r with
  | zero _ _ _ | equal _ _ _ _ => exact loopLit _ (loopLit _ (Term.guard_literalLoops _))
  | profile _ _ _ _ _ => exact localFlags_literalLoops _ (Profile.profileGen_literalLoops ..)
  | box _ _ _ _ => exact Term.guard_literalLoops _

/-- A box traversal adds one literal-bound loop per descriptor and sequences
the repeated one-copy factor actions without any data-dependent trip counts. -/
theorem sweep_literalLoops (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (hb : ∀ f j off i, (body f j off i).LiteralLoops) : (sweep body bs start).LiteralLoops := by
  induction bs generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨loopLit _ (seqMap _ _ (fun _ => hb ..)), ih _⟩

private theorem gadgetLit (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).LiteralLoops := by
  apply localFlags_literalLoops
  exact ⟨initLit .., sweep_literalLoops _ _ _ (fun _ _ _ _ => stepLit ..),
    loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩⟩

/-- Every loop in the actual sparse generator, including all box scans and
both branches of each count check, has a literal repetition count. -/
theorem Directory.program_literalLoops (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).LiteralLoops :=
  ⟨loopLit _ trivial, seqMap _ _ (recordLit D.boxes),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => ⟨Term.guard_literalLoops _,Term.emit_literalLoops _ _,trivial⟩),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => Term.guard_literalLoops _),
    seqMap _ _ (fun z => gadgetLit D z.2 z.1)⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRuntime
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

private theorem field_scale (D : Directory) (p M E : ℕ)
    (h : D.CompactFields p (4*(M+E+1)^3)) :
    (D.program p).field ≤ (10000*6^3)*(M+E+1)^9 := by
  let x := M+E+1
  have h1 : 1 ≤ x^3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hu : 4*x^3+2 ≤ 6*x^3 := by omega
  apply (D.program_field_le p h).trans
  calc 10000*(4*x^3+2)^3 ≤ 10000*(6*x^3)^3 := by gcongr
       _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm

private theorem trip_product (a p x : ℕ) :
    (a*x^9)^3*(p*x^2) = a^3*p*x^29 := by ring

private theorem runtime_product (a b x l : ℕ) :
    1000*(a*(x^2*l))*(b*x^30) = (1000*a*b)*x^32*l := by ring

/-- A fixed power of the binary input width bounds all expression calls. The physical
local load and delivered bits enter with degree at most 32, including private loop scans
and signed interpretation. -/
theorem directory_runtime_polynomial (A : ℕ) :
    ∃ C k : ℕ, 0 < k ∧ ∀ n M E p : ℕ, M ≤ n → E ≤ n → ∀ D : Directory,
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      generatedWork (D.program p) ≤ C*(M+E+1)^32*(n.size+1)^k := by
  let f := 10000*6^3
  let g := f*2^9
  obtain ⟨T,k,_,hk,vis⟩ := visitClock_polynomial_fields 8 3 2 g 9 g 9
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  let V := P+T+7*(g.size+9)+4
  let W := 30000*6^10
  let Z := (f+2)^3*P+W
  refine ⟨1000*V*Z+7*W+3,k,hk,fun n M E p hMn hEn D st hf hr hg => ?_⟩
  let s := D.program p
  let x := M+E+1
  let L := n.size+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have powx (j : ℕ) : 1 ≤ x^j := Nat.one_le_pow j x hx
  have powL : 1 ≤ L^k := Nat.one_le_pow k L hL
  have Lk : L ≤ L^k := by simpa only [pow_one] using Nat.pow_le_pow_right hL hk
  have hfield : s.field ≤ f*x^9 := field_scale D p M E hf
  have hglobal : s.field ≤ g*(n+2)^9 := by
    apply hfield.trans
    have hx' : x ≤ 2*(n+2) := by dsimp [x]; omega
    calc f*x^9 ≤ f*(2*(n+2))^9 := by gcongr
         _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hsize : s.field.size ≤ (g.size+9)*L := by
    have hh := size_of_polynomial_field hglobal
    change s.field.size ≤ g.size+9*L at hh
    rw [Nat.add_mul]
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _)
  have hvisit : (visitClock 8 3).eval (visitWidth s.field s.field s.lexical) ≤ T*L^k := by
    apply ((visitClock 8 3).monotone ?_).trans (vis n s.field s.field hglobal hglobal)
    have hh := D.program_lexical_le p
    change 1+s.field.size+s.field.size+s.lexical ≤ 1+s.field.size+s.field.size+2
    exact Nat.add_le_add_left hh _
  obtain ⟨hm,hs⟩ := syntaxBound n M E p D hMn hEn st hf
  have hxM : M+1 ≤ x := by dsimp [x]; omega
  have hmass : s.mass ≤ P*x^2 := hm.trans (by gcongr)
  let t := x^2*L^k
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (powx 2) powL
  have hLt : L^k ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (powx 2)
  have hser : (serialized 8 s).length ≤ P*t := hs.trans (by dsimp [t]; rw [← Nat.mul_assoc]; gcongr)
  have hvt := hvisit.trans (Nat.mul_le_mul_left T hLt)
  have hst := hsize.trans (Nat.mul_le_mul_left _ (Lk.trans hLt))
  have hunit : visitSize 8 3 s.field s.lexical (serialized 8 s).length ≤ V*t := by
    dsimp only [visitSize,V]
    simp only [Nat.add_mul,Nat.mul_assoc] at hst ⊢
    omega
  have hu : 4*x^3+2 ≤ 6*x^3 := by have := powx 3; omega
  have he : work s [] ≤ W*x^30 := by
    apply (D.program_work_polynomial p [] _ hf hr hg).trans
    calc 30000*(4*x^3+2)^10 ≤ 30000*(6*x^3)^10 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm
  have hf' : s.field+2 ≤ (f+2)*x^9 := by rw [Nat.add_mul]; have := powx 9; omega
  have htrip : (s.field+2)^3*s.mass ≤ (f+2)^3*P*x^30 := by
    calc _ ≤ ((f+2)*x^9)^3*(P*x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hf' 3) hmass
         _ = (f+2)^3*P*x^29 := trip_product (f+2) P x
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (show 29 ≤ 30 by decide))
  have hchildren : (s.field+2)^3*s.mass+work s [] ≤ Z*x^30 := by
    rw [show Z*x^30 = (f+2)^3*P*x^30 + W*x^30 from Nat.add_mul ..]
    exact Nat.add_le_add htrip he
  have hscan := scanCost_le s 8 3 (D.program_fitsDepth p) (D.program_literalLoops p)
  have hrun : scanCost (jobs (clocks 8) 8 s []) ≤ (1000*V*Z)*x^32*L^k := by
    apply hscan.trans
    calc 1000*visitSize 8 3 s.field s.lexical (serialized 8 s).length*
          ((s.field+2)^3*s.mass+work s []) ≤ 1000*(V*t)*(Z*x^30) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hunit) hchildren
         _ = _ := runtime_product V Z x (L^k)
  let u := x^32*L^k
  have huu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (powx 32) powL
  have he' : work s [] ≤ W*u := he.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hx
    (show 30 ≤ 32 by decide)).trans (Nat.le_mul_of_pos_right _ powL)))
  have hb : budget (s.expand []) ≤ 5*work s []+2 := budget_le _
  change scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand []) ≤
    (1000*V*Z+7*W+3)*x^32*L^k
  rw [Nat.mul_assoc,show x^32*L^k = u from rfl,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7]
  rw [Nat.mul_assoc _ (x^32) (L^k)] at hrun
  change _ ≤ 1000*V*Z*u at hrun
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

private theorem scalar_records_le (ws : List ℕ) {L : ℕ} (h : ∀ x ∈ ws, x.size ≤ L) :
    (records (ws.map Nat.bits)).length ≤ ws.length*(2*L+2) := by
  induction ws with
  | nil => simp [records]
  | cons x ws ih =>
    have ht := ih fun y hy => h y (.tail _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,records,List.length_cons,List.length_append,codeWord_length,Nat.size_eq_bits_len]
    rw [Nat.succ_mul ws.length]
    omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse VPVNP.RAMTape VPVNP.BurstRAM
open RationalHitting.StackLanguage

private theorem translator_inj : Function.Injective translatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [translatorPorts,row,env,scratch]
private theorem generator_inj : Function.Injective generatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [generatorPorts,row,env,out]

/-- The driver supplies the physical external suffix to its translator, which may
restore a sparse encoding to the logical assignment before seeding the bytecode. -/
theorem driver_run_external (translate : Fragment IO) (d h : ℕ) (metadata physical external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata physical []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ physical) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) := by
  let cmds := serialized d body
  let first := bank (codeWord metadata ++ physical) [] [] []
  obtain ⟨a,ha,split⟩ := Fragment.split_run (src := row) (dst := scratch) (by decide)
    first metadata physical rfl rfl
  have mid : Function.update (Function.update first row physical) scratch metadata = bank physical [] [] metadata := by
    funext i; rcases i with (j|u)
    · cases j <;> rfl
    · cases u; rfl
  rw [mid] at split
  have translation : (translate.mount translatorPorts).Runs t
      (bank physical [] [] metadata) (bank external cmds [] []) := by
    apply translate.runs_mount translator_inj compiled
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => exact (hi .env rfl).elim
        | env => exact (hi .out rfl).elim
        | out => rfl
      · cases u; exact (hi .row rfl).elim
  let rev := (stream (external.reverse.map Op.literal)).reverse
  have hs : seed.Runs (5*external.length+2) (bank external cmds [] []) (bank [] cmds rev []) := by
    simpa only [List.append_nil] using seed_run external cmds []
  obtain ⟨b,hb,generated⟩ := generate_run d h body [] rev depth
  have gen : ((generate d h).mount generatorPorts).Runs b (bank [] cmds rev [])
      (bank [] [] ((stream (body.expand [])).reverse ++ rev) []) := by
    apply Fragment.runs_mount _ generator_inj generated
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => rfl
        | env => exact (hi .row rfl).elim
        | out => exact (hi .out rfl).elim
      · rfl
  have target : (stream ((CompactMachine.withExternal external body).expand [])).reverse =
      (stream (body.expand [])).reverse ++ rev := by
    unfold CompactMachine.withExternal
    simp [CompactMachine.expand_push,stream,rev]
  refine ⟨a+(t+((5*external.length+2)+b)),?_,?_⟩
  · unfold generationCost
    omega
  · rw [target]
    exact Fragment.runs_hide (Fragment.runs_seq _ _ split
      (Fragment.runs_seq _ _ translation (Fragment.runs_seq _ _ hs gen)))

/-- The driver preserves every external assignment bit while materializing the true
sparse bytecode on the private output stack. The translator may use its own scratch. -/
theorem driver_run (translate : Fragment IO) (d h : ℕ) (metadata external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata external []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ external) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) :=
  driver_run_external translate d h metadata external external body depth compiled

/-- The finite table installed at slot zero consumes the packed typed packet, runs
the private translator, and counts all internal assignments with their local weights. -/
theorem typed_cell_sum {w n d h : ℕ} (translate : Fragment IO) (D : Directory)
    (k : ℕ) (ext : List Bool) (hw : 0 < w) (depth : (D.program k).FitsDepth d h)
    {t : ℕ} (compiled : translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized d (D.program k))))
    (time : let input := Packet.input D k ext
      let ops := (CompactMachine.withExternal ext (D.program k)).expand []
      2*(3*((CompactFrame.pack w input).length*w) + generationCost d (Packet.bits D k) ext (D.program k) t +
        (2*(stream ops).length+1) + budget ops) ≤ n^25) :
    ∑ o ∈ CompactMachine.choices (driver translate d h) n
        (CompactFrame.pack w (Packet.input D k ext)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x ++ ext)) := by
  obtain ⟨cost,hc,run⟩ := driver_run translate d h (Packet.bits D k) ext (D.program k) depth compiled
  exact (CompactMachine.sum_choices_packed _ n hw _ _ run (by dsimp only [Packet.input] at time; omega)).trans
    (CompactMachine.value_external_directory ..)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM
open CompactMachine (CellInput)

/-- The explicit cost uses the typed metadata size, the actual translation time, the
unseeded generator costs, and the linear private sweep of the supplied external bits. -/
theorem allowance_eq (w d : ℕ) (c : CellInput) (t : ℕ) :
    let D := c.directory
    let k := c.privateWires
    let e := c.external
    let s := D.program k
    allowance w d c t =
      3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
      (2*(7*(Packet.bits D k).length+10)+t+2) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 12*e.length := by
  dsimp only [allowance,generationCost,CellInput.stmt]
  obtain ⟨h,b⟩ := CompactMachine.byteCosts_withExternal c.external (c.directory.program c.privateWires) []
  rw [h,b]
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales CellMacro CellMacro.Generator RoutingISA

private theorem width_le_input {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    width n a ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

/-- Space and time at the actual word interface for a cell with the given local load.
Any additional private translation uses its own measured clock in this statement. -/
theorem eventually_compiled_load_log (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(logWidth r n+1)^j →
      extra ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨C,k,_,runtime⟩ := directory_runtime_polynomial A
  obtain ⟨ω,hω,room⟩ := eventually_private_budget (max k j)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room (B+C),eventually_ge_atTop 1] with n budget hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have hmn := hM.trans (width_le_input hn (by norm_num))
  have hen := hE.trans (width_le_input hn (by norm_num))
  have run := runtime n M E p hmn hen D st hf hc hg
  let L := (logWidth r n+1)^(max k j)
  have hp (d : ℕ) (hd : d ≤ max k j) : (n.size+1)^d ≤ L :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have hsmall : (logWidth r n+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hbig := hp k (le_max_left ..)
  have hpre := hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right B C)) hsmall)
  let T := (M+E+1)^96*L
  have hclock : generatedWork (D.program p) ≤ C*T := by
    rw [show C*T = C*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact run.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by decide))) hbig)
  have hmore : extra ≤ B*T := by
    rw [show B*T = B*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hwork : generatedWork (D.program p)+extra ≤ (B+C)*(M+E+1)^96*L := by
    rw [Nat.mul_assoc,Nat.add_mul]
    change _ ≤ B*T+C*T; omega
  obtain ⟨hq,ht⟩ := budget r M E w hr hrω hM hE hw hwn payload _ hpre hwork
  exact ⟨hq,by simpa only [Nat.add_assoc] using ht⟩

end CellSparse

namespace RoutingISA.CompactMachine

open Filter TeamScales CellSparse CellMacro CellMacro.Generator

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

/-- Translation and boundary injection add an exact term to the private validation work. -/
theorem packet_work (d : Directory) (p t : ℕ) (ext : List Bool) :
    let s := d.program p
    let metadata := Packet.bits d p
    let ops := (CompactMachine.withExternal ext s).expand []
    generationCost 8 metadata ext s t + (2*(stream ops).length+1) + budget ops =
      generatedWork s + (t+14*metadata.length+12*ext.length+22) := by
  dsimp only
  obtain ⟨hs,hb⟩ := CompactMachine.byteCosts_withExternal ext (d.program p) []
  rw [hs,hb]
  unfold generationCost generatedWork CellSparse.work
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketBitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open RationalHitting.StackLanguage

/-- Each raw numeric field costs at most four bits per binary digit plus four framing
bits. The packet is delimited once before the external Boolean assignment. -/
theorem input_length_of_width (D : Directory) (p : ℕ) (ext : List Bool) {W L : ℕ}
    (hw : (words D p).length ≤ W) (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ W*(4*L+4) + 1 + ext.length := by
  have hb : (bits D p).length ≤ W*(2*L+2) :=
    (OAI.Computability.BorderVNP.CellSparse.Packet.scalar_records_le _ width).trans (Nat.mul_le_mul_right _ hw)
  rw [input, List.length_append, codeWord_length]
  calc
    _ ≤ 2*(W*(2*L+2)) + 1 + ext.length := by omega
    _ = _ := by ring

/-- The one-copy syntax weights determine the word count independently of the numerical
values of global gadget IDs and raw pointers. Only their actual binary width is charged. -/
theorem input_length_from_static (D : Directory) (p : ℕ) (ext : List Bool) {A M L : ℕ}
    (hs : D.StaticBounds A M) (hb : storedMass D ≤ A*(M+1)^2)
    (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ (8*A+4)*(M+1)^2*(4*L+4) + 1 + ext.length :=
  input_length_of_width D p ext (words_length_from_static D p hs hb) width

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGlobalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

end CellSparse.Packet

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

private theorem regroup (a x l : ℕ) : a*(3*x*l) = 3*a*(x*l) := by ring

/-- The word and step allowances with arbitrary global scalars in the packed input.
Their binary widths, and the measured original-packet translation time, may grow with
the batch word width. -/
theorem eventually_global_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
      t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := (8*A+4)*(4*B+4)+1
  let C := B+42*P+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load_log A C j
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext he st hf hc hg hstore hwidth ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (logWidth r n+1)^j
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hExt : 1+ext.length ≤ Y*L := (show 1+ext.length ≤ Y by dsimp [Y]; omega).trans
    (Nat.le_mul_of_pos_right _ hL)
  have hbits := Packet.input_length_from_static D p ext st hstore hwidth
  have hwide : 4*(B*L)+4 ≤ (4*B+4)*L := by rw [Nat.add_mul,Nat.mul_assoc]; omega
  have hproduct : (8*A+4)*(M+1)^2*(4*(B*L)+4) ≤ ((8*A+4)*(4*B+4))*(Y*L) := by
    calc _ ≤ (8*A+4)*Y*((4*B+4)*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hwide
         _ = _ := by rw [Nat.mul_mul_mul_comm]
  have hpay : (Packet.input D p ext).length ≤ P*(Y*L) := by
    rw [show P*(Y*L) = ((8*A+4)*(4*B+4))*(Y*L)+Y*L from Nat.succ_mul ..]
    change _ ≤ (8*A+4)*(M+1)^2*(4*(B*L)+4)+1+ext.length at hbits
    omega
  have metaLen : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  let T := X^96*L
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hx96 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hs96 := (Nat.pow_le_pow_left (show M+1 ≤ X by dsimp [X]; omega) 2).trans
    (Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide))
  have hY96 : Y ≤ 3*X^96 := by
    dsimp only [Y]
    have : E ≤ X := by dsimp [X]; omega
    omega
  have hmeta : (Packet.bits D p).length ≤ 3*P*T :=
    (metaLen.trans hpay).trans ((Nat.mul_le_mul_left P (Nat.mul_le_mul_right L hY96)).trans_eq (regroup P (X^96) L))
  have hxT := hx96.trans (Nat.le_mul_of_pos_right _ hL)
  have heT : ext.length ≤ T := he.trans ((show E ≤ X by dsimp [X]; omega).trans hxT)
  have hT : 1 ≤ T := hx.trans hxT
  have htime : t ≤ B*T := by simpa only [T,Nat.mul_assoc] using ht
  have extra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hmeta ⊢; omega
  have hlen := hpay.trans (Nat.mul_le_mul_right (Y*L) (show P ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hlen
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hlen extra
  refine ⟨hq,?_⟩
  have h := packet_work D p t ext
  dsimp only at h ⊢
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduleMachineBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- Any smaller batch exponent preserves the same four uniform machine guarantees. -/
theorem MachineBudget.shrink {α τ u' v : ℝ} {E d A B j : ℕ} (h : MachineBudget.{u} α τ E d A B j v)
    (huv : u' ≤ v) : MachineBudget.{u} α τ E d A B j u' where
  packet := h.packet.shrink huv
  log := h.log.shrink huv
  ports c := (h.ports c).shrink huv
  field P lib weights := (h.field P lib weights).shrink huv

/-- Choose a common strictly positive exponent before fixing a field, processor,
private library, or return weights. Thresholds for their installations may depend on
these subsequently fixed data. -/
theorem exists_machineBudget {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω := by
  obtain ⟨v,hv,packet⟩ := CompactPacket.eventually_global_clock A B j
  obtain ⟨w,hw,log,ports,field⟩ := FieldProcessor.lemma7_1.{u} E d (α := α) (ξ := τ/5) (γ := τ/2000)
    (by linarith only [ha]) (by positivity) (by linarith only [ha,ht])
    (by linarith only [hα,ht]) (by positivity)
  have packet' : AdmissibleRange v (PacketBudgetAt A B j) := by
    filter_upwards [packet] with n atPacket
    intro r hr room M E' w' p t hm he hpos hlen
    exact atPacket r M E' w' p t hr room hm he hpos hlen
  refine ⟨min v w,lt_min hv hw,packet'.shrink (min_le_left ..),?_,?_,?_⟩
  · exact (show AdmissibleRange w (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000)) from log).shrink
      (min_le_right ..)
  · intro c
    exact (show AdmissibleRange w _ from ports 64 c).shrink (min_le_right ..)
  · intro pc m g Q Γ instQ F instF fintypeF P lib weights
    apply AdmissibleRange.shrink (v := w) _ (min_le_right ..)
    filter_upwards [field P lib weights] with n atField
    intro r hr room positive other
    exact atField r positive room other

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateTranslate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedNativeValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CellDispatch CompactMachine

private theorem translation {w n : ℕ} (c : CellInput) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∃ t, CellPrivate.translate.Runs t (io (Packet.bits c.directory c.privateWires) c.external [])
        (io [] c.external (serialized 8 (c.directory.program c.privateWires))) ∧
      2*CompactPacket.allowance w 8 c t ≤ n^25 := by
  obtain ⟨t,ht,run⟩ := CellPrivate.translate_run c.directory c.privateWires c.external widths
  refine ⟨t,run,?_⟩
  unfold cellClock at clock
  simp only [CompactPacket.allowance_eq] at clock ⊢
  omega

/-- The real sparse packet machine contracts all internal signed choices, including
zero-weight halts, for the actual supplied external wire assignment. -/
theorem cell_value {w n : ℕ} (c : CellInput) (hw : 0 < w) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
      o.2.value = c.weight := by
  obtain ⟨t,run,ht⟩ := translation c widths clock
  exact CompactPacket.typed_cell_sum CellPrivate.translate c.directory c.privateWires c.external hw
    (c.directory.program_fitsDepth _) run ht

open Filter TeamScales

/-- At one uniform small exponent in the batch scale, the cap and clock hypotheses
for the concrete native routine follow from the stated cell sizes and the measured
running time of its deterministic typed translator. -/
theorem eventually_cell_resources (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      (∀ v ∈ Packet.words c.directory c.privateWires, v.size ≤ B*(logWidth r n+1)^j) →
      CellPrivate.translateClock c.directory c.privateWires ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ TeamScales.width n (1/2) ∧
      cellClock w c ≤ n^25 := by
  obtain ⟨ω,hω,h⟩ := CompactPacket.eventually_global_clock A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [h] with n hn
  intro r M E w hr hrω hM hE hw hwn c hExt hStatic hFields hRows hReports hMass hRaw hCost
  exact hn r M E w c.privateWires (CellPrivate.translateClock c.directory c.privateWires) hr hrω hM hE hw hwn
    c.directory c.external hExt hStatic hFields hRows hReports hMass hRaw hCost

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedPrivateClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open Filter TeamScales CellMacro CellMacro.Generator CellSparse CompactMachine VPVNP.BurstRAM

private theorem small_width {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : width n x ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hx)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

private theorem compact_digits {n r M E : ℕ} (hr : 1 ≤ r) (hM : M ≤ n) (hE : E ≤ n) :
    (4*(M+E+1)^3).size+1 ≤ 10*(logWidth r n+1) := by
  have le : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    have a := Nat.pow_le_pow_left (show M+E+1 ≤ 2*(n+2) by omega) 3
    rw [mul_pow] at a
    omega
  have h := size_of_polynomial_field le
  have d := size_le_logWidth n r hr
  norm_num [show (32:ℕ).size=6 by decide] at h
  omega

/-- The real typed routine fits both private limits, and its exact path sum equals
the cell contraction, solely from the public format, raw field width and actual
cell size constraints. No execution-clock or compiler-run premise is needed. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w U : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      Packet.RawFields c.directory c.privateWires U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
      (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      c.directory.ProfileWidths →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ TeamScales.width n (1/2) ∧
        cellClock w c ≤ n^25 ∧
        ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
          o.2.value = c.weight := by
  obtain ⟨K,e,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let coeff := K+B+2
  let degree := max j e
  obtain ⟨ω,hω,physical⟩ := eventually_cell_resources A coeff degree
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n bound hn
  intro r M E w U hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass hraw hU hformat htable hbits hwidth
  let L := logWidth r n+1
  let X := M+E+1
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hX : 1 ≤ X := by dsimp only [X]; omega
  have bigJ := Nat.pow_le_pow_right hL (show j ≤ degree from le_max_left ..)
  have bigE := Nat.pow_le_pow_right hL (show e ≤ degree from le_max_right ..)
  have cubic := compact_digits hr (hM.trans (small_width hn _ (by norm_num))) (hE.trans (small_width hn _ (by norm_num)))
  have time := compile c.directory c.privateWires M E U (4*X^3) L hL hs hmass hraw hU hc
    (by simpa only [pow_one,X,L] using cubic) hformat htable hbits
  have boundTime : CellPrivate.translateClock c.directory c.privateWires ≤ coeff*X^96*L^degree :=
    time.trans (Nat.mul_le_mul (Nat.mul_le_mul (by dsimp [coeff]; omega)
      (Nat.pow_le_pow_right hX (show 63 ≤ 96 by decide))) bigE)
  have rawWords (v : ℕ) (hv : v ∈ Packet.words c.directory c.privateWires) : v.size ≤ coeff*L^degree := by
    have val := Packet.words_bounded _ _ hraw v hv
    rcases (max_choice 3 U) with eq|eq
    · rw [eq] at val
      have s := Nat.size_le_size val
      have hp : 1 ≤ L^degree := Nat.one_le_pow _ _ hL
      have cmin : 2 ≤ coeff := by dsimp [coeff]; omega
      exact s.trans ((show (3:ℕ).size ≤ coeff by exact cmin).trans (Nat.le_mul_of_pos_right _ hp))
    · rw [eq] at val
      have u : U.size ≤ B*L^j := (Nat.le_succ _).trans hU
      exact (Nat.size_le_size val).trans (u.trans (Nat.mul_le_mul (by dsimp [coeff]; omega) bigJ))
  obtain ⟨q,clock⟩ := bound r M E w hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass rawWords boundTime
  exact ⟨q,clock,cell_value c hw hwidth clock⟩

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- Choose the batch exponent once for all four machine bounds and the real
signed private cell contraction. Only the fixed input-format constants precede it. -/
theorem reductionHelper002ab3a58fd6 {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  obtain ⟨v,hv,machine⟩ := exists_machineBudget.{u} hα ha hτ ht E d A B j
  obtain ⟨w,hw,privateCell⟩ := TypedBatch.eventually_private_cell A T B j H R k
  have cell : AdmissibleRange w (PrivateCellBudgetAt A T B j H R k) := by
    filter_upwards [privateCell] with n check
    intro r hr room M E' word U hm he hword hlen
    exact check r M E' word U hr room hm he hword hlen
  exact ⟨min v w,lt_min hv hw,machine.shrink (min_le_left ..),cell.shrink (min_le_right ..)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Diagonal
open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u
theorem solution {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.reductionHelper002ab3a58fd6
  | apply OAI.Computability.BorderVNP.Diagonal.reductionHelper002ab3a58fd6 <;> assumption
end
