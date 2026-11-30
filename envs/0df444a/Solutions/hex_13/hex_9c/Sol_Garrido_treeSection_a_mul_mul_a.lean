-- Prove2me | solution 1 for Garrido.treeSection_a_mul_mul_a
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-25T13:16:26.291675+00:00
-- url     : https://prove2.me/submissions/90ba89ce-9352-4dcd-a919-32c064348a81

import Mathlib
import Definitions.hex_cf.hex_be.Def_Chou_Classes
import Definitions.hex_87.hex_9b.Def_Chou_ElementaryAmenable
import Definitions.hex_4b.hex_ef.Def_Chou_Growth
import Definitions.hex_66.hex_ed.Def_Garrido_Amenability
import Definitions.hex_59.hex_5c.Def_Garrido_Grigorchuk

namespace Garrido.GR.St

open Garrido

local notation "P" => Equiv.Perm (List Bool)
local notation "Γ" => GrigorchukGroup

@[simp] theorem C1a_apply (w : List Bool) :
    (((GrigorchukGroup.a : Γ) : BinaryTreeAut) : P) w = grigAFun w := rfl
@[simp] theorem C1b_apply (w : List Bool) :
    (((GrigorchukGroup.b : Γ) : BinaryTreeAut) : P) w = grigBFun w := rfl
@[simp] theorem C1c_apply (w : List Bool) :
    (((GrigorchukGroup.c : Γ) : BinaryTreeAut) : P) w = grigCFun w := rfl
@[simp] theorem C1d_apply (w : List Bool) :
    (((GrigorchukGroup.d : Γ) : BinaryTreeAut) : P) w = grigDFun w := rfl
@[simp] theorem C1mul_apply (g h : Γ) (w : List Bool) :
    (((g * h : Γ) : BinaryTreeAut) : P) w =
      ((g : BinaryTreeAut) : P) (((h : BinaryTreeAut) : P) w) := rfl
@[simp] theorem C1one_apply (w : List Bool) : (((1 : Γ) : BinaryTreeAut) : P) w = w := rfl

theorem C1len (g : Γ) (v : List Bool) : (((g : BinaryTreeAut) : P) v).length = v.length :=
  (g : BinaryTreeAut).2.1 v

/-! ### Target 1 -/

theorem sections_a_mul_mul_a (u : GrigorchukGroup) (hu : u ∈ levelStabilizer 1) :
    treeSection ((GrigorchukGroup.a * u * GrigorchukGroup.a : GrigorchukGroup) : BinaryTreeAut) [false] =
        treeSection (u : BinaryTreeAut) [true] ∧
      treeSection ((GrigorchukGroup.a * u * GrigorchukGroup.a : GrigorchukGroup) : BinaryTreeAut) [true] =
        treeSection (u : BinaryTreeAut) [false] := by
  have key : ∀ (x : Bool) (w : List Bool), ((u : BinaryTreeAut) : P) (x :: w) =
      x :: ((((u : BinaryTreeAut) : P) (x :: w)).drop 1) := by
    intro x w
    have e := BinaryTreeAut.append_drop (u : BinaryTreeAut) [x] w
    rw [hu [x] rfl] at e
    exact e.symm
  constructor <;> refine Subtype.ext (Equiv.ext fun w => ?_)
  · change ((((GrigorchukGroup.a * u * GrigorchukGroup.a : Γ) : BinaryTreeAut) : P)
      (false :: w)).drop 1 = ((((u : BinaryTreeAut) : P) (true :: w)).drop 1)
    simp only [C1mul_apply, C1a_apply]
    rw [show grigAFun (false :: w) = true :: w from rfl, key true w]
    rfl
  · change ((((GrigorchukGroup.a * u * GrigorchukGroup.a : Γ) : BinaryTreeAut) : P)
      (true :: w)).drop 1 = ((((u : BinaryTreeAut) : P) (false :: w)).drop 1)
    simp only [C1mul_apply, C1a_apply]
    rw [show grigAFun (true :: w) = false :: w from rfl, key false w]
    rfl

/-- p. 14, "aua = (u₁, u₀)": `aua` is again in `St(1)`, and its pair is `u`'s, swapped. -/
theorem treeSection_a_mul_mul_a' (u : GrigorchukGroup) (hu : u ∈ levelStabilizer 1) :
    ∃ h : GrigorchukGroup.a * u * GrigorchukGroup.a ∈ levelStabilizer 1,
      stOnePair ⟨_, h⟩ = (stOnePair ⟨u, hu⟩).swap := by
  have hmem : GrigorchukGroup.a * u * GrigorchukGroup.a ∈ levelStabilizer 1 := by
    intro v hv
    match v, hv with
    | [x], _ =>
      change ((((GrigorchukGroup.a * u * GrigorchukGroup.a : Γ) : BinaryTreeAut) : P) [x]) = [x]
      simp only [C1mul_apply, C1a_apply]
      rw [show grigAFun [x] = [!x] from rfl, hu [!x] rfl]
      simp [grigAFun]
  refine ⟨hmem, ?_⟩
  obtain ⟨h0, h1⟩ := sections_a_mul_mul_a u hu
  exact Prod.ext h0 h1


/-! ### Target 2 -/



/-! ### Target 3 -/



end Garrido.GR.St

namespace Garrido.GR.Sec

open Garrido

local notation "P" => Equiv.Perm (List Bool)


end Garrido.GR.Sec

namespace Garrido.GR.Tor

open Equiv

abbrev P' := Perm (List Bool)

def pairFun (u v : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | false :: w => false :: u w
  | true :: w => true :: v w

def pr (u v : P') : P' where
  toFun := pairFun u v
  invFun := pairFun ⇑u⁻¹ ⇑v⁻¹
  left_inv w := by rcases w with _ | ⟨_ | _, w⟩ <;> simp [pairFun]
  right_inv w := by rcases w with _ | ⟨_ | _, w⟩ <;> simp [pairFun]

@[simp] lemma pr_nil (u v : P') : pr u v [] = [] := rfl
@[simp] lemma pr_false (u v : P') (w) : pr u v (false :: w) = false :: u w := rfl
@[simp] lemma pr_true (u v : P') (w) : pr u v (true :: w) = true :: v w := rfl

lemma pr_mul (u v u' v' : P') : pr u v * pr u' v' = pr (u * u') (v * v') := by
  ext w; rcases w with _ | ⟨_ | _, w⟩ <;> simp

def σ : P' := ((grigA : BinaryTreeAut) : P')
def eB : P' := ((grigB : BinaryTreeAut) : P')
def eC : P' := ((grigC : BinaryTreeAut) : P')
def eD : P' := ((grigD : BinaryTreeAut) : P')

@[simp] lemma σ_apply (w) : σ w = grigAFun w := rfl
@[simp] lemma eB_apply (w) : eB w = grigBFun w := rfl
@[simp] lemma eC_apply (w) : eC w = grigCFun w := rfl
@[simp] lemma eD_apply (w) : eD w = grigDFun w := rfl

lemma σ_pr (u v : P') : σ * pr u v = pr v u * σ := by
  ext w; rcases w with _ | ⟨_ | _, w⟩ <;> simp [grigAFun]

inductive L | a | b | c | d
  deriving DecidableEq

def ev : L → P'
  | .a => σ
  | .b => eB
  | .c => eC
  | .d => eD

def ew (w : List L) : P' := (w.map ev).prod

@[simp] lemma ew_nil : ew [] = 1 := rfl
@[simp] lemma ew_cons (x : L) (w : List L) : ew (x :: w) = ev x * ew w := by simp [ew]
@[simp] lemma ew_append (u v : List L) : ew (u ++ v) = ew u * ew v := by simp [ew]

lemma ev_sq (x : L) : ev x * ev x = 1 := by
  cases x <;> ext w <;>
    simp [ev, grigAFun_involutive w, (grigBCD_involutive w).1, (grigBCD_involutive w).2.1,
      (grigBCD_involutive w).2.2]

/-! ### The torsion predicate -/


end Garrido.GR.Tor

/-!
# Lemma 4.8 of Garrido's notes: `∑_{v ∈ level 3} l(g|_v) ≤ 3/4 l(g) + 8`

Proof strategy (block decomposition).

* Words in the letters `a, b, c, d` (`Ltr`) evaluate to `Γ` (`ev`).  The level-1 section of the
  element represented by a word is represented by an explicit word (`sec1`), computed letter by
  letter (`b = (a, c)`, `c = (a, d)`, `d = (1, b)`); iterating gives level-3 sections (`sec3`).
* Sections are a cocycle: `sec3 (u ++ u') v = sec3 u (act3 u' v) ++ sec3 u' v`, where
  `act3 u'` is a bijection of the 8 level-3 vertices.  Hence if `u` and `u'` have level-3
  sections of total lengths `≤ K` and `≤ K'`, so has `u ++ u'`, with `K + K'`.
* A shortest word for `g` reduces (free product `ℤ/2 * (ℤ/2)²`) to a normal form
  `[a] x₁ a x₂ a … xₘ a [x]`.  Cut `x₁ a … xₘ a` greedily into blocks `xᵢ a … xⱼ a` with
  `4 F(block) ≤ 3 |block|`, where `F` is the total length of the reduced level-3 sections: a
  finite check (`check_nil_eight`, by `decide`) shows every run of 8 pairs has such a prefix.
  Fewer than 8 pairs left over, and the end letters, cost a bounded amount.

The hypothesis `g ∈ St(3)` is not needed.
-/

namespace Garrido.GR.L48

open Garrido

/-! ### Letters and evaluation -/

inductive Ltr | a | b | c | d
  deriving DecidableEq, Repr

inductive NL | b | c | d
  deriving DecidableEq, Repr

def ltrAut : Ltr → BinaryTreeAut
  | .a => grigA
  | .b => grigB
  | .c => grigC
  | .d => grigD

theorem ltrAut_mem (x : Ltr) : ltrAut x ∈ GrigorchukGroup := by
  apply Subgroup.subset_closure
  cases x <;> simp [ltrAut]

def ltrG (x : Ltr) : GrigorchukGroup := ⟨ltrAut x, ltrAut_mem x⟩

def ev (u : List Ltr) : GrigorchukGroup := (u.map ltrG).prod

/-! ### Relations -/

/-! ### Sections of words -/

/-! ### Reduction to normal form `[a] x₁ a … xₘ a [x]` -/

structure NF where
  lead : Bool
  xs : List NL
  t : Option NL

/-! ### The finite check -/

/-! ### Bounds on the total length of level-3 sections -/

/-! ### Words and word length in `Γ` -/

/-! ### Lemma 4.8 -/


end Garrido.GR.L48

namespace Garrido.GR.Gro

open Chou

section Ball
variable {G : Type*} [Group G] (S : Set G)

end Ball

section Index
variable {G : Type*} [Group G] (S : Set G) (H : Subgroup G)


end Index

section Grig

section Hyp
variable (h_psi : ∀ n : ℕ,
    (∀ g : GrigorchukGroup, g ∈ levelStabilizer n → ∀ v : Fin n → Bool,
        treeSection (g : BinaryTreeAut) (List.ofFn v) ∈ GrigorchukGroup) ∧
      (∀ g h : GrigorchukGroup, g ∈ levelStabilizer n → h ∈ levelStabilizer n →
        ∀ v : Fin n → Bool, treeSection ((g * h : GrigorchukGroup) : BinaryTreeAut) (List.ofFn v) =
          treeSection (g : BinaryTreeAut) (List.ofFn v) * treeSection (h : BinaryTreeAut) (List.ofFn v)) ∧
      ∀ g h : GrigorchukGroup, g ∈ levelStabilizer n → h ∈ levelStabilizer n →
        (∀ v : Fin n → Bool, treeSection (g : BinaryTreeAut) (List.ofFn v) =
          treeSection (h : BinaryTreeAut) (List.ofFn v)) → g = h)

variable (h48 : ∀ (g : GrigorchukGroup) (hg : g ∈ levelStabilizer 3)
    (h : (Fin 3 → Bool) → GrigorchukGroup)
    (hh : ∀ v, (h v : BinaryTreeAut) = treeSection (g : BinaryTreeAut) (List.ofFn v)),
    (∑ v, (wordLength (h v) : ℝ)) ≤ 3 / 4 * (wordLength g : ℝ) + 8)

variable (h_index : (levelStabilizer 3).index = 2 ^ 7)

end Hyp


end Grig

end Garrido.GR.Gro

namespace Garrido.GR.Final

open Garrido

theorem treeSection_a_mul_mul_a (u : GrigorchukGroup) (hu : u ∈ levelStabilizer 1) :
    ∃ h : GrigorchukGroup.a * u * GrigorchukGroup.a ∈ levelStabilizer 1,
      stOnePair ⟨_, h⟩ = (stOnePair ⟨u, hu⟩).swap :=
  by first | exact Garrido.GR.St.treeSection_a_mul_mul_a' | (intros; apply Garrido.GR.St.treeSection_a_mul_mul_a' <;> assumption)


end Garrido.GR.Final

open Garrido

theorem solution (u : GrigorchukGroup) (hu : u ∈ levelStabilizer 1) :
    ∃ h : GrigorchukGroup.a * u * GrigorchukGroup.a ∈ levelStabilizer 1,
      stOnePair ⟨_, h⟩ = (stOnePair ⟨u, hu⟩).swap :=
  Garrido.GR.Final.treeSection_a_mul_mul_a u hu
