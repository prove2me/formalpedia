-- Prove2me | Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:12.239489+00:00
-- url     : https://prove2.me/theorems/aa2ae8a3-7746-43f3-ad4f-e2fd1e776d07
-- title:
--   Exists Iso Of Section Ring Equiv
-- statement:
--   Definitions and structural lemmas for Exists Iso Of Section Ring Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
section General
variable {X X' Y Z : Scheme.{0}}
end General
section Sections
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
abbrev ch (L : LB X) (j : Fin 1 → L.ι) : X.Opens := LB.wchart L (fun _ : Fin 1 => 𝟙 X) j
def fn (a : H0 L n) (j : Fin 1 → L.ι) : Γ(X, ch L j) := a.f j
abbrev sv (r : Z ⟶ X) (z : Z) (a : H0 L n) (j : Fin 1 → L.ι) : Z.presheaf.stalk z := gs r z (ch L j) (fn a j)
theorem exists_mul (a : H0 L n) (b : H0 L m) : ∃ d : H0 L (n + m), ∀ j, fn d j = fn a j * fn b j :=
  ⟨secOfGerm (M := LB.LinComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => ((n + m : ℕ) : ℤ))) (fun j => fn a j * fn b j)
    fun y j j' hj hj' => by
      refine (gs_mul (𝟙 X) y _ hj (fn a j) (fn b j)).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg Units.val
        (gm_linComb L (fun _ : Fin 1 => 𝟙 X) _ (𝟙 X) y j j' hj hj')) (gs_mul (𝟙 X) y _ hj' (fn a j') (fn b j'))).symm)
      refine (congrArg₂ (· * ·) (sec_trans a (𝟙 X) y hj hj') (sec_trans b (𝟙 X) y hj hj')).trans ?_
      simp only [trF, Fintype.prod_unique, Nat.cast_add, zpow_add, Units.val_mul]
      exact mul_mul_mul_comm _ _ _ _, fun _ => rfl⟩
def IsQuot (t u : H0 L n) (W : X.Opens) (f : Γ(X, W)) : Prop :=
  ∀ (x : X) (j : Fin 1 → L.ι), x ∈ W → x ∈ ch L j → sv (𝟙 X) x t j = sv (𝟙 X) x u j * gs (𝟙 X) x W f
def PresMul (θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)) : Prop :=
  ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : H0 L' n) (b : H0 L' m) (d : H0 L' (n + m)),
    (∀ j, fn d j = fn a j * fn b j) →
      ∀ j, fn (θ (n + m) (hn.trans (Nat.le_add_right n m)) d) j = fn (θ n hn a) j * fn (θ m hm b) j
def PresAdd (θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)) : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (a b d : H0 L' n), (∀ j, fn d j = fn a j + fn b j) →
    ∀ j, fn (θ n hn d) j = fn (θ n hn a) j + fn (θ n hn b) j
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)}
theorem PresMul.exists_mul (h : PresMul θ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (e : k = n + m) (a : H0 L' n)
    (b : H0 L' m) : ∃ d : H0 L' k, (∀ j, fn d j = fn a j * fn b j) ∧
      ∀ j, fn (θ k hk d) j = fn (θ n hn a) j * fn (θ m hm b) j := by
  subst e
  obtain ⟨d, hd⟩ := SecRingIso.exists_mul a b
  exact ⟨d, hd, h n m hn hm a b d hd⟩
theorem PresAdd.exists_add (h : PresAdd θ) (hn : 1 ≤ n) (a b : H0 L' n) :
    ∃ d : H0 L' n, (∀ j, fn d j = fn a j + fn b j) ∧ ∀ j, fn (θ n hn d) j = fn (θ n hn a) j + fn (θ n hn b) j :=
  ⟨DVR.SecOps.secAdd a b, fun _ => rfl, h n hn a b _ fun _ => rfl⟩
theorem PresMul.symm (h : PresMul θ) : PresMul (fun n hn => (θ n hn).symm) := fun n m hn hm a b d hd j => by
  obtain ⟨e, he, he'⟩ := h.exists_mul hn hm (hn.trans (Nat.le_add_right n m)) rfl ((θ n hn).symm a) ((θ m hm).symm b)
  simp only [Equiv.apply_symm_apply] at he'
  obtain rfl : d = θ _ (hn.trans (Nat.le_add_right n m)) e := DVR.SecOps.sec_ext fun j => (hd j).trans (he' j).symm
  simp only [Equiv.symm_apply_apply]
  exact he j
theorem PresAdd.symm (h : PresAdd θ) : PresAdd (fun n hn => (θ n hn).symm) := fun n hn a b d hd j => by
  obtain ⟨e, he, he'⟩ := h.exists_add hn ((θ n hn).symm a) ((θ n hn).symm b)
  simp only [Equiv.apply_symm_apply] at he'
  obtain rfl : d = θ _ hn e := DVR.SecOps.sec_ext fun j => (hd j).trans (he' j).symm
  simp only [Equiv.symm_apply_apply]
  exact he j
end Sections
section Relation
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
def Corresp (θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)) (φ : Z ⟶ X) (ψ : Z ⟶ X') : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (a b : H0 L' n) (z : Z), (φ z ∈ nonzeroLocus (θ n hn b) ↔ ψ z ∈ nonzeroLocus b) ∧
    ∀ j j', ψ z ∈ nonzeroLocus b → φ z ∈ ch L j → ψ z ∈ ch L' j' →
      sv φ z (θ n hn a) j * sv ψ z b j' = sv φ z (θ n hn b) j * sv ψ z a j'
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
def FnCorresp (θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)) (hn : 1 ≤ n) (s : H0 L' n)
    (f : Γ(X, nonzeroLocus (θ n hn s))) (g : Γ(X', nonzeroLocus s)) : Prop :=
  ∃ (k : ℕ) (hk : 1 ≤ k) (t u : H0 L' k), nonzeroLocus s ≤ nonzeroLocus u ∧
    nonzeroLocus (θ n hn s) ≤ nonzeroLocus (θ k hk u) ∧ IsQuot (θ k hk t) (θ k hk u) _ f ∧ IsQuot t u _ g
variable {hn : 1 ≤ n} {s : H0 L' n}
end Relation
end SecRingIso
end GlobalTheory


