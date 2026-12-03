-- Prove2me | Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:55.045159+00:00
-- url     : https://prove2.me/theorems/c5749bf8-ac90-5914-be0b-ad8388b9d354
-- title:
--   Form Alternating
-- statement:
--   Definitions and structural lemmas for Form Alternating, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
def mulM (A : C ⥤ CommAlgCat.{0} R) : GlobalTheory.CatH.Mult (CH.modF A) where
  mul T := LinearMap.mul R (A.obj T)
  one T := (1 : A.obj T)
  mul_assoc T x y z := mul_assoc (G := A.obj T) x y z
  mul_comm T x y := mul_comm (G := A.obj T) x y
  one_mul T x := one_mul (M := A.obj T) x
  map_mul {X Y} f x y := map_mul (A.map f).hom (show A.obj X from x) y
  map_one {X Y} f := map_one (A.map f).hom
abbrev Co (A : C ⥤ CommAlgCat.{0} R) (n : ℕ) := ∀ s : ComposableArrows C n, A.obj (s.obj (Fin.last n))
variable {A : C ⥤ CommAlgCat.{0} R}
def dd (n : ℕ) (z : Co A n) : Co A (n + 1) := CH.d (CH.modF A) n z
def cp {p q n : ℕ} (h : p + q = n) (f : Co A p) (g : Co A q) : Co A n := (CH.mulP A).cupC h f g
def tm {p n : ℕ} (s : ComposableArrows C n) (f : Co A p) (g : Fin (p + 1) → Fin (n + 1)) (hg : Monotone g) :
    A.obj (s.obj (Fin.last n)) := CH.term (CH.modF A) s f g hg
def one : Co A 0 := fun _ => 1
section cp
variable {p q n : ℕ} (h : p + q = n)
end cp
def pw (a b : Co A 1) : Co A 1 := fun s => a s * b s
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
section filtered
variable {A : C ⥤ CommAlgCat.{0} R}
def In (a : IdF A) {n : ℕ} (z : Co A n) : Prop := ∀ s : ComposableArrows C n, z s ∈ a.S (s.obj (Fin.last n))
variable {a : IdF A} {n : ℕ} {f g : Co A n}
theorem In.tm {p : ℕ} {f : Co A p} (hf : In a f) (s : ComposableArrows C n) (g : Fin (p + 1) → Fin (n + 1))
    (hg : Monotone g) : tm s f g hg ∈ a.S (s.obj (Fin.last n)) :=
  a.map_mem _ (hf (hg.functor ⋙ s))
end filtered
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
def gm (a : Co Φ.A 1) : Co Φ.A 1 := fun s => Φ.dp 2 (a s)
def Cob (Fil : ℤ → IdF Φ.A) (m : ℕ) : ∀ n : ℕ, Co Φ.A n → Prop
  | 0, z => In (Fil ((m + 1 : ℕ) : ℤ)) z
  | n + 1, z => ∃ b : Co Φ.A n, In (Fil (m : ℤ)) b ∧ In (Fil ((m + 1 : ℕ) : ℤ)) (z - dd n b)
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
def Coc (Fil : ℤ → IdF Φ.A) (a : Co Φ.A 1) : Prop := In (Fil ((1 : ℕ) : ℤ)) a ∧ dd 1 a = 0
noncomputable def wd : ∀ j : ℕ, (Fin j → Co Φ.A 1) → Co Φ.A j
  | 0, _ => one
  | j + 1, c => cp rfl (wd j (c ∘ Fin.castSucc)) (c (Fin.last j))
theorem In.J (hF : IsFil Φ Fil) {n : ℕ} {a : Co Φ.A n} (h : In (Fil ((1 : ℕ) : ℤ)) a) : In Φ.J a := fun s => by
  have := h s
  rw [Nat.cast_one, hF.one] at this
  exact this
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
section rep
variable {A : C ⥤ CommAlgCat.{0} R}
def pj (a b : IdF A) {n : ℕ} (z : Co A n) (hz : In a z) : CH.Cn (sq a b) n := fun s => sqMk a b (z s) (hz s)
end rep
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
def pr {j : ℕ} (k : Fin j) : Fin 2 → Fin (j + 1) := fun i => ⟨k + i, by omega⟩
theorem pr_mono {j : ℕ} (k : Fin j) : Monotone (pr k) := fun a b hab =>
  show (k : ℕ) + a ≤ k + b from Nat.add_le_add_left hab _
variable {d : ℕ} (E : Frame Φ d)
def ca (σ : ∀ T : C, E.D ⟶ T) (i : Fin d) : Co Φ.A 1 := fun s => E.a σ i (s.map (homOfLE (Fin.le_last 0)))
def cx (σ : ∀ T : C, E.D ⟶ T) (x : Φ.A.obj E.D) : Co Φ.A 0 := fun s => (Φ.A.map (σ (s.obj (Fin.last 0)))).hom x
def cb (σ σ' : ∀ T : C, E.D ⟶ T) (i : Fin d) : Co Φ.A 0 := fun s => E.τ i (σ _) (σ' _)
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
variable {d : ℕ} (E : Frame Φ d)
end
end GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
end GlobalTheory.CompanionTheory.AltForm


