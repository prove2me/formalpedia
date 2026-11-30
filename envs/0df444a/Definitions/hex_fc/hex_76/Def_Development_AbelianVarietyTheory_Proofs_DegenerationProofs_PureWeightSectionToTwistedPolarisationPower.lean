-- Prove2me | Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:01:57.367488+00:00
-- url     : https://prove2.me/theorems/fc768246-ce66-5b24-9b1f-53643efcdeee
-- title:
--   Pure Weight Section To Twisted Polarisation Power
-- statement:
--   Definitions and structural lemmas for Pure Weight Section To Twisted Polarisation Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
namespace GlobalTheory.ZH.TwSec
section Cochain
variable {X Y Z : Scheme.{0}} {I I' : Type}
def Fam (W : I → X.Opens) (c : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ) (a : ∀ i, Γ(X, W i)) : Prop :=
  ∀ y i j, y ∈ W i → y ∈ W j → gs (𝟙 X) y (W i) (a i) = (c y i j).val * gs (𝟙 X) y (W j) (a j)
def Cob (W : I → X.Opens) (c : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ) : Prop :=
  ∃ u : ∀ i, Γ(X, W i)ˣ, ∀ y i j, y ∈ W i → y ∈ W j → gm (𝟙 X) y (W i) (u i) = c y i j * gm (𝟙 X) y (W j) (u j)
variable {W : I → X.Opens} {W' : I' → X.Opens} {c c₁ : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ}
  {c' : ∀ y : X, I' → I' → (X.presheaf.stalk y)ˣ}
theorem Cob.zpow (h : Cob W c) (n : ℤ) : Cob W (fun y i j => c y i j ^ n) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨fun i => u i ^ n, fun y i j hi hj => by
    rw [map_zpow, map_zpow, hu y i j hi hj, mul_zpow]⟩
theorem Cob.inv (h : Cob W c) : Cob W (fun y i j => (c y i j)⁻¹) := by
  simpa only [zpow_neg, zpow_one] using h.zpow (-1)
abbrev tr (L : LB X) (r : Z ⟶ X) (z : Z) (i j : L.ι) : (Z.presheaf.stalk z)ˣ := gm r z (L.U i ⊓ L.U j) (L.g i j)
def Fam.sec {L : LB X} {a : ∀ i, Γ(X, L.U i)} (h : Fam L.U (tr L (𝟙 X)) a) : LB.Sec L :=
  ⟨a, fun i j => fn_ext fun y hy => by
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, h y i j hy.1 hy.2]⟩
end Cochain
section Datum
variable {S Z : Scheme.{0}} (E : SplitExt S)
def cb (χ : E.X) (r : Z ⟶ E.B.left) (z : Z) (j j' : E.ChartIdx) : (Z.presheaf.stalk z)ˣ :=
  ∏ k, tr (E.O (E.basis k)).L r z (j k) (j' k) ^ E.basis.repr χ k
def IsProd (χ : E.X) : Prop :=
  Cob (fun p : (E.O χ).L.ι × E.ChartIdx => (E.O χ).L.U p.1 ⊓ E.chart p.2)
    (fun y p q => tr (E.O χ).L (𝟙 _) y p.1 q.1 * (cb E χ (𝟙 _) y p.2 q.2)⁻¹)
variable {E}
variable (E)
variable {E} {G : Over S} [GrpObj G] (D : E.GtDatum G)
def mg (χ : E.X) (z : G.left) (j : E.ChartIdx) : (G.left.presheaf.stalk z)ˣ :=
  ∏ k, gm (𝟙 _) z (D.q.left ⁻¹ᵁ E.chart j) (D.u j k) ^ E.basis.repr χ k
end Datum
section Fibre
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
def cP (y : Φ.E.B.left) (l l' : Φ.N₀.ι) : (Φ.E.B.left.presheaf.stalk y)ˣ :=
  tr Φ.N₀ (𝟙 _) y l l' ^ d * cb Φ.E α (𝟙 _) y (Φ.ch l) (Φ.ch l')
def term (l : Φ.N₀.ι) (w : Γ(Φ.E.B.left, Φ.N₀.U l)) : Γ(Φ.G.left, (Φ.H d).U l) :=
  (Φ.D.q.left.app (Φ.N₀.U l)).hom w * WtPart.mono Φ.D (Φ.ch l) _ (Φ.le l) (Multiplicative.ofAdd α)
variable {Φ d α}
variable {N : ℕ} (π : Φ.Pol N) (α)
def ψ : Fin 2 → (Φ.E.B.left ⟶ π.PB.A.left) :=
  ![π.β.hom.left, (π.β.hom * (Over.homMk Φ.E.B.hom (Category.comp_id _) ≫ π.c α)).left]
variable (d)
abbrev tw : LB Φ.E.B.left := LB.LinComb π.PB.L (ψ α π) ![((N * d : ℕ) : ℤ) - 1, 1]
variable {α d}
def ρ : Φ.E.B ⟶ Out.baseOver (Sp k) ⊗ π.PB.A := lift (Over.homMk Φ.E.B.hom (Category.comp_id _)) π.β.hom
end Fibre
end GlobalTheory.ZH.TwSec
end


