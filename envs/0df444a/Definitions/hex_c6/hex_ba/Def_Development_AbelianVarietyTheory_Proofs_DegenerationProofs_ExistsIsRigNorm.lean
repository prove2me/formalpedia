-- Prove2me | Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:28.486558+00:00
-- url     : https://prove2.me/theorems/c6ba4c15-838d-4737-bdb5-9c8f3014ab93
-- title:
--   Exists Is Rig Norm
-- statement:
--   Definitions and structural lemmas for Exists Is Rig Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsRigNorm.lean

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
namespace GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
section Bundle
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
def wg (w : LB.Iso (L.pull φ) (M.pull j)) {Z : Scheme.{0}} (q : Z ⟶ HK) (z : Z) (a : M.ι) (b : L.ι) :
    (Z.presheaf.stalk z)ˣ :=
  gm q z ((M.pull j).U (fun _ => a) ⊓ (L.pull φ).U (fun _ => b)) (w.s (fun _ => a, fun _ => b))
def wv (w : LB.Iso (L.pull φ) (M.pull j)) (q : Sp (PadicAlgCl p) ⟶ HK) (a : M.ι) (b : L.ι) : ℝ :=
  un p (wg w q (z₀ p) a b)
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K]
  [Algebra V K] [IsFractionRing V K]
end Bundle
section Test
variable {C : Core} {T : C.Theta} {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y)
abbrev jg : pullback τ.H.hom (Out.jK τ.V) ⟶ τ.H.left := pullback.fst τ.H.hom (Out.jK τ.V)
def IsLift (c : Sp (OO p) ⟶ τ.H.left) (q : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)) : Prop :=
  c ≫ τ.H.hom = spMap τ.j ∧ q ≫ jg τ = gPt p ≫ c
variable {τ} {c c' : Sp (OO p) ⟶ τ.H.left} {q q' : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)}
variable (E : T.Ext τ)
def IsRigNorm (ρ : ℝ) : Prop :=
  ∀ c q (u : Sp (PadicAlgCl p) ⟶ C.U.toScheme) (a : E.L.L.ι) (b : T.L.L.ι), IsLift τ c q →
    q ≫ τ.φ = u ≫ eSec C.A → c (cPt p) ∈ E.L.L.U a → (q ≫ τ.φ) (z₀ p) ∈ T.L.L.U b →
    un p (gm u (z₀ p) (LB.wchart T.L.L (fun _ : PUnit => eSec C.A) fun _ => b) (T.L.rig.s fun _ => b)) *
      wv E.w q a b = ρ
variable {E}
end Test
end GlobalTheory.ZJ.TestNorm


