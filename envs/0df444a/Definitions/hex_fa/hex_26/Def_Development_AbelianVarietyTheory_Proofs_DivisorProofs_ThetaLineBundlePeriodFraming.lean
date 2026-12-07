-- Prove2me | Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:20.753263+00:00
-- url     : https://prove2.me/theorems/fa26cbdc-a193-57b6-90a8-c0457770719a
-- title:
--   Theta Line Bundle Period Framing
-- statement:
--   Definitions and structural lemmas for Theta Line Bundle Period Framing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineBundlePeriodFraming.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Theorems.hex_54.hex_79.Thm_P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SymChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (transl per IsBundleIso mulPullFactor)
section
open MonObj CartesianMonoidalCategory
end
section Lift
variable {k : Type} [CommRing k] {X : Scheme.{0}} {q : X ⟶ Sp k} {σ : k →+* ℂ}
theorem range_sub (O : X.Opens) {y : Sp ℂ ⟶ X} (hy : ⊤ ≤ y ⁻¹ᵁ O) :
    Set.range y.base ⊆ Set.range O.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  exact hy (show z ∈ (⊤ : (Sp ℂ).Opens) from trivial)
def liftPt (O : X.Opens) (y : CxPts q σ) (h : y ∈ ptsIn q σ O) : CxPts (O.ι ≫ q) σ :=
  ⟨IsOpenImmersion.lift O.ι y.1 (range_sub O h), by
    rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact y.2⟩
end Lift
section Gen
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
variable {k' : Type} [CommRing k'] {Y' : Scheme.{0}} {p' : Y' ⟶ Sp k'} {σ' : k' →+* ℂ}
  {κ : Type} [Fintype κ] {f : κ → (Y' ⟶ Y)} {z : CxPts p' σ'} {m : κ → CxPts p σ}
end Gen
section Hol
variable {k : Type} [CommRing k] {X : Scheme.{0}} {q : X ⟶ Sp k} {σ : k →+* ℂ}
open Classical in

def evLift (O : X.Opens) (W : O.toScheme.Opens) (s : Γ(O.toScheme, W)) (y : CxPts q σ) : ℂ :=
  if h : y ∈ ptsIn q σ O then ev (O.ι ≫ q) σ W s (liftPt O y h) else 0
end Hol
section SymLB
open MonObj
abbrev symLB {S : Scheme.{0}} (A : Over S) [GrpObj A] (U : S.Opens) (L : LB A.left) :
    LB (A.hom ⁻¹ᵁ U).toScheme :=
  LB.LinComb L (K := Fin 2) ![(A.hom ⁻¹ᵁ U).ι ≫ (ι[A]).left, (A.hom ⁻¹ᵁ U).ι] ![1, -1]
end SymLB
section Core
open MonObj
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {σ : k →+* ℂ} {A : Over S}
  [GrpObj A] {g : ℕ} {h : VMetric p (omega A) g} {c : AlgChart p σ 1}
  {τ : V 1 → Matrix (Fin g) (Fin g) ℂ} {ex : Pt (V 1) g → CxPts (A.hom ≫ p) σ}
end Core
end GlobalTheory.SymChart


