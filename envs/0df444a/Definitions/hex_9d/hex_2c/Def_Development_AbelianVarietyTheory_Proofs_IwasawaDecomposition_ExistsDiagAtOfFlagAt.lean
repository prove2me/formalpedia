-- Prove2me | Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:41:36.111063+00:00
-- url     : https://prove2.me/theorems/9d2ca33c-83e3-553f-965f-6f11e45fa53d
-- title:
--   Exists Diag At Of Flag At
-- statement:
--   Definitions and structural lemmas for Exists Diag At Of Flag At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagAtOfFlagAt.lean

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransitionUniqueAndPoints
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulEqOneOfSubst
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
namespace GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
theorem inf_le_preimage (q q' : LatChart Z L) (hg : q.g = q'.g) : q.U ⊓ q'.U ≤ q.g ⁻¹ᵁ (q.V ⊓ q'.V) :=
  fun z hz => ⟨q.le hz.1, by rw [hg]; exact q'.le hz.2⟩
def pullInf (q q' : LatChart Z L) (hg : q.g = q'.g) : Γ(B.X, q.V ⊓ q'.V) →+* Γ(Z.X, q.U ⊓ q'.U) :=
  (q.g.appLE _ _ (inf_le_preimage q q' hg)).hom
def crd (q q' : LatChart Z L) (l : Fin q'.n) (j : Fin q.n) : Γ(B.X, q.V ⊓ q'.V) :=
  (q.frame.basis (inf_le_left : q.V ⊓ q'.V ≤ q.V)).repr (GlobalTheory.Twist.resM _ inf_le_right (q'.m l)) j
def crossC (q q' : LatChart Z L) (hg : q.g = q'.g) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) (l : Fin q'.n) :
    Γ(Z.X, q.U ⊓ q'.U) :=
  ∑ j, pullInf q q' hg (crd q q' l j) * resG _ inf_le_left (q.c σ i j)
def extMat (q : LatChart Z L) (σ : E →+* ℂ) : GL (Fin q.n) Γ(Z.X, q.U) := (q.ext σ).choose
def extEmb (q : LatChart Z L) (σ : E →+* ℂ) : Fin (Dw.mult σ) ↪ Fin q.n := (q.ext σ).choose_spec.choose
def diagFn (q q' : LatChart Z L) (hg : q.g = q'.g) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) : Γ(Z.X, q.U ⊓ q'.U) :=
  ∑ l, crossC q q' hg σ i l *
    resG _ inf_le_right ((((q'.extMat σ)⁻¹ : GL (Fin q'.n) Γ(Z.X, q'.U)) : Matrix (Fin q'.n) (Fin q'.n) Γ(Z.X, q'.U))
      l (q'.extEmb σ i))
end GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
end GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
end GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
end GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
end GlobalTheory.LocM.LatChart
namespace GlobalTheory.LocM.LatChart
end GlobalTheory.LocM.LatChart


