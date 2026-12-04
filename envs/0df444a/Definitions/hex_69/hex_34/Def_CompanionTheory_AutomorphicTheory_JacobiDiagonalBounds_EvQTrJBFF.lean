-- Prove2me | Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:45:55.543797+00:00
-- url     : https://prove2.me/theorems/6934f6d6-6e05-540c-b6d0-68c1487821d3
-- title:
--   Ev QTr JBFF
-- statement:
--   Definitions and structural lemmas for Ev QTr JBFF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/EvQTrJBFF.lean

import Definitions.hex_71.hex_80.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_StepCpt
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_51.hex_0a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellSmoothness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
def LocLift : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (J J₀ : B.Mat k r → (Wq →L[ℂ] Wp)) (g₀ : B.Mat k r),
    J ∈ Q.FFl k r Bs.z Bs.z' Bs.π Bs.π' 0 (OmB Bs) → J₀ ∈ Q.FFl k r Bs.z Bs.z' Bs.π Bs.π' 0 (OmB Bs) →
    g₀ ∈ JF.Om k r Bs.z Bs.z' → J₀ g₀ ≠ 0 →
    (∀ H : B.Mat k r → (Wq →L[ℂ] Wp), KB.CptCoef Bs H → B.JF Bs H ∈ Q.FFl k r Bs.z Bs.z' Bs.π Bs.π' 0 (OmB Bs)) →
    ∃ F₁ : B.Mat k r → (Wq →L[ℂ] Wp), KB.CptCoef Bs F₁ ∧ ∃ U : Set (B.Mat k r), IsOpen U ∧ g₀ ∈ U ∧
      ∀ g ∈ U, g ∈ B.GV k r → B.JF Bs F₁ g = J g
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def PD {E : Type} [AddCommGroup E] [Module ℂ E] (o : ℕ) (f : ℕ → E) : Prop :=
  ∃ a : ℕ → E, ∀ s : ℕ, f s = ∑ n ∈ Finset.range (o + 1), (s : ℂ) ^ n • a n
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


