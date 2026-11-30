-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.Loc.intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:55.281+00:00
-- url     : https://prove2.me/submissions/3a23223d-4278-47ce-8dcb-acedfd9f1a4a

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_ed.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_Loc_mem_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {A B : Lat ξ E} {ϖ : Ω} {p q : ℕ} {J J' : Cpt ξ → (E →ₗ[Ω] (Fin (p + q) → Ω))}
  {x y : Cpt ξ} {v : Fin p → E} {w : Fin q → E} {T : Matrix (Fin (p + q)) (Fin q) Ω}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
namespace Loc
theorem _root_.solution (h : Loc A B ϖ J J' x v w T y) : IntM (regAt ξ y) (Mat (J' x) w)ᵀ :=
  fun i k => (h.sb.1 _ (h.mem_b i) k).1
end Loc
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
