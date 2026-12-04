-- Prove2me | Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:14:43.685181+00:00
-- url     : https://prove2.me/theorems/e68c4a39-acc4-5f3d-ba63-7e1f6adaedae
-- title:
--   PBGWave
-- statement:
--   Definitions and structural lemmas for PBGWave, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section sesq
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (Dv : V → Prop) (Dv' : V' → Prop) (f : V → V' → ℂ)
end sesq
section dec
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def DecV {S : Type} (x : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)) : Prop := ∀ a (A : ℝ) (m : ℕ), B.InCC A m (x a)
end dec
section pairJ
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter)
end pairJ
section wave
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def EqGV {S : Type} (x y : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)) : Prop := ∀ a, ∀ g ∈ B.GV k ρ, x a g = y a g
end wave
end Formalism.FourierDecayAlt.P.PBG


