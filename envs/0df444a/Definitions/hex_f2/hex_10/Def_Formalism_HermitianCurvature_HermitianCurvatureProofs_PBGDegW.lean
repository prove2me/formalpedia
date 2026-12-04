-- Prove2me | Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:54:21.295386+00:00
-- url     : https://prove2.me/theorems/f210f69b-8cb6-5433-ba3f-674fb79100b4
-- title:
--   PBGDeg W
-- statement:
--   Definitions and structural lemmas for PBGDeg W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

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
section eqgv
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {S : Type}
end eqgv
section deg
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def SlicePoly {k r : ℕ} (T : D.LevTower k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ r)
    (h : C.LPt) (hh : D.ptSize h = j) : Prop :=
  ∀ (w' : List C.Letter) (b : Bool) (δ : ℝ) (e : Fin 2), ∃ Cf : Fin (j + 1) → Wd.Ix (Fin w'.length) →
      B.Mat k (r - j) → (Wq →L[ℂ] Wp),
    Cf (Fin.last j) = (if e = 0 then KB.slv T F j hj w' h hh else 0) ∧
    (∀ l, ∃ ε, ∀ a, JC.NiceCoef (T.bs j) ε (Cf l a)) ∧
    ∀ t : ℝ, EqGV (fun a => KB.slv T F j hj ((b, t + δ) :: w') h hh (Fin.cons e a)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • Cf l)
variable {P : M.Par} (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
  (w : List C.Letter) (h h' : C.LPt) (hh : D.ptSize h = j) (hh' : D.ptSize h' = j) (s : ℂ)
  (Mo : (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) →ₗ[ℂ]
      (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)))
def xP (ys : List ℝ) : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp) :=
  KB.waveG (p.T.bs j) s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (KB.slv p.T F j hj (KB.plusW ys w) h hh))
def xM (ys : List ℝ) : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp) :=
  KB.slv p.T F j hj (KB.minusW ys w) h' hh'
def Wv (ys : List ℝ) : ℂ := KB.pairJ (p.form j hj w) ys (xP p F j hj w h hh s Mo ys) (xM p F j hj w h' hh' ys)
end deg
def Lst (K m : ℕ) (y : Fin K → ℝ) : List ℝ := List.ofFn fun b : Fin m => if hb : m - 1 - b < K then y ⟨m - 1 - b, hb⟩ else 0
section final
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def SlicePolyAll : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), KB.CptCoef p.T.base F → ∀ (j : ℕ) (hj : j ≤ P.r) (h : C.LPt)
    (hh : D.IsLocPt h j), SlicePoly p.T F j hj h hh.2
end final
end Formalism.FourierDecayAlt.P.PBG


