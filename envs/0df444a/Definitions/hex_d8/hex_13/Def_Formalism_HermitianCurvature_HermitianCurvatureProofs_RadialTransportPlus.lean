-- Prove2me | Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialTransportPlus
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialTransportPlus
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:19:55.292434+00:00
-- url     : https://prove2.me/theorems/d81397c0-9fa6-5aad-854d-cf2f08507032
-- title:
--   Radial Transport Plus
-- statement:
--   Definitions and structural lemmas for Radial Transport Plus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialTransportPlus.lean

import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def RadTransportPl : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (j : ℕ) (hj : j + 1 ≤ P.r)
    (X : Q.ActualOps (JC.parLev P j).k (JC.parLev P j).r (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π')
    (μ : Measure (Mt P.k (P.r - j))) (L) (st)
    (Xs : Q.ActualOps (JC.parLev P (j + 1)).k (JC.parLev P (j + 1)).r (p.T.bs (j + 1)).z (p.T.bs (j + 1)).z'
      (p.T.bs (j + 1)).π (p.T.bs (j + 1)).π')
    (μs : Measure (Mt P.k (P.r - (j + 1)))) (Ls) (sts),
    P5.IsData (JC.parLev P j) (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π' X μ L st p.l0 →
    KB.ZetaNorm (p.T.bs j) μ →
    P5.IsData (JC.parLev P (j + 1)) (p.T.bs (j + 1)).z (p.T.bs (j + 1)).z' (p.T.bs (j + 1)).π
      (p.T.bs (j + 1)).π' Xs μs Ls sts p.l0 →
    KB.ZetaNorm (p.T.bs (j + 1)) μs →
    ∀ t : ℂ, t ≠ 0 →
      ∃ T : Q.RadSp P.k (P.r - j) (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π' →ₗ[ℂ]
          Q.RadSp P.k (P.r - (j + 1)) (p.T.bs (j + 1)).z (p.T.bs (j + 1)).z' (p.T.bs (j + 1)).π
            (p.T.bs (j + 1)).π',
        (∀ Φ c g, (T Φ : Q.Fn P.k (P.r - (j + 1)) (Wq →L[ℂ] Wp)) c g =
          (Φ : Q.Fn P.k (P.r - j) (Wq →L[ℂ] Wp)) (fun l => consC t c (Fin.cast (by omega) l))
            (D.castM (by omega) (ιLev P.k 1 (P.r - (j + 1)) g))) ∧
        ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Wd.Letter ℂ S))
          (x y : Wd.Ix S → Q.RadSp P.k (P.r - j) (p.T.bs j).z (p.T.bs j).z' (p.T.bs j).π (p.T.bs j).π')
          (c : Fin (P.r - j) → ℂ) (c₀ : Fin (P.r - (j + 1)) → ℂ),
          P5.ph L st μ (⟨0, by change 0 < P.r - j; omega⟩ : Fin (JC.parLev P j).r) w x y c t =
            ((‖t‖ ^ (-2 : ℤ) : ℝ) : ℂ) *
              P5.RRform Ls sts μs 0 w
                (fun a => T (P5.act (P5.bTl L (⟨0, by change 0 < P.r - j; omega⟩ : Fin (JC.parLev P j).r) w) x a))
                (fun a => T (P5.act (P5.bTl L (⟨0, by change 0 < P.r - j; omega⟩ : Fin (JC.parLev P j).r) w) y a))
                c₀
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
end Formalism.FourierDecayAlt.P


