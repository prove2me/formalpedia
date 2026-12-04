-- Prove2me | Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:07.701297+00:00
-- url     : https://prove2.me/theorems/cae13a43-5c36-5ba5-b4a3-791d6089005e
-- title:
--   Cut JASASection Cut
-- statement:
--   Definitions and structural lemmas for Cut JASASection Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASectionCut.lean

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_ca.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
def SARadSec : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq),
    Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π' → ∀ e : M.Ty P → ℂ → (Wq →L[ℂ] Wp), Gauge.IsFrameB P Bs e →
      ∀ U : M.Ty P → MA.SmQ P.r P.TT, ∃ Φ ∈ Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π', ∀ q : MA.Qp P.r P.TT,
        Φ q.1.1 (NF.muZ P.k P.r Bs.μsec q.1.2) =
          (((Real.sqrt (MA.wq P.k q.1 P.TT))⁻¹ : ℝ) : ℂ) • ∑ ρ, (U ρ : MA.Qp P.r P.TT → ℂ) q • e ρ q.1.2
def SADescend : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq)),
    inWb k r z → inWb k r z' → ∀ Φ ∈ Q.RadSp k r z z' π π',
      ∃ D₀ : Set (Q.Mx k r), Q.IsDom k r z z' 0 D₀ ∧ ∃ K ∈ Q.FFl k r z z' π π' 0 D₀,
        ∀ c ∈ OmX r, ∀ g ∈ Q.Glev k r (Fin.last r), 0 < Q.GGl k r z z' g →
          Q.wCell k r (Fin.last r) c * g ∈ D₀ ∧ K (Q.wCell k r (Fin.last r) c * g) = Φ c g
def SACover : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), inWb k r z → inWb k r z' →
    ∀ g ∈ Q.Glev k r 0 ∩ Q.OmPlus k r z z', ∃ n ∈ Q.Nlev k r 0, ∃ n' ∈ Q.Nlev k r 0, ∃ c ∈ OmX r,
      ∃ g₁ ∈ Q.Glev k r (Fin.last r), 0 < Q.GGl k r z z' g₁ ∧ g = n * (Q.wCell k r (Fin.last r) c * g₁) * n'
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


