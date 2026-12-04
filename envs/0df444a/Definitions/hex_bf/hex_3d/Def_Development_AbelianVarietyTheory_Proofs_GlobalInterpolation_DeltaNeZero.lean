-- Prove2me | Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:34:02.845559+00:00
-- url     : https://prove2.me/theorems/bf3da467-25ad-5aac-9638-006949accbfd
-- title:
--   Delta Ne Zero
-- statement:
--   Definitions and structural lemmas for Delta Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DeltaNeZero.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InterTransport
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgreeStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MovedVacuumMemThetaFunctionsAndMovesStatement
import Definitions.hex_1e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLatticesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
namespace GlobalTheory.ThetaMove.SeamMoves
variable {X : Fields} {D : D7} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ)
def reidx (a b : ℕ) : VCx X.Tau a b ≃ₗ[ℂ] TaylorLogMetric.VC D a b := LinearEquiv.funCongrLeft ℂ (Fin b → Fin a → ℂ) s.iT.symm
end GlobalTheory.ThetaMove.SeamMoves


