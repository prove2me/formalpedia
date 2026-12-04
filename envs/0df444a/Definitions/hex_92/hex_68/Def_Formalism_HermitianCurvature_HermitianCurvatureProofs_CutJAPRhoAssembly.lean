-- Prove2me | Definitions.hex_92.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoAssembly
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoAssembly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:10:02.550613+00:00
-- url     : https://prove2.me/theorems/92685bd8-0012-5163-a7fe-41a8ae99c27e
-- title:
--   Cut JAPRho Assembly
-- statement:
--   Definitions and structural lemmas for Cut JAPRho Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoAssembly.lean

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace Asm
variable {k r : ℕ}
section Wp
variable {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
variable [FiniteDimensional ℂ Wp]
end Wp
section Proj
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end Proj
def PrDef {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (P : M.Par)
    (z : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp)) (ρ : M.Ty P) (a : Fin (2 * P.r + P.k + 1) → ℂ) :
    Wp →L[ℂ] Wp :=
  haveI := Classical.dec
  if 0 < PRho.nrmW P.k P.r z a then
    (K P.k P.r z (SSn.prWv P.k P.r z a) π (fun w => M.xC P ρ (w - ((P.k : ℂ) - 2) / 2))).starProjection
  else 0
end Asm
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut


