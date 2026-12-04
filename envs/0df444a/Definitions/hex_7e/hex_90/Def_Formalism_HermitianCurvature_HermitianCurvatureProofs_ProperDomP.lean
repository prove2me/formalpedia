-- Prove2me | Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:58:43.670284+00:00
-- url     : https://prove2.me/theorems/7e90a26e-52a4-5317-ab83-35655aa11a7a
-- title:
--   Proper Dom P
-- statement:
--   Definitions and structural lemmas for Proper Dom P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ProperDomP.lean

import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_50.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixLeviBlockThree
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
def ProperDomP : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (j : ℕ) (hj : j ≤ P.r) (Cs : Set (B.Mat P.k P.r)), IsCompact Cs →
    PartialBesselProperness.Proper (p.T.bs j) p.T.base (by omega : j + (P.r - j) = P.r) Cs (domP P.k P.r j p.T.base.z p.T.base.z')
end Formalism.FourierDecayAlt.P.PBQ
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


