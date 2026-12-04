-- Prove2me | Definitions.hex_7f.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFModelNFg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NFModelNFg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:30.107342+00:00
-- url     : https://prove2.me/theorems/7f201d17-c432-55e4-85cb-06d9d239f62e
-- title:
--   NFModel NFg
-- statement:
--   Definitions and structural lemmas for NFModel NFg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFModelNFg.lean

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
def NFModelNFg : Prop :=
  ∀ (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r), 0 < P.TT → MA.IsModelLevel P (MA.DQ P) L →
    ∀ (l0 : ℕ) (Y : Finset ℝ) (w : List C.Letter), TBB.AdmW P l0 Y w → ∀ e : Wd.Ix (Fin w.length),
      ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (i i' : Fin m → ℕ) (h : Fin m → List (MA.A P (MA.DQ P))),
        (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, i j + i' j = w.length) ∧
        (∀ j, (h j).length = w.length ∧ ∀ a ∈ h j, a ∈ MA.hatSet P L) ∧
        ∑ e' : Wd.Ix (Fin w.length),
            (Fr.ofWord L (MA.startM P (MA.DQ P) l0) (D.positionted w)).F e e' *
              Wd.uw (MA.sites P (MA.DQ P)) (D.positionted w) e' =
          ∑ j, b j * L.Di ^ i j * L.Dbi ^ i' j * (h j).prod
end
end Formalism.FourierDecayAlt.P.CutBP


