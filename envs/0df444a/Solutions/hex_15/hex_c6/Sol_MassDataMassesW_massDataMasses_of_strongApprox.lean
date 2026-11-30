-- Prove2me | solution 1 for MassDataMassesW.massDataMasses_of_strongApprox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:39.009398+00:00
-- url     : https://prove2.me/submissions/224565a3-565c-4be5-bf8a-cb5f9f151884

import Definitions.hex_e5.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassDataMassesOf
import Definitions.hex_1b.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
import Definitions.hex_3d.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Assembly
import Theorems.hex_a9.hex_71.Thm_MassDataMassesW_elliptic_centralizer_quotient_compact
import Theorems.hex_eb.hex_9a.Thm_MassDataMassesW_massAll_of
import Theorems.hex_7d.hex_f0.Thm_MassDataMassesW_massDataMasses_of
import Theorems.hex_5e.hex_83.Thm_MassDataMassesW_n4cov_holds
import Theorems.hex_0a.hex_81.Thm_MassDataMassesW_nVolAll_of
import Theorems.hex_22.hex_d1.Thm_MassDataMassesW_splitIso_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.TypedSets
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution (hH : HinfCompact) (hK : KCompactOpen) (hC : ClassFinite) (hSA : StrongApproxN)
    (h3 : UnipotentFundamentalDomain) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A :=
  massDataMasses_of (massAll_of hH hK hC) (nVolAll_of hSA splitIso_holds h3 (elliptic_centralizer_quotient_compact hK) n4cov_holds)
end MassDataMassesW
