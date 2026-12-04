-- Prove2me | Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:05:11.963376+00:00
-- url     : https://prove2.me/theorems/6c11ea46-7237-5b4a-ad53-e80a8fdba0ac
-- title:
--   Up Lat Loc0 Of
-- statement:
--   Definitions and structural lemmas for Up Lat Loc0 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/UpLatLoc0Of.lean

import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix IsDedekindDomain
namespace PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}
def AwayLat0 (T : Forms0 D u) : Prop :=
  ∀ (v v' : (D.mem u).A.vT), v' ≠ v → ∀ (c c' : (D.mem u).C.cls 0)
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : T.cls0.lev.U),
    (∀ v'', v'' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v'') η.1 = 1) →
    bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 * (T.cls0.y c').1 = (T.cls0.y c).1 * η.1 * κ.1 →
    Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v') (mulLat γ.1.1 (Ld D u 0 (Nat.zero_le _) c')) =
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v') (Ld D u 0 (Nat.zero_le _) c)
end PI.UnitaryGroupMassFormula.IAT
end


