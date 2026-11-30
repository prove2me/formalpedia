-- Prove2me | Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:05:55.356148+00:00
-- url     : https://prove2.me/theorems/22ec5273-f1bd-5894-8e24-a4d45189c738
-- title:
--   At Pt Rel
-- statement:
--   Definitions and structural lemmas for At Pt Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
namespace Formalism.L2.SG.Pf.FinXP
section Mono
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
def smono (π : Fin n → Fin n) (c ε : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun a b => (if b = π a then c a else 0) * ε b
end Mono
section PtStruct
variable {K : Type} [Field K]
end PtStruct
section Cell
variable {K : Type} [Field K] [StarRing K] {r : ℕ}
end Cell
section Geo
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def coefM (F : FlagG S r T) (Y : S.V →ₗ[E] S.V) : Matrix (Fin (r + 1)) (Fin (r + 1)) E :=
  fun d ρ => if hd : d.val < ρ.val then F.coefX (Y (F.fvec ρ)) ⟨d.val, by omega⟩ else 0
end Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def AtPtRelevantAll : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (t : Formalism.L2.SG.TermDef.Term D u u' F0 what₂)
    (w : Point D.host.E (D.R.rS + 1)), t.atPt w → t.relevant
end Formalism.L2.SG.Pf.FinXP
end


