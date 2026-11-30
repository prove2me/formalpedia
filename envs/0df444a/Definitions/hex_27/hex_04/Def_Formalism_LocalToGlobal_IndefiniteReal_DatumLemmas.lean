-- Prove2me | Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:55.1779+00:00
-- url     : https://prove2.me/theorems/27043056-2db2-51eb-bb9e-4c2c34d68118
-- title:
--   Datum Lemmas
-- statement:
--   Definitions and structural lemmas for Datum Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DatumLemmas.lean

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.IndefR.Datum
end Formalism.IndefR.Datum
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
namespace Formalism.IndefR.Datum.Brg
section Gen
variable {R : Type*} [CommRing R] (c : R →+* R) {n m : ℕ}
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev GG (S : HSp D) : Matrix (Fin S.rank) (Fin S.rank) (AE D) := S.gram.map (incA D)
abbrev GI (S : HSp D) : Matrix (Fin S.rank) (Fin S.rank) (AE D) := (S.gram⁻¹).map (incA D)
end Formalism.IndefR.Datum.Brg
end


