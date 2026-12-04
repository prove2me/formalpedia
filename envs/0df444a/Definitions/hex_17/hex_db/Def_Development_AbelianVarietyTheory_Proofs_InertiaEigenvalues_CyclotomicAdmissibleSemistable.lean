-- Prove2me | Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:31.239385+00:00
-- url     : https://prove2.me/theorems/17db53bb-8294-5c42-8144-b37635bac360
-- title:
--   Cyclotomic Admissible Semistable
-- statement:
--   Definitions and structural lemmas for Cyclotomic Admissible Semistable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicAdmissibleSemistable.lean

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon.Inhab
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def cyc (K : FinExt l) (a : ℤ) : ↥(GK K) →* GL (Fin 1) ↥(MaximalUnramifiedExtension l) :=
  (Units.map ((Matrix.scalar (Fin 1)).comp (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l))).toMonoidHom).comp
    ((zpowGroupHom a).comp (P.χQ.comp (GK K).subtype))
end GlobalTheory.PMon.Inhab
end


