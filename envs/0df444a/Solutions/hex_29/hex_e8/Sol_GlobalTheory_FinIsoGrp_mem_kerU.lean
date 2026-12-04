-- Prove2me | solution 1 for GlobalTheory.FinIsoGrp.mem_kerU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:23:46.078165+00:00
-- url     : https://prove2.me/submissions/a63900b0-dfd4-40d4-87c3-22569965e6d1

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinIsoGrp
open Formalism.UG
variable {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
namespace GlobalTheory.FinIsoGrp
theorem _root_.solution (σ : R →+* R) (p : R →+* R₁) (J : Matrix n n R) (g : UJ σ J) :
    g ∈ kerU σ p J ↔ (g.1 : Matrix n n R).map p = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
end GlobalTheory.FinIsoGrp
