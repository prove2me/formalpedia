-- Prove2me | solution 1 for GlobalTheory.St.G.Dual.hR_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:41:54.834141+00:00
-- url     : https://prove2.me/submissions/5e4a4aa8-d7f8-4f3f-8213-aae01d741572

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Theorems.hex_85.hex_05.Thm_PI_SelfDualLoc_W_hform_map
import Theorems.hex_be.hex_7e.Thm_PI_SelfDualLoc_W_sigR_inclE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Dual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.St.G.Dual
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (a b : Fin n → E) :
    hR σ J R (fun i => inclE (F := F) R (a i)) (fun i => inclE (F := F) R (b i)) =
      inclE (F := F) R (hform (σ : E →+* E) J a b) :=
  PI.SelfDualLoc.W.hform_map (σ : E →+* E) J (sigR σ R) (inclE (F := F) R)
    (fun e => (PI.SelfDualLoc.W.sigR_inclE σ R e).symm) a b
end GlobalTheory.St.G.Dual
