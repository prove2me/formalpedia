-- Prove2me | solution 1 for GlobalTheory.St.G.mem_hat_iff_forall_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:56:26.079297+00:00
-- url     : https://prove2.me/submissions/49c880c1-5d9d-4f77-a409-cf4ac9c7aa6c

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_LatticeStabLocal_mem_latS_adele_iff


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
namespace GlobalTheory.St.G
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → ∀ x : Fin n → E ⊗[F] Ad F, x ∈ hat F L ↔ ∀ v : HeightOneSpectrum (𝓞 F), prVec v x ∈ loc v L := by
  intro F E _ _ _ _ _ n L hL x
  haveI := hL.1
  exact GlobalTheory.LatticeStabLocal.mem_latS_adele_iff L x
end GlobalTheory.St.G
