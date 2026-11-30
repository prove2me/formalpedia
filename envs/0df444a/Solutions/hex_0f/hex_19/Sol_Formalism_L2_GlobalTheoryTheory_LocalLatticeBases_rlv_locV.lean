-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_locV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:25:03.320536+00:00
-- url     : https://prove2.me/submissions/5515afbb-7ec2-45eb-8a80-33318867d5ad

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_90.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_two
import Theorems.hex_36.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_latS_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {n : Type} [Fintype n] [DecidableEq n] (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime]
    (hN : ∀ a : 𝓞 E, a ∉ P → a ∉ Q → ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ b : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) r = b * a)
    {L M : Submodule (𝓞 E) (n → E)} (hP : Formalism.HermitianLatticesTheory.localization₂ P L ≤ Formalism.HermitianLatticesTheory.localization₂ P M)
    (hQ : Formalism.HermitianLatticesTheory.localization₂ Q L ≤ Formalism.HermitianLatticesTheory.localization₂ Q M) :
    latS (F := F) (v.adicCompletion F) (intV E v) L ≤ latS (F := F) (v.adicCompletion F) (intV E v) M := by
  apply rlv_latS_mono
  intro x hx
  obtain ⟨a, haP, haQ, hax⟩ := rlv_two P Q hP hQ hx
  obtain ⟨r, hr, b, hb⟩ := hN a haP haQ
  refine ⟨r, hr, ?_⟩
  rw [hb, mul_smul]
  exact M.smul_mem b hax
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
