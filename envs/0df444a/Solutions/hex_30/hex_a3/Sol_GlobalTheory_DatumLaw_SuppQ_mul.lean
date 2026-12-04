-- Prove2me | solution 1 for GlobalTheory.DatumLaw.SuppQ.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:22.927832+00:00
-- url     : https://prove2.me/submissions/493b0aba-54db-4965-a485-5bda3d89078a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_1a.hex_df.Thm_GlobalTheory_DatumLaw_dT_mul
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}
namespace GlobalTheory.DatumLaw
namespace SuppQ
theorem _root_.solution {r : ℕ} (h : IsMul n A B C) (hb : r ≤ b) (hn : r ≤ n) (ha : r ≤ a) (hA : SuppQ P r b n A)
    (hB : SuppQ P r n a B) : SuppQ P r b a C ∧ dT (red P C) r = dT (red P A) r * dT (red P B) r := by
  refine ⟨⟨h.int hA.1 hB.1, fun p p' h1 h2 h3 => h.div hA.1 hB.1 h2 (by omega) fun l hl => ?_⟩, ?_⟩
  · by_cases hlr : l < r
    · exact Or.inl (hA.2 p l h1 h2 hlr)
    · exact Or.inr (hB.2 l p' (by omega) hl h3)
  · exact dT_mul hn (fun u l hu h1 h2 => (of_div (hB.2 l u h1 h2 hu)).2)
      fun u u' hu hu' => h.red hA.1 hB.1 (by omega) (by omega)
end SuppQ
end GlobalTheory.DatumLaw
