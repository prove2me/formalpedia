-- Prove2me | solution 1 for GlobalTheory.DatumLaw.suppQ_of_JQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:44.109541+00:00
-- url     : https://prove2.me/submissions/1d5ab57f-5116-4e6f-9e44-3b0ca91af52a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_DatumLaw_ent_div
import Theorems.hex_f3.hex_ed.Thm_GlobalTheory_DatumLaw_ent_int
import Theorems.hex_a3.hex_ca.Thm_GlobalTheory_DatumLaw_scE_zero
import Theorems.hex_0b.hex_5f.Thm_GlobalTheory_DatumLaw_stdAt_eq
import Theorems.hex_df.hex_5e.Thm_GlobalTheory_LastSteps_mem_sclLat
import Theorems.hex_ff.hex_09.Thm_GlobalTheory_SymLevelInv_mem_sclLat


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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution {kj : ℕ} (hk : k₀ ≤ kj) (hn : kj ≤ n) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ JQ P (qOf P) kj n c) :
    SuppQ P (kj + c) (n + c) (n + c) (entB (qOf P) k₀ c n c n 0 0 g.toLinearMap) := by
  refine ⟨ent_int (stdAt_eq (E := E) (P := P) (n := n) (c := c) ▸ hg.1), fun p p' h1 h2 h3 => ?_⟩
  have e : parL P (qOf P) kj n c = midL P k₀ n c 0 fun l => kj + c ≤ l := by
    ext v
    unfold parL midL
    rw [LastSteps.mem_sclLat, LastSteps.mem_sclLat]
    refine forall_congr' fun l => ?_
    have := l.2
    rw [scE_zero, zero_add, if_congr (show (kj ≤ l.1 ∧ l.1 < n) ↔ kj + c ≤ fPos k₀ c n l.1 by
      unfold fPos; split_ifs <;> omega) rfl rfl]
  exact ent_div (D := fun l => kj + c ≤ l) (by omega) (e ▸ hg.2) h2 (by omega) h1 (by omega)
end GlobalTheory.DatumLaw
