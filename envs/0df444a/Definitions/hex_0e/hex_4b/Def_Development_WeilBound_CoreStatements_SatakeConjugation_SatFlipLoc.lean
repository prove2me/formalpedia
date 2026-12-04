-- Prove2me | Definitions.hex_0e.hex_4b.Def_Development_WeilBound_CoreStatements_SatakeConjugation_SatFlipLoc
-- name    : Development_WeilBound_CoreStatements_SatakeConjugation_SatFlipLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:37.209061+00:00
-- url     : https://prove2.me/theorems/0e4bfbe6-dac1-5cdc-8e27-e758cbf17cc4
-- title:
--   Sat Flip Loc
-- statement:
--   Definitions and structural lemmas for Sat Flip Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/SatFlipLoc.lean

import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a5.hex_c1.Thm_GlobalTheory_WeylGL_flip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace PositivityTheory.NCmp
open GlobalTheory.CuspRep
def SatFlipLoc : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (w : HeightOneSpectrum (𝓞 L))
    (σ : SmIrr (GL (Fin a) (w.adicCompletion L))) (B : Multiset ℂˣ), GlobalTheory.LFun.HasSatGL w σ.ρ B →
      GlobalTheory.LFun.HasSatGL (conjSrc (cc L) w) (σ.ρ.comp (ParLaws.flip (conjLoc (cc L) w) a)) (B.map (·⁻¹))
end PositivityTheory.NCmp


