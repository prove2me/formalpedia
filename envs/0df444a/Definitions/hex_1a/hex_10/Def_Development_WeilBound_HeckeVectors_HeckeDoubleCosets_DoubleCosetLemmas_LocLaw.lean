-- Prove2me | Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
-- name    : Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T22:33:41.488484+00:00
-- url     : https://prove2.me/theorems/1a10502c-6c33-5e0c-a914-60866be71c1c
-- title:
--   Loc Law
-- statement:
--   Definitions and structural lemmas for Loc Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocLaw.lean

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}
def Cnd (x : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v)) : Prop :=
  UnM (bAA x) ∧ SmM (bDA x) ∧ IntM (bAD x) ∧ IntM (bDD x)
variable {J : Subgroup (GL (Fin (r + c)) (Cv v))} {J' : Subgroup (GL (Fin (r + d)) (Cv v))}
end CompanionTheory.D.Upq.DoubleCosetLemmas


