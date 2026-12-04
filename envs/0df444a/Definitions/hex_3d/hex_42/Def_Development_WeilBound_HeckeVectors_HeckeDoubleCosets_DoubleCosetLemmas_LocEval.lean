-- Prove2me | Definitions.hex_3d.hex_42.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocEval
-- name    : Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocEval
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:49:09.207208+00:00
-- url     : https://prove2.me/theorems/3d428400-48df-5c69-b168-d87bb91e0a9c
-- title:
--   Loc Eval
-- statement:
--   Definitions and structural lemmas for Loc Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/LocEval.lean

import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
  {δS δT : (Cv v)ˣ →* ℂˣ}
  {J : Subgroup (GL (Fin (r + c)) (Cv v))} {J' : Subgroup (GL (Fin (r + d)) (Cv v))}
def FT (δS δT : (Cv v)ˣ →* ℂˣ) (h : GL (Fin (r + d)) (Cv v) → ℂ)
    (y : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v)) (z : GL (Fin (r + d)) (Cv v)) : ℂ :=
  h z * linAct v δS δT 1 z (phiB v δT r d c) y
def FS (δS δT : (Cv v)ˣ →* ℂˣ) (h : GL (Fin (r + c)) (Cv v) → ℂ)
    (y : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v)) (z : GL (Fin (r + c)) (Cv v)) : ℂ :=
  h z * linAct v δS δT z 1 (phiB v δT r d c) y
def one0 (v : HeightOneSpectrum (𝓞 K)) (d c : ℕ) : Matrix (Fin d) (Fin c) (Cv v) → ℂ :=
  Set.indicator {x | ∀ i j, Valued.v (x i j) ≤ 1} 1
section Laws
variable (hS : IsTame v δS) (hT : IsTame v δT)
  (he : ∀ x : (Cv v)ˣ, Valued.v (x : Cv v) = 1 → δS x = δT x)
include hS hT he
end Laws
open Classical in

def eps (δ : (Cv v)ˣ →* ℂˣ) (x : Matrix (Fin r) (Fin r) (Cv v)) : ℂ :=
  if UnM x then chi0 δ x.det else 0
end CompanionTheory.D.Upq.DoubleCosetLemmas


