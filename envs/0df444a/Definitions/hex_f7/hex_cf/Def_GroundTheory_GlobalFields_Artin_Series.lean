-- Prove2me | Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
-- name    : GroundTheory_GlobalFields_Artin_Series
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T22:36:40.984327+00:00
-- url     : https://prove2.me/theorems/f7cfa5bf-ef4c-54c1-8f77-495f1a59cb04
-- title:
--   Series
-- statement:
--   Definitions and structural lemmas for Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
namespace GroundTheory.Global
section Average
variable {G : Type*} [Group G]
end Average
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
section LocalAverage
variable (v : HeightOneSpectrum (𝓞 K))
end LocalAverage
variable (K L) in

def artinTerm (f : Gal(L/K) → ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) : ℂ :=
  localAverage L v f m * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ m / m
variable (K L) in

def artinLocalLog (f : Gal(L/K) → ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  ∑' m : ℕ, artinTerm K L f s v m
variable (K L) in

def artinLogL (f : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' v : HeightOneSpectrum (𝓞 K), artinLocalLog K L f s v
variable (K L) in

def artinL (f : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (artinLogL K L f s)
section Convergence
end Convergence
section Holomorphy
end Holomorphy
section Additivity
end Additivity
section Conjugation
end Conjugation
end GroundTheory.Global


