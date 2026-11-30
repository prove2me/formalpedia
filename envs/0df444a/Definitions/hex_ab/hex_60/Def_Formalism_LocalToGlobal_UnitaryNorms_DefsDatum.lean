-- Prove2me | Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
-- name    : Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:50:50.327262+00:00
-- url     : https://prove2.me/theorems/ab600a18-9a96-4852-a292-24b02799e625
-- title:
--   Defs Datum
-- statement:
--   Definitions and structural lemmas for Defs Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/DefsDatum.lean

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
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
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
def OverPF (p : ℕ) (v : HeightOneSpectrum (𝓞 H.F)) : Prop := ((p : ℕ) : 𝓞 H.F) ∈ v.asIdeal
def PvSet (𝔭 : HeightOneSpectrum (𝓞 H.K)) (v : HeightOneSpectrum (𝓞 H.F)) : Set (HeightOneSpectrum (𝓞 H.E)) :=
  {w | w ∈ aboveF (L := H.E) H.F v ∧ w.under (𝓞 H.K) = 𝔭}
structure PlacesOverCommonPrime where

  pK : HeightOneSpectrum (𝓞 H.K)

  pK' : HeightOneSpectrum (𝓞 H.K)
  pK_over : ((H.pde : ℕ) : 𝓞 H.K) ∈ pK.asIdeal
  pK'_over : ((H.pde' : ℕ) : 𝓞 H.K) ∈ pK'.asIdeal

  P : ∀ v : HeightOneSpectrum (𝓞 H.F), OverPF H H.pde v → HeightOneSpectrum (𝓞 H.E)

  P' : ∀ v : HeightOneSpectrum (𝓞 H.F), OverPF H H.pde' v → HeightOneSpectrum (𝓞 H.E)

  P_mem : ∀ v hv, P v hv ∈ PvSet H pK v
  P'_mem : ∀ v hv, P' v hv ∈ PvSet H pK' v
structure ClsRepK where
  rep : ClassGroup (𝓞 H.K) → (nonZeroDivisors (Ideal (𝓞 H.K)))
  rep_cls : ∀ c, ClassGroup.mk0 (rep c) = c
variable {H}
def idK (p : ℕ) : Ideal (𝓞 H.K) := Ideal.span {((p : ℕ) : 𝓞 H.K)}
def PrimeToPl (𝔞 : Ideal (𝓞 H.K)) (v : HeightOneSpectrum (𝓞 H.E)) : Prop := ¬ 𝔞 ≤ (v.under (𝓞 H.K)).asIdeal
end Formalism.L2.Host


