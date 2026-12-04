-- Prove2me | Definitions.hex_dd.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LeviMaps
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LeviMaps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:36:05.545366+00:00
-- url     : https://prove2.me/theorems/dd78e8ae-3ea5-50df-b7a1-b2bea28e8484
-- title:
--   Levi Maps
-- statement:
--   Definitions and structural lemmas for Levi Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/LeviMaps.lean

import Mathlib
import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.RSHS.LeviInductionForms
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
def LocMaps (I : Submodule ℂ (Sm E N)) (w : HeightOneSpectrum (𝓞 E)) {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (GL (Fin N) (w.adicCompletion E)) X) : Type :=
  {F : X →ₗ[ℂ] Sm E N // (∀ v, F v ∈ I) ∧ ∀ g v, F (ρ g v) = finRep E N (locGL E N w g) (F v)}
def LeviMaps {c : ℕ} {n : Fin c → ℕ} (T : Submodule ℂ ((∀ i, GA E (n i)) → ℂ)) (w : HeightOneSpectrum (𝓞 E))
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (∀ i, GL (Fin (n i)) (w.adicCompletion E)) X) : Type :=
  {Φ : X →ₗ[ℂ] ((∀ i, GA E (n i)) → ℂ) // (∀ v, Φ v ∈ T) ∧
    ∀ g v, Φ (ρ g v) = fun m => Φ v fun i => m i * finGL E (n i) (locGL E (n i) w (g i))}
end PositivityTheory.RSHS.LeviInductionForms
end


