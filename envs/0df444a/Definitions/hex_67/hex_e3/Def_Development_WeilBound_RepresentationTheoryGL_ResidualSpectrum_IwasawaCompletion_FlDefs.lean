-- Prove2me | Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:44:00.665155+00:00
-- url     : https://prove2.me/theorems/67e39a64-78c0-5b73-9e1c-3163a50a5b14
-- title:
--   Fl Defs
-- statement:
--   Definitions and structural lemmas for Fl Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/FlDefs.lean

import Mathlib
import Definitions.hex_dd.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LeviMaps
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def wPart (N : ℕ) (w : HeightOneSpectrum (𝓞 E)) : GA E N →* GL (Fin N) (w.adicCompletion E) :=
  Matrix.GeneralLinearGroup.map ((pLoc E w).comp (pFin E))
abbrev iota (N : ℕ) (w : HeightOneSpectrum (𝓞 E)) : GL (Fin N) (w.adicCompletion E) →* GA E N :=
  (finGL E N).comp (locGL E N w)
def awayPart (N : ℕ) (w : HeightOneSpectrum (𝓞 E)) (g : GA E N) : GA E N :=
  g * (iota N w (wPart N w g))⁻¹
def fixedSub {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X) (C : Subgroup G) :
    Submodule ℂ X where
  carrier := {v | ∀ c ∈ C, ρ c v = v}
  add_mem' := fun {u v} hu hv c hc => by rw [map_add, hu c hc, hv c hc]
  zero_mem' := fun c _ => map_zero _
  smul_mem' := fun z v hv c hc => by rw [map_smul, hv c hc]
def rtw {c : ℕ} {n : Fin c → ℕ} (w : HeightOneSpectrum (𝓞 E)) (x : ∀ i, GL (Fin (n i)) (w.adicCompletion E))
    (t : (∀ i, GA E (n i)) → ℂ) : (∀ i, GA E (n i)) → ℂ :=
  fun m => t fun i => m i * iota (n i) w (x i)
end PositivityTheory.Rg.Rs.C3.Fl
end


