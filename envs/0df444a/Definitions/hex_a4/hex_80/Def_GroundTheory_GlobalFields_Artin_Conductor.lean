-- Prove2me | Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
-- name    : GroundTheory_GlobalFields_Artin_Conductor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:29.894258+00:00
-- url     : https://prove2.me/theorems/a4801383-3dd6-5422-8fc7-0839c43cfc34
-- title:
--   Conductor
-- statement:
--   Definitions and structural lemmas for Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Conductor.lean

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
namespace GroundTheory.Global
section Transport
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra F L₁] [ValuativeExtension F L₁] [FiniteDimensional F L₁] [IsGalois F L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra F L₂] [ValuativeExtension F L₂] [FiniteDimensional F L₂] [IsGalois F L₂]
end Transport
section Local
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
def localToGlobal (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Gal(w.adicCompletion L/v.adicCompletion K) →* Gal(L/K) :=
  (MulAction.stabilizer Gal(L/K) w.asIdeal).subtype.comp
    (decompositionMulEquiv v w).symm.toMonoidHom
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
def localArtinConductor (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (ρ : Representation ℂ Gal(L/K) V) : ℚ :=
  artinConductor (ρ.comp (localToGlobal v w))
def artinExponent (ρ : Representation ℂ Gal(L/K) V) : ℕ :=
  ⌊localArtinConductor v (placeAbove (L := L) v) ρ⌋₊
end Local
section Ideal
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
def artinConductorIdeal (ρ : Representation ℂ Gal(L/K) V) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ artinExponent v ρ
def artinConductorConstant (ρ : Representation ℂ Gal(L/K) V) : ℕ :=
  (discr K).natAbs ^ finrank ℂ V * Ideal.absNorm (artinConductorIdeal ρ)
end Ideal
end GroundTheory.Global


