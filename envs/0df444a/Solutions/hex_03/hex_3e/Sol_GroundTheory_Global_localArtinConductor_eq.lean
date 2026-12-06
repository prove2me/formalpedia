-- Prove2me | solution 1 for GroundTheory.Global.localArtinConductor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:34:07.155309+00:00
-- url     : https://prove2.me/submissions/41b56e1a-d631-404a-bdbe-cff612fb092d

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Theorems.hex_b0.hex_bd.Thm_GroundTheory_Global_charArtinConductor_localToGlobal_eq
import Theorems.hex_ab.hex_33.Thm_GroundTheory_Global_natCast_localArtinConductor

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
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.Global
theorem _root_.solution (ρ : Representation ℂ Gal(L/K) V) (w w' : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal] :
    localArtinConductor v w ρ = localArtinConductor v w' ρ := by
  apply Rat.cast_injective (α := ℂ)
  rw [natCast_localArtinConductor, natCast_localArtinConductor]
  exact charArtinConductor_localToGlobal_eq v ρ.character (fun g h ↦ ρ.char_conj g h) w w'
end GroundTheory.Global
