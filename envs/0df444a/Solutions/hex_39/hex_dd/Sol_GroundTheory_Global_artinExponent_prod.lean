-- Prove2me | solution 1 for GroundTheory.Global.artinExponent_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:35.02549+00:00
-- url     : https://prove2.me/submissions/39962bba-a49c-45b8-9210-9561c435f3e8

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Theorems.hex_4d.hex_44.Thm_GroundTheory_Global_natCast_artinExponent
import Theorems.hex_6d.hex_77.Thm_GroundTheory_Global_character_prod
import Theorems.hex_6b.hex_46.Thm_GroundTheory_LocalField_charArtinConductor_add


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
  [IsGalois K L] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (ρ : Representation ℂ Gal(L/K) V)
    (ρ' : Representation ℂ Gal(L/K) W) :
    artinExponent v (ρ.prod ρ') = artinExponent v ρ + artinExponent v ρ' := by
  apply Nat.cast_injective (R := ℂ)
  push_cast
  rw [natCast_artinExponent v _ (placeAbove v), natCast_artinExponent v ρ (placeAbove v),
    natCast_artinExponent v ρ' (placeAbove v), ← charArtinConductor_add]
  congr 1
  funext T
  rw [Pi.add_apply, character_prod]
end GroundTheory.Global
