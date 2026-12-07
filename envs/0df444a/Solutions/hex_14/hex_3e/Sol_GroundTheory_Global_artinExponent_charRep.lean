-- Prove2me | solution 1 for GroundTheory.Global.artinExponent_charRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:59.879059+00:00
-- url     : https://prove2.me/submissions/4682b37a-8b65-40fe-8ca0-c339ef92b7a9

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Theorems.hex_68.hex_26.Thm_GroundTheory_Global_artinConductor_charRep_eq_sInf
import Theorems.hex_cc.hex_58.Thm_GroundTheory_Global_unitFiltrationUnits_eq_unitsLevel
import Theorems.hex_79.hex_3b.Thm_GroundTheory_Global_charRep_eq_comp_restrictNormalHom
import Theorems.hex_b4.hex_f9.Thm_GroundTheory_Global_artinExponent_comp_restrictNormalHom
import Theorems.hex_5f.hex_a0.Thm_GroundTheory_Global_artinExponent_eq
import Theorems.hex_a2.hex_b7.Thm_GroundTheory_Global_ker_localSymbol
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective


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
open IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    artinExponent v (charRep χ) = localConductorExponent (charField χ) v := by
  rw [charRep_eq_comp_restrictNormalHom, artinExponent_comp_restrictNormalHom]
  let u := placeAbove (L := charField χ) v
  have hinj : Function.Injective ((charBar χ).comp (localToGlobal v u)) :=
    (charBar_injective χ).comp (Subtype.val_injective.comp (decompositionMulEquiv v u).symm.injective)
  have h := artinExponent_eq v (charRep (charBar χ)) u
  rw [localArtinConductor] at h
  change _ = artinConductor (charRep ((charBar χ).comp (localToGlobal v u))) at h
  rw [artinConductor_charRep_eq_sInf _ hinj] at h
  have h' := Nat.cast_injective (R := ℚ) h
  rw [h', localConductorExponent, ker_localSymbol (charField χ) v ⟨u, inferInstance⟩]
  simp_rw [unitFiltrationUnits_eq_unitsLevel]
end GroundTheory.Global
