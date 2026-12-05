-- Prove2me | solution 1 for GlobalTheory.StringDecomp.epsQU_frob
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:44.089363+00:00
-- url     : https://prove2.me/submissions/3942cdda-8f53-4acd-81ff-b9d813127f8b

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_37.hex_30.Thm_GlobalTheory_StringDecomp_epsQU_inv_val
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
theorem solution {w : PlE H} (hl : w ∉ placesOver H.E (N.l i)) {B : ValuationSubring N.Om}
    {σ : G H.E N.Om} (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ) :
    (A.iotaQC i).toRingHom (((epsQU N A i)⁻¹ σ : (Qbar (N.l i))ˣ) : Qbar (N.l i)) = (((normV w : ℕ) : ℂ))⁻¹ := by
  rw [epsQU_inv_val, map_inv₀]
  congr 1
  show (A.iotaQC i).toRingHom (iotaOQ N A i (algebraMap ℤ_[N.l i] (N.O i)
    ((cycZ (F := H.E) (Ω := N.Om) (N.l i) σ : ℤ_[N.l i]ˣ) : ℤ_[N.l i]))) = _
  rw [cycZ_of_isFrob hl hB hσ]
  simp only [map_natCast]
