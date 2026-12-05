-- Prove2me | solution 1 for GlobalTheory.StringDecomp.cont_epsQU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:33.299041+00:00
-- url     : https://prove2.me/submissions/662a4098-0480-4f6d-be41-e1362a5e64eb

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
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
theorem solution : Continuous fun g => ((epsQU N A i g : (Qbar (N.l i))ˣ) : Qbar (N.l i)) := by
  have e : (fun g => ((epsQU N A i g : (Qbar (N.l i))ˣ) : Qbar (N.l i))) = fun g =>
      algebraMap ℚ_[N.l i] (Qbar (N.l i)) (((cycZ (F := H.E) (Ω := N.Om) (N.l i) g : ℤ_[N.l i]ˣ) : ℤ_[N.l i]) :
        ℚ_[N.l i]) := by
    funext g
    exact A.iotaQ_alg i _
  rw [e]
  have h1 : Continuous fun g => ((cycZ (F := H.E) (Ω := N.Om) (N.l i) g : ℤ_[N.l i]ˣ) : ℤ_[N.l i]) :=
    Units.continuous_val.comp (continuous_cycZ H.E N.Om (N.l i))
  have h2 : Continuous fun z : ℤ_[N.l i] => (z : ℚ_[N.l i]) := continuous_subtype_val
  exact (continuous_algebraMap ℚ_[N.l i] (Qbar (N.l i))).comp (h2.comp h1)
