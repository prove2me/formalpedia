-- Prove2me | solution 1 for GlobalTheory.TwistLG.isSSRep_iotaOQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:21.015478+00:00
-- url     : https://prove2.me/submissions/54acd9f3-9ad1-4809-a406-b0f6aab05835

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b8.hex_ff.Thm_ssAscent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
open GlobalTheory GlobalTheory.TwistLG
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.TwistLG
theorem _root_.solution (i : N.Loc) {a : ℕ} (ρ : G H.E N.Om →* GL (Fin a) (N.O i))
    (h : IsSSRep (mapRep (algebraMap (N.O i) (Kf N i)) ρ)) : IsSSRep (mapRep (iotaOQ N A i) ρ) := by
  let _ : Algebra (Kf N i) (Qbar (N.l i)) := (A.iotaQ i).toAlgebra
  have : CharZero (Kf N i) := RingHom.charZero (A.iotaQ i)
  have e : mapRep (iotaOQ N A i) ρ =
      mapRep (algebraMap (Kf N i) (Qbar (N.l i))) (mapRep (algebraMap (N.O i) (Kf N i)) ρ) := by
    ext g p q
    rfl
  rw [e]
  exact ssAscent (Kf N i) (Qbar (N.l i)) (G H.E N.Om) a _ h
end GlobalTheory.TwistLG
