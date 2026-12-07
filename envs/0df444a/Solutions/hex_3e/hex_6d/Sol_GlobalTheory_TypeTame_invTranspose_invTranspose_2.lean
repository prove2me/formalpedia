-- Prove2me | solution 2 for GlobalTheory.TypeTame.invTranspose_invTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:55.474085+00:00
-- url     : https://prove2.me/submissions/4439544c-31b5-488f-b9c2-4dc6566fdd1f

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypeTame
theorem solution {R : Type} [CommRing R] (n : ℕ) (g : GL (Fin n) R) :
    invTranspose n (invTranspose n g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
