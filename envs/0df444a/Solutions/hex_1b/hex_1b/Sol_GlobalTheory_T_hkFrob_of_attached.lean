-- Prove2me | solution 1 for GlobalTheory.T.hkFrob_of_attached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:51.116152+00:00
-- url     : https://prove2.me/submissions/3d34e1e5-eca3-41cb-8f35-b79388d930a9

import Mathlib
import Definitions.hex_fe.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttached
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_23.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkFrobOfAttachedStatement
import Theorems.hex_0e.hex_18.Thm_GlobalTheory_TripleGal_HkFrobProof_hkFrob_of_tripleAtt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), TripleAtt D.naut bkP i s → HkFrob i s := by
  first | exact @GlobalTheory.TripleGal.HkFrobProof.hkFrob_of_tripleAtt | exact GlobalTheory.TripleGal.HkFrobProof.hkFrob_of_tripleAtt | (intros; apply GlobalTheory.TripleGal.HkFrobProof.hkFrob_of_tripleAtt <;> assumption)
end _root_.GlobalTheory.T
