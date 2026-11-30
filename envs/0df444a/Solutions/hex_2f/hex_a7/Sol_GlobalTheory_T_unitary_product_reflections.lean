-- Prove2me | solution 1 for GlobalTheory.T.unitary_product_reflections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:34.234049+00:00
-- url     : https://prove2.me/submissions/852edd7f-885b-4676-a6ca-27debc1dac90

import Mathlib
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_cd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflectionsStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_e5.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_exists_qr_list


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] (c : R →+* R), (∀ x, c (c x) = x) → NormOneGen c → ∀ {M : ℕ} (Jm : Matrix (Fin M) (Fin M) R), (∀ i j, c (Jm j i) = Jm i j) → ∀ e : Fin M → Fin M → R, (∀ i j, i ≠ j → Formalism.UG.hform c Jm (e i) (e j) = 0) → (∀ i, IsUnit (Formalism.UG.hform c Jm (e i) (e i))) → IsUnit (Matrix.of e).det → ∀ x : GL (Fin M) R, x ∈ Formalism.UG.UJ c Jm → ∃ l : List (GL (Fin M) R), (∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) ∧ l.prod = x := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list | exact GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list | (intros; apply GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list <;> assumption)
end _root_.GlobalTheory.T
