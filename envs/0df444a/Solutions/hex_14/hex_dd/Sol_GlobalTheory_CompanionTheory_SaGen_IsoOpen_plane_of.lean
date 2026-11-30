-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.IsoOpen.plane_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:50.456223+00:00
-- url     : https://prove2.me/submissions/c1d764f5-1ee8-4c34-9e73-1daad4cf39c1

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_be.hex_1b.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_form_left
import Theorems.hex_c0.hex_09.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_form_right
import Theorems.hex_ef.hex_fd.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_form_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
variable {c Jm}
namespace GlobalTheory.CompanionTheory.SaGen.IsoOpen
theorem _root_.solution (hc : ∀ t, c (c t) = t) (hJ : ∀ i j, c (Jm j i) = Jm i j) (a b : Fin M → R) (T S : R)
    (hT : c T = T) (hS : c S = S) (hSA : S * Formalism.UG.hform c Jm a a = 1)
    (hTD : T * T * (Formalism.UG.hform c Jm a a * Formalism.UG.hform c Jm b b -
      Formalism.UG.hform c Jm a b * Formalism.UG.hform c Jm b a) = -(Formalism.UG.hform c Jm a a * Formalism.UG.hform c Jm a a)) :
    ∃ (x y : R) (z : Fin M → R), Formalism.UG.hform c Jm (x • a + y • b) (x • a + y • b) = 0 ∧
      Formalism.UG.hform c Jm (x • a + y • b) z = 1 := by
  have hB : c (Formalism.UG.hform c Jm a b) = Formalism.UG.hform c Jm b a := form_conj hc hJ a b
  set A := Formalism.UG.hform c Jm a a with hA
  set B := Formalism.UG.hform c Jm a b with hBd
  set B' := Formalism.UG.hform c Jm b a with hB'
  set C := Formalism.UG.hform c Jm b b with hC
  have hcx : c (1 - T * B * S) = 1 - T * B' * S := by
    rw [map_sub, map_one, map_mul, map_mul, hT, hS, hB]
  refine ⟨1 - T * B * S, T, S • a + (0 : R) • a, ?_, ?_⟩
  · rw [form_left, form_right, form_right, hcx, hT, ← hA, ← hBd, ← hB', ← hC]
    linear_combination S * hTD + (-T * B - T * B' + T * T * B * B' * S - A - T * T * C) * hSA
  · rw [form_left, form_right, form_right, hcx, hT, ← hA, ← hB']
    linear_combination (1 - T * B' * S) * hSA
end GlobalTheory.CompanionTheory.SaGen.IsoOpen
