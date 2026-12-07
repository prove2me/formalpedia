-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.KFin.HermForm.sigR_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:23:40.303517+00:00
-- url     : https://prove2.me/submissions/1c3266dc-ad36-44e3-b5bc-ac068d4a8e15

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_68.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.HermForm
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem solution (a : E) : sigR R σ (inclR (F := F) R a) = inclR (F := F) R (σ a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
