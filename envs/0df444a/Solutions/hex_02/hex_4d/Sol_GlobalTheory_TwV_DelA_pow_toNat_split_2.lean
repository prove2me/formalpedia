-- Prove2me | solution 2 for GlobalTheory.TwV.DelA.pow_toNat_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:29:35.77967+00:00
-- url     : https://prove2.me/submissions/acacf458-50b9-4341-89fb-54dda533067f

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorMatricesAtComplexPointStatement
import Definitions.hex_4a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumeratorDivDenominatorAtComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
theorem _root_.solution {K : Type} [Field K] {a : K} (ha : a ≠ 0) (e : ℤ) :
    a ^ e.toNat = a ^ (-e).toNat * a ^ e := by
  rcases le_or_gt 0 e with he | he
  · have h1 : (-e).toNat = 0 := by omega
    rw [h1, _root_.pow_zero, _root_.one_mul, ← zpow_natCast, Int.toNat_of_nonneg he]
  · have h1 : e.toNat = 0 := by omega
    rw [h1, _root_.pow_zero, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ha,
      neg_add_cancel, zpow_zero]
