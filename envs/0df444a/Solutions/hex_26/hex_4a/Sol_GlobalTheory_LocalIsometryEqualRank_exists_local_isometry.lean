-- Prove2me | solution 1 for GlobalTheory.LocalIsometryEqualRank.exists_local_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:48.803799+00:00
-- url     : https://prove2.me/submissions/3baef507-2046-4951-97b8-322b8484b1bf

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
import Theorems.hex_85.hex_d9.Thm_GlobalTheory_LocalIsometryEqualRank_exists_of_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalIsometryEqualRank
theorem solution : ∀ (D : D7) (V V' : Formalism.BasicNotions.TH.HSp D), V'.rank = V.rank → ∀ v : HeightOneSpectrum (𝓞 D.host.F), ∃ (φ : Matrix (Fin V'.rank) (Fin V.rank) (Fv D.host.F v ⊗[D.host.F] D.host.E)) (ψ : Matrix (Fin V.rank) (Fin V'.rank) (Fv D.host.F v ⊗[D.host.F] D.host.E)), φ * ψ = 1 ∧ ψ * φ = 1 ∧ (Formalism.UG.cT (sigR (Fv D.host.F v) D.sp.cm.sig) φ * JR (Fv D.host.F v) V'.gram : Matrix (Fin V.rank) (Fin V'.rank) (Fv D.host.F v ⊗[D.host.F] D.host.E)) * φ = JR (Fv D.host.F v) V.gram ∧ ∀ x, x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := D.host.F) V v ↔ φ.mulVec x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := D.host.F) V' v := by
  intro D V V' hr v
  have := D.host.isCMField_hostE
  have key := exists_of_cm (E := D.host.E) D.sp.cm V V' hr v
  exact key
